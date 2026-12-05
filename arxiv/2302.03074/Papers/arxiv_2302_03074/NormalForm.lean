module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03074.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

/-!
# Normal Form for Boolean Monadic Recursive Schemes

This module formalizes Section 6.1 of Bhaskar, Chandlee, and Jardine,
*"Rational functions via recursive schemes"* (`arXiv:2302.03074`):

Every BMRS (and every interpretation) can be transformed into an equivalent BMRS in
*normal form* (`Term.IsNormalForm`), in which:
1. Every primitive boolean call has the form `γ(x)`, `min(x)`, or `max(x)`.
2. Every recursive call has the form `f(x)`, `f(S x)`, or `f(P x)`.
3. Index-valued `if-then-else` expressions are eliminated first (clarifying Section 6.1,
   where index terms can also contain conditionals from Figure `fig:terms`).

The transformation preserves exact big-step semantics, `WellDefined`, `Strict`, `transduction`,
`IsPredBMRS`, `IsSuccBMRS`, and finiteness of the recursive function set.
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Normal-form predicates -/

namespace Term

/-- A boolean term is in Section 6.1 normal form: primitives apply only to `x`, recursive
calls apply only to `x`, `S x`, or `P x`, and no index-level `ite` occurs. -/
inductive IsNormalForm {α F : Type*} : Term α F .bool → Prop
  | tt : IsNormalForm .tt
  | ff : IsNormalForm .ff
  | char (a : α) : IsNormalForm (.char a .var)
  | isMin : IsNormalForm (.isMin .var)
  | isMax : IsNormalForm (.isMax .var)
  | callVar (f : F) : IsNormalForm (.call f .var)
  | callSucc (f : F) : IsNormalForm (.call f (.succ .var))
  | callPred (f : F) : IsNormalForm (.call f (.pred .var))
  | ite {c t₁ t₂ : Term α F .bool} :
      IsNormalForm c → IsNormalForm t₁ → IsNormalForm t₂ → IsNormalForm (.ite c t₁ t₂)

theorem isNormalForm_mapFun {α F G : Type*} {g : F → G} {t : Term α F .bool}
    (h : t.IsNormalForm) : (t.mapFun g).IsNormalForm := by
  induction h with
  | tt => simpa only [mapFun_tt] using IsNormalForm.tt
  | ff => simpa only [mapFun_ff] using IsNormalForm.ff
  | char a => simpa only [mapFun_char, mapFun_var] using IsNormalForm.char a
  | isMin => simpa only [mapFun_isMin, mapFun_var] using IsNormalForm.isMin
  | isMax => simpa only [mapFun_isMax, mapFun_var] using IsNormalForm.isMax
  | callVar f => simpa only [mapFun_call, mapFun_var] using IsNormalForm.callVar (g f)
  | callSucc f =>
      simpa only [mapFun_call, mapFun_succ, mapFun_var] using IsNormalForm.callSucc (g f)
  | callPred f =>
      simpa only [mapFun_call, mapFun_pred, mapFun_var] using IsNormalForm.callPred (g f)
  | ite _ _ _ ihc ih₁ ih₂ =>
      simpa only [mapFun_ite] using IsNormalForm.ite ihc ih₁ ih₂

end Term

/-- A headless BMRS is in normal form if all defining terms are in normal form. -/
def HeadlessBMRS.IsNormalForm {α F : Type*} (p : HeadlessBMRS α F) : Prop :=
  ∀ f, (p.defs f).IsNormalForm

/-- An interpretation is in normal form if its body and all heads are in normal form. -/
def Interpretation.IsNormalForm {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Prop :=
  π.toHeadlessBMRS.IsNormalForm ∧ ∀ σ i, (π.head σ i).IsNormalForm

theorem HeadlessBMRS.isNormalForm_iff {α F : Type*} {p : HeadlessBMRS α F} :
    p.IsNormalForm ↔ ∀ f, (p.defs f).IsNormalForm := by rfl

theorem Interpretation.isNormalForm_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.IsNormalForm ↔ π.toHeadlessBMRS.IsNormalForm ∧ ∀ σ i, (π.head σ i).IsNormalForm := by rfl

/-! ## Step-indexed big-step evaluation -/

/-- Step-indexed version of `HeadlessBMRS.Eval` tracking derivation height. -/
inductive EvalN {α F : Type*} (p : HeadlessBMRS α F) (s : List α) :
    ℕ → Fin s.length → {τ : SortType} → Term α F τ → Term.Value s τ → Prop
  | var {n} (x : Fin s.length) :
      EvalN p s (n + 1) x .var x
  | tt {n} (x : Fin s.length) :
      EvalN p s (n + 1) x .tt true
  | ff {n} (x : Fin s.length) :
      EvalN p s (n + 1) x .ff false
  | pred {n} {x v : Fin s.length} {t : Term α F .ind} :
      EvalN p s n x t v → EvalN p s (n + 1) x (.pred t) (strPred s v)
  | succ {n} {x v : Fin s.length} {t : Term α F .ind} :
      EvalN p s n x t v → EvalN p s (n + 1) x (.succ t) (strSucc s v)
  | isMin {n} {x v : Fin s.length} {t : Term α F .ind} :
      EvalN p s n x t v → EvalN p s (n + 1) x (.isMin t) (strMin s v)
  | isMax {n} {x v : Fin s.length} {t : Term α F .ind} :
      EvalN p s n x t v → EvalN p s (n + 1) x (.isMax t) (strMax s v)
  | charTrue {n} {x v : Fin s.length} {σ : α} {t : Term α F .ind} :
      EvalN p s n x t v → s[v.val]'v.isLt = σ → EvalN p s (n + 1) x (.char σ t) true
  | charFalse {n} {x v : Fin s.length} {σ : α} {t : Term α F .ind} :
      EvalN p s n x t v → s[v.val]'v.isLt ≠ σ → EvalN p s (n + 1) x (.char σ t) false
  | call {n} {x v : Fin s.length} {f : F} {t : Term α F .ind} {w : Bool} :
      EvalN p s n x t v → EvalN p s n v (p.defs f) w → EvalN p s (n + 1) x (.call f t) w
  | iteTrue {n} {x : Fin s.length} {τ : SortType} {c : Term α F .bool}
      {t₁ t₂ : Term α F τ} {v : Term.Value s τ} :
      EvalN p s n x c true → EvalN p s n x t₁ v → EvalN p s (n + 1) x (.ite c t₁ t₂) v
  | iteFalse {n} {x : Fin s.length} {τ : SortType} {c : Term α F .bool}
      {t₁ t₂ : Term α F τ} {v : Term.Value s τ} :
      EvalN p s n x c false → EvalN p s n x t₂ v → EvalN p s (n + 1) x (.ite c t₁ t₂) v

theorem EvalN.mono {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {n m : ℕ} {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ}
    (h : EvalN p s n x t v) (hnm : n ≤ m) : EvalN p s m x t v := by
  induction h generalizing m with
  | var x =>
      rcases m with _ | m
      · omega
      · exact .var x
  | tt x =>
      rcases m with _ | m
      · omega
      · exact .tt x
  | ff x =>
      rcases m with _ | m
      · omega
      · exact .ff x
  | pred _ ih =>
      rcases m with _ | m
      · omega
      · exact .pred (ih (by omega))
  | succ _ ih =>
      rcases m with _ | m
      · omega
      · exact .succ (ih (by omega))
  | isMin _ ih =>
      rcases m with _ | m
      · omega
      · exact .isMin (ih (by omega))
  | isMax _ ih =>
      rcases m with _ | m
      · omega
      · exact .isMax (ih (by omega))
  | charTrue _ hch ih =>
      rcases m with _ | m
      · omega
      · exact .charTrue (ih (by omega)) hch
  | charFalse _ hne ih =>
      rcases m with _ | m
      · omega
      · exact .charFalse (ih (by omega)) hne
  | call _ _ ih₁ ih₂ =>
      rcases m with _ | m
      · omega
      · exact .call (ih₁ (by omega)) (ih₂ (by omega))
  | iteTrue _ _ ihc iht =>
      rcases m with _ | m
      · omega
      · exact .iteTrue (ihc (by omega)) (iht (by omega))
  | iteFalse _ _ ihc iht =>
      rcases m with _ | m
      · omega
      · exact .iteFalse (ihc (by omega)) (iht (by omega))

theorem eval_iff_exists_evalN {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ} :
    p.Eval s x t v ↔ ∃ n, EvalN p s n x t v := by
  constructor
  · intro h
    induction h with
    | var x => exact ⟨1, .var x⟩
    | tt x => exact ⟨1, .tt x⟩
    | ff x => exact ⟨1, .ff x⟩
    | pred _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .pred hn⟩
    | succ _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hn⟩
    | isMin _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .isMin hn⟩
    | isMax _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .isMax hn⟩
    | charTrue _ hch ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .charTrue hn hch⟩
    | charFalse _ hne ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .charFalse hn hne⟩
    | call _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨n₁, hn₁⟩
        rcases ih₂ with ⟨n₂, hn₂⟩
        exact ⟨max n₁ n₂ + 1, .call (hn₁.mono (le_max_left _ _)) (hn₂.mono (le_max_right _ _))⟩
    | iteTrue _ _ ihc iht =>
        rcases ihc with ⟨n₁, hn₁⟩
        rcases iht with ⟨n₂, hn₂⟩
        exact ⟨max n₁ n₂ + 1, .iteTrue (hn₁.mono (le_max_left _ _)) (hn₂.mono (le_max_right _ _))⟩
    | iteFalse _ _ ihc iht =>
        rcases ihc with ⟨n₁, hn₁⟩
        rcases iht with ⟨n₂, hn₂⟩
        exact ⟨max n₁ n₂ + 1, .iteFalse (hn₁.mono (le_max_left _ _)) (hn₂.mono (le_max_right _ _))⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | var x => exact .var x
    | tt x => exact .tt x
    | ff x => exact .ff x
    | pred _ ih => exact .pred ih
    | succ _ ih => exact .succ ih
    | isMin _ ih => exact .isMin ih
    | isMax _ ih => exact .isMax ih
    | charTrue _ hch ih => exact .charTrue ih hch
    | charFalse _ hne ih => exact .charFalse ih hne
    | call _ _ ih₁ ih₂ => exact .call ih₁ ih₂
    | iteTrue _ _ ihc iht => exact .iteTrue ihc iht
    | iteFalse _ _ ihc iht => exact .iteFalse ihc iht

/-! ## Step 1: Eliminating index-valued `if-then-else` -/

/-- Apply a chain of `S` (`true`) and `P` (`false`) operations to `.var`. -/
def applyChain {α F : Type*} : List Bool → Term α F .ind
  | [] => .var
  | true :: cs => .succ (applyChain cs)
  | false :: cs => .pred (applyChain cs)

/-- Semantic evaluation of a chain of `S` (`true`) and `P` (`false`) operations. -/
def evalChain {α : Type*} (s : List α) (x : Fin s.length) : List Bool → Fin s.length
  | [] => x
  | true :: cs => strSucc s (evalChain s x cs)
  | false :: cs => strPred s (evalChain s x cs)

/-- Semantic evaluation of a reversed chain (innermost operation at head). -/
def evalRevChain {α : Type*} (s : List α) : Fin s.length → List Bool → Fin s.length
  | x, [] => x
  | x, true :: cs => evalRevChain s (strSucc s x) cs
  | x, false :: cs => evalRevChain s (strPred s x) cs

theorem evalRevChain_append {α : Type*} (s : List α) (x : Fin s.length) (cs₁ cs₂ : List Bool) :
    evalRevChain s x (cs₁ ++ cs₂) = evalRevChain s (evalRevChain s x cs₁) cs₂ := by
  induction cs₁ generalizing x with
  | nil => rfl
  | cons d cs ih =>
      cases d <;> simp only [List.cons_append, evalRevChain, ih]

theorem evalRevChain_reverse {α : Type*} (s : List α) (x : Fin s.length) (cs : List Bool) :
    evalRevChain s x cs.reverse = evalChain s x cs := by
  induction cs with
  | nil => rfl
  | cons d cs ih =>
      cases d <;> simp [List.reverse_cons, evalRevChain_append, evalRevChain, evalChain, ih]

theorem eval_applyChain {α F : Type*} (p : HeadlessBMRS α F) (s : List α) (x : Fin s.length)
    (cs : List Bool) : p.Eval s x (applyChain cs) (evalChain s x cs) := by
  induction cs with
  | nil => exact .var x
  | cons d cs ih =>
      cases d with
      | true => exact .succ ih
      | false => exact .pred ih

theorem eval_applyChain_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x v : Fin s.length} {cs : List Bool} :
    p.Eval s x (applyChain cs) v ↔ v = evalChain s x cs := by
  constructor
  · intro h
    exact h.deterministic (eval_applyChain p s x cs)
  · rintro rfl
    exact eval_applyChain p s x cs

theorem hasNoSucc_applyChain_iff {α F : Type*} (cs : List Bool) :
    (applyChain (α := α) (F := F) cs).HasNoSucc ↔ ∀ d ∈ cs, d ≠ true := by
  induction cs with
  | nil => simp [applyChain]
  | cons d cs ih =>
      cases d <;> simp [applyChain, ih]

theorem hasNoPred_applyChain_iff {α F : Type*} (cs : List Bool) :
    (applyChain (α := α) (F := F) cs).HasNoPred ↔ ∀ d ∈ cs, d ≠ false := by
  induction cs with
  | nil => simp [applyChain]
  | cons d cs ih =>
      cases d <;> simp [applyChain, ih]

/-- Extract the pure `S`/`P` chain of an index term, returning `none` if an `ite` occurs. -/
def extractChain {α F : Type*} : Term α F .ind → Option (List Bool)
  | .var => some []
  | .succ u => (extractChain u).map (true :: ·)
  | .pred u => (extractChain u).map (false :: ·)
  | .ite _ _ _ => none

theorem extractChain_applyChain {α F : Type*} (cs : List Bool) :
    extractChain (applyChain (α := α) (F := F) cs) = some cs := by
  induction cs with
  | nil => simp [applyChain, extractChain]
  | cons d cs ih => cases d <;> simp [applyChain, extractChain, ih]

theorem applyChain_of_extractChain {α F : Type*} :
    ∀ {u : Term α F .ind} {cs : List Bool}, extractChain u = some cs → applyChain cs = u
  | .var, cs, h => by
      simp only [extractChain, Option.some.injEq] at h
      subst h; rfl
  | .succ u, cs, h => by
      simp only [extractChain, Option.map_eq_some_iff] at h
      rcases h with ⟨cs', h', rfl⟩
      simp [applyChain, applyChain_of_extractChain h']
  | .pred u, cs, h => by
      simp only [extractChain, Option.map_eq_some_iff] at h
      rcases h with ⟨cs', h', rfl⟩
      simp [applyChain, applyChain_of_extractChain h']
  | .ite _ _ _, _, h => by simp [extractChain] at h

/-- A boolean term has no index-level `if-then-else` expressions. -/
inductive Term.IsChainOnly {α F : Type*} : Term α F .bool → Prop
  | tt : Term.IsChainOnly .tt
  | ff : Term.IsChainOnly .ff
  | char (a : α) (u : Term α F .ind) : (extractChain u).isSome → Term.IsChainOnly (.char a u)
  | isMin (u : Term α F .ind) : (extractChain u).isSome → Term.IsChainOnly (.isMin u)
  | isMax (u : Term α F .ind) : (extractChain u).isSome → Term.IsChainOnly (.isMax u)
  | call (f : F) (u : Term α F .ind) : (extractChain u).isSome → Term.IsChainOnly (.call f u)
  | ite {c t₁ t₂ : Term α F .bool} :
      Term.IsChainOnly c → Term.IsChainOnly t₁ → Term.IsChainOnly t₂ →
      Term.IsChainOnly (.ite c t₁ t₂)

/-- Maximum `S`/`P` chain length inside a boolean term. -/
def maxChainDepth {α F : Type*} : Term α F .bool → ℕ
  | .tt | .ff => 0
  | .char _ u | .isMin u | .isMax u | .call _ u =>
      match extractChain u with
      | some cs => cs.length
      | none => 0
  | .ite c t₁ t₂ => max (maxChainDepth c) (max (maxChainDepth t₁) (maxChainDepth t₂))

mutual
/-- Lift a continuation on pure `S`/`P` chains across an arbitrary index term,
hoisting any index-valued `ite` to the boolean level. -/
def liftInd {α F : Type*} (k : List Bool → Term α F .bool) :
    Term α F .ind → Term α F .bool
  | .var => k []
  | .succ u => liftInd (fun cs ↦ k (true :: cs)) u
  | .pred u => liftInd (fun cs ↦ k (false :: cs)) u
  | .ite c u₁ u₂ => .ite (elimIte c) (liftInd k u₁) (liftInd k u₂)

/-- Eliminate all index-valued `ite` expressions from a boolean term. -/
def elimIte {α F : Type*} : Term α F .bool → Term α F .bool
  | .tt => .tt
  | .ff => .ff
  | .char σ u => liftInd (fun cs ↦ .char σ (applyChain cs)) u
  | .isMin u => liftInd (fun cs ↦ .isMin (applyChain cs)) u
  | .isMax u => liftInd (fun cs ↦ .isMax (applyChain cs)) u
  | .call f u => liftInd (fun cs ↦ .call f (applyChain cs)) u
  | .ite c t₁ t₂ => .ite (elimIte c) (elimIte t₁) (elimIte t₂)
end

/-- Apply `elimIte` to every body definition of a headless BMRS. -/
@[expose] def elimIteBMRS {α F : Type*} (p : HeadlessBMRS α F) : HeadlessBMRS α F where
  defs f := elimIte (p.defs f)

private theorem isChainOnly_liftInd_and_elimIte {α F : Type*} :
    ∀ {τ : SortType} (t : Term α F τ),
      match τ, t with
      | .ind, u => ∀ (k : List Bool → Term α F .bool),
          (∀ cs, (k cs).IsChainOnly) → (liftInd k u).IsChainOnly
      | .bool, t => (elimIte t).IsChainOnly := by
  intro τ t
  induction t with
  | var => intro k hk; simpa only [liftInd] using hk []
  | pred u ih =>
      intro k hk
      simpa only [liftInd] using ih (fun cs ↦ k (false :: cs)) (fun cs ↦ hk _)
  | succ u ih =>
      intro k hk
      simpa only [liftInd] using ih (fun cs ↦ k (true :: cs)) (fun cs ↦ hk _)
  | tt => simp only [elimIte]; exact .tt
  | ff => simp only [elimIte]; exact .ff
  | call f u ih =>
      simpa only [elimIte] using ih (fun cs ↦ .call f (applyChain cs)) (fun cs ↦
        .call f _ (by simp [extractChain_applyChain]))
  | char σ u ih =>
      simpa only [elimIte] using ih (fun cs ↦ .char σ (applyChain cs)) (fun cs ↦
        .char σ _ (by simp [extractChain_applyChain]))
  | isMax u ih =>
      simpa only [elimIte] using ih (fun cs ↦ .isMax (applyChain cs)) (fun cs ↦
        .isMax _ (by simp [extractChain_applyChain]))
  | isMin u ih =>
      simpa only [elimIte] using ih (fun cs ↦ .isMin (applyChain cs)) (fun cs ↦
        .isMin _ (by simp [extractChain_applyChain]))
  | @ite τ c t₁ t₂ ihc ih₁ ih₂ =>
      cases τ with
      | ind =>
          intro k hk
          simp only [liftInd]
          exact .ite ihc (ih₁ k hk) (ih₂ k hk)
      | bool =>
          simp only [elimIte]
          exact .ite ihc ih₁ ih₂

theorem isChainOnly_elimIte {α F : Type*} (t : Term α F .bool) :
    (elimIte t).IsChainOnly :=
  isChainOnly_liftInd_and_elimIte t

private theorem hasNoSucc_elimIte_aux {α F : Type*} :
    ∀ {τ : SortType} (t : Term α F τ),
      match τ, t with
      | .ind, u => u.HasNoSucc → ∀ (k : List Bool → Term α F .bool),
          (∀ cs, (∀ d ∈ cs, d ≠ true) → (k cs).HasNoSucc) → (liftInd k u).HasNoSucc
      | .bool, t => t.HasNoSucc → (elimIte t).HasNoSucc := by
  intro τ t
  induction t with
  | var => intro _ k hk; simpa only [liftInd] using hk [] (by simp)
  | pred u ih =>
      intro hu k hk
      simp only [Term.hasNoSucc_pred] at hu
      simpa only [liftInd] using ih hu (fun cs ↦ k (false :: cs)) (fun cs hcs ↦ hk (false :: cs) (by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | h'
        · exact Bool.false_ne_true
        · exact hcs d h'))
  | succ _ _ => intro h; exact absurd h Term.not_hasNoSucc_succ
  | tt => intro _; simp only [elimIte, Term.hasNoSucc_tt]
  | ff => intro _; simp only [elimIte, Term.hasNoSucc_ff]
  | call f u ih =>
      intro hu
      simp only [Term.hasNoSucc_call] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .call f (applyChain cs)) (fun cs hcs ↦
        Term.hasNoSucc_call.mpr ((hasNoSucc_applyChain_iff cs).mpr hcs))
  | char σ u ih =>
      intro hu
      simp only [Term.hasNoSucc_char] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .char σ (applyChain cs)) (fun cs hcs ↦
        Term.hasNoSucc_char.mpr ((hasNoSucc_applyChain_iff cs).mpr hcs))
  | isMax u ih =>
      intro hu
      simp only [Term.hasNoSucc_isMax] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .isMax (applyChain cs)) (fun cs hcs ↦
        Term.hasNoSucc_isMax.mpr ((hasNoSucc_applyChain_iff cs).mpr hcs))
  | isMin u ih =>
      intro hu
      simp only [Term.hasNoSucc_isMin] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .isMin (applyChain cs)) (fun cs hcs ↦
        Term.hasNoSucc_isMin.mpr ((hasNoSucc_applyChain_iff cs).mpr hcs))
  | @ite τ c t₁ t₂ ihc ih₁ ih₂ =>
      cases τ with
      | ind =>
          intro h k hk
          rw [Term.hasNoSucc_ite_iff] at h
          simp only [liftInd]
          rw [Term.hasNoSucc_ite_iff]
          exact ⟨ihc h.1, ih₁ h.2.1 k hk, ih₂ h.2.2 k hk⟩
      | bool =>
          intro h
          rw [Term.hasNoSucc_ite_iff] at h
          simp only [elimIte]
          rw [Term.hasNoSucc_ite_iff]
          exact ⟨ihc h.1, ih₁ h.2.1, ih₂ h.2.2⟩

theorem hasNoSucc_elimIte {α F : Type*} {t : Term α F .bool} (h : t.HasNoSucc) :
    (elimIte t).HasNoSucc :=
  hasNoSucc_elimIte_aux t h

private theorem hasNoPred_elimIte_aux {α F : Type*} :
    ∀ {τ : SortType} (t : Term α F τ),
      match τ, t with
      | .ind, u => u.HasNoPred → ∀ (k : List Bool → Term α F .bool),
          (∀ cs, (∀ d ∈ cs, d ≠ false) → (k cs).HasNoPred) → (liftInd k u).HasNoPred
      | .bool, t => t.HasNoPred → (elimIte t).HasNoPred := by
  intro τ t
  induction t with
  | var => intro _ k hk; simpa only [liftInd] using hk [] (by simp)
  | pred _ _ => intro h; exact absurd h Term.not_hasNoPred_pred
  | succ u ih =>
      intro hu k hk
      simp only [Term.hasNoPred_succ] at hu
      simpa only [liftInd] using ih hu (fun cs ↦ k (true :: cs)) (fun cs hcs ↦ hk (true :: cs) (by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | h'
        · exact Bool.false_ne_true.symm
        · exact hcs d h'))
  | tt => intro _; simp only [elimIte, Term.hasNoPred_tt]
  | ff => intro _; simp only [elimIte, Term.hasNoPred_ff]
  | call f u ih =>
      intro hu
      simp only [Term.hasNoPred_call] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .call f (applyChain cs)) (fun cs hcs ↦
        Term.hasNoPred_call.mpr ((hasNoPred_applyChain_iff cs).mpr hcs))
  | char σ u ih =>
      intro hu
      simp only [Term.hasNoPred_char] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .char σ (applyChain cs)) (fun cs hcs ↦
        Term.hasNoPred_char.mpr ((hasNoPred_applyChain_iff cs).mpr hcs))
  | isMax u ih =>
      intro hu
      simp only [Term.hasNoPred_isMax] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .isMax (applyChain cs)) (fun cs hcs ↦
        Term.hasNoPred_isMax.mpr ((hasNoPred_applyChain_iff cs).mpr hcs))
  | isMin u ih =>
      intro hu
      simp only [Term.hasNoPred_isMin] at hu
      simpa only [elimIte] using ih hu (fun cs ↦ .isMin (applyChain cs)) (fun cs hcs ↦
        Term.hasNoPred_isMin.mpr ((hasNoPred_applyChain_iff cs).mpr hcs))
  | @ite τ c t₁ t₂ ihc ih₁ ih₂ =>
      cases τ with
      | ind =>
          intro h k hk
          rw [Term.hasNoPred_ite_iff] at h
          simp only [liftInd]
          rw [Term.hasNoPred_ite_iff]
          exact ⟨ihc h.1, ih₁ h.2.1 k hk, ih₂ h.2.2 k hk⟩
      | bool =>
          intro h
          rw [Term.hasNoPred_ite_iff] at h
          simp only [elimIte]
          rw [Term.hasNoPred_ite_iff]
          exact ⟨ihc h.1, ih₁ h.2.1, ih₂ h.2.2⟩

theorem hasNoPred_elimIte {α F : Type*} {t : Term α F .bool} (h : t.HasNoPred) :
    (elimIte t).HasNoPred :=
  hasNoPred_elimIte_aux t h

/-- Forward semantic soundness of `elimIteBMRS`: every evaluation in `p` transfers to
`elimIteBMRS p`. -/
theorem eval_elimIteBMRS_of_eval {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t : Term α F .bool} {b : Bool} (h : p.Eval s x t b) :
    (elimIteBMRS p).Eval s x (elimIte t) b := by
  have hgen : ∀ {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ},
      p.Eval s x t v →
        match τ, t, v with
        | .ind, u, v => ∀ (k : List Bool → Term α F .bool) (P : Fin s.length → Bool → Prop),
            (∀ cs b, P (evalChain s x cs) b → (elimIteBMRS p).Eval s x (k cs) b) →
            ∀ b, P v b → (elimIteBMRS p).Eval s x (liftInd k u) b
        | .bool, t, b => (elimIteBMRS p).Eval s x (elimIte t) b := by
    intro x τ t v h
    induction h with
    | var x =>
        intro k P hk b hP
        simpa only [liftInd] using hk [] b hP
    | tt x =>
        simp only [elimIte]
        exact .tt x
    | ff x =>
        simp only [elimIte]
        exact .ff x
    | pred _ ih =>
        intro k P hk b hP
        simp only [liftInd]
        exact ih (fun cs ↦ k (false :: cs)) (fun y b' ↦ P (strPred s y) b')
          (fun cs b' hP' ↦ hk (false :: cs) b' hP') b hP
    | succ _ ih =>
        intro k P hk b hP
        simp only [liftInd]
        exact ih (fun cs ↦ k (true :: cs)) (fun y b' ↦ P (strSucc s y) b')
          (fun cs b' hP' ↦ hk (true :: cs) b' hP') b hP
    | isMin _ ih =>
        simp only [elimIte]
        exact ih (fun cs ↦ .isMin (applyChain cs)) (fun y b ↦ b = strMin s y)
          (fun cs b hb ↦ hb ▸ HeadlessBMRS.Eval.isMin (eval_applyChain _ _ _ cs)) _ rfl
    | isMax _ ih =>
        simp only [elimIte]
        exact ih (fun cs ↦ .isMax (applyChain cs)) (fun y b ↦ b = strMax s y)
          (fun cs b hb ↦ hb ▸ HeadlessBMRS.Eval.isMax (eval_applyChain _ _ _ cs)) _ rfl
    | @charTrue x v σ t _ hch ih =>
        simp only [elimIte]
        exact ih (fun cs ↦ .char σ (applyChain cs)) (fun y b ↦ b = true ∧ s[y.val]'y.isLt = σ)
          (fun cs b ⟨hb, hy⟩ ↦ hb ▸ HeadlessBMRS.Eval.charTrue (eval_applyChain _ _ _ cs) hy)
          true ⟨rfl, hch⟩
    | @charFalse x v σ t _ hne ih =>
        simp only [elimIte]
        exact ih (fun cs ↦ .char σ (applyChain cs)) (fun y b ↦ b = false ∧ s[y.val]'y.isLt ≠ σ)
          (fun cs b ⟨hb, hy⟩ ↦ hb ▸ HeadlessBMRS.Eval.charFalse (eval_applyChain _ _ _ cs) hy)
          false ⟨rfl, hne⟩
    | @call x v f t w _ _ ih₁ ih₂ =>
        simp only [elimIte]
        exact ih₁ (fun cs ↦ .call f (applyChain cs))
          (fun y b ↦ (elimIteBMRS p).Eval s y (elimIte (p.defs f)) b)
          (fun cs b hw ↦ HeadlessBMRS.Eval.call (eval_applyChain _ _ _ cs) hw) w ih₂
    | @iteTrue x τ c t₁ t₂ v _ _ ihc iht =>
        cases τ with
        | ind =>
            intro k P hk b hP
            simp only [liftInd]
            exact .iteTrue ihc (iht k P hk b hP)
        | bool =>
            simp only [elimIte]
            exact .iteTrue ihc iht
    | @iteFalse x τ c t₁ t₂ v _ _ ihc iht =>
        cases τ with
        | ind =>
            intro k P hk b hP
            simp only [liftInd]
            exact .iteFalse ihc (iht k P hk b hP)
        | bool =>
            simp only [elimIte]
            exact .iteFalse ihc iht
  exact hgen h

/-- Backward semantic soundness of `elimIteBMRS`: every evaluation in `elimIteBMRS p` pulls back
to `p`. -/
theorem eval_of_eval_elimIteBMRS {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t : Term α F .bool} {b : Bool}
    (h : (elimIteBMRS p).Eval s x (elimIte t) b) : p.Eval s x t b := by
  obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp h
  have hmain : ∀ n, ∀ (x : Fin s.length) (t : Term α F .bool) (b : Bool),
      EvalN (elimIteBMRS p) s n x (elimIte t) b → p.Eval s x t b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let rec hlift : ∀ (u : Term α F .ind) (m : ℕ), m ≤ n → ∀ (x : Fin s.length)
          (k : List Bool → Term α F .bool) (b : Bool),
          EvalN (elimIteBMRS p) s m x (liftInd k u) b →
          ∃ cs m', m' ≤ m ∧ p.Eval s x u (evalChain s x cs) ∧
            EvalN (elimIteBMRS p) s m' x (k cs) b
        | .var, m, _, x, k, b, hm => by
            simp only [liftInd] at hm
            exact ⟨[], m, le_rfl, .var x, hm⟩
        | .pred u, m, hmn, x, k, b, hm => by
            simp only [liftInd] at hm
            rcases hlift u m hmn x (fun cs ↦ k (false :: cs)) b hm with ⟨cs, m', hm', hu, hk⟩
            exact ⟨false :: cs, m', hm', .pred hu, hk⟩
        | .succ u, m, hmn, x, k, b, hm => by
            simp only [liftInd] at hm
            rcases hlift u m hmn x (fun cs ↦ k (true :: cs)) b hm with ⟨cs, m', hm', hu, hk⟩
            exact ⟨true :: cs, m', hm', .succ hu, hk⟩
        | .ite c u₁ u₂, m, hmn, x, k, b, hm => by
            simp only [liftInd] at hm
            cases hm with
            | iteTrue hc hu₁ =>
                have hpc : p.Eval s x c true := ih _ (by omega) x c true hc
                rcases hlift u₁ _ (by omega) x k b hu₁ with ⟨cs, m', hm', hpu₁, hk⟩
                exact ⟨cs, m', by omega, .iteTrue hpc hpu₁, hk⟩
            | iteFalse hc hu₂ =>
                have hpc : p.Eval s x c false := ih _ (by omega) x c false hc
                rcases hlift u₂ _ (by omega) x k b hu₂ with ⟨cs, m', hm', hpu₂, hk⟩
                exact ⟨cs, m', by omega, .iteFalse hpc hpu₂, hk⟩
      intro x t b hn
      cases t with
      | tt =>
          simp only [elimIte] at hn
          cases hn
          exact .tt x
      | ff =>
          simp only [elimIte] at hn
          cases hn
          exact .ff x
      | isMin u =>
          simp only [elimIte] at hn
          rcases hlift u n le_rfl x (fun cs ↦ .isMin (applyChain cs)) b hn with
            ⟨cs, m', _, hu, hk⟩
          cases hk with
          | isMin ha =>
              have hv := eval_applyChain_iff.mp (eval_iff_exists_evalN.mpr ⟨_, ha⟩)
              subst hv
              exact .isMin hu
      | isMax u =>
          simp only [elimIte] at hn
          rcases hlift u n le_rfl x (fun cs ↦ .isMax (applyChain cs)) b hn with
            ⟨cs, m', _, hu, hk⟩
          cases hk with
          | isMax ha =>
              have hv := eval_applyChain_iff.mp (eval_iff_exists_evalN.mpr ⟨_, ha⟩)
              subst hv
              exact .isMax hu
      | char σ u =>
          simp only [elimIte] at hn
          rcases hlift u n le_rfl x (fun cs ↦ .char σ (applyChain cs)) b hn with
            ⟨cs, m', _, hu, hk⟩
          cases hk with
          | charTrue ha hch =>
              have hv := eval_applyChain_iff.mp (eval_iff_exists_evalN.mpr ⟨_, ha⟩)
              subst hv
              exact .charTrue hu hch
          | charFalse ha hne =>
              have hv := eval_applyChain_iff.mp (eval_iff_exists_evalN.mpr ⟨_, ha⟩)
              subst hv
              exact .charFalse hu hne
      | call f u =>
          simp only [elimIte] at hn
          rcases hlift u n le_rfl x (fun cs ↦ .call f (applyChain cs)) b hn with
            ⟨cs, m', hm', hu, hk⟩
          cases hk with
          | call ha hb =>
              have hv := eval_applyChain_iff.mp (eval_iff_exists_evalN.mpr ⟨_, ha⟩)
              subst hv
              have hpb : p.Eval s (evalChain s x cs) (p.defs f) b :=
                ih _ (by omega) _ (p.defs f) b hb
              exact .call hu hpb
      | ite c t₁ t₂ =>
          simp only [elimIte] at hn
          cases hn with
          | iteTrue hc ht₁ =>
              exact .iteTrue (ih _ (by omega) x c true hc) (ih _ (by omega) x t₁ b ht₁)
          | iteFalse hc ht₂ =>
              exact .iteFalse (ih _ (by omega) x c false hc) (ih _ (by omega) x t₂ b ht₂)
  exact hmain n x t b hn

theorem eval_elimIteBMRS_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t : Term α F .bool} {b : Bool} :
    (elimIteBMRS p).Eval s x (elimIte t) b ↔ p.Eval s x t b :=
  ⟨eval_of_eval_elimIteBMRS, eval_elimIteBMRS_of_eval⟩

/-! ## Step 2: Flattening `S`/`P` chains into unary normal-form calls -/

/-- Base symbols introduced during normal-form flattening. -/
inductive NormBase (α : Type*) (F : Type*)
  | orig (f : F)
  | char (a : α)
  | isMin
  | isMax
  deriving DecidableEq

/-- Recursive function names for the flattened normal form of depth at most `M`,
respecting `allowSucc` and `allowPred` flags to preserve one-way subclasses. -/
@[ext]
structure NormFun (α : Type*) (F : Type*) (M : ℕ) (allowSucc allowPred : Bool) where
  /-- Underlying primitive or original recursive function symbol. -/
  base : NormBase α F
  /-- Reversed `S`/`P` shift chain applied before evaluating `base`. -/
  dirs : List Bool
  /-- Length bound on the shift chain. -/
  length_le : dirs.length ≤ M
  /-- No `S` steps if `allowSucc = false`. -/
  succ_ok : allowSucc = false → ∀ d ∈ dirs, d ≠ true
  /-- No `P` steps if `allowPred = false`. -/
  pred_ok : allowPred = false → ∀ d ∈ dirs, d ≠ false

instance instFiniteNormBase {α F : Type*} [Finite α] [Finite F] : Finite (NormBase α F) := by
  let f : NormBase α F → F ⊕ α ⊕ Bool
    | .orig x => Sum.inl x
    | .char a => Sum.inr (Sum.inl a)
    | .isMin => Sum.inr (Sum.inr false)
    | .isMax => Sum.inr (Sum.inr true)
  refine Finite.of_injective f ?_
  intro x y h
  cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    Bool.false_eq_true, Bool.true_eq_false] at h
  · rw [h]
  · rw [h]
  · rfl
  · rfl

instance instFiniteNormFun {α F : Type*} [Finite α] [Finite F]
    {M : ℕ} {allowSucc allowPred : Bool} :
    Finite (NormFun α F M allowSucc allowPred) := by
  let f : NormFun α F M allowSucc allowPred →
      NormBase α F × Fin (M + 1) × (Fin M → Bool) :=
    fun x ↦ (x.base, ⟨x.dirs.length, Nat.lt_succ_of_le x.length_le⟩,
      fun i ↦ x.dirs.getD i.val false)
  refine Finite.of_injective f ?_
  intro x y h
  have hbase : x.base = y.base := congrArg Prod.fst h
  have hlen : x.dirs.length = y.dirs.length := congrArg (fun p ↦ p.2.1.val) h
  have hdirs : x.dirs = y.dirs := by
    refine List.ext_getElem hlen ?_
    intro i hi₁ hi₂
    have hiM : i < M := Nat.lt_of_lt_of_le hi₁ x.length_le
    have hget := congrFun (congrArg (fun p ↦ p.2.2) h) ⟨i, hiM⟩
    simpa [f, List.getD_eq_getElem?_getD, hi₁, hi₂] using hget
  exact NormFun.ext hbase hdirs

noncomputable instance instFintypeNormFun {α F : Type*} [Finite α] [Finite F]
    {M : ℕ} {allowSucc allowPred : Bool} :
    Fintype (NormFun α F M allowSucc allowPred) :=
  Fintype.ofFinite _

private theorem isChainOnly_char_isSome {α F : Type*} {a : α} {u : Term α F .ind}
    (h : (Term.char a u).IsChainOnly) : (extractChain u).isSome := by
  cases h; assumption

private theorem isChainOnly_isMin_isSome {α F : Type*} {u : Term α F .ind}
    (h : (Term.isMin u).IsChainOnly) : (extractChain u).isSome := by
  cases h; assumption

private theorem isChainOnly_isMax_isSome {α F : Type*} {u : Term α F .ind}
    (h : (Term.isMax u).IsChainOnly) : (extractChain u).isSome := by
  cases h; assumption

private theorem isChainOnly_call_isSome {α F : Type*} {f : F} {u : Term α F .ind}
    (h : (Term.call f u).IsChainOnly) : (extractChain u).isSome := by
  cases h; assumption

private theorem isChainOnly_ite_inv {α F : Type*} {c t₁ t₂ : Term α F .bool}
    (h : (Term.ite c t₁ t₂).IsChainOnly) :
    c.IsChainOnly ∧ t₁.IsChainOnly ∧ t₂.IsChainOnly := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Flatten a chain-only boolean term of chain depth `≤ M` into normal form. -/
def flattenTerm {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool} :
    (t : Term α F .bool) → t.IsChainOnly → maxChainDepth t ≤ M →
    (allowSucc = false → t.HasNoSucc) → (allowPred = false → t.HasNoPred) →
    Term α (NormFun α F M allowSucc allowPred) .bool
  | .tt, _, _, _, _ => .tt
  | .ff, _, _, _, _ => .ff
  | .char a u, hch, hdep, hs, hp =>
      match hu : extractChain u with
      | some cs =>
          .call ⟨.char a, cs.reverse,
            by simpa [maxChainDepth, hu] using hdep,
            fun h0 d hd ↦ by
              have hcs := (hasNoSucc_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoSucc_char.mp (hs h0))
              exact hcs d (List.mem_reverse.mp hd),
            fun h0 d hd ↦ by
              have hcs := (hasNoPred_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoPred_char.mp (hp h0))
              exact hcs d (List.mem_reverse.mp hd)⟩ .var
      | none => False.elim (by have h := isChainOnly_char_isSome hch; simp [hu] at h)
  | .isMin u, hch, hdep, hs, hp =>
      match hu : extractChain u with
      | some cs =>
          .call ⟨.isMin, cs.reverse,
            by simpa [maxChainDepth, hu] using hdep,
            fun h0 d hd ↦ by
              have hcs := (hasNoSucc_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoSucc_isMin.mp (hs h0))
              exact hcs d (List.mem_reverse.mp hd),
            fun h0 d hd ↦ by
              have hcs := (hasNoPred_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoPred_isMin.mp (hp h0))
              exact hcs d (List.mem_reverse.mp hd)⟩ .var
      | none => False.elim (by have h := isChainOnly_isMin_isSome hch; simp [hu] at h)
  | .isMax u, hch, hdep, hs, hp =>
      match hu : extractChain u with
      | some cs =>
          .call ⟨.isMax, cs.reverse,
            by simpa [maxChainDepth, hu] using hdep,
            fun h0 d hd ↦ by
              have hcs := (hasNoSucc_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoSucc_isMax.mp (hs h0))
              exact hcs d (List.mem_reverse.mp hd),
            fun h0 d hd ↦ by
              have hcs := (hasNoPred_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoPred_isMax.mp (hp h0))
              exact hcs d (List.mem_reverse.mp hd)⟩ .var
      | none => False.elim (by have h := isChainOnly_isMax_isSome hch; simp [hu] at h)
  | .call f u, hch, hdep, hs, hp =>
      match hu : extractChain u with
      | some cs =>
          .call ⟨.orig f, cs.reverse,
            by simpa [maxChainDepth, hu] using hdep,
            fun h0 d hd ↦ by
              have hcs := (hasNoSucc_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoSucc_call.mp (hs h0))
              exact hcs d (List.mem_reverse.mp hd),
            fun h0 d hd ↦ by
              have hcs := (hasNoPred_applyChain_iff cs).mp
                ((applyChain_of_extractChain hu).symm ▸ Term.hasNoPred_call.mp (hp h0))
              exact hcs d (List.mem_reverse.mp hd)⟩ .var
      | none => False.elim (by have h := isChainOnly_call_isSome hch; simp [hu] at h)
  | .ite c t₁ t₂, hch, hdep, hs, hp =>
      .ite
        (flattenTerm c (isChainOnly_ite_inv hch).1
          (by simp only [maxChainDepth] at hdep; omega)
          (fun h0 ↦ (Term.hasNoSucc_ite_iff.mp (hs h0)).1)
          (fun h0 ↦ (Term.hasNoPred_ite_iff.mp (hp h0)).1))
        (flattenTerm t₁ (isChainOnly_ite_inv hch).2.1
          (by simp only [maxChainDepth] at hdep; omega)
          (fun h0 ↦ (Term.hasNoSucc_ite_iff.mp (hs h0)).2.1)
          (fun h0 ↦ (Term.hasNoPred_ite_iff.mp (hp h0)).2.1))
        (flattenTerm t₂ (isChainOnly_ite_inv hch).2.2
          (by simp only [maxChainDepth] at hdep; omega)
          (fun h0 ↦ (Term.hasNoSucc_ite_iff.mp (hs h0)).2.2)
          (fun h0 ↦ (Term.hasNoPred_ite_iff.mp (hp h0)).2.2))

theorem isNormalForm_flattenTerm {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool} :
    ∀ (t : Term α F .bool) (hch : t.IsChainOnly) (hdep : maxChainDepth t ≤ M)
      (hs : allowSucc = false → t.HasNoSucc) (hp : allowPred = false → t.HasNoPred),
      (flattenTerm t hch hdep hs hp).IsNormalForm
  | .tt, _, _, _, _ => by simp only [flattenTerm]; exact .tt
  | .ff, _, _, _, _ => by simp only [flattenTerm]; exact .ff
  | .char a u, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      split
      · exact .callVar _
      · rename_i h; exfalso; have h' := isChainOnly_char_isSome hch; simp [h] at h'
  | .isMin u, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      split
      · exact .callVar _
      · rename_i h; exfalso; have h' := isChainOnly_isMin_isSome hch; simp [h] at h'
  | .isMax u, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      split
      · exact .callVar _
      · rename_i h; exfalso; have h' := isChainOnly_isMax_isSome hch; simp [h] at h'
  | .call f u, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      split
      · exact .callVar _
      · rename_i h; exfalso; have h' := isChainOnly_call_isSome hch; simp [h] at h'
  | .ite c t₁ t₂, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      exact .ite (isNormalForm_flattenTerm c _ _ _ _) (isNormalForm_flattenTerm t₁ _ _ _ _)
        (isNormalForm_flattenTerm t₂ _ _ _ _)

theorem hasNoSucc_flattenTerm {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool} :
    ∀ (t : Term α F .bool) (hch : t.IsChainOnly) (hdep : maxChainDepth t ≤ M)
      (hs : allowSucc = false → t.HasNoSucc) (hp : allowPred = false → t.HasNoPred),
      (flattenTerm t hch hdep hs hp).HasNoSucc
  | .tt, _, _, _, _ => by simp only [flattenTerm, Term.hasNoSucc_tt]
  | .ff, _, _, _, _ => by simp only [flattenTerm, Term.hasNoSucc_ff]
  | .char a u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoSucc_call.mpr Term.hasNoSucc_var
      · rename_i h; exfalso; have h' := isChainOnly_char_isSome hch; simp [h] at h'
  | .isMin u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoSucc_call.mpr Term.hasNoSucc_var
      · rename_i h; exfalso; have h' := isChainOnly_isMin_isSome hch; simp [h] at h'
  | .isMax u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoSucc_call.mpr Term.hasNoSucc_var
      · rename_i h; exfalso; have h' := isChainOnly_isMax_isSome hch; simp [h] at h'
  | .call f u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoSucc_call.mpr Term.hasNoSucc_var
      · rename_i h; exfalso; have h' := isChainOnly_call_isSome hch; simp [h] at h'
  | .ite c t₁ t₂, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      exact Term.hasNoSucc_ite_iff.mpr ⟨hasNoSucc_flattenTerm c _ _ _ _,
        hasNoSucc_flattenTerm t₁ _ _ _ _, hasNoSucc_flattenTerm t₂ _ _ _ _⟩

theorem hasNoPred_flattenTerm {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool} :
    ∀ (t : Term α F .bool) (hch : t.IsChainOnly) (hdep : maxChainDepth t ≤ M)
      (hs : allowSucc = false → t.HasNoSucc) (hp : allowPred = false → t.HasNoPred),
      (flattenTerm t hch hdep hs hp).HasNoPred
  | .tt, _, _, _, _ => by simp only [flattenTerm, Term.hasNoPred_tt]
  | .ff, _, _, _, _ => by simp only [flattenTerm, Term.hasNoPred_ff]
  | .char a u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoPred_call.mpr Term.hasNoPred_var
      · rename_i h; exfalso; have h' := isChainOnly_char_isSome hch; simp [h] at h'
  | .isMin u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoPred_call.mpr Term.hasNoPred_var
      · rename_i h; exfalso; have h' := isChainOnly_isMin_isSome hch; simp [h] at h'
  | .isMax u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoPred_call.mpr Term.hasNoPred_var
      · rename_i h; exfalso; have h' := isChainOnly_isMax_isSome hch; simp [h] at h'
  | .call f u, hch, hdep, hs, hp => by
      simp only [flattenTerm]; split
      · exact Term.hasNoPred_call.mpr Term.hasNoPred_var
      · rename_i h; exfalso; have h' := isChainOnly_call_isSome hch; simp [h] at h'
  | .ite c t₁ t₂, hch, hdep, hs, hp => by
      simp only [flattenTerm]
      exact Term.hasNoPred_ite_iff.mpr ⟨hasNoPred_flattenTerm c _ _ _ _,
        hasNoPred_flattenTerm t₁ _ _ _ _, hasNoPred_flattenTerm t₂ _ _ _ _⟩

/-- Construct the normal-form headless BMRS from a chain-only headless BMRS `p` whose body
chain depths are bounded by `M`. -/
def flattenBMRS {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool}
    (p : HeadlessBMRS α F) (hch : ∀ f, (p.defs f).IsChainOnly)
    (hdep : ∀ f, maxChainDepth (p.defs f) ≤ M)
    (hs : allowSucc = false → p.IsPredBMRS)
    (hp : allowPred = false → p.IsSuccBMRS) :
    HeadlessBMRS α (NormFun α F M allowSucc allowPred) where
  defs nf :=
    match nf.dirs, nf.length_le, nf.succ_ok, nf.pred_ok with
    | [], _, _, _ =>
        match nf.base with
        | .orig f =>
            flattenTerm (p.defs f) (hch f) (hdep f)
              (fun h0 ↦ HeadlessBMRS.isPredBMRS_iff.mp (hs h0) f)
              (fun h0 ↦ HeadlessBMRS.isSuccBMRS_iff.mp (hp h0) f)
        | .char a => .char a .var
        | .isMin => .isMin .var
        | .isMax => .isMax .var
    | true :: cs', hlen, hsok, hpok =>
        .call ⟨nf.base, cs', Nat.le_of_succ_le (by simpa using hlen),
          fun h0 d hd ↦ hsok h0 d (List.mem_cons_of_mem _ hd),
          fun h0 d hd ↦ hpok h0 d (List.mem_cons_of_mem _ hd)⟩ (.succ .var)
    | false :: cs', hlen, hsok, hpok =>
        .call ⟨nf.base, cs', Nat.le_of_succ_le (by simpa using hlen),
          fun h0 d hd ↦ hsok h0 d (List.mem_cons_of_mem _ hd),
          fun h0 d hd ↦ hpok h0 d (List.mem_cons_of_mem _ hd)⟩ (.pred .var)

theorem isNormalForm_flattenBMRS {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool}
    (p : HeadlessBMRS α F) (hch : ∀ f, (p.defs f).IsChainOnly)
    (hdep : ∀ f, maxChainDepth (p.defs f) ≤ M)
    (hs : allowSucc = false → p.IsPredBMRS) (hp : allowPred = false → p.IsSuccBMRS) :
    (flattenBMRS p hch hdep hs hp).IsNormalForm := by
  rw [HeadlessBMRS.isNormalForm_iff]
  rintro ⟨b, dirs, hlen, hsok, hpok⟩
  cases dirs with
  | nil =>
      cases b with
      | orig f => exact isNormalForm_flattenTerm _ _ _ _ _
      | char a => exact .char a
      | isMin => exact .isMin
      | isMax => exact .isMax
  | cons d cs' =>
      cases d with
      | true => exact .callSucc _
      | false => exact .callPred _

theorem isPredBMRS_flattenBMRS {α F : Type*} {M : ℕ} {allowPred : Bool}
    (p : HeadlessBMRS α F) (hch : ∀ f, (p.defs f).IsChainOnly)
    (hdep : ∀ f, maxChainDepth (p.defs f) ≤ M)
    (hs : false = false → p.IsPredBMRS) (hp : allowPred = false → p.IsSuccBMRS) :
    (flattenBMRS p hch hdep hs hp).IsPredBMRS := by
  rw [HeadlessBMRS.isPredBMRS_iff]
  rintro ⟨b, dirs, hlen, hsok, hpok⟩
  cases dirs with
  | nil =>
      cases b with
      | orig f => exact hasNoSucc_flattenTerm _ _ _ _ _
      | char a => exact Term.hasNoSucc_char.mpr Term.hasNoSucc_var
      | isMin => exact Term.hasNoSucc_isMin.mpr Term.hasNoSucc_var
      | isMax => exact Term.hasNoSucc_isMax.mpr Term.hasNoSucc_var
  | cons d cs' =>
      cases d with
      | true => exact absurd rfl (hsok rfl true List.mem_cons_self)
      | false => exact Term.hasNoSucc_call.mpr (Term.hasNoSucc_pred.mpr Term.hasNoSucc_var)

theorem isSuccBMRS_flattenBMRS {α F : Type*} {M : ℕ} {allowSucc : Bool}
    (p : HeadlessBMRS α F) (hch : ∀ f, (p.defs f).IsChainOnly)
    (hdep : ∀ f, maxChainDepth (p.defs f) ≤ M)
    (hs : allowSucc = false → p.IsPredBMRS) (hp : false = false → p.IsSuccBMRS) :
    (flattenBMRS p hch hdep hs hp).IsSuccBMRS := by
  rw [HeadlessBMRS.isSuccBMRS_iff]
  rintro ⟨b, dirs, hlen, hsok, hpok⟩
  cases dirs with
  | nil =>
      cases b with
      | orig f => exact hasNoPred_flattenTerm _ _ _ _ _
      | char a => exact Term.hasNoPred_char.mpr Term.hasNoPred_var
      | isMin => exact Term.hasNoPred_isMin.mpr Term.hasNoPred_var
      | isMax => exact Term.hasNoPred_isMax.mpr Term.hasNoPred_var
  | cons d cs' =>
      cases d with
      | true => exact Term.hasNoPred_call.mpr (Term.hasNoPred_succ.mpr Term.hasNoPred_var)
      | false => exact absurd rfl (hpok rfl false List.mem_cons_self)

private theorem eval_flatten_chain {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool}
    {p : HeadlessBMRS α F} {hch : ∀ f, (p.defs f).IsChainOnly}
    {hdep : ∀ f, maxChainDepth (p.defs f) ≤ M}
    {hs : allowSucc = false → p.IsPredBMRS} {hp : allowPred = false → p.IsSuccBMRS}
    {s : List α} {b : NormBase α F} {dirs : List Bool}
    {hlen : dirs.length ≤ M}
    {hsok : allowSucc = false → ∀ d ∈ dirs, d ≠ true}
    {hpok : allowPred = false → ∀ d ∈ dirs, d ≠ false}
    {x : Fin s.length} {w : Bool} :
    (flattenBMRS p hch hdep hs hp).Eval s x
      (.call ⟨b, dirs, hlen, hsok, hpok⟩ .var) w ↔
    (flattenBMRS p hch hdep hs hp).Eval s (evalRevChain s x dirs)
      (.call ⟨b, [], Nat.zero_le _, by simp, by simp⟩ .var) w := by
  induction dirs generalizing x with
  | nil => rfl
  | cons d cs ih =>
      have hlen' : cs.length ≤ M := Nat.le_of_succ_le (by simpa using hlen)
      have hsok' : allowSucc = false → ∀ d' ∈ cs, d' ≠ true :=
        fun h0 d' hd' ↦ hsok h0 d' (List.mem_cons_of_mem _ hd')
      have hpok' : allowPred = false → ∀ d' ∈ cs, d' ≠ false :=
        fun h0 d' hd' ↦ hpok h0 d' (List.mem_cons_of_mem _ hd')
      cases d with
      | true =>
          simp only [evalRevChain]
          rw [← ih (hlen := hlen') (hsok := hsok') (hpok := hpok')]
          constructor
          · intro h
            cases h with
            | call hv hb =>
                cases hv
                simp only [flattenBMRS] at hb
                cases hb with
                | call hsuc hb' =>
                    cases hsuc with
                    | succ hv' =>
                        cases hv'
                        exact .call (.var _) hb'
          · intro h
            cases h with
            | call hv hb =>
                cases hv
                exact .call (.var _) (.call (.succ (.var _)) hb)
      | false =>
          simp only [evalRevChain]
          rw [← ih (hlen := hlen') (hsok := hsok') (hpok := hpok')]
          constructor
          · intro h
            cases h with
            | call hv hb =>
                cases hv
                simp only [flattenBMRS] at hb
                cases hb with
                | call hpre hb' =>
                    cases hpre with
                    | pred hv' =>
                        cases hv'
                        exact .call (.var _) hb'
          · intro h
            cases h with
            | call hv hb =>
                cases hv
                exact .call (.var _) (.call (.pred (.var _)) hb)

/-- Exact semantic equivalence of `flattenBMRS` and `flattenTerm` for chain-only terms. -/
theorem eval_flattenBMRS_iff {α F : Type*} {M : ℕ} {allowSucc allowPred : Bool}
    {p : HeadlessBMRS α F} {hch : ∀ f, (p.defs f).IsChainOnly}
    {hdep : ∀ f, maxChainDepth (p.defs f) ≤ M}
    {hs : allowSucc = false → p.IsPredBMRS} {hp : allowPred = false → p.IsSuccBMRS}
    {s : List α} {x : Fin s.length} {t : Term α F .bool}
    (htch : t.IsChainOnly) (htdep : maxChainDepth t ≤ M)
    (hts : allowSucc = false → t.HasNoSucc) (htp : allowPred = false → t.HasNoPred)
    {w : Bool} :
    (flattenBMRS p hch hdep hs hp).Eval s x (flattenTerm t htch htdep hts htp) w ↔
      p.Eval s x t w := by
  let q := flattenBMRS p hch hdep hs hp
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp hq
    have hback : ∀ n,
        (∀ (x : Fin s.length) (t : Term α F .bool) (htch : t.IsChainOnly)
            (htdep : maxChainDepth t ≤ M)
            (hts : allowSucc = false → t.HasNoSucc) (htp : allowPred = false → t.HasNoPred)
            (w : Bool),
            EvalN q s n x (flattenTerm t htch htdep hts htp) w → p.Eval s x t w) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have hnf : ∀ (dirs : List Bool) (m : ℕ) (_ : m ≤ n) (x : Fin s.length)
            (b : NormBase α F) (hlen : dirs.length ≤ M)
            (hsok : allowSucc = false → ∀ d ∈ dirs, d ≠ true)
            (hpok : allowPred = false → ∀ d ∈ dirs, d ≠ false) (w : Bool),
            EvalN q s m x (.call ⟨b, dirs, hlen, hsok, hpok⟩ .var) w →
            match b with
            | .orig f => p.Eval s (evalRevChain s x dirs) (p.defs f) w
            | .char a => p.Eval s (evalRevChain s x dirs) (.char a .var) w
            | .isMin => p.Eval s (evalRevChain s x dirs) (.isMin .var) w
            | .isMax => p.Eval s (evalRevChain s x dirs) (.isMax .var) w := by
          intro dirs
          induction dirs with
          | nil =>
              intro m hmn x b hlen hsok hpok w hm
              cases hm with
              | call hv hb =>
                  cases hv
                  cases b with
                  | orig f =>
                      simp only [evalRevChain]
                      exact ih _ (by omega) x (p.defs f) (hch f) (hdep f)
                        (fun h0 ↦ HeadlessBMRS.isPredBMRS_iff.mp (hs h0) f)
                        (fun h0 ↦ HeadlessBMRS.isSuccBMRS_iff.mp (hp h0) f) w hb
                  | char a =>
                      simp only [evalRevChain]
                      cases hb with
                      | charTrue hv' hch' => cases hv'; exact .charTrue (.var x) hch'
                      | charFalse hv' hne' => cases hv'; exact .charFalse (.var x) hne'
                  | isMin =>
                      simp only [evalRevChain]
                      cases hb with
                      | isMin hv' => cases hv'; exact .isMin (.var x)
                  | isMax =>
                      simp only [evalRevChain]
                      cases hb with
                      | isMax hv' => cases hv'; exact .isMax (.var x)
          | cons d cs ihd =>
              intro m hmn x b hlen hsok hpok w hm
              cases hm with
              | call hv hb =>
                  cases hv
                  cases d with
                  | true =>
                      simp only [evalRevChain]
                      cases hb with
                      | call hsuc hb₁ =>
                          cases hsuc with
                          | succ hv₁ =>
                              cases hv₁
                              exact ihd _ (by omega) (strSucc s x) b _ _ _ w
                                (.call (.var _) hb₁)
                  | false =>
                      simp only [evalRevChain]
                      cases hb with
                      | call hpre hb₁ =>
                          cases hpre with
                          | pred hv₁ =>
                              cases hv₁
                              exact ihd _ (by omega) (strPred s x) b _ _ _ w
                                (.call (.var _) hb₁)
        intro x t htch htdep hts htp w hn
        cases htch with
        | tt => simp only [flattenTerm] at hn; cases hn; exact .tt x
        | ff => simp only [flattenTerm] at hn; cases hn; exact .ff x
        | char a u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm] at hn
                split at hn
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  have hres := hnf cs.reverse n le_rfl x (.char a) _ _ _ w hn
                  rw [evalRevChain_reverse] at hres
                  rw [← hcs]
                  cases hres with
                  | charTrue hv hch' => cases hv; exact .charTrue (eval_applyChain p s x cs) hch'
                  | charFalse hv hne' => cases hv; exact .charFalse (eval_applyChain p s x cs) hne'
                · rename_i hnone; simp [hnone] at hu
        | isMin u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm] at hn
                split at hn
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  have hres := hnf cs.reverse n le_rfl x .isMin _ _ _ w hn
                  rw [evalRevChain_reverse] at hres
                  rw [← hcs]
                  cases hres with
                  | isMin hv => cases hv; exact .isMin (eval_applyChain p s x cs)
                · rename_i hnone; simp [hnone] at hu
        | isMax u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm] at hn
                split at hn
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  have hres := hnf cs.reverse n le_rfl x .isMax _ _ _ w hn
                  rw [evalRevChain_reverse] at hres
                  rw [← hcs]
                  cases hres with
                  | isMax hv => cases hv; exact .isMax (eval_applyChain p s x cs)
                · rename_i hnone; simp [hnone] at hu
        | call f u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm] at hn
                split at hn
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  have hres := hnf cs.reverse n le_rfl x (.orig f) _ _ _ w hn
                  rw [evalRevChain_reverse] at hres
                  rw [← hcs]
                  exact .call (eval_applyChain p s x cs) hres
                · rename_i hnone; simp [hnone] at hu
        | ite hc h₁ h₂ =>
            simp only [flattenTerm] at hn
            cases hn with
            | iteTrue hc' ht₁ =>
                exact .iteTrue (ih _ (by omega) x _ hc _ _ _ true hc')
                  (ih _ (by omega) x _ h₁ _ _ _ w ht₁)
            | iteFalse hc' ht₂ =>
                exact .iteFalse (ih _ (by omega) x _ hc _ _ _ false hc')
                  (ih _ (by omega) x _ h₂ _ _ _ w ht₂)
    exact hback n x t htch htdep hts htp w hn
  · intro hp_ev
    obtain ⟨n, hn⟩ := eval_iff_exists_evalN.mp hp_ev
    have hfwd : ∀ n, ∀ (x : Fin s.length) (t : Term α F .bool)
        (htch : t.IsChainOnly) (htdep : maxChainDepth t ≤ M)
        (hts : allowSucc = false → t.HasNoSucc) (htp : allowPred = false → t.HasNoPred)
        (w : Bool),
        EvalN p s n x t w → q.Eval s x (flattenTerm t htch htdep hts htp) w := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x t htch htdep hts htp w hn
        cases htch with
        | tt => simp only [flattenTerm]; cases hn; exact .tt x
        | ff => simp only [flattenTerm]; cases hn; exact .ff x
        | char a u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm]
                split
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  rw [eval_flatten_chain, evalRevChain_reverse]
                  cases hn with
                  | charTrue ha hch' =>
                      have hv : _ = evalChain s x cs :=
                        eval_applyChain_iff.mp (hcs.symm ▸ eval_iff_exists_evalN.mpr ⟨_, ha⟩)
                      subst hv
                      exact .call (.var _) (.charTrue (.var _) hch')
                  | charFalse ha hne' =>
                      have hv : _ = evalChain s x cs :=
                        eval_applyChain_iff.mp (hcs.symm ▸ eval_iff_exists_evalN.mpr ⟨_, ha⟩)
                      subst hv
                      exact .call (.var _) (.charFalse (.var _) hne')
                · rename_i hnone; simp [hnone] at hu
        | isMin u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm]
                split
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  rw [eval_flatten_chain, evalRevChain_reverse]
                  cases hn with
                  | isMin ha =>
                      have hv : _ = evalChain s x cs :=
                        eval_applyChain_iff.mp (hcs.symm ▸ eval_iff_exists_evalN.mpr ⟨_, ha⟩)
                      subst hv
                      exact .call (.var _) (.isMin (.var _))
                · rename_i hnone; simp [hnone] at hu
        | isMax u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm]
                split
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  rw [eval_flatten_chain, evalRevChain_reverse]
                  cases hn with
                  | isMax ha =>
                      have hv : _ = evalChain s x cs :=
                        eval_applyChain_iff.mp (hcs.symm ▸ eval_iff_exists_evalN.mpr ⟨_, ha⟩)
                      subst hv
                      exact .call (.var _) (.isMax (.var _))
                · rename_i hnone; simp [hnone] at hu
        | call f u hch_u =>
            cases hu : extractChain u with
            | none => simp [hu] at hch_u
            | some cs =>
                have hcs : applyChain cs = u := applyChain_of_extractChain hu
                simp only [flattenTerm]
                split
                · rename_i cs' hcs'
                  have hceq : cs' = cs := Option.some.inj (hcs'.symm.trans hu)
                  subst cs'
                  rw [eval_flatten_chain, evalRevChain_reverse]
                  cases hn with
                  | call ha hb =>
                      have hv : _ = evalChain s x cs :=
                        eval_applyChain_iff.mp (hcs.symm ▸ eval_iff_exists_evalN.mpr ⟨_, ha⟩)
                      subst hv
                      exact .call (.var _) (ih _ (by omega) (evalChain s x cs) (p.defs f)
                        (hch f) (hdep f)
                        (fun h0 ↦ HeadlessBMRS.isPredBMRS_iff.mp (hs h0) f)
                        (fun h0 ↦ HeadlessBMRS.isSuccBMRS_iff.mp (hp h0) f) w hb)
                · rename_i hnone; simp [hnone] at hu
        | ite hc h₁ h₂ =>
            simp only [flattenTerm]
            cases hn with
            | iteTrue hc' ht₁ =>
                exact .iteTrue (ih _ (by omega) x _ hc _ _ _ true hc')
                  (ih _ (by omega) x _ h₁ _ _ _ w ht₁)
            | iteFalse hc' ht₂ =>
                exact .iteFalse (ih _ (by omega) x _ hc _ _ _ false hc')
                  (ih _ (by omega) x _ h₂ _ _ _ w ht₂)
    exact hfwd n x t htch htdep hts htp w hn

/-! ## Packaged normal-form transformation for interpretations -/

/-- Maximum chain depth across the `elimIte`-transformed body and heads of an interpretation. -/
def interpChainBound {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) : ℕ :=
  max (Finset.univ.sup (fun f : F ↦ maxChainDepth (elimIte (π.defs f))))
      (Finset.univ.sup (fun p : α × Fin m ↦ maxChainDepth (elimIte (π.head p.1 p.2))))

theorem le_interpChainBound_defs {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (f : F) :
    maxChainDepth (elimIte (π.defs f)) ≤ interpChainBound π :=
  le_trans (Finset.le_sup (f := fun f : F ↦ maxChainDepth (elimIte (π.defs f)))
    (Finset.mem_univ f)) (le_max_left _ _)

theorem le_interpChainBound_head {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (σ : α) (i : Fin m) :
    maxChainDepth (elimIte (π.head σ i)) ≤ interpChainBound π :=
  le_trans (Finset.le_sup (f := fun p : α × Fin m ↦ maxChainDepth (elimIte (π.head p.1 p.2)))
    (Finset.mem_univ (σ, i))) (le_max_right _ _)

/-- Normal-form equivalent of any interpretation `π`, optionally preserving `IsPredBMRS`
(`allowSucc = false`) or `IsSuccBMRS` (`allowPred = false`). -/
def normalizeInterp {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS) :
    Interpretation α β m (NormFun β F (interpChainBound π) allowSucc allowPred) where
  toHeadlessBMRS := flattenBMRS (elimIteBMRS π.toHeadlessBMRS)
    (fun f ↦ isChainOnly_elimIte (π.defs f))
    (fun f ↦ le_interpChainBound_defs π f)
    (fun h0 ↦ HeadlessBMRS.isPredBMRS_iff.mpr fun f ↦
      hasNoSucc_elimIte (HeadlessBMRS.isPredBMRS_iff.mp
        (Interpretation.isPredBMRS_iff.mp (hs h0)).1 f))
    (fun h0 ↦ HeadlessBMRS.isSuccBMRS_iff.mpr fun f ↦
      hasNoPred_elimIte (HeadlessBMRS.isSuccBMRS_iff.mp
        (Interpretation.isSuccBMRS_iff.mp (hp h0)).1 f))
  head σ i := flattenTerm (elimIte (π.head σ i))
    (isChainOnly_elimIte (π.head σ i))
    (le_interpChainBound_head π σ i)
    (fun h0 ↦ hasNoSucc_elimIte ((Interpretation.isPredBMRS_iff.mp (hs h0)).2 σ i))
    (fun h0 ↦ hasNoPred_elimIte ((Interpretation.isSuccBMRS_iff.mp (hp h0)).2 σ i))

theorem isNormalForm_normalizeInterp {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS) :
    (normalizeInterp π allowSucc allowPred hs hp).IsNormalForm := by
  rw [Interpretation.isNormalForm_iff]
  unfold normalizeInterp
  dsimp only
  exact ⟨isNormalForm_flattenBMRS _ _ _ _ _, fun _ _ ↦ isNormalForm_flattenTerm _ _ _ _ _⟩

theorem isPredBMRS_normalizeInterp {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowPred : Bool)
    (hs : false = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS) :
    (normalizeInterp π false allowPred hs hp).IsPredBMRS := by
  rw [Interpretation.isPredBMRS_iff]
  unfold normalizeInterp
  dsimp only
  exact ⟨isPredBMRS_flattenBMRS _ _ _ _ _, fun _ _ ↦ hasNoSucc_flattenTerm _ _ _ _ _⟩

theorem isSuccBMRS_normalizeInterp {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : false = false → π.IsSuccBMRS) :
    (normalizeInterp π allowSucc false hs hp).IsSuccBMRS := by
  rw [Interpretation.isSuccBMRS_iff]
  unfold normalizeInterp
  dsimp only
  exact ⟨isSuccBMRS_flattenBMRS _ _ _ _ _, fun _ _ ↦ hasNoPred_flattenTerm _ _ _ _ _⟩

theorem eval_normalizeInterp_head_iff {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS)
    {s : List β} {x : Fin s.length} {σ : α} {i : Fin m} {b : Bool} :
    (normalizeInterp π allowSucc allowPred hs hp).Eval s x
      ((normalizeInterp π allowSucc allowPred hs hp).head σ i) b ↔
      π.Eval s x (π.head σ i) b := by
  unfold normalizeInterp
  dsimp only
  exact (eval_flattenBMRS_iff _ _ _ _).trans eval_elimIteBMRS_iff

theorem wellDefined_normalizeInterp_iff {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS) :
    (normalizeInterp π allowSucc allowPred hs hp).WellDefined ↔ π.WellDefined := by
  simp only [Interpretation.wellDefined_iff, eval_normalizeInterp_head_iff]

theorem strict_normalizeInterp_iff {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS) :
    (normalizeInterp π allowSucc allowPred hs hp).Strict ↔ π.Strict := by
  simp only [Interpretation.strict_iff, wellDefined_normalizeInterp_iff,
    eval_normalizeInterp_head_iff]

theorem transduction_normalizeInterp {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (allowSucc allowPred : Bool)
    (hs : allowSucc = false → π.IsPredBMRS) (hp : allowPred = false → π.IsSuccBMRS)
    (s : List β) :
    (normalizeInterp π allowSucc allowPred hs hp).transduction s = π.transduction s :=
  Interpretation.transduction_congr_eval s (fun _ _ _ ↦
    eval_normalizeInterp_head_iff π allowSucc allowPred hs hp)

/-- Convenience normalizer for arbitrary interpretations (both `S` and `P` allowed). -/
def normalize {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) :
    Interpretation α β m (NormFun β F (interpChainBound π) true true) :=
  normalizeInterp π true true (by simp) (by simp)

theorem isNormalForm_normalize {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) : (normalize π).IsNormalForm :=
  isNormalForm_normalizeInterp π true true _ _

theorem wellDefined_normalize_iff {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) : (normalize π).WellDefined ↔ π.WellDefined :=
  wellDefined_normalizeInterp_iff π true true _ _

theorem strict_normalize_iff {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) : (normalize π).Strict ↔ π.Strict :=
  strict_normalizeInterp_iff π true true _ _

theorem transduction_normalize {α β F : Type*} {m : ℕ} [Fintype α] [Fintype F]
    (π : Interpretation α β m F) (s : List β) :
    (normalize π).transduction s = π.transduction s :=
  transduction_normalizeInterp π true true _ _ s

end Papers.arxiv_2302_03074

end
