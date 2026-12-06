module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, "Denotational Semantics and
   a Fast Interpreter for jq", arXiv:2302.10576, https://arxiv.org/abs/2302.10576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10576.Semantics

/-!
# Alpha-Renaming, Fold Unrolling, and the Binding Elimination Lemma

This module establishes the core semantic metatheory of Section 3.2 of Michael Färber,
*Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`):

## Main definitions

- `valToFilter`: syntactic encoding of any `Val` as a constant jq filter.
- `unrollReduce`, `unrollForeach`: syntactic unrollings of `reduce` and `foreach` over a finite
  value sequence (`main.tex:650-658`).

## Main results

- `evalDenot_renameVars`, `evalUpdateDenot_renameVars`: α-renaming invariance of evaluation and
  update semantics under closed environments.
- `evalDenot_congr_ctx`, `evalUpdateDenot_congr_ctx`: context congruence on free variables.
- `evalDenot_renameVar`, `evalUpdateDenot_renameVar`: single-variable capture-avoiding renaming
  invariance (used for Table 4's variable-binding update rule).
- `evalDenot_reduce_unroll`, `evalDenot_foreach_unroll`: equivalence between the recursive
  definitions of `reduce`/`foreach` (`main.tex:641-645`) and their syntactic unrollings
  (`main.tex:650-658`).
- `bind_elim_headCtx`: the main Lemma (`main.tex:666-685`), proving `φ(f) ≡ f as $x | φ($x)` for
  all nine leading-summation contexts `φ : HeadFilterCtx` whenever `ClosedEnv env` and
  `x ∉ φ.freeVars`, together with all nine individual corollaries,
  `bind_elim_capture_counterexample` (sharpness of `x ∉ φ.freeVars`),
  `bind_elim_nonclosed_counterexample` (necessity of `ClosedEnv env`),
  `bind_elim_tryOpt_err_witness` (error-binding witness for `Ctx := VarName → ValResult`), and
  `foreach_err_unroll_witness` (reconciliation of `foreach` error strictness with unrolling).
-/

public section

namespace Papers.arxiv_2302_10576

open OmegaCompletePartialOrder

/-! ### Fuel-Error and Substitution Helpers -/

private theorem lookupParam_map (f : Filter → Filter) (ps : List FilterName) (as : List Filter)
    (name : FilterName) :
    lookupParam ps (as.map f) name = (lookupParam ps as name).map f := by
  induction ps generalizing as with
  | nil => cases as <;> rfl
  | cons p ps ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      simp only [List.map_cons, lookupParam_cons]
      split_ifs <;> [rfl; exact ih as]

private theorem Filter.freeVars_subset_freeVarsList_of_mem {a : Filter} {fs : List Filter}
    (ha : a ∈ fs) : a.freeVars ⊆ Filter.freeVarsList fs := by
  induction fs with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (ih hmem) Finset.subset_union_right

private theorem Filter.renameVars_call (ρ : VarName → VarName) (avoid : Finset VarName)
    (name : FilterName) (args : List Filter) :
    (Filter.call name args).renameVars ρ avoid =
      .call name (args.map (Filter.renameVars ρ avoid)) := by
  cases args with
  | nil => rfl
  | cons a as =>
    rw [Filter.renameVars_eq_subst]
    simp only [Filter.subst_call_cons, Filter.substList_eq_map]
    rfl

/-! ### Simultaneous α-Renaming and Substitution Invariance -/

private def RenameInv (env : DefEnv) (n : ℕ) : Prop :=
  ∀ (φ : Filter) (ρ : VarName → VarName) (avoid : Finset VarName) (c₁ c₂ : Ctx) (v : ValResult),
    (∀ y ∈ φ.freeVars, c₁ (ρ y) = c₂ y) →
    evalFuel env n (φ.renameVars ρ avoid) c₁ v = evalFuel env n φ c₂ v ∧
    ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
      evalUpdateFuel env n (φ.renameVars ρ avoid) upd₁ c₁ v =
        evalUpdateFuel env n φ upd₂ c₂ v

private theorem ctx_congr_of_renameInv {env : DefEnv} {n : ℕ} (hR : RenameInv env n)
    (φ : Filter) (c₁ c₂ : Ctx) (v : ValResult) (h : ∀ y ∈ φ.freeVars, c₁ y = c₂ y) :
    evalFuel env n φ c₁ v = evalFuel env n φ c₂ v ∧
    ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
      evalUpdateFuel env n φ upd₁ c₁ v = evalUpdateFuel env n φ upd₂ c₂ v := by
  have h1 := hR φ (fun y ↦ y) ∅ c₁ c₁ v (fun _ _ ↦ rfl)
  have h2 := hR φ (fun y ↦ y) ∅ c₁ c₂ v h
  exact ⟨h1.1.symm.trans h2.1,
    fun upd₁ upd₂ hupd ↦ (h1.2 upd₁ upd₁ (fun _ ↦ rfl)).symm.trans (h2.2 upd₁ upd₂ hupd)⟩

private def SubstEquiv (env : DefEnv) (n : ℕ) (σ₁ σ₂ : Subst) (c₁ c₂ : Ctx) : Prop :=
  (∀ name, σ₁.filterMap name = none ↔ σ₂.filterMap name = none) ∧
  ∀ name a₁ a₂, σ₁.filterMap name = some a₁ → σ₂.filterMap name = some a₂ →
    a₁.freeVars ⊆ σ₁.avoid ∧ a₂.freeVars ⊆ σ₂.avoid ∧
    (∀ k ≤ n, ∀ c₁' c₂' v,
      (∀ y ∈ σ₁.avoid, c₁' y = c₁ y) → (∀ y ∈ σ₂.avoid, c₂' y = c₂ y) →
      evalFuel env k a₁ c₁' v = evalFuel env k a₂ c₂' v) ∧
    (∀ k ≤ n, ∀ upd₁ upd₂ c₁' c₂' v,
      (∀ x, upd₁ x = upd₂ x) →
      (∀ y ∈ σ₁.avoid, c₁' y = c₁ y) → (∀ y ∈ σ₂.avoid, c₂' y = c₂ y) →
      evalUpdateFuel env k a₁ upd₁ c₁' v = evalUpdateFuel env k a₂ upd₂ c₂' v)

private theorem SubstEquiv.mono {env : DefEnv} {m n : ℕ} (hmn : m ≤ n) {σ₁ σ₂ : Subst}
    {c₁ c₂ : Ctx} (h : SubstEquiv env n σ₁ σ₂ c₁ c₂) : SubstEquiv env m σ₁ σ₂ c₁ c₂ := by
  refine ⟨h.1, fun name a₁ a₂ h1 h2 ↦ ?_⟩
  obtain ⟨ha₁, ha₂, hev, hup⟩ := h.2 name a₁ a₂ h1 h2
  exact ⟨ha₁, ha₂, fun k hk ↦ hev k (le_trans hk hmn), fun k hk ↦ hup k (le_trans hk hmn)⟩

private theorem SubstEquiv.extend_binder {env : DefEnv} {n : ℕ} {σ₁ σ₂ : Subst} {c₁ c₂ : Ctx}
    (h : SubstEquiv env n σ₁ σ₂ c₁ c₂)
    {x₁' x₂' : VarName} {avoid₁' avoid₂' : Finset VarName}
    (hx₁ : x₁' ∉ σ₁.avoid) (hx₂ : x₂' ∉ σ₂.avoid)
    (hsub₁ : σ₁.avoid ⊆ avoid₁') (hsub₂ : σ₂.avoid ⊆ avoid₂')
    (vm₁ vm₂ : VarName → VarName) (val : ValResult) :
    SubstEquiv env n ⟨σ₁.filterMap, vm₁, avoid₁'⟩ ⟨σ₂.filterMap, vm₂, avoid₂'⟩
      (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) := by
  refine ⟨h.1, fun name a₁ a₂ h1 h2 ↦ ?_⟩
  obtain ⟨ha₁, ha₂, hev, hup⟩ := h.2 name a₁ a₂ h1 h2
  refine ⟨Finset.Subset.trans ha₁ hsub₁, Finset.Subset.trans ha₂ hsub₂, ?_, ?_⟩
  · intro k hk c₁' c₂' v hc₁ hc₂
    refine hev k hk c₁' c₂' v ?_ ?_
    · intro y hy
      have hne : y ≠ x₁' := fun heq ↦ hx₁ (heq ▸ hy)
      rw [hc₁ y (hsub₁ hy), Function.update_of_ne hne]
    · intro y hy
      have hne : y ≠ x₂' := fun heq ↦ hx₂ (heq ▸ hy)
      rw [hc₂ y (hsub₂ hy), Function.update_of_ne hne]
  · intro k hk upd₁ upd₂ c₁' c₂' v hupd hc₁ hc₂
    refine hup k hk upd₁ upd₂ c₁' c₂' v hupd ?_ ?_
    · intro y hy
      have hne : y ≠ x₁' := fun heq ↦ hx₁ (heq ▸ hy)
      rw [hc₁ y (hsub₁ hy), Function.update_of_ne hne]
    · intro y hy
      have hne : y ≠ x₂' := fun heq ↦ hx₂ (heq ▸ hy)
      rw [hc₂ y (hsub₂ hy), Function.update_of_ne hne]

private def SubstInv (env : DefEnv) (n : ℕ) : Prop :=
  ∀ (φ : Filter) (σ₁ σ₂ : Subst) (c₁ c₂ : Ctx) (v : ValResult),
    SubstEquiv env n σ₁ σ₂ c₁ c₂ →
    (∀ y ∈ φ.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y)) →
    evalFuel env n (φ.subst σ₁) c₁ v = evalFuel env n (φ.subst σ₂) c₂ v ∧
    ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
      evalUpdateFuel env n (φ.subst σ₁) upd₁ c₁ v =
        evalUpdateFuel env n (φ.subst σ₂) upd₂ c₂ v

private theorem renameInv_step (env : DefEnv) (hclosed : ClosedEnv env) (n : ℕ)
    (ih : ∀ k < n, RenameInv env k ∧ SubstInv env k) :
    ∀ (φ : Filter) (ρ : VarName → VarName) (avoid : Finset VarName) (c₁ c₂ : Ctx) (v : ValResult),
      (∀ y ∈ φ.freeVars, c₁ (ρ y) = c₂ y) →
      evalFuel env n (φ.renameVars ρ avoid) c₁ v = evalFuel env n φ c₂ v ∧
      ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
        evalUpdateFuel env n (φ.renameVars ρ avoid) upd₁ c₁ v =
          evalUpdateFuel env n φ upd₂ c₂ v
  | _, _, _, _, _, .err, _ =>
    ⟨by rw [evalFuel_err, evalFuel_err],
     fun _ _ _ ↦ by rw [evalUpdateFuel_err, evalUpdateFuel_err]⟩
  | .empty, _, _, _, _, .ok _, _ =>
    ⟨by cases n <;> rfl, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .int _, _, _, _, _, .ok _, _ =>
    ⟨by cases n <;> rfl, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .id, _, _, _, _, .ok u, _ =>
    ⟨by cases n <;> rfl,
     fun _ _ hupd ↦ by
       rw [Filter.renameVars_eq_subst]
       simp [hupd]⟩
  | .iter, _, _, _, _, .ok u, _ =>
    ⟨by cases n <;> cases u <;> rfl,
     fun upd₁ upd₂ hupd ↦ by
       have h : upd₁ = upd₂ := funext hupd
       subst h
       cases n <;> cases u <;> rfl⟩
  | .var x, ρ, _, c₁, c₂, .ok _, hagree =>
    ⟨by
       have hx : c₁ (ρ x) = c₂ x := hagree x (by simp)
       rw [Filter.renameVars_eq_subst]
       simp [hx],
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .index f, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u) hagree).1
    refine ⟨by cases n <;> exact congrArg (fun s ↦ PartialStream.bind s _) hf,
      fun upd₁ upd₂ hupd ↦ ?_⟩
    have h : upd₁ = upd₂ := funext hupd
    subst h
    cases n <;>
      exact congrArg (fun s ↦ evalFoldFuel .reduce s (.ok u) (updateIndexFuel upd₁)) hf
  | .arr f, ρ, avoid, c₁, c₂, .ok u, hagree =>
    ⟨by
       have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u) hagree).1
       cases n <;> exact congrArg collectArrayFuel hf,
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .tryOpt f, ρ, avoid, c₁, c₂, .ok u, hagree =>
    ⟨by
       have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u) hagree).1
       cases n <;> exact congrArg (fun s ↦ PartialStream.bind s _) hf,
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .pipe f g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hfg₁ : ∀ y ∈ f.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hfg₂ : ∀ y ∈ g.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hf := renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u) hfg₁
    have hg : ∀ x, evalFuel env n (g.renameVars ρ avoid) c₁ x = evalFuel env n g c₂ x :=
      fun x ↦ (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ x hfg₂).1
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · cases n <;>
        exact (congrArg (fun s ↦ PartialStream.bind s _) hf.1).trans
          (PartialStream.bind_congr_fun hg)
    · have hgupd : ∀ x, evalUpdateFuel env n (g.renameVars ρ avoid) upd₁ c₁ x =
          evalUpdateFuel env n g upd₂ c₂ x :=
        fun x ↦ (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ x hfg₂).2 upd₁ upd₂ hupd
      have hfu := hf.2 _ _ hgupd
      cases n <;> exact hfu
  | .comma f g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hfg₁ : ∀ y ∈ f.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hfg₂ : ∀ y ∈ g.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hf := renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u) hfg₁
    have hg := renameInv_step env hclosed n ih g ρ avoid c₁ c₂ (.ok u) hfg₂
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · cases n <;> exact congrArg₂ PartialStream.append hf.1 hg.1
    · have hgu : ∀ x, evalUpdateFuel env n (g.renameVars ρ avoid) upd₁ c₁ x =
          evalUpdateFuel env n g upd₂ c₂ x :=
        fun x ↦ (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ x hfg₂).2 upd₁ upd₂ hupd
      have hfu := hf.2 upd₁ upd₂ hupd
      cases n <;>
        exact (congrArg (fun s ↦ PartialStream.bind s _) hfu).trans
          (PartialStream.bind_congr_fun hgu)
  | .update μ σ, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hμ : ∀ y ∈ μ.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hσ : ∀ y ∈ σ.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hσeq : ∀ x, evalFuel env n (σ.renameVars ρ avoid) c₁ x = evalFuel env n σ c₂ x :=
      fun x ↦ (renameInv_step env hclosed n ih σ ρ avoid c₁ c₂ x hσ).1
    have hμeq := (renameInv_step env hclosed n ih μ ρ avoid c₁ c₂ (.ok u) hμ).2 _ _ hσeq
    exact ⟨by cases n <;> exact hμeq, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .or f g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          iteFuel x (.bool true) (.singleton (.ok (.bool true))) t) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .and f g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          iteFuel x (.bool false) (.singleton (.ok (.bool false))) t) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .cart op f g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (renameInv_step env hclosed n ih g ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          PartialStream.bind t fun y ↦ .singleton (op.eval x y)) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .ite cond t e, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hc : ∀ y ∈ cond.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have ht : ∀ y ∈ t.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
    have he : ∀ y ∈ e.freeVars, c₁ (ρ y) = c₂ y :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hcf := (renameInv_step env hclosed n ih cond ρ avoid c₁ c₂ (.ok u) hc).1
    have htf := (renameInv_step env hclosed n ih t ρ avoid c₁ c₂ (.ok u) ht).1
    have hef := (renameInv_step env hclosed n ih e ρ avoid c₁ c₂ (.ok u) he).1
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · have hfn : (fun x ↦ iteFuel x (.bool true)
            (evalFuel env n (t.renameVars ρ avoid) c₁ (.ok u))
            (evalFuel env n (e.renameVars ρ avoid) c₁ (.ok u))) =
          (fun x ↦ iteFuel x (.bool true)
            (evalFuel env n t c₂ (.ok u)) (evalFuel env n e c₂ (.ok u))) := by
        rw [htf, hef]
      cases n <;> exact congrArg₂ PartialStream.bind hcf hfn
    · have hstep : (fun acc b ↦ iteFuel b (.bool true)
            (evalUpdateFuel env n (t.renameVars ρ avoid) upd₁ c₁ acc)
            (evalUpdateFuel env n (e.renameVars ρ avoid) upd₁ c₁ acc)) =
          (fun acc b ↦ iteFuel b (.bool true)
            (evalUpdateFuel env n t upd₂ c₂ acc)
            (evalUpdateFuel env n e upd₂ c₂ acc)) :=
        funext fun acc ↦ funext fun b ↦ by
          rw [(renameInv_step env hclosed n ih t ρ avoid c₁ c₂ acc ht).2 upd₁ upd₂ hupd,
            (renameInv_step env hclosed n ih e ρ avoid c₁ c₂ acc he).2 upd₁ upd₂ hupd]
      cases n <;> exact congrArg₂ (fun s st ↦ evalFoldFuel .reduce s (.ok u) st) hcf hstep
  | .bind f x g, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hf := (renameInv_step env hclosed n ih f ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    let avoid' := avoid ∪ g.allVars ∪ g.allVars.image ρ
    let x' := freshVar avoid'
    let ρ' := Function.update ρ x x'
    have hx' : x' ∉ avoid' := freshVar_notMem avoid'
    have hgagree : ∀ val y, y ∈ g.freeVars →
        Function.update c₁ x' val (ρ' y) = Function.update c₂ x val y := by
      intro val y hy
      by_cases hyx : y = x
      · subst hyx; simp [ρ']
      · have hρy : ρ' y = ρ y := Function.update_of_ne hyx _ _
        have hmem : ρ y ∈ avoid' :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem ρ (g.freeVars_subset_allVars hy))
        have hne : ρ y ≠ x' := fun h ↦ hx' (h ▸ hmem)
        rw [hρy, Function.update_of_ne hne, Function.update_of_ne hyx]
        exact hagree y (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · have hg : (fun val ↦ evalFuel env n (g.renameVars ρ' (insert x' avoid'))
            (Function.update c₁ x' val) (.ok u)) =
          (fun val ↦ evalFuel env n g (Function.update c₂ x val) (.ok u)) :=
        funext fun val ↦ (renameInv_step env hclosed n ih g ρ' (insert x' avoid')
          (Function.update c₁ x' val) (Function.update c₂ x val) (.ok u) (hgagree val)).1
      cases n <;> exact congrArg₂ PartialStream.bind hf hg
    · have hstep : (fun acc val ↦ evalUpdateFuel env n (g.renameVars ρ' (insert x' avoid'))
            upd₁ (Function.update c₁ x' val) acc) =
          (fun acc val ↦ evalUpdateFuel env n g upd₂ (Function.update c₂ x val) acc) :=
        funext fun acc ↦ funext fun val ↦
          (renameInv_step env hclosed n ih g ρ' (insert x' avoid')
            (Function.update c₁ x' val) (Function.update c₂ x val) acc
            (hgagree val)).2 upd₁ upd₂ hupd
      cases n <;> exact congrArg₂ (fun s st ↦ evalFoldFuel .reduce s (.ok u) st) hf hstep
  | .fold kind xs x init body, ρ, avoid, c₁, c₂, .ok u, hagree => by
    have hxs := (renameInv_step env hclosed n ih xs ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))).1
    have hinit := (renameInv_step env hclosed n ih init ρ avoid c₁ c₂ (.ok u)
      (fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))).1
    let avoid' := avoid ∪ body.allVars ∪ body.allVars.image ρ
    let x' := freshVar avoid'
    let ρ' := Function.update ρ x x'
    have hx' : x' ∉ avoid' := freshVar_notMem avoid'
    have hbagree : ∀ val y, y ∈ body.freeVars →
        Function.update c₁ x' val (ρ' y) = Function.update c₂ x val y := by
      intro val y hy
      by_cases hyx : y = x
      · subst hyx; simp [ρ']
      · have hρy : ρ' y = ρ y := Function.update_of_ne hyx _ _
        have hmem : ρ y ∈ avoid' :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem ρ (body.freeVars_subset_allVars hy))
        have hne : ρ y ≠ x' := fun h ↦ hx' (h ▸ hmem)
        rw [hρy, Function.update_of_ne hne, Function.update_of_ne hyx]
        exact hagree y (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have hstep : (fun acc val ↦ evalFuel env n (body.renameVars ρ' (insert x' avoid'))
          (Function.update c₁ x' val) acc) =
        (fun acc val ↦ evalFuel env n body (Function.update c₂ x val) acc) :=
      funext fun acc ↦ funext fun val ↦
        (renameInv_step env hclosed n ih body ρ' (insert x' avoid')
          (Function.update c₁ x' val) (Function.update c₂ x val) acc (hbagree val)).1
    have hfn : (fun i ↦ evalFoldFuel kind (evalFuel env n (xs.renameVars ρ avoid) c₁ (.ok u)) i
          (fun acc val ↦ evalFuel env n (body.renameVars ρ' (insert x' avoid'))
            (Function.update c₁ x' val) acc)) =
        (fun i ↦ evalFoldFuel kind (evalFuel env n xs c₂ (.ok u)) i
          (fun acc val ↦ evalFuel env n body (Function.update c₂ x val) acc)) := by
      rw [hxs, hstep]
    exact ⟨by cases n <;> exact congrArg₂ PartialStream.bind hinit hfn,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .call name args, ρ, avoid, c₁, c₂, .ok u, hagree => by
    rw [Filter.renameVars_call]
    let args' := args.map (Filter.renameVars ρ avoid)
    cases n with
    | zero =>
      refine ⟨?_, fun _ _ _ ↦ ?_⟩
      · simp only [evalFuel_call_zero, List.length_map]
      · simp only [evalUpdateFuel_call_zero, List.length_map]
    | succ k =>
      have hsub : ∀ d, env name = some d → d.params.length = args.length →
          evalFuel env k (d.body.substParams d.params args') c₁ (.ok u) =
            evalFuel env k (d.body.substParams d.params args) c₂ (.ok u) ∧
          ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
            evalUpdateFuel env k (d.body.substParams d.params args') upd₁ c₁ (.ok u) =
              evalUpdateFuel env k (d.body.substParams d.params args) upd₂ c₂ (.ok u) := by
        intro d hd _
        have hbody : d.body.freeVars = ∅ := hclosed name d hd
        refine (ih k (Nat.lt_succ_self k)).2 d.body _ _ c₁ c₂ (.ok u) ?_
          (fun y hy ↦ by rw [hbody] at hy; exact absurd hy (Finset.notMem_empty y))
        refine ⟨fun p ↦ by simp [args', lookupParam_map], fun p a₁ a₂ h1 h2 ↦ ?_⟩
        dsimp only at h1 h2
        simp only [args', lookupParam_map, h2, Option.map_some, Option.some.injEq] at h1
        subst h1
        have ha₂_mem : a₂ ∈ args := lookupParam_mem h2
        have ha₁_mem : a₂.renameVars ρ avoid ∈ args' := List.mem_map_of_mem ha₂_mem
        have ha₁_fv :
            (a₂.renameVars ρ avoid).freeVars ⊆ Filter.allVarsList args' ∪ d.body.allVars :=
          Finset.Subset.trans (Filter.freeVars_subset_allVarsList_of_mem ha₁_mem)
            Finset.subset_union_left
        have ha₂_fv : a₂.freeVars ⊆ Filter.allVarsList args ∪ d.body.allVars :=
          Finset.Subset.trans (Filter.freeVars_subset_allVarsList_of_mem ha₂_mem)
            Finset.subset_union_left
        have ha₂_ag : ∀ y ∈ a₂.freeVars, c₁ (ρ y) = c₂ y :=
          fun y hy ↦ hagree y (Filter.freeVars_subset_freeVarsList_of_mem ha₂_mem hy)
        refine ⟨ha₁_fv, ha₂_fv, ?_, ?_⟩
        · intro k' hk' c₁' c₂' v' hc₁ hc₂
          have hR := (ih k' (Nat.lt_of_le_of_lt hk' (Nat.lt_succ_self k))).1
          have hcc₁ := (ctx_congr_of_renameInv hR (a₂.renameVars ρ avoid) c₁' c₁ v'
            (fun y hy ↦ hc₁ y (ha₁_fv hy))).1
          have hcc₂ := (ctx_congr_of_renameInv hR a₂ c₂ c₂' v'
            (fun y hy ↦ (hc₂ y (ha₂_fv hy)).symm)).1
          exact hcc₁.trans ((hR a₂ ρ avoid c₁ c₂ v' ha₂_ag).1.trans hcc₂)
        · intro k' hk' upd₁ upd₂ c₁' c₂' v' hupd hc₁ hc₂
          have hR := (ih k' (Nat.lt_of_le_of_lt hk' (Nat.lt_succ_self k))).1
          have hcc₁ := (ctx_congr_of_renameInv hR (a₂.renameVars ρ avoid) c₁' c₁ v'
            (fun y hy ↦ hc₁ y (ha₁_fv hy))).2 upd₁ upd₁ (fun _ ↦ rfl)
          have hcc₂ := (ctx_congr_of_renameInv hR a₂ c₂ c₂' v'
            (fun y hy ↦ (hc₂ y (ha₂_fv hy)).symm)).2 upd₂ upd₂ (fun _ ↦ rfl)
          exact hcc₁.trans (((hR a₂ ρ avoid c₁ c₂ v' ha₂_ag).2 upd₁ upd₂ hupd).trans hcc₂)
      refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
      · simp only [evalFuel_call_succ, List.length_map]
        cases hd : env name with
        | none => rfl
        | some d =>
          dsimp only
          split_ifs with hlen
          · exact (hsub d hd hlen).1
          · rfl
      · simp only [evalUpdateFuel_call_succ, List.length_map]
        cases hd : env name with
        | none => rfl
        | some d =>
          dsimp only
          split_ifs with hlen
          · exact (hsub d hd hlen).2 upd₁ upd₂ hupd
          · rfl

private theorem substInv_step (env : DefEnv) (hclosed : ClosedEnv env) (n : ℕ)
    (ih : ∀ k < n, RenameInv env k ∧ SubstInv env k) :
    ∀ (φ : Filter) (σ₁ σ₂ : Subst) (c₁ c₂ : Ctx) (v : ValResult),
      SubstEquiv env n σ₁ σ₂ c₁ c₂ →
      (∀ y ∈ φ.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y)) →
      evalFuel env n (φ.subst σ₁) c₁ v = evalFuel env n (φ.subst σ₂) c₂ v ∧
      ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
        evalUpdateFuel env n (φ.subst σ₁) upd₁ c₁ v =
          evalUpdateFuel env n (φ.subst σ₂) upd₂ c₂ v
  | _, _, _, _, _, .err, _, _ =>
    ⟨by rw [evalFuel_err, evalFuel_err],
     fun _ _ _ ↦ by rw [evalUpdateFuel_err, evalUpdateFuel_err]⟩
  | .empty, _, _, _, _, .ok _, _, _ =>
    ⟨by cases n <;> rfl, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .int _, _, _, _, _, .ok _, _, _ =>
    ⟨by cases n <;> rfl, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .id, _, _, _, _, .ok _, _, _ =>
    ⟨by cases n <;> rfl,
     fun _ _ hupd ↦ by simp [hupd]⟩
  | .iter, _, _, _, _, .ok u, _, _ =>
    ⟨by cases n <;> cases u <;> rfl,
     fun upd₁ upd₂ hupd ↦ by
       have h : upd₁ = upd₂ := funext hupd
       subst h
       cases n <;> cases u <;> rfl⟩
  | .var x, σ₁, σ₂, c₁, c₂, .ok _, _, hagree =>
    ⟨by
       have hx : c₁ (σ₁.varMap x) = c₂ (σ₂.varMap x) := hagree x (by simp)
       simp [hx],
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .index f, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse hagree).1
    refine ⟨by cases n <;> exact congrArg (fun s ↦ PartialStream.bind s _) hf,
      fun upd₁ upd₂ hupd ↦ ?_⟩
    have h : upd₁ = upd₂ := funext hupd
    subst h
    cases n <;>
      exact congrArg (fun s ↦ evalFoldFuel .reduce s (.ok u) (updateIndexFuel upd₁)) hf
  | .arr f, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree =>
    ⟨by
       have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse hagree).1
       cases n <;> exact congrArg collectArrayFuel hf,
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .tryOpt f, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree =>
    ⟨by
       have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse hagree).1
       cases n <;> exact congrArg (fun s ↦ PartialStream.bind s _) hf,
     fun _ _ _ ↦ by cases n <;> rfl⟩
  | .pipe f g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hfg₁ : ∀ y ∈ f.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hfg₂ : ∀ y ∈ g.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hf := substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse hfg₁
    have hg : ∀ x, evalFuel env n (g.subst σ₁) c₁ x = evalFuel env n (g.subst σ₂) c₂ x :=
      fun x ↦ (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ x hse hfg₂).1
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · cases n <;>
        exact (congrArg (fun s ↦ PartialStream.bind s _) hf.1).trans
          (PartialStream.bind_congr_fun hg)
    · have hgupd : ∀ x, evalUpdateFuel env n (g.subst σ₁) upd₁ c₁ x =
          evalUpdateFuel env n (g.subst σ₂) upd₂ c₂ x :=
        fun x ↦ (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ x hse hfg₂).2 upd₁ upd₂ hupd
      have hfu := hf.2 _ _ hgupd
      cases n <;> exact hfu
  | .comma f g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hfg₁ : ∀ y ∈ f.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hfg₂ : ∀ y ∈ g.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hf := substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse hfg₁
    have hg := substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ (.ok u) hse hfg₂
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · cases n <;> exact congrArg₂ PartialStream.append hf.1 hg.1
    · have hgu : ∀ x, evalUpdateFuel env n (g.subst σ₁) upd₁ c₁ x =
          evalUpdateFuel env n (g.subst σ₂) upd₂ c₂ x :=
        fun x ↦ (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ x hse hfg₂).2 upd₁ upd₂ hupd
      have hfu := hf.2 upd₁ upd₂ hupd
      cases n <;>
        exact (congrArg (fun s ↦ PartialStream.bind s _) hfu).trans
          (PartialStream.bind_congr_fun hgu)
  | .update μ σ, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hμ : ∀ y ∈ μ.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ hy)
    have hσ : ∀ y ∈ σ.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hσeq : ∀ x, evalFuel env n (σ.subst σ₁) c₁ x = evalFuel env n (σ.subst σ₂) c₂ x :=
      fun x ↦ (substInv_step env hclosed n ih σ σ₁ σ₂ c₁ c₂ x hse hσ).1
    have hμeq := (substInv_step env hclosed n ih μ σ₁ σ₂ c₁ c₂ (.ok u) hse hμ).2 _ _ hσeq
    exact ⟨by cases n <;> exact hμeq, fun _ _ _ ↦ by cases n <;> rfl⟩
  | .or f g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          iteFuel x (.bool true) (.singleton (.ok (.bool true))) t) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .and f g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          iteFuel x (.bool false) (.singleton (.ok (.bool false))) t) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .cart op f g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    have hg := (substInv_step env hclosed n ih g σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_right _ hy))).1
    exact ⟨by cases n <;>
        exact congrArg₂ (fun s t ↦ PartialStream.bind s fun x ↦
          PartialStream.bind t fun y ↦ .singleton (op.eval x y)) hf hg,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .ite cond t e, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hc : ∀ y ∈ cond.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have ht : ∀ y ∈ t.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
    have he : ∀ y ∈ e.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
      fun y hy ↦ hagree y (Finset.mem_union_right _ hy)
    have hcf := (substInv_step env hclosed n ih cond σ₁ σ₂ c₁ c₂ (.ok u) hse hc).1
    have htf := (substInv_step env hclosed n ih t σ₁ σ₂ c₁ c₂ (.ok u) hse ht).1
    have hef := (substInv_step env hclosed n ih e σ₁ σ₂ c₁ c₂ (.ok u) hse he).1
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · have hfn : (fun x ↦ iteFuel x (.bool true)
            (evalFuel env n (t.subst σ₁) c₁ (.ok u))
            (evalFuel env n (e.subst σ₁) c₁ (.ok u))) =
          (fun x ↦ iteFuel x (.bool true)
            (evalFuel env n (t.subst σ₂) c₂ (.ok u))
            (evalFuel env n (e.subst σ₂) c₂ (.ok u))) := by
        rw [htf, hef]
      cases n <;> exact congrArg₂ PartialStream.bind hcf hfn
    · have hstep : (fun acc b ↦ iteFuel b (.bool true)
            (evalUpdateFuel env n (t.subst σ₁) upd₁ c₁ acc)
            (evalUpdateFuel env n (e.subst σ₁) upd₁ c₁ acc)) =
          (fun acc b ↦ iteFuel b (.bool true)
            (evalUpdateFuel env n (t.subst σ₂) upd₂ c₂ acc)
            (evalUpdateFuel env n (e.subst σ₂) upd₂ c₂ acc)) :=
        funext fun acc ↦ funext fun b ↦ by
          rw [(substInv_step env hclosed n ih t σ₁ σ₂ c₁ c₂ acc hse ht).2 upd₁ upd₂ hupd,
            (substInv_step env hclosed n ih e σ₁ σ₂ c₁ c₂ acc hse he).2 upd₁ upd₂ hupd]
      cases n <;> exact congrArg₂ (fun s st ↦ evalFoldFuel .reduce s (.ok u) st) hcf hstep
  | .bind f x g, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hf := (substInv_step env hclosed n ih f σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ hy))).1
    let avoid₁' := σ₁.avoid ∪ g.allVars ∪ g.allVars.image σ₁.varMap
    let x₁' := freshVar avoid₁'
    let σ₁' : Subst := ⟨σ₁.filterMap, Function.update σ₁.varMap x x₁', insert x₁' avoid₁'⟩
    let avoid₂' := σ₂.avoid ∪ g.allVars ∪ g.allVars.image σ₂.varMap
    let x₂' := freshVar avoid₂'
    let σ₂' : Subst := ⟨σ₂.filterMap, Function.update σ₂.varMap x x₂', insert x₂' avoid₂'⟩
    have hx₁' : x₁' ∉ avoid₁' := freshVar_notMem avoid₁'
    have hx₂' : x₂' ∉ avoid₂' := freshVar_notMem avoid₂'
    have hsub₁ : σ₁.avoid ⊆ insert x₁' avoid₁' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hsub₂ : σ₂.avoid ⊆ insert x₂' avoid₂' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hx₁_av : x₁' ∉ σ₁.avoid :=
      fun h ↦ hx₁' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hx₂_av : x₂' ∉ σ₂.avoid :=
      fun h ↦ hx₂' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hse' : ∀ val, SubstEquiv env n σ₁' σ₂'
        (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) :=
      fun val ↦ hse.extend_binder hx₁_av hx₂_av hsub₁ hsub₂ _ _ val
    have hgagree : ∀ val y, y ∈ g.freeVars →
        Function.update c₁ x₁' val (σ₁'.varMap y) =
          Function.update c₂ x₂' val (σ₂'.varMap y) := by
      intro val y hy
      by_cases hyx : y = x
      · subst hyx; simp [σ₁', σ₂']
      · have hm₁ : σ₁'.varMap y = σ₁.varMap y := Function.update_of_ne hyx _ _
        have hm₂ : σ₂'.varMap y = σ₂.varMap y := Function.update_of_ne hyx _ _
        have hne₁ : σ₁.varMap y ≠ x₁' := fun h ↦ hx₁' (h ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem σ₁.varMap (g.freeVars_subset_allVars hy)))
        have hne₂ : σ₂.varMap y ≠ x₂' := fun h ↦ hx₂' (h ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem σ₂.varMap (g.freeVars_subset_allVars hy)))
        rw [hm₁, hm₂, Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact hagree y (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
    · have hg : (fun val ↦ evalFuel env n (g.subst σ₁') (Function.update c₁ x₁' val) (.ok u)) =
          (fun val ↦ evalFuel env n (g.subst σ₂') (Function.update c₂ x₂' val) (.ok u)) :=
        funext fun val ↦ (substInv_step env hclosed n ih g σ₁' σ₂'
          (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) (.ok u)
          (hse' val) (hgagree val)).1
      cases n <;> exact congrArg₂ PartialStream.bind hf hg
    · have hstep : (fun acc val ↦ evalUpdateFuel env n (g.subst σ₁') upd₁
            (Function.update c₁ x₁' val) acc) =
          (fun acc val ↦ evalUpdateFuel env n (g.subst σ₂') upd₂
            (Function.update c₂ x₂' val) acc) :=
        funext fun acc ↦ funext fun val ↦
          (substInv_step env hclosed n ih g σ₁' σ₂'
            (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) acc
            (hse' val) (hgagree val)).2 upd₁ upd₂ hupd
      cases n <;> exact congrArg₂ (fun s st ↦ evalFoldFuel .reduce s (.ok u) st) hf hstep
  | .fold kind xs x init body, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    have hxs := (substInv_step env hclosed n ih xs σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))).1
    have hinit := (substInv_step env hclosed n ih init σ₁ σ₂ c₁ c₂ (.ok u) hse
      (fun y hy ↦ hagree y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))).1
    let avoid₁' := σ₁.avoid ∪ body.allVars ∪ body.allVars.image σ₁.varMap
    let x₁' := freshVar avoid₁'
    let σ₁' : Subst := ⟨σ₁.filterMap, Function.update σ₁.varMap x x₁', insert x₁' avoid₁'⟩
    let avoid₂' := σ₂.avoid ∪ body.allVars ∪ body.allVars.image σ₂.varMap
    let x₂' := freshVar avoid₂'
    let σ₂' : Subst := ⟨σ₂.filterMap, Function.update σ₂.varMap x x₂', insert x₂' avoid₂'⟩
    have hx₁' : x₁' ∉ avoid₁' := freshVar_notMem avoid₁'
    have hx₂' : x₂' ∉ avoid₂' := freshVar_notMem avoid₂'
    have hsub₁ : σ₁.avoid ⊆ insert x₁' avoid₁' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hsub₂ : σ₂.avoid ⊆ insert x₂' avoid₂' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    have hx₁_av : x₁' ∉ σ₁.avoid :=
      fun h ↦ hx₁' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hx₂_av : x₂' ∉ σ₂.avoid :=
      fun h ↦ hx₂' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hse' : ∀ val, SubstEquiv env n σ₁' σ₂'
        (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) :=
      fun val ↦ hse.extend_binder hx₁_av hx₂_av hsub₁ hsub₂ _ _ val
    have hbagree : ∀ val y, y ∈ body.freeVars →
        Function.update c₁ x₁' val (σ₁'.varMap y) =
          Function.update c₂ x₂' val (σ₂'.varMap y) := by
      intro val y hy
      by_cases hyx : y = x
      · subst hyx; simp [σ₁', σ₂']
      · have hm₁ : σ₁'.varMap y = σ₁.varMap y := Function.update_of_ne hyx _ _
        have hm₂ : σ₂'.varMap y = σ₂.varMap y := Function.update_of_ne hyx _ _
        have hne₁ : σ₁.varMap y ≠ x₁' := fun h ↦ hx₁' (h ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem σ₁.varMap (body.freeVars_subset_allVars hy)))
        have hne₂ : σ₂.varMap y ≠ x₂' := fun h ↦ hx₂' (h ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem σ₂.varMap (body.freeVars_subset_allVars hy)))
        rw [hm₁, hm₂, Function.update_of_ne hne₁, Function.update_of_ne hne₂]
        exact hagree y (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    have hstep : (fun acc val ↦ evalFuel env n (body.subst σ₁')
          (Function.update c₁ x₁' val) acc) =
        (fun acc val ↦ evalFuel env n (body.subst σ₂')
          (Function.update c₂ x₂' val) acc) :=
      funext fun acc ↦ funext fun val ↦
        (substInv_step env hclosed n ih body σ₁' σ₂'
          (Function.update c₁ x₁' val) (Function.update c₂ x₂' val) acc
          (hse' val) (hbagree val)).1
    have hfn : (fun i ↦ evalFoldFuel kind (evalFuel env n (xs.subst σ₁) c₁ (.ok u)) i
          (fun acc val ↦ evalFuel env n (body.subst σ₁')
            (Function.update c₁ x₁' val) acc)) =
        (fun i ↦ evalFoldFuel kind (evalFuel env n (xs.subst σ₂) c₂ (.ok u)) i
          (fun acc val ↦ evalFuel env n (body.subst σ₂')
            (Function.update c₂ x₂' val) acc)) := by
      rw [hxs, hstep]
    exact ⟨by cases n <;> exact congrArg₂ PartialStream.bind hinit hfn,
      fun _ _ _ ↦ by cases n <;> rfl⟩
  | .call name args, σ₁, σ₂, c₁, c₂, .ok u, hse, hagree => by
    cases args with
    | nil =>
      simp only [Filter.subst_call_nil]
      cases h1 : σ₁.filterMap name with
      | some a₁ =>
        cases h2 : σ₂.filterMap name with
        | none => exact absurd ((hse.1 name).mpr h2) (by simp [h1])
        | some a₂ =>
          obtain ⟨_, _, hev, hup⟩ := hse.2 name a₁ a₂ h1 h2
          exact ⟨hev n (le_refl n) c₁ c₂ (.ok u) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
            fun upd₁ upd₂ hupd ↦ hup n (le_refl n) upd₁ upd₂ c₁ c₂ (.ok u) hupd
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩
      | none =>
        have h2 : σ₂.filterMap name = none := (hse.1 name).mp h1
        rw [h2]
        simp only [Option.getD_none]
        cases n with
        | zero => exact ⟨rfl, fun _ _ _ ↦ rfl⟩
        | succ k =>
          have hsub : ∀ d, env name = some d → d.params.length = 0 →
              evalFuel env k (d.body.substParams d.params []) c₁ (.ok u) =
                evalFuel env k (d.body.substParams d.params []) c₂ (.ok u) ∧
              ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
                evalUpdateFuel env k (d.body.substParams d.params []) upd₁ c₁ (.ok u) =
                  evalUpdateFuel env k (d.body.substParams d.params []) upd₂ c₂ (.ok u) := by
            intro d hd _
            have hbody : d.body.freeVars = ∅ := hclosed name d hd
            refine (ih k (Nat.lt_succ_self k)).2 d.body _ _ c₁ c₂ (.ok u) ?_
              (fun y hy ↦ by rw [hbody] at hy; exact absurd hy (Finset.notMem_empty y))
            exact ⟨fun _ ↦ Iff.rfl, fun p _ _ h ↦ by simp [lookupParam_nil_right] at h⟩
          refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
          · simp only [evalFuel_call_succ]
            cases hd : env name with
            | none => rfl
            | some d =>
              dsimp only
              split_ifs with hlen
              · exact (hsub d hd hlen).1
              · rfl
          · simp only [evalUpdateFuel_call_succ]
            cases hd : env name with
            | none => rfl
            | some d =>
              dsimp only
              split_ifs with hlen
              · exact (hsub d hd hlen).2 upd₁ upd₂ hupd
              · rfl
    | cons a as =>
      simp only [Filter.subst_call_cons, Filter.substList_eq_map]
      let args := a :: as
      let args₁ := args.map (Filter.subst σ₁)
      let args₂ := args.map (Filter.subst σ₂)
      cases n with
      | zero =>
        exact ⟨by simp only [evalFuel_call_zero, List.length_map],
          fun _ _ _ ↦ by simp only [evalUpdateFuel_call_zero, List.length_map]⟩
      | succ k =>
        have hsub : ∀ d, env name = some d → d.params.length = args.length →
            evalFuel env k (d.body.substParams d.params args₁) c₁ (.ok u) =
              evalFuel env k (d.body.substParams d.params args₂) c₂ (.ok u) ∧
            ∀ upd₁ upd₂, (∀ x, upd₁ x = upd₂ x) →
              evalUpdateFuel env k (d.body.substParams d.params args₁) upd₁ c₁ (.ok u) =
                evalUpdateFuel env k (d.body.substParams d.params args₂) upd₂ c₂ (.ok u) := by
          intro d hd _
          have hbody : d.body.freeVars = ∅ := hclosed name d hd
          refine (ih k (Nat.lt_succ_self k)).2 d.body _ _ c₁ c₂ (.ok u) ?_
            (fun y hy ↦ by rw [hbody] at hy; exact absurd hy (Finset.notMem_empty y))
          refine ⟨fun p ↦ by simp [args₁, args₂, lookupParam_map], fun p b₁ b₂ h1 h2 ↦ ?_⟩
          dsimp only at h1 h2
          simp only [args₁, lookupParam_map] at h1
          simp only [args₂, lookupParam_map] at h2
          cases hb : lookupParam d.params args p with
          | none => simp [hb] at h1
          | some b =>
            simp only [hb, Option.map_some, Option.some.injEq] at h1 h2
            subst h1; subst h2
            have hb_mem : b ∈ args := lookupParam_mem hb
            have hb₁_mem : b.subst σ₁ ∈ args₁ := List.mem_map_of_mem hb_mem
            have hb₂_mem : b.subst σ₂ ∈ args₂ := List.mem_map_of_mem hb_mem
            have hb₁_fv : (b.subst σ₁).freeVars ⊆ Filter.allVarsList args₁ ∪ d.body.allVars :=
              Finset.Subset.trans (Filter.freeVars_subset_allVarsList_of_mem hb₁_mem)
                Finset.subset_union_left
            have hb₂_fv : (b.subst σ₂).freeVars ⊆ Filter.allVarsList args₂ ∪ d.body.allVars :=
              Finset.Subset.trans (Filter.freeVars_subset_allVarsList_of_mem hb₂_mem)
                Finset.subset_union_left
            have hb_ag : ∀ y ∈ b.freeVars, c₁ (σ₁.varMap y) = c₂ (σ₂.varMap y) :=
              fun y hy ↦ hagree y (Filter.freeVars_subset_freeVarsList_of_mem hb_mem hy)
            refine ⟨hb₁_fv, hb₂_fv, ?_, ?_⟩
            · intro k' hk' c₁' c₂' v' hc₁ hc₂
              have hlt : k' < k + 1 := Nat.lt_of_le_of_lt hk' (Nat.lt_succ_self k)
              have hR := (ih k' hlt).1
              have hS := (ih k' hlt).2
              have hcc₁ := (ctx_congr_of_renameInv hR (b.subst σ₁) c₁' c₁ v'
                (fun y hy ↦ hc₁ y (hb₁_fv hy))).1
              have hcc₂ := (ctx_congr_of_renameInv hR (b.subst σ₂) c₂ c₂' v'
                (fun y hy ↦ (hc₂ y (hb₂_fv hy)).symm)).1
              exact hcc₁.trans
                ((hS b σ₁ σ₂ c₁ c₂ v' (hse.mono (le_of_lt hlt)) hb_ag).1.trans hcc₂)
            · intro k' hk' upd₁ upd₂ c₁' c₂' v' hupd hc₁ hc₂
              have hlt : k' < k + 1 := Nat.lt_of_le_of_lt hk' (Nat.lt_succ_self k)
              have hR := (ih k' hlt).1
              have hS := (ih k' hlt).2
              have hcc₁ := (ctx_congr_of_renameInv hR (b.subst σ₁) c₁' c₁ v'
                (fun y hy ↦ hc₁ y (hb₁_fv hy))).2 upd₁ upd₁ (fun _ ↦ rfl)
              have hcc₂ := (ctx_congr_of_renameInv hR (b.subst σ₂) c₂ c₂' v'
                (fun y hy ↦ (hc₂ y (hb₂_fv hy)).symm)).2 upd₂ upd₂ (fun _ ↦ rfl)
              exact hcc₁.trans
                (((hS b σ₁ σ₂ c₁ c₂ v' (hse.mono (le_of_lt hlt)) hb_ag).2 upd₁ upd₂ hupd).trans
                  hcc₂)
        refine ⟨?_, fun upd₁ upd₂ hupd ↦ ?_⟩
        · simp only [evalFuel_call_succ, List.length_map]
          cases hd : env name with
          | none => rfl
          | some d =>
            dsimp only
            split_ifs with hlen
            · exact (hsub d hd hlen).1
            · rfl
        · simp only [evalUpdateFuel_call_succ, List.length_map]
          cases hd : env name with
          | none => rfl
          | some d =>
            dsimp only
            split_ifs with hlen
            · exact (hsub d hd hlen).2 upd₁ upd₂ hupd
            · rfl

private theorem rename_and_subst_inv (env : DefEnv) (hclosed : ClosedEnv env) (n : ℕ) :
    RenameInv env n ∧ SubstInv env n :=
  Nat.strong_induction_on n fun k ih ↦
    ⟨renameInv_step env hclosed k ih, substInv_step env hclosed k ih⟩

/-! ### Denotational α-Renaming and Context Congruence -/

/-- Variable α-renaming invariance for `evalDenot` under a closed environment. -/
public theorem evalDenot_renameVars {env : DefEnv} (hclosed : ClosedEnv env)
    (φ : Filter) (ρ : VarName → VarName) (avoid : Finset VarName) (c₁ c₂ : Ctx) (v : ValResult)
    (hagree : ∀ y ∈ φ.freeVars, c₁ (ρ y) = c₂ y) :
    evalDenot env (φ.renameVars ρ avoid) c₁ v = evalDenot env φ c₂ v :=
  evalDenot_eq_of_evalFuel_eq fun n ↦
    ((rename_and_subst_inv env hclosed n).1 φ ρ avoid c₁ c₂ v hagree).1

/-- Variable α-renaming invariance for `evalUpdateDenot` under a closed environment. -/
public theorem evalUpdateDenot_renameVars {env : DefEnv} (hclosed : ClosedEnv env)
    (μ : Filter) (ρ : VarName → VarName) (avoid : Finset VarName)
    (upd : ValResult → LazyStream ValResult) (c₁ c₂ : Ctx) (v : ValResult)
    (hagree : ∀ y ∈ μ.freeVars, c₁ (ρ y) = c₂ y) :
    evalUpdateDenot env (μ.renameVars ρ avoid) upd c₁ v = evalUpdateDenot env μ upd c₂ v :=
  evalUpdateDenot_eq_of_evalUpdateFuel_eq fun n ↦
    ((rename_and_subst_inv env hclosed n).1 μ ρ avoid c₁ c₂ v hagree).2
      (fun x ↦ LazyStream.takePrefix n (upd x))
      (fun x ↦ LazyStream.takePrefix n (upd x)) (fun _ ↦ rfl)

/-- Two contexts agreeing on all free variables of `φ` yield the same evaluation stream. -/
public theorem evalDenot_congr_ctx {env : DefEnv} (hclosed : ClosedEnv env)
    (φ : Filter) (c₁ c₂ : Ctx) (v : ValResult)
    (hagree : ∀ y ∈ φ.freeVars, c₁ y = c₂ y) :
    evalDenot env φ c₁ v = evalDenot env φ c₂ v :=
  (evalDenot_renameVars hclosed φ (fun y ↦ y) ∅ c₁ c₁ v (fun _ _ ↦ rfl)).symm.trans
    (evalDenot_renameVars hclosed φ (fun y ↦ y) ∅ c₁ c₂ v hagree)

/-- Two contexts agreeing on all free variables of `μ` yield the same update stream. -/
public theorem evalUpdateDenot_congr_ctx {env : DefEnv} (hclosed : ClosedEnv env)
    (μ : Filter) (upd : ValResult → LazyStream ValResult) (c₁ c₂ : Ctx) (v : ValResult)
    (hagree : ∀ y ∈ μ.freeVars, c₁ y = c₂ y) :
    evalUpdateDenot env μ upd c₁ v = evalUpdateDenot env μ upd c₂ v :=
  (evalUpdateDenot_renameVars hclosed μ (fun y ↦ y) ∅ upd c₁ c₁ v (fun _ _ ↦ rfl)).symm.trans
    (evalUpdateDenot_renameVars hclosed μ (fun y ↦ y) ∅ upd c₁ c₂ v hagree)

/-- Updating a variable not free in `φ` leaves `evalDenot` unchanged. -/
public theorem evalDenot_update_notMem {env : DefEnv} (hclosed : ClosedEnv env)
    (φ : Filter) (c : Ctx) (x : VarName) (val v : ValResult) (hx : x ∉ φ.freeVars) :
    evalDenot env φ (Function.update c x val) v = evalDenot env φ c v :=
  evalDenot_congr_ctx hclosed φ _ c v fun y hy ↦
    Function.update_of_ne (fun (h : y = x) ↦ hx (h ▸ hy)) _ _

/-- Updating a variable not free in `μ` leaves `evalUpdateDenot` unchanged. -/
public theorem evalUpdateDenot_update_notMem {env : DefEnv} (hclosed : ClosedEnv env)
    (μ : Filter) (upd : ValResult → LazyStream ValResult) (c : Ctx) (x : VarName)
    (val v : ValResult) (hx : x ∉ μ.freeVars) :
    evalUpdateDenot env μ upd (Function.update c x val) v = evalUpdateDenot env μ upd c v :=
  evalUpdateDenot_congr_ctx hclosed μ upd _ c v fun y hy ↦
    Function.update_of_ne (fun (h : y = x) ↦ hx (h ▸ hy)) _ _

/-- Single-variable capture-avoiding renaming invariance for `evalDenot`. -/
public theorem evalDenot_renameVar {env : DefEnv} (hclosed : ClosedEnv env)
    (φ : Filter) (x x' : VarName) (c : Ctx) (val v : ValResult)
    (hx' : x' ∉ φ.freeVars ∨ x' = x) :
    evalDenot env (φ.renameVar x x') (Function.update c x' val) v =
      evalDenot env φ (Function.update c x val) v := by
  refine evalDenot_renameVars hclosed φ _ _ _ _ v fun y hy ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    have hne : y ≠ x' := by
      rcases hx' with hnot | rfl
      · exact fun h ↦ hnot (h ▸ hy)
      · exact hyx
    exact Function.update_of_ne hne _ _

/-- Single-variable capture-avoiding renaming invariance for `evalUpdateDenot` (used in
Table 4's `f as $x | g |= σ` equation, `main.tex:777`). -/
public theorem evalUpdateDenot_renameVar {env : DefEnv} (hclosed : ClosedEnv env)
    (μ : Filter) (x x' : VarName) (upd : ValResult → LazyStream ValResult) (c : Ctx)
    (val v : ValResult) (hx' : x' ∉ μ.freeVars ∨ x' = x) :
    evalUpdateDenot env (μ.renameVar x x') upd (Function.update c x' val) v =
      evalUpdateDenot env μ upd (Function.update c x val) v := by
  refine evalUpdateDenot_renameVars hclosed μ _ _ upd _ _ v fun y hy ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    have hne : y ≠ x' := by
      rcases hx' with hnot | rfl
      · exact fun h ↦ hnot (h ▸ hy)
      · exact hyx
    exact Function.update_of_ne hne _ _

/-! ### Pipe Associativity and Syntactic Fold Unrolling (`main.tex:650-658`) -/

/-- Right-unit law of `LazyStream.bind` with `LazyStream.singleton`. -/
public theorem LazyStream.bind_singleton_right {α : Type*} (s : LazyStream α) :
    s.bind LazyStream.singleton = s := by
  have hpart : ∀ ps : PartialStream α,
      (LazyStream.ofPartial ps).bind LazyStream.singleton = LazyStream.ofPartial ps := by
    intro ps
    induction ps with
    | div => simp
    | nil => simp
    | cons a t ih => simp [ih]
  conv_lhs => rw [← LazyStream.ωSup_takePrefix s]
  have hb := LazyStream.ωSup_bind
    (mkChain (fun k ↦ LazyStream.ofPartial (LazyStream.takePrefix k s))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h s)))
    (fun _ ↦ LazyStream.singleton) (fun _ _ _ _ ↦ le_refl _)
  simp only [LazyStream.ωSup_const] at hb
  rw [hb]
  trans ωSup (mkChain (fun n ↦ LazyStream.ofPartial (LazyStream.takePrefix n s))
      (fun _ _ h ↦ LazyStream.ofPartial_mono (LazyStream.takePrefix_mono_nat h s)))
  · exact LazyStream.ωSup_congr fun n ↦ by simp [hpart]
  · exact LazyStream.ωSup_takePrefix s

/-- Composition (`|`) is associative (`main.tex:294-296`). -/
public theorem pipe_assoc (env : DefEnv) (f g h : Filter) :
    FilterEquiv env (.pipe (.pipe f g) h) (.pipe f (.pipe g h)) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_pipe, LazyStream.bind_assoc]
    refine LazyStream.bind_congr_fun fun x ↦ ?_
    cases x with
    | err => simp
    | ok w => simp

mutual
/-- Syntactic encoding of any `Val` as a constant jq filter (`true := 0 = 0`, `false := 0 ≠ 0`,
`int n := n`, `arr vs := [v₀, ..., vₙ]`). -/
@[expose] public def valToFilter : Val → Filter
  | .bool true => .cart .eq (.int 0) (.int 0)
  | .bool false => .cart .ne (.int 0) (.int 0)
  | .int n => .int n
  | .arr vs => .arr (valListToFilter vs)

/-- Comma-separated sequence of constant value filters. -/
@[expose] public def valListToFilter : List Val → Filter
  | [] => .empty
  | v :: vs => .comma (valToFilter v) (valListToFilter vs)
end

mutual
/-- `valToFilter w` evaluates to `⟨w⟩` on every non-error input `u`. -/
public theorem evalDenot_valToFilter (env : DefEnv) (c : Ctx) (u : Val) :
    ∀ w : Val, evalDenot env (valToFilter w) c (.ok u) = LazyStream.singleton (.ok w)
  | .bool true => by
    simp [valToFilter, CartOp.eval]
  | .bool false => by
    simp [valToFilter, CartOp.eval]
  | .int n => by
    simp [valToFilter]
  | .arr vs => by
    simp [valToFilter, evalDenot_valListToFilter env c u vs]

/-- `valListToFilter vs` evaluates to `LazyStream.ofList (vs.map ValResult.ok)`. -/
public theorem evalDenot_valListToFilter (env : DefEnv) (c : Ctx) (u : Val) :
    ∀ vs : List Val,
      evalDenot env (valListToFilter vs) c (.ok u) = LazyStream.ofList (vs.map ValResult.ok)
  | [] => by simp [valListToFilter]
  | v :: vs => by
    simp [valListToFilter, evalDenot_valToFilter env c u v,
      evalDenot_valListToFilter env c u vs]
end

/-- Right-nested syntactic unrolling of `reduce` steps (`main.tex:651-658`). -/
@[expose] public def unrollReduceStep (x : VarName) (body : Filter) : List Val → Filter
  | [] => .id
  | v :: vs => .pipe (.bind (valToFilter v) x body) (unrollReduceStep x body vs)

/-- Syntactic unrolling of `reduce xs as $x (init; body)` when `xs` evaluates to `vs`
(`main.tex:651-658`). -/
@[expose] public def unrollReduce (x : VarName) (init body : Filter) (vs : List Val) : Filter :=
  .pipe init (unrollReduceStep x body vs)

/-- Syntactic unrolling of `foreach` steps (`main.tex:651-658`). -/
@[expose] public def unrollForeachStep (x : VarName) (body : Filter) : List Val → Filter
  | [] => .id
  | [v] => .comma .id (.bind (valToFilter v) x body)
  | v :: w :: vs =>
    .comma .id (.bind (valToFilter v) x (.pipe body (unrollForeachStep x body (w :: vs))))

/-- Syntactic unrolling of `foreach xs as $x (init; body)` when `xs` evaluates to `vs`
(`main.tex:651-658`). -/
@[expose] public def unrollForeach (x : VarName) (init body : Filter) (vs : List Val) : Filter :=
  .pipe init (unrollForeachStep x body vs)

private theorem evalDenot_unrollReduceStep (env : DefEnv) (x : VarName) (body : Filter)
    (c : Ctx) (vs : List Val) (acc : ValResult) :
    evalDenot env (unrollReduceStep x body vs) c acc =
      evalFoldLazy .reduce (LazyStream.ofList (vs.map ValResult.ok)) acc
        (fun a w ↦ evalDenot env body (Function.update c x w) a) := by
  induction vs generalizing acc with
  | nil =>
    cases acc <;> simp [unrollReduceStep]
  | cons v vs ih =>
    cases acc with
    | err => simp [unrollReduceStep]
    | ok u =>
      simp only [unrollReduceStep, evalDenot_pipe, evalDenot_bind,
        evalDenot_valToFilter, LazyStream.bind_singleton, List.map_cons,
        LazyStream.ofList_cons, evalFoldLazy_cons_reduce]
      exact LazyStream.bind_congr_fun fun a ↦ ih a

/-- Equivalence between recursive `reduce` (`main.tex:641-645`) and its syntactic unrolling
(`main.tex:650-658`) whenever `xs` evaluates to a finite stream of values `vs`. -/
public theorem evalDenot_reduce_unroll (env : DefEnv) (xs : Filter) (x : VarName)
    (init body : Filter) (c : Ctx) (u : Val) (vs : List Val)
    (hxs : evalDenot env xs c (.ok u) = LazyStream.ofList (vs.map ValResult.ok)) :
    evalDenot env (.fold .reduce xs x init body) c (.ok u) =
      evalDenot env (unrollReduce x init body vs) c (.ok u) := by
  simp only [evalDenot_fold, hxs, unrollReduce, evalDenot_pipe]
  exact LazyStream.bind_congr_fun fun i ↦ (evalDenot_unrollReduceStep env x body c vs i).symm

private theorem evalDenot_unrollForeachStep (env : DefEnv) (x : VarName) (body : Filter)
    (c : Ctx) (vs : List Val) (acc : ValResult) :
    evalDenot env (unrollForeachStep x body vs) c acc =
      evalFoldLazy .foreach (LazyStream.ofList (vs.map ValResult.ok)) acc
        (fun a w ↦ evalDenot env body (Function.update c x w) a) := by
  induction vs generalizing c acc with
  | nil =>
    cases acc <;> simp [unrollForeachStep]
  | cons v rest ih =>
    cases rest with
    | nil =>
      cases acc with
      | err => simp [unrollForeachStep]
      | ok u =>
        simp only [unrollForeachStep, evalDenot_comma, evalDenot_id, evalDenot_bind,
          evalDenot_valToFilter, LazyStream.bind_singleton, LazyStream.singleton_append,
          List.map_cons, List.map_nil, LazyStream.ofList_cons, LazyStream.ofList_nil,
          evalFoldLazy_cons_foreach]
        have hnil : (fun a ↦ evalFoldLazy .foreach LazyStream.nil a
            (fun acc' w ↦ evalDenot env body (Function.update c x w) acc')) =
            LazyStream.singleton := funext fun a ↦ by cases a <;> simp
        rw [hnil, LazyStream.bind_singleton_right]
    | cons w ws =>
      cases acc with
      | err => simp [unrollForeachStep]
      | ok u =>
        simp only [unrollForeachStep, evalDenot_comma, evalDenot_id, evalDenot_bind,
          evalDenot_valToFilter, evalDenot_pipe, LazyStream.bind_singleton,
          LazyStream.singleton_append, List.map_cons, LazyStream.ofList_cons,
          evalFoldLazy_cons_foreach]
        congr 1
        refine LazyStream.bind_congr_fun fun a ↦ ?_
        rw [ih (Function.update c x (.ok v)) a]
        simp only [List.map_cons, LazyStream.ofList_cons]
        exact evalFoldLazy_congr_step .foreach _ a fun a' u' ↦ by
          rw [Function.update_idem]

/-- Equivalence between recursive `foreach` (`main.tex:641-645`) and its syntactic unrolling
(`main.tex:650-658`) whenever `xs` evaluates to a finite stream of values `vs`. -/
public theorem evalDenot_foreach_unroll (env : DefEnv) (xs : Filter) (x : VarName)
    (init body : Filter) (c : Ctx) (u : Val) (vs : List Val)
    (hxs : evalDenot env xs c (.ok u) = LazyStream.ofList (vs.map ValResult.ok)) :
    evalDenot env (.fold .foreach xs x init body) c (.ok u) =
      evalDenot env (unrollForeach x init body vs) c (.ok u) := by
  simp only [evalDenot_fold, hxs, unrollForeach, evalDenot_pipe]
  exact LazyStream.bind_congr_fun fun i ↦ (evalDenot_unrollForeachStep env x body c vs i).symm

/-! ### Main Lemma: Binding Elimination (`main.tex:666-685`) -/

/-- **Main Lemma** (`main.tex:666-685`): For any of the nine leading-summation single-hole
contexts `φ : HeadFilterCtx`, any filter `f`, and any variable `$x` not free in the surrounding
subfilters (`x ∉ φ.freeVars`), plugging `f` into `φ` is semantically equivalent to
`f as $x | φ($x)`. -/
public theorem bind_elim_headCtx (env : DefEnv) (hclosed : ClosedEnv env)
    (φ : HeadFilterCtx) (f : Filter) (x : VarName) (hx : x ∉ φ.freeVars) :
    FilterEquiv env (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ f)
      (.bind f x (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ (Filter.var x))) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    cases φ with
    | pipe g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_pipe,
        HeadFilterCtx.freeVars_pipe] at hx ⊢
      simp only [evalDenot_pipe, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      exact LazyStream.bind_congr_fun fun val ↦
        (evalDenot_update_notMem hclosed g c x val val hx).symm
    | bind y g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_bind,
        HeadFilterCtx.freeVars_bind] at hx ⊢
      simp only [evalDenot_bind, evalDenot_var, LazyStream.bind_singleton, Function.update_self]
      refine LazyStream.bind_congr_fun fun val ↦
        (evalDenot_congr_ctx hclosed g _ _ (.ok u) fun z hz ↦ ?_).symm
      by_cases hzy : z = y
      · subst hzy; simp
      · have hzx : z ≠ x := fun h ↦ hx (Finset.mem_erase.mpr ⟨h ▸ hzy, h ▸ hz⟩)
        simp [hzy, hzx]
    | cart op g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_cart,
        HeadFilterCtx.freeVars_cart] at hx ⊢
      simp only [evalDenot_cart, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      exact LazyStream.bind_congr_fun fun val ↦ by
        rw [evalDenot_update_notMem hclosed g c x val (.ok u) hx]
    | tryOpt =>
      simp
    | and g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_and,
        HeadFilterCtx.freeVars_and] at hx ⊢
      simp only [evalDenot_and, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      exact LazyStream.bind_congr_fun fun val ↦ by
        rw [evalDenot_update_notMem hclosed g c x val (.ok u) hx]
    | or g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_or,
        HeadFilterCtx.freeVars_or] at hx ⊢
      simp only [evalDenot_or, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      exact LazyStream.bind_congr_fun fun val ↦ by
        rw [evalDenot_update_notMem hclosed g c x val (.ok u) hx]
    | ite g h =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_ite,
        HeadFilterCtx.freeVars_ite, Finset.mem_union, not_or] at hx ⊢
      simp only [evalDenot_ite, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      exact LazyStream.bind_congr_fun fun val ↦ by
        rw [evalDenot_update_notMem hclosed g c x val (.ok u) hx.1,
          evalDenot_update_notMem hclosed h c x val (.ok u) hx.2]
    | index =>
      simp
    | fold kind xs y g =>
      simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_fold,
        HeadFilterCtx.freeVars_fold, Finset.mem_union, not_or] at hx ⊢
      simp only [evalDenot_fold, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton,
        Function.update_self]
      refine LazyStream.bind_congr_fun fun val ↦ ?_
      rw [evalDenot_update_notMem hclosed xs c x val (.ok u) hx.1]
      refine evalFoldLazy_congr_step kind _ val fun acc w ↦
        (evalDenot_congr_ctx hclosed g _ _ acc fun z hz ↦ ?_).symm
      by_cases hzy : z = y
      · subst hzy; simp
      · have hzx : z ≠ x := fun h ↦ hx.2 (Finset.mem_erase.mpr ⟨h ▸ hzy, h ▸ hz⟩)
        simp [hzy, hzx]

/-- Binding elimination for composition: `f | g ≡ f as $x | ($x | g)` (`main.tex:672`). -/
public theorem bind_elim_pipe (env : DefEnv) (hclosed : ClosedEnv env) (f g : Filter)
    (x : VarName) (hx : x ∉ g.freeVars) :
    FilterEquiv env (.pipe f g) (.bind f x (.pipe (.var x) g)) :=
  bind_elim_headCtx env hclosed (.pipe g) f x hx

/-- Binding elimination for variable binding: `f as $y | g ≡ f as $x | ($x as $y | g)`
(`main.tex:672`, holding in particular when `x = y`). -/
public theorem bind_elim_bind (env : DefEnv) (hclosed : ClosedEnv env) (f g : Filter)
    (x y : VarName) (hx : x ∉ g.freeVars.erase y) :
    FilterEquiv env (.bind f y g) (.bind f x (.bind (.var x) y g)) :=
  bind_elim_headCtx env hclosed (.bind y g) f x hx

/-- Binding elimination for Cartesian operators: `f ∘ g ≡ f as $x | ($x ∘ g)` (`main.tex:672`). -/
public theorem bind_elim_cart (env : DefEnv) (hclosed : ClosedEnv env) (op : CartOp)
    (f g : Filter) (x : VarName) (hx : x ∉ g.freeVars) :
    FilterEquiv env (.cart op f g) (.bind f x (.cart op (.var x) g)) :=
  bind_elim_headCtx env hclosed (.cart op g) f x hx

/-- Binding elimination for optional error suppression: `f? ≡ f as $x | $x?` (`main.tex:673`).
Holds unconditionally without environment or freshness hypotheses. -/
public theorem bind_elim_tryOpt (env : DefEnv) (f : Filter) (x : VarName) :
    FilterEquiv env (.tryOpt f) (.bind f x (.tryOpt (.var x))) := by
  intro c v
  cases v <;> simp

/-- Binding elimination for conjunction: `f and g ≡ f as $x | ($x and g)` (`main.tex:673`). -/
public theorem bind_elim_and (env : DefEnv) (hclosed : ClosedEnv env) (f g : Filter)
    (x : VarName) (hx : x ∉ g.freeVars) :
    FilterEquiv env (.and f g) (.bind f x (.and (.var x) g)) :=
  bind_elim_headCtx env hclosed (.and g) f x hx

/-- Binding elimination for disjunction: `f or g ≡ f as $x | ($x or g)` (`main.tex:673`). -/
public theorem bind_elim_or (env : DefEnv) (hclosed : ClosedEnv env) (f g : Filter)
    (x : VarName) (hx : x ∉ g.freeVars) :
    FilterEquiv env (.or f g) (.bind f x (.or (.var x) g)) :=
  bind_elim_headCtx env hclosed (.or g) f x hx

/-- Binding elimination for conditionals:
`if f then g else h ≡ f as $x | if $x then g else h` (`main.tex:674`). -/
public theorem bind_elim_ite (env : DefEnv) (hclosed : ClosedEnv env) (f g h : Filter)
    (x : VarName) (hx : x ∉ g.freeVars ∪ h.freeVars) :
    FilterEquiv env (.ite f g h) (.bind f x (.ite (.var x) g h)) :=
  bind_elim_headCtx env hclosed (.ite g h) f x hx

/-- Binding elimination for indexing (worked proof case in `main.tex:674-684`):
`.[f] ≡ f as $x | .[$x]`. Holds unconditionally without environment or freshness hypotheses. -/
public theorem bind_elim_index (env : DefEnv) (f : Filter) (x : VarName) :
    FilterEquiv env (.index f) (.bind f x (.index (.var x))) := by
  intro c v
  cases v <;> simp

/-- Binding elimination for folds (`reduce`/`foreach`):
`φ xs as $y (f; g) ≡ f as $x | φ xs as $y ($x; g)` (`main.tex:675`, holding also for `x = y`). -/
public theorem bind_elim_fold (env : DefEnv) (hclosed : ClosedEnv env) (kind : FoldKind)
    (xs f g : Filter) (x y : VarName) (hx : x ∉ xs.freeVars ∪ g.freeVars.erase y) :
    FilterEquiv env (.fold kind xs y f g) (.bind f x (.fold kind xs y (.var x) g)) :=
  bind_elim_headCtx env hclosed (.fold kind xs y g) f x hx

/-- Sharpness of the capture-avoidance side-condition `x ∉ φ.freeVars` in `bind_elim_headCtx`:
without freshness, `0 | $x` evaluates to `⟨1⟩` under `c($x) = 1`, whereas `0 as $x | ($x | $x)`
captures `$x` and evaluates to `⟨0⟩`. -/
public theorem bind_elim_capture_counterexample :
    ∃ (φ : HeadFilterCtx) (f : Filter) (x : VarName),
      ¬ FilterEquiv emptyDefEnv (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ f)
          (.bind f x (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ (Filter.var x))) := by
  refine ⟨.pipe (.var "x"), .int 0, "x", fun h ↦ ?_⟩
  have h0 := h (Function.update emptyCtx "x" (.ok (.int 1))) (.ok (.int 0))
  simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_pipe, evalDenot_pipe,
    evalDenot_bind, evalDenot_int, evalDenot_var, LazyStream.bind_singleton,
    Function.update_self] at h0
  have hget := congrArg (fun s ↦ s.get? 0) h0
  rw [← LazyStream.ofList_singleton, ← LazyStream.ofList_singleton] at hget
  simp at hget

/-- Non-vacuity witness for `bind_elim_headCtx` on a multi-element array input with `.[f]`,
verifying both hypotheses (`ClosedEnv` and `x ∉ φ.freeVars`) and concrete multi-value output. -/
public theorem bind_elim_headCtx_witness :
    ClosedEnv emptyDefEnv ∧
    "x" ∉ (HeadFilterCtx.index).freeVars ∧
    evalDenot emptyDefEnv (.index (.comma (.int 0) (.int 1))) emptyCtx
        (.ok (.arr [.int 10, .int 20])) =
      LazyStream.ofList [.ok (.int 10), .ok (.int 20)] := by
  refine ⟨closedEnv_empty, by simp, ?_⟩
  simp [← LazyStream.ofList_singleton]

/-- Sharpness of `ClosedEnv env` in `bind_elim_headCtx`: if a defined filter body contains free
`$`-variables (contrary to `main.tex:480-481`), then `0 | h()` and `0 as $x | ($x | h())` can
diverge even when `"x" ∉ φ.freeVars`. -/
public theorem bind_elim_nonclosed_counterexample :
    ∃ (env : DefEnv) (φ : HeadFilterCtx) (f : Filter) (x : VarName),
      x ∉ φ.freeVars ∧
      ¬ FilterEquiv env (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ f)
          (.bind f x (Cslib.HasHContext.fill (α := Filter) (β := Filter) φ (Filter.var x))) := by
  let env : DefEnv := fun name ↦ if name = "h" then some ⟨[], .var "x"⟩ else none
  let φ : HeadFilterCtx := .pipe (.call "h" [])
  refine ⟨env, φ, .int 0, "x", by change "x" ∉ (∅ : Finset VarName); simp, fun h ↦ ?_⟩
  have h0 := h (Function.update emptyCtx "x" (.ok (.int 1))) (.ok (.int 0))
  have hcall : ∀ c u, evalDenot env (.call "h" []) c (.ok u) = LazyStream.singleton (c "x") := by
    intro c u
    have hc := evalDenot_call env "h" [] ⟨[], .var "x"⟩ (by simp [env]) rfl c u
    have hsub : (Filter.var "x").substParams [] [] = .var "x" := rfl
    rw [hc, hsub, evalDenot_var]
  simp only [HeadFilterCtx.hasHContext_fill, HeadFilterCtx.fill_pipe, evalDenot_pipe,
    evalDenot_bind, evalDenot_int, evalDenot_var, LazyStream.bind_singleton, hcall,
    Function.update_self, φ] at h0
  have hget := congrArg (fun s ↦ s.get? 0) h0
  rw [← LazyStream.ofList_singleton, ← LazyStream.ofList_singleton] at hget
  simp at hget

/-- Error-binding witness for `Ctx := VarName → ValResult` (`main.tex:507-508`, `612`, `614`,
`673`): `(1 / 0)?` and `(1 / 0) as $x | $x?` both suppress the error output `⊥` to `⟨⟩` because `$x`
can bind `.err`. -/
public theorem bind_elim_tryOpt_err_witness :
    let f : Filter := .cart .div (.int 1) (.int 0)
    evalDenot emptyDefEnv (.tryOpt f) emptyCtx (.ok (.int 0)) = LazyStream.nil ∧
    evalDenot emptyDefEnv (.bind f "x" (.tryOpt (.var "x"))) emptyCtx (.ok (.int 0)) =
      LazyStream.nil := by
  refine ⟨?_, ?_⟩ <;> simp

/-- Fold error-strictness witness (`main.tex:516`, `641-645`, `650-658`): when `init` yields `.err`
(`1 / 0`), recursive `foreach (1, 2) as $x (1 / 0; . + $x)` and its syntactic unrolling both
produce a single `⟨⊥⟩` (`LazyStream.singleton .err`). -/
public theorem foreach_err_unroll_witness :
    let xs : Filter := .comma (.int 1) (.int 2)
    let init : Filter := .cart .div (.int 1) (.int 0)
    let body : Filter := .cart .add .id (.var "x")
    evalDenot emptyDefEnv (.fold .foreach xs "x" init body) emptyCtx (.ok (.int 0)) =
        LazyStream.singleton .err ∧
      evalDenot emptyDefEnv (unrollForeach "x" init body [.int 1, .int 2]) emptyCtx
          (.ok (.int 0)) =
        LazyStream.singleton .err := by
  refine ⟨?_, ?_⟩
  · simp [← LazyStream.ofList_singleton]
  · simp [unrollForeach, unrollForeachStep]

end Papers.arxiv_2302_10576
