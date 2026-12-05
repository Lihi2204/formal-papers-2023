module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis,
   "Compositional Inductive Invariant Based Verification of Neural Network Controlled Systems",
   arXiv:2312.10842, https://arxiv.org/abs/2312.10842. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10842.Defs

/-!
# Compositional Inductiveness Verification and Falsification Theorems

This module formalizes Theorems 1–4 and the intermediate logical equivalences from Sections
3.1–3.3 (`sec:our_approach`, `subsec:automatic_bridge_predicate_inference`, `sec:falsifying`) of
Zhou and Tripakis (`arXiv:2312.10842`).

## Main results

- `sufficiency_of_bridge_predicate`: Theorem 1 (Soundness,
  `thm:sufficiency_of_bridge_predicate`, `main.tex:265-268`).
- `existence_of_bridge_predicate`: Theorem 2 (Completeness,
  `thm:existence_of_bridge_predicate`, `main.tex:272-275`).
- `nncCheck_disjBridge_iff_forall_clause` and `nnc_check_valid_by_construction`: Equation
  `condconstruction` and Theorem 3 (`thm:nnc_check_valid_by_construction`, `main.tex:364, 374-377`).
- `envCheck_disjBridge_iff` and `monolithicInductive_of_decomposition`: Equation
  `eq:env_check_clauses` and full decomposed compositional verification (`main.tex:383-401`).
- `falsifying_combined`, `falsifying_predicate_rel`, and `falsifying_predicate`: Equation
  `condfalsify` and Theorem 4 (Falsifying Inductiveness, `thm:falsifying_predicate`,
  `main.tex:425, 429-432`).
- `falsifying_predicate_deadlock_necessary` and `failed_bridge_not_sufficient_to_falsify`:
  sharpness of the Section 2 deadlock-freedom assumption and the remark at `main.tex:410`.
-/

public section

namespace Papers.arxiv_2312_10842

variable {State Action : Type*}

/-! ### Section 3.1: Soundness and Completeness of Bridge Predicates -/

/-- **Theorem 1 (Soundness)** (`thm:sufficiency_of_bridge_predicate`, `main.tex:265-268`):
if Conditions (`eq:nnc_check`) and (`eq:env_check`) hold for some bridge predicate `bridge`,
then the monolithic inductiveness Condition (`eq:monolithic_method_inductiveness`) holds. -/
theorem sufficiency_of_bridge_predicate
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv : State → Prop} {bridge : State → Action → Prop}
    (hnnc : NncCheck nextNNC indInv bridge)
    (henv : EnvCheck nextEnv indInv bridge) :
    MonolithicInductive nextNNC nextEnv indInv := by
  rw [monolithicInductive_iff]
  intro s a s' hind hnnc_sa henv_sas'
  exact (envCheck_iff ..).mp henv s a s' ((nncCheck_iff ..).mp hnnc s a hind hnnc_sa) henv_sas'

/-- Specialization of Theorem 1 to an `NNCS`: Conditions (`eq:nnc_check`) and (`eq:env_check`)
establish STS inductiveness of `indInv` for `M.toSTS`. -/
theorem nncs_inductive_of_bridge (M : NNCS State Action)
    {indInv : State → Prop} {bridge : State → Action → Prop}
    (hnnc : NncCheck M.nextNNC indInv bridge)
    (henv : EnvCheck M.nextEnv indInv bridge) :
    M.toSTS.IsInductive indInv :=
  (monolithicInductive_iff_isInductive M indInv).mp
    (sufficiency_of_bridge_predicate hnnc henv)

/-- End-to-end NNCS safety verification via Theorem 1 and the inductive invariant method
(Sections 2 and 3.1): `Init → IndInv`, `IndInv → Safe`, and a valid bridge predicate imply
`Safe` is an invariant of `M.toSTS`. -/
theorem nncs_safe_of_bridge (M : NNCS State Action)
    {indInv safe : State → Prop} {bridge : State → Action → Prop}
    (hinit : ∀ s, M.init s → indInv s)
    (hnnc : NncCheck M.nextNNC indInv bridge)
    (henv : EnvCheck M.nextEnv indInv bridge)
    (hsafe : ∀ s, indInv s → safe s) :
    M.toSTS.IsInvariant safe := by
  have hinit' : ∀ s, M.toSTS.init s → indInv s := by
    simpa [M.toSTS_init] using hinit
  exact STS.IsInductiveInvariant.isInvariant_safe
    ⟨hinit', nncs_inductive_of_bridge M hnnc henv, hsafe⟩

/-- **Theorem 2 (Completeness)** (`thm:existence_of_bridge_predicate`, `main.tex:272-275`):
if the monolithic inductiveness Condition (`eq:monolithic_method_inductiveness`) holds, then
there exists a generalized bridge predicate `bridge` satisfying Conditions (`eq:nnc_check`) and
(`eq:env_check`), witnessed by `IndInv ∧ Next_NNC` (`main.tex:271`). -/
theorem existence_of_bridge_predicate
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv : State → Prop}
    (hmono : MonolithicInductive nextNNC nextEnv indInv) :
    ∃ bridge : State → Action → Prop,
      NncCheck nextNNC indInv bridge ∧ EnvCheck nextEnv indInv bridge := by
  refine ⟨fun s a ↦ indInv s ∧ nextNNC s a, ?_, ?_⟩
  · rw [nncCheck_iff]
    intro s a hind hnnc_sa
    exact ⟨hind, hnnc_sa⟩
  · rw [envCheck_iff]
    rintro s a s' ⟨hind, hnnc_sa⟩ henv_sas'
    exact (monolithicInductive_iff ..).mp hmono s a s' hind hnnc_sa henv_sas'

/-- Specialization of Theorem 2 to an `NNCS`: inductiveness of `indInv` guarantees existence of
a valid generalized bridge predicate. -/
theorem nncs_existence_of_bridge_predicate (M : NNCS State Action) {indInv : State → Prop}
    (hind : M.toSTS.IsInductive indInv) :
    ∃ bridge : State → Action → Prop,
      NncCheck M.nextNNC indInv bridge ∧ EnvCheck M.nextEnv indInv bridge :=
  existence_of_bridge_predicate ((monolithicInductive_iff_isInductive M indInv).mpr hind)

/-- Combined soundness and completeness of generalized bridge predicates (Theorems 1 and 2). -/
theorem monolithicInductive_iff_exists_bridge
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv : State → Prop} :
    MonolithicInductive nextNNC nextEnv indInv ↔
      ∃ bridge : State → Action → Prop,
        NncCheck nextNNC indInv bridge ∧ EnvCheck nextEnv indInv bridge :=
  ⟨existence_of_bridge_predicate, fun ⟨_, hnnc, henv⟩ ↦
    sufficiency_of_bridge_predicate hnnc henv⟩

/-! ### Section 3.2: Automatic Inference of Generalized Bridge Predicates -/

/-- Logical equivalence between Condition (`eq:nnc_check`) for a decomposed bridge predicate
`disjBridge p ψ` and the conjunction of per-piece implications (`condconstruction`,
`main.tex:352-365`). -/
theorem nncCheck_disjBridge_iff_forall_clause {n : ℕ}
    {nextNNC : State → Action → Prop} {indInv : State → Prop}
    {p : Fin n → State → Prop} {ψ : Fin n → Action → Prop}
    (hdecomp : IsDecomposition indInv p) :
    NncCheck nextNNC indInv (disjBridge p ψ) ↔
      ∀ i : Fin n, ∀ s a, p i s → nextNNC s a → ∃ j : Fin n, p j s ∧ ψ j a := by
  rw [nncCheck_iff]
  constructor
  · intro h i s a hpi hnnc
    have hind : indInv s := ((isDecomposition_iff ..).mp hdecomp s).mp ⟨i, hpi⟩
    exact (disjBridge_iff ..).mp (h s a hind hnnc)
  · intro h s a hind hnnc
    obtain ⟨i, hpi⟩ := ((isDecomposition_iff ..).mp hdecomp s).mpr hind
    exact (disjBridge_iff ..).mpr (h i s a hpi hnnc)

/-- **Theorem 3 (Condition (`eq:nnc_check`) holds by construction)**
(`thm:nnc_check_valid_by_construction`, `main.tex:374-377`): for any decomposed bridge predicate
`(p₁ ∧ ψ₁) ∨ ⋯ ∨ (pₙ ∧ ψₙ)` satisfying Conditions (`eq:ind_inv_split_condition`) and
(`eq:nnc_post_condition_in_bridge`), Condition (`eq:nnc_check`) holds automatically. -/
theorem nnc_check_valid_by_construction {n : ℕ}
    {nextNNC : State → Action → Prop} {indInv : State → Prop}
    {p : Fin n → State → Prop} {ψ : Fin n → Action → Prop}
    (hdecomp : IsDecomposition indInv p)
    (hpost : ∀ i : Fin n, ψ i ∈ allPosts nextNNC (p i)) :
    NncCheck nextNNC indInv (disjBridge p ψ) := by
  rw [nncCheck_disjBridge_iff_forall_clause hdecomp]
  intro i s a hpi hnnc
  exact ⟨i, hpi, (mem_allPosts_iff ..).mp (hpost i) s a hnnc hpi⟩

/-- Clause-wise decomposition of Condition (`eq:env_check`) for a decomposed bridge predicate
(Equation `eq:env_check_clauses`, `main.tex:379-396`):
`((⋁ᵢ (pᵢ ∧ ψᵢ)) ∧ Next_ENV → IndInv') ↔ ∀ i, (pᵢ ∧ ψᵢ ∧ Next_ENV → IndInv')`. -/
theorem envCheck_disjBridge_iff {n : ℕ}
    {nextEnv : State → Action → State → Prop} {indInv : State → Prop}
    {p : Fin n → State → Prop} {ψ : Fin n → Action → Prop} :
    EnvCheck nextEnv indInv (disjBridge p ψ) ↔
      ∀ i : Fin n, ∀ s a s', p i s → ψ i a → nextEnv s a s' → indInv s' := by
  rw [envCheck_iff]
  constructor
  · intro h i s a s' hpi hψi henv
    exact h s a s' ((disjBridge_iff ..).mpr ⟨i, hpi, hψi⟩) henv
  · intro h s a s' hbridge henv
    obtain ⟨i, hpi, hψi⟩ := (disjBridge_iff ..).mp hbridge
    exact h i s a s' hpi hψi henv

/-- Combined compositional inductiveness certificate via decomposition (Theorems 1 and 3 with
Equation `eq:env_check_clauses`, `main.tex:374-396`). -/
theorem monolithicInductive_of_decomposition {n : ℕ}
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv : State → Prop} {p : Fin n → State → Prop} {ψ : Fin n → Action → Prop}
    (hdecomp : IsDecomposition indInv p)
    (hpost : ∀ i : Fin n, ψ i ∈ allPosts nextNNC (p i))
    (henv : ∀ i : Fin n, ∀ s a s', p i s → ψ i a → nextEnv s a s' → indInv s') :
    MonolithicInductive nextNNC nextEnv indInv :=
  sufficiency_of_bridge_predicate
    (nnc_check_valid_by_construction hdecomp hpost)
    (envCheck_disjBridge_iff.mpr henv)

/-- Single-piece (`n = 1`, `p₁ = IndInv`) base case of the compositional check (`main.tex:398-401`):
if `ψ ∈ AllPosts(Next_NNC, IndInv)` and `(IndInv ∧ ψ ∧ Next_ENV) → IndInv'`, then
`IndInv ∧ ψ` is a valid bridge predicate and inductiveness holds. -/
theorem monolithicInductive_of_single_post
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv : State → Prop} {ψ : Action → Prop}
    (hpost : ψ ∈ allPosts nextNNC indInv)
    (henv : ∀ s a s', indInv s → ψ a → nextEnv s a s' → indInv s') :
    MonolithicInductive nextNNC nextEnv indInv := by
  have hdecomp : IsDecomposition indInv (fun (_ : Fin 1) ↦ indInv) := by
    rw [isDecomposition_iff]
    intro s
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩
  exact monolithicInductive_of_decomposition hdecomp (fun _ ↦ hpost) (fun _ ↦ henv)

/-! ### Section 3.3: Heuristic for Falsifying Inductiveness -/

/-- Conjunction of Conditions (`eq:falsifying_nnc_check`) and (`eq:falsifying_env_check`) implies
`(FState ∧ Next_NNC ∧ Next_ENV) → ¬IndInv'` (Equation `condfalsify`, `main.tex:422-426`). -/
theorem falsifying_combined
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv fState : State → Prop} {fPred : Action → Prop}
    (hnnc : FalsifyingNncCheck nextNNC fState fPred)
    (henv : FalsifyingEnvCheck nextEnv indInv fState fPred) :
    ∀ s a s', fState s → nextNNC s a → nextEnv s a s' → ¬indInv s' := by
  intro s a s' hf hnnc_sa henv_sas'
  exact (falsifyingEnvCheck_iff ..).mp henv s a s' hf
    ((falsifyingNncCheck_iff ..).mp hnnc s a hf hnnc_sa) henv_sas'

/-- General relational version of Theorem 4 (`thm:falsifying_predicate`): if `fState` is
satisfiable, every state in `fState` has at least one closed-loop transition, and Conditions
(`eq:fal_state`), (`eq:falsifying_nnc_check`), and (`eq:falsifying_env_check`) hold, then
Condition (`eq:monolithic_method_inductiveness`) fails. -/
theorem falsifying_predicate_rel
    {nextNNC : State → Action → Prop} {nextEnv : State → Action → State → Prop}
    {indInv fState : State → Prop} {fPred : Action → Prop}
    (hsat : ∃ s, fState s)
    (htotal : ∀ s, fState s → ∃ a s', nextNNC s a ∧ nextEnv s a s')
    (himp : ∀ s, fState s → indInv s)
    (hnnc : FalsifyingNncCheck nextNNC fState fPred)
    (henv : FalsifyingEnvCheck nextEnv indInv fState fPred) :
    ¬MonolithicInductive nextNNC nextEnv indInv := by
  intro hmono
  obtain ⟨s, hs⟩ := hsat
  obtain ⟨a, s', hnnc_sa, henv_sas'⟩ := htotal s hs
  have hind' : indInv s' :=
    (monolithicInductive_iff ..).mp hmono s a s' (himp s hs) hnnc_sa henv_sas'
  exact falsifying_combined hnnc henv s a s' hs hnnc_sa henv_sas' hind'

/-- **Theorem 4 (Falsifying Inductiveness)** (`thm:falsifying_predicate`, `main.tex:429-432`):
for any NNCS `M` (which satisfies the standing Section 2 assumptions `a = f_NN(s)` and
deadlock-freedom of `Next_ENV`, `main.tex:221, 224`), if `fState` is satisfiable and Conditions
(`eq:fal_state`), (`eq:falsifying_nnc_check`), and (`eq:falsifying_env_check`) hold, then the
monolithic inductiveness Condition (`eq:monolithic_method_inductiveness`) does not hold. -/
theorem falsifying_predicate (M : NNCS State Action)
    {indInv fState : State → Prop} {fPred : Action → Prop}
    (hsat : ∃ s, fState s)
    (himp : ∀ s, fState s → indInv s)
    (hnnc : FalsifyingNncCheck M.nextNNC fState fPred)
    (henv : FalsifyingEnvCheck M.nextEnv indInv fState fPred) :
    ¬MonolithicInductive M.nextNNC M.nextEnv indInv := by
  refine falsifying_predicate_rel hsat ?_ himp hnnc henv
  intro s _
  obtain ⟨s', hs'⟩ := M.deadlock_free s (M.fNN s)
  exact ⟨M.fNN s, s', M.nextNNC_fNN s, hs'⟩

/-- Corollary of Theorem 4 in STS form: `indInv` is not inductive for `M.toSTS`. -/
theorem not_isInductive_of_falsifying (M : NNCS State Action)
    {indInv fState : State → Prop} {fPred : Action → Prop}
    (hsat : ∃ s, fState s)
    (himp : ∀ s, fState s → indInv s)
    (hnnc : FalsifyingNncCheck M.nextNNC fState fPred)
    (henv : FalsifyingEnvCheck M.nextEnv indInv fState fPred) :
    ¬M.toSTS.IsInductive indInv := by
  rw [← monolithicInductive_iff_isInductive]
  exact falsifying_predicate M hsat himp hnnc henv

/-- Sharpness of the Section 2 deadlock-freedom assumption (`main.tex:224`) in Theorem 4:
if `nextEnv` is allowed to deadlock (empty transition relation), then a satisfiable `fState` can
satisfy Conditions (`eq:fal_state`), (`eq:falsifying_nnc_check`), and (`eq:falsifying_env_check`)
while monolithic inductiveness holds vacuously. -/
theorem falsifying_predicate_deadlock_necessary :
    ∃ (nextNNC : ℤ → ℤ → Prop) (nextEnv : ℤ → ℤ → ℤ → Prop)
      (indInv fState : ℤ → Prop) (fPred : ℤ → Prop),
      (∃ s, fState s) ∧
      (∀ s, fState s → indInv s) ∧
      FalsifyingNncCheck nextNNC fState fPred ∧
      FalsifyingEnvCheck nextEnv indInv fState fPred ∧
      MonolithicInductive nextNNC nextEnv indInv := by
  refine ⟨fun s a ↦ a = s, fun _ _ _ ↦ False, fun _ ↦ True, fun s ↦ s = 0, fun _ ↦ True,
    ⟨0, rfl⟩, fun _ _ ↦ trivial, ?_, ?_, ?_⟩
  · rw [falsifyingNncCheck_iff]
    intro _ _ _ _
    trivial
  · rw [falsifyingEnvCheck_iff]
    intro _ _ _ _ _ hfalse
    exact False.elim hfalse
  · rw [monolithicInductive_iff]
    intro _ _ _ _ _ hfalse
    exact False.elim hfalse

/-- Remark (`main.tex:410`): falsifying Condition (`eq:nnc_check`) or Condition (`eq:env_check`)
for a particular bridge predicate does not disprove inductiveness of `IndInv`. -/
theorem failed_bridge_not_sufficient_to_falsify :
    ∃ (M : NNCS ℤ ℤ) (indInv : ℤ → Prop) (bridge₁ bridge₂ : ℤ → ℤ → Prop),
      M.toSTS.IsInductive indInv ∧
      ¬NncCheck M.nextNNC indInv bridge₁ ∧
      ¬EnvCheck M.nextEnv indInv bridge₂ := by
  let M : NNCS ℤ ℤ :=
    { init := fun s ↦ s = 0
      fNN := fun _ ↦ 0
      nextEnv := fun _ a s' ↦ s' = a
      deadlock_free := fun _ a ↦ ⟨a, rfl⟩ }
  refine ⟨M, fun s ↦ s = 0, fun _ _ ↦ False, fun _ _ ↦ True, ?_, ?_, ?_⟩
  · rw [← monolithicInductive_iff_isInductive, monolithicInductive_iff]
    intro s a s' _ hnnc henv
    rw [M.nextNNC_iff] at hnnc
    exact henv.trans hnnc
  · rw [nncCheck_iff]
    intro h
    exact h 0 0 rfl (M.nextNNC_fNN 0)
  · rw [envCheck_iff]
    intro h
    have h1 : (1 : ℤ) = 0 := h 0 1 1 trivial rfl
    exact one_ne_zero h1

end Papers.arxiv_2312_10842
