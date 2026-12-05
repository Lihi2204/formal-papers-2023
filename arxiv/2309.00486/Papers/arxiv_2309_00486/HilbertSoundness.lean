module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ian Shillito, Iris van der Giessen,
Rajeev Goré, Rosalie Iemhoff, "A new calculus for intuitionistic Strong Löb logic:
strong termination and cut-elimination, formalised", arXiv:2309.00486 (v1),
https://arxiv.org/abs/2309.00486v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_00486.AdmissibleRules

/-!
# Derivability of $\mathsf{iSLH}$ Axioms in $\mathsf{G4iSLt}$ and Syntactic Soundness

This module establishes two core deductive bridges between the generalised Hilbert calculus
$\mathsf{iSLH}$ and the terminating sequent calculus $\mathsf{G4iSLt}$ from Shillito, van der
Giessen, Goré, and Iemhoff, *A new calculus for intuitionistic Strong Löb logic: strong
termination and cut-elimination, formalised* (`arXiv:2309.00486v1`), proved under standard Lean
axioms:

1. **Derivability of all $\mathsf{iSLH}$ axioms in $\mathsf{G4iSLt}$**:
   Explicit $\mathsf{G4iSLt}$ proof trees from the empty antecedent context for all eleven axiom
   schemas $A_1$–$A_{11}$ of $\mathsf{iSLH}$, including modal normality
   $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ via $(\mathrm{SLtR})$ and the Strong
   Löb axiom $(\Box\varphi \to \varphi) \to \varphi$ via $(\Box{\to}\mathrm{L})$
   (`ISLFormula.IsAxiom.g4iSLtProof`, `ISLFormula.IsAxiom.g4iSLtPrv`).
2. **Modal context helpers in $\mathsf{iSLH}$**:
   Single-formula cut admissibility (`ISLFormula.ISLHProves.cut`), boxed consequence lift across
   finite assumption lists (`ISLFormula.ISLHProves.box_of_list`), and boxed derivability of every
   formula in an unboxed context (`ISLFormula.ISLHProves.box_unbox_of_mem`).
3. **Direct syntactic soundness of $\mathsf{G4iSLt}$ in $\mathsf{iSLH}$**:
   Structural induction on $\mathsf{G4iSLt}$ proof trees showing that every provable sequent
   $\Gamma \Rightarrow \chi$ satisfies $\{\psi \mid \psi \in \Gamma\} \vdash_{\mathsf{iSLH}} \chi$
   directly in the Hilbert system without appealing to external Kripke completeness
   (`ISLFormula.G4iSLtProof.islhProves`, `ISLFormula.G4iSLtPrv.islhProves`).

## Main declarations

* `ISLFormula.IsAxiom.g4iSLtProof`, `ISLFormula.IsAxiom.g4iSLtPrv`: $\mathsf{G4iSLt}$ proof trees
  and provability from the empty context for every $\mathsf{iSLH}$ axiom instance.
* `ISLFormula.ISLHProves.cut`: cut admissibility for $\mathsf{iSLH}$ derivability.
* `ISLFormula.ISLHProves.box_of_list`: modal distribution of $\Box$ over finite assumption lists
  in $\mathsf{iSLH}$.
* `ISLFormula.ISLHProves.box_unbox_of_mem`: $\mathsf{iSLH}$ derivability of $\Box\delta$ from
  $\{\theta \mid \theta \in \Gamma\}$ for every $\delta \in \mathrm{unbox}(\Gamma)$.
* `ISLFormula.G4iSLtProof.islhProves`, `ISLFormula.G4iSLtPrv.islhProves`: direct syntactic
  soundness of $\mathsf{G4iSLt}$ proofs and provability with respect to $\mathsf{iSLH}$.

## Source correspondence

* Section 2.2, Figure 1 `\label{fig:Hilbert}` (lines 253–318) $\leftrightarrow$
  `ISLFormula.IsAxiom.g4iSLtProof`, `ISLFormula.IsAxiom.g4iSLtPrv`,
  `ISLFormula.ISLHProves.cut`, `ISLFormula.ISLHProves.box_of_list`,
  `ISLFormula.ISLHProves.box_unbox_of_mem`.
* Section 2.4, Figure 2 `\label{fig:iseq-pc}` and Theorem 1 (lines 418–508, 547–565)
  $\leftrightarrow$ `ISLFormula.IsAxiom.g4iSLtPrv`, `ISLFormula.G4iSLtProof.islhProves`,
  `ISLFormula.G4iSLtPrv.islhProves`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Derivability of All $\mathsf{iSLH}$ Axioms in $\mathsf{G4iSLt}$ -/

private noncomputable def g4iSLtProofA1 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp φ (.imp ψ φ)) :=
  .impR (.impR ((G4iSLtProof.idCons φ []).wknCons ψ))

private noncomputable def g4iSLtProofA2 (φ ψ χ : ISLFormula α) :
    G4iSLtProof [] (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) := by
  refine .impR (.impR (.impR ?_))
  refine G4iSLtProof.impL (Γ₀ := [φ]) (Γ₁ := [.imp φ (.imp ψ χ)])
    (G4iSLtProof.idCons φ [.imp φ (.imp ψ χ)]) ?_
  refine G4iSLtProof.impL (Γ₀ := [φ, ψ]) (Γ₁ := [])
    (G4iSLtProof.idCons φ [ψ]) ?_
  exact G4iSLtProof.impL (Γ₀ := [φ, ψ]) (Γ₁ := [])
    (G4iSLtProof.idAt ψ [φ] [])
    (G4iSLtProof.idAt χ [φ, ψ] [])

private noncomputable def g4iSLtProofA3 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp φ (.or φ ψ)) :=
  .impR (.orR1 (G4iSLtProof.idCons φ []))

private noncomputable def g4iSLtProofA4 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp ψ (.or φ ψ)) :=
  .impR (.orR2 (G4iSLtProof.idCons ψ []))

private noncomputable def g4iSLtProofA5 (φ ψ χ : ISLFormula α) :
    G4iSLtProof [] (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))) := by
  refine .impR (.impR (.impR (.orL (Γ₀ := []) ?_ ?_)))
  · exact G4iSLtProof.impL (Γ₀ := [φ, .imp ψ χ]) (Γ₁ := [])
      (G4iSLtProof.idCons φ [.imp ψ χ])
      (G4iSLtProof.idAt χ [φ, .imp ψ χ] [])
  · exact G4iSLtProof.impL (Γ₀ := [ψ]) (Γ₁ := [.imp φ χ])
      (G4iSLtProof.idCons ψ [.imp φ χ])
      (G4iSLtProof.idAt χ [ψ] [.imp φ χ])

private noncomputable def g4iSLtProofA6 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp (.and φ ψ) φ) :=
  .impR (.andL (Γ₀ := []) (G4iSLtProof.idCons φ [ψ]))

private noncomputable def g4iSLtProofA7 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp (.and φ ψ) ψ) :=
  .impR (.andL (Γ₀ := []) ((G4iSLtProof.idCons ψ []).wknCons φ))

private noncomputable def g4iSLtProofA8 (φ ψ χ : ISLFormula α) :
    G4iSLtProof [] (.imp (.imp φ ψ) (.imp (.imp φ χ) (.imp φ (.and ψ χ)))) := by
  refine .impR (.impR (.impR (.andR ?_ ?_)))
  · exact G4iSLtProof.impL (Γ₀ := [φ, .imp φ χ]) (Γ₁ := [])
      (G4iSLtProof.idCons φ [.imp φ χ])
      (G4iSLtProof.idAt ψ [φ, .imp φ χ] [])
  · exact G4iSLtProof.impL (Γ₀ := [φ]) (Γ₁ := [.imp φ ψ])
      (G4iSLtProof.idCons φ [.imp φ ψ])
      (G4iSLtProof.idAt χ [φ] [.imp φ ψ])

private noncomputable def g4iSLtProofA9 (φ : ISLFormula α) :
    G4iSLtProof [] (.imp .bot φ) :=
  .impR (.botL [] [] φ)

private noncomputable def g4iSLtProofA10 (φ ψ : ISLFormula α) :
    G4iSLtProof [] (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) := by
  refine .impR (.impR (.sltR ?_))
  exact G4iSLtProof.impL (Γ₀ := [.box ψ, φ]) (Γ₁ := [])
    (G4iSLtProof.idAt φ [.box ψ] [])
    (G4iSLtProof.idAt ψ [.box ψ, φ] [])

private noncomputable def g4iSLtProofA11 (φ : ISLFormula α) :
    G4iSLtProof [] (.imp (.imp (.box φ) φ) φ) :=
  .impR (.boxImpL (Γ₀ := []) (Γ₁ := [])
    ((G4iSLtProof.idCons φ []).wknCons (.box φ))
    (G4iSLtProof.idCons φ []))

/-- Every axiom instance of the generalised Hilbert calculus $\mathsf{iSLH}$ is provable from the
empty antecedent context in the sequent calculus $\mathsf{G4iSLt}$. -/
theorem IsAxiom.g4iSLtPrv {φ : ISLFormula α} (h : φ.IsAxiom) : G4iSLtPrv [] φ := by
  cases h with
  | a1 φ ψ => exact (g4iSLtProofA1 φ ψ).prv
  | a2 φ ψ χ => exact (g4iSLtProofA2 φ ψ χ).prv
  | a3 φ ψ => exact (g4iSLtProofA3 φ ψ).prv
  | a4 φ ψ => exact (g4iSLtProofA4 φ ψ).prv
  | a5 φ ψ χ => exact (g4iSLtProofA5 φ ψ χ).prv
  | a6 φ ψ => exact (g4iSLtProofA6 φ ψ).prv
  | a7 φ ψ => exact (g4iSLtProofA7 φ ψ).prv
  | a8 φ ψ χ => exact (g4iSLtProofA8 φ ψ χ).prv
  | a9 φ => exact (g4iSLtProofA9 φ).prv
  | a10 φ ψ => exact (g4iSLtProofA10 φ ψ).prv
  | a11 φ => exact (g4iSLtProofA11 φ).prv

/-- Constructive extraction (up to classical choice) of a $\mathsf{G4iSLt}$ proof tree from the
empty context for any $\mathsf{iSLH}$ axiom instance. -/
noncomputable def IsAxiom.g4iSLtProof {φ : ISLFormula α} (h : φ.IsAxiom) :
    G4iSLtProof [] φ :=
  h.g4iSLtPrv.some

/-! ### Modal Context Helpers in $\mathsf{iSLH}$ -/

namespace ISLHProves

/-- Single-formula cut in $\mathsf{iSLH}$: if $\Gamma \vdash_{\mathsf{iSLH}} \varphi$ and
$\Gamma \cup \{\varphi\} \vdash_{\mathsf{iSLH}} \psi$, then
$\Gamma \vdash_{\mathsf{iSLH}} \psi$. -/
theorem cut {Γ : Set (ISLFormula α)} {φ ψ : ISLFormula α}
    (hφ : ISLHProves Γ φ) (hψ : ISLHProves (insert φ Γ) ψ) :
    ISLHProves Γ ψ :=
  .mp hφ (insert_iff.mp hψ)

/-- Modal distribution across a finite list of assumptions in $\mathsf{iSLH}$: if $L$ proves
$\varphi$ in $\mathsf{iSLH}$ and $\Gamma \vdash_{\mathsf{iSLH}} \Box\delta$ for every
$\delta \in L$, then $\Gamma \vdash_{\mathsf{iSLH}} \Box\varphi$. -/
theorem box_of_list {L : List (ISLFormula α)} {Γ : Set (ISLFormula α)} {φ : ISLFormula α}
    (hL : ISLHProves {δ | δ ∈ L} φ) (hΓ : ∀ δ ∈ L, ISLHProves Γ (.box δ)) :
    ISLHProves Γ (.box φ) := by
  induction L generalizing φ with
  | nil =>
    have hemp :
        ({δ : ISLFormula α | δ ∈ ([] : List (ISLFormula α))} : Set (ISLFormula α)) = ∅ := by
      ext x
      simp
    rw [hemp] at hL
    exact .nec hL
  | cons δ L' ih =>
    have hcons :
        ({x : ISLFormula α | x ∈ δ :: L'} : Set (ISLFormula α)) =
          insert δ {x | x ∈ L'} := by
      ext x
      simp
    rw [hcons] at hL
    have himp : ISLHProves {x | x ∈ L'} (.imp δ φ) := insert_iff.mp hL
    have hΓ' : ∀ θ ∈ L', ISLHProves Γ (.box θ) :=
      fun θ hθ ↦ hΓ θ (List.mem_cons_of_mem δ hθ)
    have hboxImp : ISLHProves Γ (.box (.imp δ φ)) := ih himp hΓ'
    have hboxHead : ISLHProves Γ (.box δ) := hΓ δ List.mem_cons_self
    exact .mp hboxHead (.mp hboxImp (.ax (.a10 δ φ)))

/-- Every formula $\delta \in \mathrm{unbox}(\Gamma)$ has $\Box\delta$ derivable from the
assumption set $\{\theta \mid \theta \in \Gamma\}$ in $\mathsf{iSLH}$: boxed elements of $\Gamma$
already appear in $\{\theta \mid \theta \in \Gamma\}$, while non-boxed elements use the
completeness principle $\theta \to \Box\theta$. -/
theorem box_unbox_of_mem {Γ : List (ISLFormula α)} {δ : ISLFormula α}
    (hδ : δ ∈ unboxContext Γ) : ISLHProves {θ | θ ∈ Γ} (.box δ) := by
  rw [unboxContext_def, List.mem_map] at hδ
  rcases hδ with ⟨θ, hθ, rfl⟩
  cases θ with
  | box ψ => exact .el hθ
  | var _ | bot | and _ _ | or _ _ | imp _ _ => exact (ISLHProves.el hθ).box

private theorem of_forall_mem_list {Δ : List (ISLFormula α)} {Γ : Set (ISLFormula α)}
    {χ : ISLFormula α} (hΔ : ISLHProves {θ | θ ∈ Δ} χ)
    (hΓ : ∀ θ ∈ Δ, ISLHProves Γ θ) : ISLHProves Γ χ := by
  induction Δ generalizing χ with
  | nil =>
    exact hΔ.mono (by intro _ h; cases h)
  | cons δ Δ' ih =>
    have hsub : ({θ : ISLFormula α | θ ∈ δ :: Δ'} : Set (ISLFormula α)) ⊆
        insert δ {θ | θ ∈ Δ'} := by
      intro x hx
      simpa using hx
    have himp : ISLHProves {θ | θ ∈ Δ'} (.imp δ χ) :=
      insert_iff.mp (hΔ.mono hsub)
    have hΓ' : ∀ θ ∈ Δ', ISLHProves Γ θ :=
      fun θ hθ ↦ hΓ θ (List.mem_cons_of_mem δ hθ)
    exact .mp (hΓ δ List.mem_cons_self) (ih himp hΓ')

private theorem insert_of_mid {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (ih : ISLHProves {θ | θ ∈ Γ₀ ++ ψ :: Γ₁} χ) :
    ISLHProves (insert ψ {θ | θ ∈ Γ₀ ++ φ :: Γ₁}) χ := by
  refine of_forall_mem_list ih ?_
  intro θ hθ
  rcases List.mem_append.mp hθ with h₀ | h₁
  · exact .el (Set.mem_insert_of_mem ψ (List.mem_append_left _ h₀))
  · rcases List.mem_cons.mp h₁ with hEq | h₁'
    · rw [hEq]
      exact .el (Set.mem_insert ψ _)
    · exact .el (Set.mem_insert_of_mem ψ
        (List.mem_append_right _ (List.mem_cons_of_mem φ h₁')))

private theorem replace_mid₁ {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (ih : ISLHProves {θ | θ ∈ Γ₀ ++ ψ :: Γ₁} χ)
    (hψ : ISLHProves {θ | θ ∈ Γ₀ ++ φ :: Γ₁} ψ) :
    ISLHProves {θ | θ ∈ Γ₀ ++ φ :: Γ₁} χ :=
  hψ.cut (insert_of_mid ih)

private theorem replace_mid₂ {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ₁ ψ₂ χ : ISLFormula α}
    (ih : ISLHProves {θ | θ ∈ Γ₀ ++ ψ₁ :: ψ₂ :: Γ₁} χ)
    (hψ₁ : ISLHProves {θ | θ ∈ Γ₀ ++ φ :: Γ₁} ψ₁)
    (hψ₂ : ISLHProves {θ | θ ∈ Γ₀ ++ φ :: Γ₁} ψ₂) :
    ISLHProves {θ | θ ∈ Γ₀ ++ φ :: Γ₁} χ := by
  refine of_forall_mem_list ih ?_
  intro θ hθ
  rcases List.mem_append.mp hθ with h₀ | h₁
  · exact .el (List.mem_append_left _ h₀)
  · rcases List.mem_cons.mp h₁ with hEq₁ | h₁'
    · rw [hEq₁]
      exact hψ₁
    · rcases List.mem_cons.mp h₁' with hEq₂ | h₁''
      · rw [hEq₂]
        exact hψ₂
      · exact .el (List.mem_append_right _ (List.mem_cons_of_mem φ h₁''))

private theorem mem_mid (Γ₀ Γ₁ : List (ISLFormula α)) (φ : ISLFormula α) :
    φ ∈ ({θ : ISLFormula α | θ ∈ Γ₀ ++ φ :: Γ₁} : Set (ISLFormula α)) :=
  List.mem_append_right Γ₀ List.mem_cons_self

end ISLHProves

/-! ### Direct Syntactic Soundness of $\mathsf{G4iSLt}$ in $\mathsf{iSLH}$ -/

/-- Direct syntactic soundness of $\mathsf{G4iSLt}$ proof trees in $\mathsf{iSLH}$: every
$\mathsf{G4iSLt}$ proof tree of $\Gamma \Rightarrow \chi$ yields a Hilbert derivation
$\{\psi \mid \psi \in \Gamma\} \vdash_{\mathsf{iSLH}} \chi$. -/
theorem G4iSLtProof.islhProves {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : ISLHProves {ψ | ψ ∈ Γ} χ := by
  induction d with
  | botL Γ₀ Γ₁ χ =>
    exact .mp (.el (ISLHProves.mem_mid Γ₀ Γ₁ .bot)) (.ax (.a9 χ))
  | idP Γ₀ Γ₁ p =>
    exact .el (ISLHProves.mem_mid Γ₀ Γ₁ (.var p))
  | @andL Γ₀ Γ₁ φ ψ χ _ ih =>
    have hand : ISLHProves {θ | θ ∈ Γ₀ ++ .and φ ψ :: Γ₁} (.and φ ψ) :=
      .el (ISLHProves.mem_mid Γ₀ Γ₁ (.and φ ψ))
    exact ISLHProves.replace_mid₂ ih
      (.mp hand (.ax (.a6 φ ψ)))
      (.mp hand (.ax (.a7 φ ψ)))
  | andR _ _ ih₁ ih₂ =>
    exact ih₁.and_intro ih₂
  | @orL Γ₀ Γ₁ φ ψ χ _ _ ih₁ ih₂ =>
    let S : Set (ISLFormula α) := {θ | θ ∈ Γ₀ ++ .or φ ψ :: Γ₁}
    have hφχ : ISLHProves S (.imp φ χ) :=
      ISLHProves.insert_iff.mp (ISLHProves.insert_of_mid ih₁)
    have hψχ : ISLHProves S (.imp ψ χ) :=
      ISLHProves.insert_iff.mp (ISLHProves.insert_of_mid ih₂)
    have hor : ISLHProves S (.or φ ψ) := .el (ISLHProves.mem_mid Γ₀ Γ₁ (.or φ ψ))
    exact .mp hor (.mp hψχ (.mp hφχ (.ax (.a5 φ ψ χ))))
  | orR1 _ ih =>
    exact .mp ih (.ax (.a3 _ _))
  | orR2 _ ih =>
    exact .mp ih (.ax (.a4 _ _))
  | @impVarL Γ₀ Γ₁ p φ χ hp _ ih =>
    have hpMem : ISLFormula.var p ∈ ({θ | θ ∈ Γ₀ ++ .imp (.var p) φ :: Γ₁} : Set _) := by
      rcases List.mem_append.mp hp with h₀ | h₁
      · exact List.mem_append_left _ h₀
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₁)
    have himp : ISLHProves {θ | θ ∈ Γ₀ ++ .imp (.var p) φ :: Γ₁} (.imp (.var p) φ) :=
      .el (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.var p) φ))
    exact ISLHProves.replace_mid₁ ih (.mp (.el hpMem) himp)
  | @impR Γ φ ψ _ ih =>
    refine ISLHProves.insert_iff.mp (ih.mono ?_)
    intro θ hθ
    simpa using hθ
  | @boxImpL Γ₀ Γ₁ φ ψ χ _ _ ih₁ ih₂ =>
    let L : List (ISLFormula α) := .imp (.box φ) ψ :: unboxContext (Γ₀ ++ Γ₁)
    let S : Set (ISLFormula α) := {θ | θ ∈ Γ₀ ++ .imp (.box φ) ψ :: Γ₁}
    have hφFromBox : ISLHProves (insert (.box φ) {δ | δ ∈ L}) φ := by
      refine ISLHProves.of_forall_mem_list ih₁ ?_
      intro θ hθ
      rcases List.mem_cons.mp hθ with hEq | hrest
      · rw [hEq]
        exact .el (Set.mem_insert (box φ) _)
      · rcases List.mem_append.mp hrest with h₀ | h₁
        · have hmemL : θ ∈ L :=
            List.mem_cons_of_mem _ (by rw [unboxContext_append]; exact List.mem_append_left _ h₀)
          exact .el (Set.mem_insert_of_mem (box φ) hmemL)
        · rcases List.mem_cons.mp h₁ with hEq | h₁'
          · rw [hEq]
            have hboxφ : ISLHProves (insert (.box φ) {δ | δ ∈ L}) (.box φ) :=
              .el (Set.mem_insert (box φ) _)
            have himpL : ISLHProves (insert (.box φ) {δ | δ ∈ L}) (.imp (.box φ) ψ) :=
              .el (Set.mem_insert_of_mem (box φ) List.mem_cons_self)
            exact .mp hboxφ himpL
          · have hmemL : θ ∈ L :=
              List.mem_cons_of_mem _
                (by rw [unboxContext_append]; exact List.mem_append_right _ h₁')
            exact .el (Set.mem_insert_of_mem (box φ) hmemL)
    have hφL : ISLHProves {δ | δ ∈ L} φ :=
      .mp (ISLHProves.insert_iff.mp hφFromBox) (.ax (.a11 φ))
    have hboxφS : ISLHProves S (.box φ) := by
      refine ISLHProves.box_of_list hφL ?_
      intro δ hδ
      rcases List.mem_cons.mp hδ with hEq | hunbox
      · rw [hEq]
        exact (ISLHProves.el (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.box φ) ψ))).box
      · refine (ISLHProves.box_unbox_of_mem hunbox).mono ?_
        intro ξ hξ
        rcases List.mem_append.mp hξ with h₀ | h₁
        · exact List.mem_append_left _ h₀
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h₁)
    have himpS : ISLHProves S (.imp (.box φ) ψ) :=
      .el (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.box φ) ψ))
    exact ISLHProves.replace_mid₁ ih₂ (.mp hboxφS himpS)
  | @sltR Γ φ _ ih =>
    have hsub :
        ({θ : ISLFormula α | θ ∈ .box φ :: unboxContext Γ} : Set (ISLFormula α)) ⊆
          insert (.box φ) {δ | δ ∈ unboxContext Γ} := by
      intro θ hθ
      simpa using hθ
    have hφUnbox : ISLHProves {δ | δ ∈ unboxContext Γ} φ :=
      .mp (ISLHProves.insert_iff.mp (ih.mono hsub)) (.ax (.a11 φ))
    exact ISLHProves.box_of_list hφUnbox (fun _ hδ ↦ ISLHProves.box_unbox_of_mem hδ)
  | @andImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    let S : Set (ISLFormula α) := {θ | θ ∈ Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁}
    have hcurried : ISLHProves S (.imp φ (.imp ψ χ)) := by
      refine ISLHProves.insert_iff.mp (ISLHProves.insert_iff.mp ?_)
      have hφ : ISLHProves (insert ψ (insert φ S)) φ :=
        .el (Set.mem_insert_of_mem ψ (Set.mem_insert φ S))
      have hψ : ISLHProves (insert ψ (insert φ S)) ψ :=
        .el (Set.mem_insert ψ (insert φ S))
      have himp : ISLHProves (insert ψ (insert φ S)) (.imp (.and φ ψ) χ) :=
        .el (Set.mem_insert_of_mem ψ
          (Set.mem_insert_of_mem φ (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.and φ ψ) χ))))
      exact .mp (hφ.and_intro hψ) himp
    exact ISLHProves.replace_mid₁ ih hcurried
  | @orImpL Γ₀ Γ₁ φ ψ χ δ _ ih =>
    let S : Set (ISLFormula α) := {θ | θ ∈ Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁}
    have hφχ : ISLHProves S (.imp φ χ) := by
      refine ISLHProves.insert_iff.mp ?_
      have hφ : ISLHProves (insert φ S) φ := .el (Set.mem_insert φ S)
      have himp : ISLHProves (insert φ S) (.imp (.or φ ψ) χ) :=
        .el (Set.mem_insert_of_mem φ (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.or φ ψ) χ)))
      exact .mp (.mp hφ (.ax (.a3 φ ψ))) himp
    have hψχ : ISLHProves S (.imp ψ χ) := by
      refine ISLHProves.insert_iff.mp ?_
      have hψ : ISLHProves (insert ψ S) ψ := .el (Set.mem_insert ψ S)
      have himp : ISLHProves (insert ψ S) (.imp (.or φ ψ) χ) :=
        .el (Set.mem_insert_of_mem ψ (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.or φ ψ) χ)))
      exact .mp (.mp hψ (.ax (.a4 φ ψ))) himp
    exact ISLHProves.replace_mid₂ ih hφχ hψχ
  | @impImpL Γ₀ Γ₁ φ ψ χ δ _ _ ih₁ ih₂ =>
    let S : Set (ISLFormula α) := {θ | θ ∈ Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁}
    have hψχ : ISLHProves S (.imp ψ χ) := by
      refine ISLHProves.insert_iff.mp ?_
      have hψ : ISLHProves (insert ψ S) ψ := .el (Set.mem_insert ψ S)
      have himp : ISLHProves (insert ψ S) (.imp (.imp φ ψ) χ) :=
        .el (Set.mem_insert_of_mem ψ (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.imp φ ψ) χ)))
      exact .mp (.mp hψ (.ax (.a1 ψ φ))) himp
    have hφψ : ISLHProves S (.imp φ ψ) := ISLHProves.replace_mid₁ ih₁ hψχ
    have himpS : ISLHProves S (.imp (.imp φ ψ) χ) :=
      .el (ISLHProves.mem_mid Γ₀ Γ₁ (.imp (.imp φ ψ) χ))
    exact ISLHProves.replace_mid₁ ih₂ (.mp hφψ himpS)

/-- Direct syntactic soundness of $\mathsf{G4iSLt}$ provability in $\mathsf{iSLH}$: if
$\Gamma \Rightarrow \chi$ is provable in $\mathsf{G4iSLt}$, then
$\{\psi \mid \psi \in \Gamma\} \vdash_{\mathsf{iSLH}} \chi$. -/
theorem G4iSLtPrv.islhProves {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (h : G4iSLtPrv Γ χ) : ISLHProves {ψ | ψ ∈ Γ} χ :=
  let ⟨d⟩ := h
  d.islhProves

end ISLFormula

end Papers.arxiv_2309_00486

end
