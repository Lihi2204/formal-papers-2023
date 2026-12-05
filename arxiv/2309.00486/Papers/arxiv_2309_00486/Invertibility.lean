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

public import Papers.arxiv_2309_00486.SequentCalculus

/-!
# Left-Unboxing and Height-Preserving Invertibility in $\mathsf{G4iSLt}$

This module formalizes the height-preserving left-unboxing rule $(\boxtimes)$, the explicit
$\Phi, \Box\Gamma$ modal rule constructors, the right-premise invertibility rules
$(\Box{\to}\mathrm{LIR})$ and $({\to}{\to}\mathrm{LIR})$, and the height-preserving invertibility
lemma for $\mathsf{G4iSLt}$ from Section 3 of Shillito, van der Giessen, Goré, and Iemhoff,
*A new calculus for intuitionistic Strong Löb logic: strong termination and cut-elimination,
formalised* (`arXiv:2309.00486v1`), proved under standard Lean axioms:

1. **Height-preserving left-unboxing $(\boxtimes)$ and modal rule presentations**:
   Single-formula, prefix, suffix, boxed-context, and full-context left-unboxing on
   $\mathsf{G4iSLt}$ proof trees (`ISLFormula.G4iSLtProof.unboxLSingleWithHeight`,
   `ISLFormula.G4iSLtProof.unboxLPrefixWithHeight`,
   `ISLFormula.G4iSLtProof.unboxLSuffixWithHeight`,
   `ISLFormula.G4iSLtProof.unboxLBoxContextWithHeight`,
   `ISLFormula.G4iSLtProof.unboxLContextWithHeight`) and explicit $\Phi, \Box\Gamma$ constructors
   for $(\mathrm{SLtR})$ and $(\Box{\to}\mathrm{L})$ (`ISLFormula.G4iSLtProof.sltRBoxContext`,
   `ISLFormula.G4iSLtProof.boxImpLBoxContext`).
2. **Height-preserving right-premise invertibility $(\Box{\to}\mathrm{LIR})$ and
   $({\to}{\to}\mathrm{LIR})$**:
   `ISLFormula.G4iSLtProof.boxImpLInvRightWithHeight` and
   `ISLFormula.G4iSLtProof.impImpLInvRightWithHeight`.
3. **Height-preserving invertibility of propositional and implication-left rules**:
   Height-preserving invertibility of $(\land\mathrm{L})$, $(\lor\mathrm{L})$,
   $(p{\to}\mathrm{L})$, $(\land{\to}\mathrm{L})$, $(\lor{\to}\mathrm{L})$, $(\land\mathrm{R})$,
   and $({\to}\mathrm{R})$.

## Main declarations

* `ISLFormula.G4iSLtProof.unboxLSingleWithHeight`,
  `ISLFormula.G4iSLtProof.unboxLPrefixWithHeight`,
  `ISLFormula.G4iSLtProof.unboxLSuffixWithHeight`,
  `ISLFormula.G4iSLtProof.unboxLBoxContextWithHeight`,
  `ISLFormula.G4iSLtProof.unboxLContextWithHeight`: height-preserving left-unboxing $(\boxtimes)$.
* `ISLFormula.G4iSLtProof.sltRBoxContext`, `ISLFormula.G4iSLtProof.boxImpLBoxContext`:
  explicit $\Phi, \Box\Gamma$ modal rule constructors.
* `ISLFormula.G4iSLtProof.boxImpLInvRightWithHeight`,
  `ISLFormula.G4iSLtProof.impImpLInvRightWithHeight`: height-preserving right-premise
  invertibility $(\Box{\to}\mathrm{LIR})$ and $({\to}{\to}\mathrm{LIR})$.
* `ISLFormula.G4iSLtProof.andLInvWithHeight`, `ISLFormula.G4iSLtProof.orLInvLeftWithHeight`,
  `ISLFormula.G4iSLtProof.orLInvRightWithHeight`, `ISLFormula.G4iSLtProof.impVarLInvWithHeight`,
  `ISLFormula.G4iSLtProof.andImpLInvWithHeight`, `ISLFormula.G4iSLtProof.orImpLInvWithHeight`,
  `ISLFormula.G4iSLtProof.andRInvLeftWithHeight`,
  `ISLFormula.G4iSLtProof.andRInvRightWithHeight`, `ISLFormula.G4iSLtProof.impRInvWithHeight`:
  height-preserving invertibility of rules in $\mathsf{G4iSLt}$.

## Source correspondence

* Section 2.4, Figure 2 `\label{fig:iseq-pc}` modal rules (lines 473–482) $\leftrightarrow$
  `ISLFormula.G4iSLtProof.sltRBoxContext`, `ISLFormula.G4iSLtProof.boxImpLBoxContext`.
* Section 3, Lemma 2 `\label{lem:inv_rules}` (lines 578–580) $\leftrightarrow$
  `ISLFormula.G4iSLtProof.andRInvLeftWithHeight`,
  `ISLFormula.G4iSLtProof.andRInvRightWithHeight`, `ISLFormula.G4iSLtProof.andLInvWithHeight`,
  `ISLFormula.G4iSLtProof.orLInvLeftWithHeight`, `ISLFormula.G4iSLtProof.orLInvRightWithHeight`,
  `ISLFormula.G4iSLtProof.impRInvWithHeight`, `ISLFormula.G4iSLtProof.impVarLInvWithHeight`,
  `ISLFormula.G4iSLtProof.andImpLInvWithHeight`, `ISLFormula.G4iSLtProof.orImpLInvWithHeight`.
* Section 3, Figure 3 `\label{fig:adm}`, top block $(\boxtimes)$, $(\Box{\to}\mathrm{LIR})$,
  $({\to}{\to}\mathrm{LIR})$ (lines 603–621) $\leftrightarrow$
  `ISLFormula.G4iSLtProof.unboxLBoxContextWithHeight`,
  `ISLFormula.G4iSLtProof.boxImpLInvRightWithHeight`,
  `ISLFormula.G4iSLtProof.impImpLInvRightWithHeight`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Height-Preserving Left-Unboxing $(\boxtimes)$ and Modal Rules -/

private theorem nat_max_le_max {a b c d : ℕ} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    max a b ≤ max c d := by omega

private theorem exists_split_of_perm_cons_ne {β : Type u} {a b : β} {Γ Δ₀ Δ₁ : List β}
    (h : (a :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hne : a ≠ b) :
    ∃ Γ' : List β, Γ.Perm (b :: Γ') ∧ (Δ₀ ++ Δ₁).Perm (a :: Γ') := by
  have ha : a ∈ Δ₀ ++ b :: Δ₁ := h.subset List.mem_cons_self
  have ha' : a ∈ Δ₀ ++ Δ₁ := by
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    rcases ha with h₀ | rfl | h₁
    · exact Or.inl h₀
    · exact False.elim (hne rfl)
    · exact Or.inr h₁
  rcases List.append_of_mem ha' with ⟨E₀, E₁, hE⟩
  refine ⟨E₀ ++ E₁, ?_, hE ▸ List.perm_middle⟩
  have h1 : (a :: Γ).Perm (b :: (Δ₀ ++ Δ₁)) := h.trans List.perm_middle
  have h2 : (b :: (Δ₀ ++ Δ₁)).Perm (b :: (a :: (E₀ ++ E₁))) :=
    hE ▸ List.perm_middle.cons b
  exact (h1.trans (h2.trans (List.Perm.swap a b (E₀ ++ E₁)))).cons_inv

private noncomputable def splitOfPermConsNe {β : Type u} {a b : β} {Γ Δ₀ Δ₁ : List β}
    (h : (a :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hne : a ≠ b) :
    Σ' Γ' : List β, Γ.Perm (b :: Γ') ∧ (Δ₀ ++ Δ₁).Perm (a :: Γ') :=
  let hsplit := exists_split_of_perm_cons_ne h hne
  ⟨hsplit.choose, hsplit.choose_spec⟩

private theorem perm_step₁ {β : Type u} {a c : β} {Δ₀ Δ₁ Γ' : List β}
    (h : (Δ₀ ++ Δ₁).Perm (a :: Γ')) : (a :: c :: Γ').Perm (Δ₀ ++ c :: Δ₁) :=
  (List.Perm.swap c a Γ').trans ((h.symm.cons c).trans List.perm_middle.symm)

private theorem perm_step₂ {β : Type u} {a c₁ c₂ : β} {Δ₀ Δ₁ Γ' : List β}
    (h : (Δ₀ ++ Δ₁).Perm (a :: Γ')) : (a :: c₁ :: c₂ :: Γ').Perm (Δ₀ ++ c₁ :: c₂ :: Δ₁) :=
  perm_step₁ (perm_step₁ h).symm

private theorem perm_step_unbox {a φ₀ ψ₀ : ISLFormula α} {Δ₀ Δ₁ Γ' : List (ISLFormula α)}
    (h : (Δ₀ ++ Δ₁).Perm (a :: Γ')) :
    (a.unbox :: .box φ₀ :: ψ₀ :: unboxContext Γ').Perm
      (.box φ₀ :: (unboxContext Δ₀ ++ ψ₀ :: unboxContext Δ₁)) := by
  have hunbox : (unboxContext Δ₀ ++ unboxContext Δ₁).Perm (a.unbox :: unboxContext Γ') := by
    simpa [unboxContext_def] using h.map unbox
  exact (List.Perm.swap (.box φ₀) a.unbox (ψ₀ :: unboxContext Γ')).trans
    ((perm_step₁ hunbox).cons (.box φ₀))

private theorem mem_of_perm_cons_ne {β : Type u} {x a : β} {Δ Γ' : List β}
    (hx : x ∈ Δ) (hperm : Δ.Perm (a :: Γ')) (hne : a ≠ x) : x ∈ Γ' := by
  rcases List.mem_cons.mp (hperm.subset hx) with rfl | hmem
  · exact False.elim (hne rfl)
  · exact hmem

namespace G4iSLtProof

private noncomputable def liftPermLe {Γ Γ' : List (ISLFormula α)} {χ : ISLFormula α} {n : ℕ}
    (d : G4iSLtProof Γ χ) (hd : d.height ≤ n) (h : Γ.Perm Γ') :
    { d' : G4iSLtProof Γ' χ // d'.height ≤ n } :=
  let ⟨d', hd'⟩ := d.permWithHeight h; ⟨d', hd'.trans hd⟩

private noncomputable def unboxLSingleAux {Δ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Δ χ) :
    ∀ {φ : ISLFormula α} {Γ : List (ISLFormula α)},
      (.box φ :: Γ).Perm Δ →
      { d' : G4iSLtProof (φ :: Γ) χ // d'.height ≤ d.height } := by
  induction d with
  | botL Δ₀ Δ₁ χ =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, _⟩
    exact liftPermLe (.botL [φ] Γ' χ) le_rfl (hΓ.symm.cons φ)
  | idP Δ₀ Δ₁ p =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, _⟩
    exact liftPermLe (.idP [φ] Γ' p) le_rfl (hΓ.symm.cons φ)
  | @andL Δ₀ Δ₁ ψ₁ ψ₂ χ _ ih =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_step₂ hΔ)
    exact liftPermLe (.andL (Γ₀ := [φ]) d₁') (Nat.add_le_add_right hd₁' 1) (hΓ.symm.cons φ)
  | andR _ _ ih₁ ih₂ =>
    intro φ Γ h; let ⟨d₁', hd₁'⟩ := ih₁ h; let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.andR d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @orL Δ₀ Δ₁ ψ₁ ψ₂ χ _ _ ih₁ ih₂ =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih₁ (perm_step₁ hΔ); let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
    exact liftPermLe (.orL (Γ₀ := [φ]) d₁' d₂')
      (Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1) (hΓ.symm.cons φ)
  | orR1 _ ih =>
    intro φ Γ h; let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR1 d₁', Nat.add_le_add_right hd₁' 1⟩
  | orR2 _ ih =>
    intro φ Γ h; let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR2 d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impVarL Δ₀ Δ₁ p ψ χ hp _ ih =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_step₁ hΔ)
    have hp' : .var p ∈ [φ] ++ Γ' :=
      List.mem_cons_of_mem φ (mem_of_perm_cons_ne hp hΔ nofun)
    exact liftPermLe (.impVarL (Γ₀ := [φ]) hp' d₁')
      (Nat.add_le_add_right hd₁' 1) (hΓ.symm.cons φ)
  | @impR Δ ψ₁ ψ₂ _ ih =>
    intro φ Γ h
    let ⟨d₁', hd₁'⟩ := ih ((List.Perm.swap ψ₁ (.box φ) Γ).trans (h.cons ψ₁))
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight (List.Perm.swap ψ₁ φ Γ)
    exact ⟨.impR d₁'', Nat.add_le_add_right (hd₁''.trans hd₁') 1⟩
  | @boxImpL Δ₀ Δ₁ ψ₁ ψ₂ χ d₁ _ ih₁ ih₂ =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    have h₁ : (φ :: .box ψ₁ :: ψ₂ :: unboxContext Γ').Perm
        (.box ψ₁ :: (unboxContext Δ₀ ++ ψ₂ :: unboxContext Δ₁)) := perm_step_unbox hΔ
    let ⟨d₁', hd₁'⟩ :
        { d' : G4iSLtProof (φ.unbox :: .box ψ₁ :: ψ₂ :: unboxContext Γ') ψ₁ //
          d'.height ≤ d₁.height } :=
      match φ with
      | .box _ => ih₁ h₁
      | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => d₁.permWithHeight h₁.symm
    let ⟨d₁'', hd₁''⟩ :=
      d₁'.permWithHeight (List.Perm.swap (.box ψ₁) φ.unbox (ψ₂ :: unboxContext Γ'))
    let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
    exact liftPermLe (.boxImpL (Γ₀ := [φ]) d₁'' d₂')
      (Nat.add_le_add_right (nat_max_le_max (hd₁''.trans hd₁') hd₂') 1) (hΓ.symm.cons φ)
  | @sltR Δ ψ d₁ ih =>
    intro φ Γ h
    have h₁ : (φ :: .box ψ :: unboxContext Γ).Perm (.box ψ :: unboxContext Δ) :=
      (List.Perm.swap (.box ψ) φ (unboxContext Γ)).trans ((h.map unbox).cons (.box ψ))
    let ⟨d₁', hd₁'⟩ :
        { d' : G4iSLtProof (φ.unbox :: .box ψ :: unboxContext Γ) ψ //
          d'.height ≤ d₁.height } :=
      match φ with
      | .box _ => ih h₁
      | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => d₁.permWithHeight h₁.symm
    let ⟨d₁'', hd₁''⟩ :=
      d₁'.permWithHeight (List.Perm.swap (.box ψ) φ.unbox (unboxContext Γ))
    exact ⟨.sltR d₁'', Nat.add_le_add_right (hd₁''.trans hd₁') 1⟩
  | @andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ _ ih =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_step₁ hΔ)
    exact liftPermLe (.andImpL (Γ₀ := [φ]) d₁')
      (Nat.add_le_add_right hd₁' 1) (hΓ.symm.cons φ)
  | @orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ _ ih =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih (perm_step₂ hΔ)
    exact liftPermLe (.orImpL (Γ₀ := [φ]) d₁')
      (Nat.add_le_add_right hd₁' 1) (hΓ.symm.cons φ)
  | @impImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ _ _ ih₁ ih₂ =>
    intro φ Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    let ⟨d₁', hd₁'⟩ := ih₁ (perm_step₁ hΔ); let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
    exact liftPermLe (.impImpL (Γ₀ := [φ]) d₁' d₂')
      (Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1) (hΓ.symm.cons φ)

/-- Height-preserving single-formula left-unboxing $(\boxtimes)$: from
$\Gamma_0, \Box\varphi, \Gamma_1 \Rightarrow \chi$ infer
$\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$ without increasing height. -/
noncomputable def unboxLSingleWithHeight {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ .box φ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := d.unboxLSingleAux List.perm_middle.symm
  liftPermLe d₁ hd₁ List.perm_middle.symm

/-- Single-formula left-unboxing $(\boxtimes)$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def unboxLSingle {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ .box φ :: Γ₁) χ) : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ :=
  d.unboxLSingleWithHeight.1

/-- Height-preserving admissibility of the left-unboxing rule $(\boxtimes)$: from
$\Phi, \Box\Gamma \Rightarrow \chi$ infer $\Phi, \Gamma \Rightarrow \chi$ without increasing proof
height. -/
noncomputable def unboxLBoxContextWithHeight :
    ∀ {Φ Γ : List (ISLFormula α)} {χ : ISLFormula α}
      (d : G4iSLtProof (Φ ++ boxContext Γ) χ),
      { d' : G4iSLtProof (Φ ++ Γ) χ // d'.height ≤ d.height }
  | _, [], _, d => ⟨d, le_rfl⟩
  | Φ, φ :: Γ, _, d =>
    let ⟨d₁, hd₁⟩ := d.unboxLSingleWithHeight (Γ₀ := Φ) (φ := φ) (Γ₁ := boxContext Γ)
    let ⟨d₂, hd₂⟩ := d₁.permWithHeight (by simp : (Φ ++ φ :: boxContext Γ).Perm
      ((Φ ++ [φ]) ++ boxContext Γ))
    let ⟨d₃, hd₃⟩ := d₂.unboxLBoxContextWithHeight (Φ := Φ ++ [φ]) (Γ := Γ)
    liftPermLe d₃ (hd₃.trans (hd₂.trans hd₁)) (by simp : ((Φ ++ [φ]) ++ Γ).Perm (Φ ++ φ :: Γ))

/-- The left-unboxing rule $(\boxtimes)$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def unboxLBoxContext {Φ Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Φ ++ boxContext Γ) χ) : G4iSLtProof (Φ ++ Γ) χ :=
  d.unboxLBoxContextWithHeight.1

private noncomputable def unboxLFormulaConsWithHeight {Γ : List (ISLFormula α)}
    {θ χ : ISLFormula α} (d : G4iSLtProof (θ :: Γ) χ) :
    { d' : G4iSLtProof (θ.unbox :: Γ) χ // d'.height ≤ d.height } :=
  match θ with
  | .box _ => d.unboxLSingleWithHeight (Γ₀ := [])
  | .var _ | .bot | .and _ _ | .or _ _ | .imp _ _ => ⟨d, le_rfl⟩

/-- Height-preserving unboxing of a prefix of the antecedent context: from
$L \mathbin{+\!\!+} \Gamma \Rightarrow \chi$ infer
$\mathrm{unbox}(L) \mathbin{+\!\!+} \Gamma \Rightarrow \chi$ without increasing proof height. -/
noncomputable def unboxLPrefixWithHeight :
    ∀ {L Γ : List (ISLFormula α)} {χ : ISLFormula α}
      (d : G4iSLtProof (L ++ Γ) χ),
      { d' : G4iSLtProof (unboxContext L ++ Γ) χ // d'.height ≤ d.height }
  | [], _, _, d => ⟨d, le_rfl⟩
  | θ :: L, Γ, _, d =>
    let ⟨d₁, hd₁⟩ := d.unboxLFormulaConsWithHeight
    let ⟨d₂, hd₂⟩ := d₁.permWithHeight
      (List.perm_middle (a := θ.unbox) (l₁ := L) (l₂ := Γ)).symm
    let ⟨d₃, hd₃⟩ := d₂.unboxLPrefixWithHeight (L := L) (Γ := θ.unbox :: Γ)
    liftPermLe d₃ (hd₃.trans (hd₂.trans hd₁))
      (List.perm_middle (a := θ.unbox) (l₁ := unboxContext L) (l₂ := Γ))

/-- Unboxing of a prefix of the antecedent context on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def unboxLPrefix {L Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (L ++ Γ) χ) : G4iSLtProof (unboxContext L ++ Γ) χ :=
  d.unboxLPrefixWithHeight.1

/-- Height-preserving unboxing of a suffix of the antecedent context: from
$\Gamma \mathbin{+\!\!+} L \Rightarrow \chi$ infer
$\Gamma \mathbin{+\!\!+} \mathrm{unbox}(L) \Rightarrow \chi$ without increasing proof height. -/
noncomputable def unboxLSuffixWithHeight {Γ L : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ ++ L) χ) :
    { d' : G4iSLtProof (Γ ++ unboxContext L) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := d.permWithHeight List.perm_append_comm
  let ⟨d₂, hd₂⟩ := d₁.unboxLPrefixWithHeight
  liftPermLe d₂ (hd₂.trans hd₁) List.perm_append_comm

/-- Unboxing of a suffix of the antecedent context on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def unboxLSuffix {Γ L : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof (Γ ++ L) χ) : G4iSLtProof (Γ ++ unboxContext L) χ :=
  d.unboxLSuffixWithHeight.1

/-- Height-preserving unboxing of the entire antecedent context: from $\Gamma \Rightarrow \chi$
infer $\mathrm{unbox}(\Gamma) \Rightarrow \chi$ without increasing proof height. -/
noncomputable def unboxLContextWithHeight {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    { d' : G4iSLtProof (unboxContext Γ) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := d.permWithHeight (by simp : Γ.Perm (Γ ++ []))
  let ⟨d₂, hd₂⟩ := d₁.unboxLPrefixWithHeight (L := Γ) (Γ := [])
  liftPermLe d₂ (hd₂.trans hd₁) (by simp : (unboxContext Γ ++ []).Perm (unboxContext Γ))

/-- Unboxing of the entire antecedent context on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def unboxLContext {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) : G4iSLtProof (unboxContext Γ) χ :=
  d.unboxLContextWithHeight.1

/-- Explicit $\Phi, \Box\Gamma$ presentation of the rule $(\mathrm{SLtR})$ (where $\Phi$ contains no
boxed formula): from $\Phi, \Gamma, \Box\varphi \Rightarrow \varphi$ infer
$\Phi, \Box\Gamma \Rightarrow \Box\varphi$. -/
noncomputable def sltRBoxContext {Φ Γ : List (ISLFormula α)} {φ : ISLFormula α}
    (hΦ : ∀ δ ∈ Φ, ¬ δ.IsBoxed)
    (d : G4iSLtProof (Φ ++ Γ ++ [.box φ]) φ) :
    G4iSLtProof (Φ ++ boxContext Γ) (.box φ) := by
  have hperm :
      (Φ ++ Γ ++ [ISLFormula.box φ]).Perm
        (ISLFormula.box φ :: unboxContext (Φ ++ boxContext Γ)) := by
    rw [unboxContext_append_boxContext hΦ]
    simpa [List.append_assoc] using
      (List.perm_middle (a := ISLFormula.box φ) (l₁ := Φ ++ Γ) (l₂ := []))
  exact .sltR (d.perm hperm)

/-- Explicit $\Phi, \Box\Gamma$ presentation of the rule $(\Box{\to}\mathrm{L})$ (where $\Phi$
contains no boxed formula): from $\Phi, \Gamma, \psi, \Box\varphi \Rightarrow \varphi$ and
$\Phi, \Box\Gamma, \psi \Rightarrow \chi$ infer
$\Phi, \Box\Gamma, \Box\varphi \to \psi \Rightarrow \chi$. -/
noncomputable def boxImpLBoxContext {Φ Γ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (hΦ : ∀ δ ∈ Φ, ¬ δ.IsBoxed)
    (d₁ : G4iSLtProof (Φ ++ Γ ++ [ψ, .box φ]) φ)
    (d₂ : G4iSLtProof (Φ ++ boxContext Γ ++ [ψ]) χ) :
    G4iSLtProof (Φ ++ boxContext Γ ++ [.imp (.box φ) ψ]) χ := by
  have hperm₁ :
      (Φ ++ Γ ++ [ψ, ISLFormula.box φ]).Perm
        (ISLFormula.box φ :: (unboxContext (Φ ++ boxContext Γ) ++ ψ :: unboxContext [])) := by
    rw [unboxContext_append_boxContext hΦ, unboxContext_nil]
    simpa [List.append_assoc] using
      (List.perm_middle (a := ISLFormula.box φ) (l₁ := Φ ++ Γ ++ [ψ]) (l₂ := []))
  have hd₂ : G4iSLtProof ((Φ ++ boxContext Γ) ++ ψ :: []) χ := by
    simpa [List.append_assoc] using d₂
  have hres := G4iSLtProof.boxImpL (Γ₀ := Φ ++ boxContext Γ) (Γ₁ := []) (d₁.perm hperm₁) hd₂
  simpa [List.append_assoc] using hres

end G4iSLtProof

/-- Single-formula left-unboxing $(\boxtimes)$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.unboxLSingle {Γ₀ Γ₁ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (hprv : G4iSLtPrv (Γ₀ ++ .box φ :: Γ₁) χ) : G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ :=
  let ⟨d⟩ := hprv; ⟨d.unboxLSingle⟩

/-- The left-unboxing rule $(\boxtimes)$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.unboxLBoxContext {Φ Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv (Φ ++ boxContext Γ) χ) : G4iSLtPrv (Φ ++ Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.unboxLBoxContext⟩

/-- Full-context left-unboxing for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.unboxLContext {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (hprv : G4iSLtPrv Γ χ) : G4iSLtPrv (unboxContext Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.unboxLContext⟩

/-! ### Height-Preserving Invertibility Rules -/

private theorem perm_principal₁ {β : Type u} {a b c : β} {L Γ Δ₀ Δ₁ : List β}
    (h : (a :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hab : a = b) (hL : L = [c]) :
    (Δ₀ ++ c :: Δ₁).Perm (L ++ Γ) := by
  subst hab hL
  have hΓ : (Δ₀ ++ Δ₁).Perm Γ := (h.trans List.perm_middle).cons_inv.symm
  exact List.perm_middle.trans (hΓ.cons c)

private theorem perm_principal₂ {β : Type u} {a b c₁ c₂ : β} {L Γ Δ₀ Δ₁ : List β}
    (h : (a :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hab : a = b) (hL : L = [c₁, c₂]) :
    (Δ₀ ++ c₁ :: c₂ :: Δ₁).Perm (L ++ Γ) := by
  subst hab hL
  have hΓ : (Δ₀ ++ Δ₁).Perm Γ := (h.trans List.perm_middle).cons_inv.symm
  have h1 : (Δ₀ ++ c₁ :: c₂ :: Δ₁).Perm (c₁ :: (Δ₀ ++ c₂ :: Δ₁)) := List.perm_middle
  have h2 : (c₁ :: (Δ₀ ++ c₂ :: Δ₁)).Perm (c₁ :: c₂ :: (Δ₀ ++ Δ₁)) :=
    List.perm_middle.cons c₁
  exact h1.trans (h2.trans ((hΓ.cons c₂).cons c₁))

private theorem perm_singleton_middle {β : Type u} (c : β) (Γ₀ Γ₁ : List β) :
    ([c] ++ (Γ₀ ++ Γ₁)).Perm (Γ₀ ++ c :: Γ₁) :=
  (List.perm_middle (a := c) (l₁ := Γ₀) (l₂ := Γ₁)).symm

private theorem perm_pair_middle {β : Type u} (c₁ c₂ : β) (Γ₀ Γ₁ : List β) :
    ([c₁, c₂] ++ (Γ₀ ++ Γ₁)).Perm (Γ₀ ++ c₁ :: c₂ :: Γ₁) :=
  ((List.perm_middle (a := c₂) (l₁ := Γ₀) (l₂ := Γ₁)).symm.cons c₁).trans
    (List.perm_middle (a := c₁) (l₁ := Γ₀) (l₂ := c₂ :: Γ₁)).symm

namespace G4iSLtProof

private noncomputable def leftInvAux
    (a : ISLFormula α) (L : List (ISLFormula α))
    (ha_unbox : a.unbox = a)
    (ha_bot : a ≠ .bot)
    (ha_var : ∀ p, a ≠ .var p)
    (hAnd : ∀ φ₀ ψ₀, a = .and φ₀ ψ₀ → L = [φ₀, ψ₀])
    (hOr : ∀ φ₀ ψ₀, a = .or φ₀ ψ₀ → PSum (L = [φ₀]) (L = [ψ₀]))
    (hImpVar : ∀ p₀ φ₀, a = .imp (.var p₀) φ₀ → L = [φ₀])
    (hBoxImp : ∀ φ₀ ψ₀, a = .imp (.box φ₀) ψ₀ → L = [ψ₀])
    (hAndImp : ∀ φ₀ ψ₀ χ₀, a = .imp (.and φ₀ ψ₀) χ₀ → L = [.imp φ₀ (.imp ψ₀ χ₀)])
    (hOrImp : ∀ φ₀ ψ₀ χ₀, a = .imp (.or φ₀ ψ₀) χ₀ → L = [.imp φ₀ χ₀, .imp ψ₀ χ₀])
    (hImpImp : ∀ φ₀ ψ₀ χ₀, a = .imp (.imp φ₀ ψ₀) χ₀ → L = [χ₀])
    {Δ : List (ISLFormula α)} {χ : ISLFormula α} (d : G4iSLtProof Δ χ) :
    ∀ {Γ : List (ISLFormula α)},
      (a :: Γ).Perm Δ →
      { d' : G4iSLtProof (L ++ Γ) χ // d'.height ≤ d.height } := by
  induction d with
  | botL Δ₀ Δ₁ χ =>
    intro Γ h; rcases splitOfPermConsNe h ha_bot with ⟨Γ', hΓ, _⟩
    exact liftPermLe (.botL L Γ' χ) le_rfl (hΓ.symm.append_left L)
  | idP Δ₀ Δ₁ p =>
    intro Γ h; rcases splitOfPermConsNe h (ha_var p) with ⟨Γ', hΓ, _⟩
    exact liftPermLe (.idP L Γ' p) le_rfl (hΓ.symm.append_left L)
  | @andL Δ₀ Δ₁ ψ₁ ψ₂ χ d₁ ih =>
    intro Γ h
    by_cases hab : a = .and ψ₁ ψ₂
    · exact liftPermLe d₁ (Nat.le_succ _) (perm_principal₂ h hab (hAnd ψ₁ ψ₂ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih (perm_step₂ hΔ)
      exact liftPermLe (.andL (Γ₀ := L) d₁')
        (Nat.add_le_add_right hd₁' 1) (hΓ.symm.append_left L)
  | andR _ _ ih₁ ih₂ =>
    intro Γ h; let ⟨d₁', hd₁'⟩ := ih₁ h; let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.andR d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @orL Δ₀ Δ₁ ψ₁ ψ₂ χ d₁ d₂ ih₁ ih₂ =>
    intro Γ h
    by_cases hab : a = .or ψ₁ ψ₂
    · cases hOr ψ₁ ψ₂ hab with
      | inl hL => exact liftPermLe d₁ (by simp; omega) (perm_principal₁ h hab hL)
      | inr hL => exact liftPermLe d₂ (by simp; omega) (perm_principal₁ h hab hL)
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih₁ (perm_step₁ hΔ); let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
      exact liftPermLe (.orL (Γ₀ := L) d₁' d₂')
        (Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1) (hΓ.symm.append_left L)
  | orR1 _ ih => intro Γ h; let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR1 d₁', Nat.add_le_add_right hd₁' 1⟩
  | orR2 _ ih => intro Γ h; let ⟨d₁', hd₁'⟩ := ih h; exact ⟨.orR2 d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impVarL Δ₀ Δ₁ p ψ χ hp d₁ ih =>
    intro Γ h
    by_cases hab : a = .imp (.var p) ψ
    · exact liftPermLe d₁ (Nat.le_succ _) (perm_principal₁ h hab (hImpVar p ψ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih (perm_step₁ hΔ)
      have hp' : .var p ∈ L ++ Γ' :=
        List.mem_append_right L (mem_of_perm_cons_ne hp hΔ (ha_var p))
      exact liftPermLe (.impVarL (Γ₀ := L) hp' d₁')
        (Nat.add_le_add_right hd₁' 1) (hΓ.symm.append_left L)
  | @impR Δ ψ₁ ψ₂ _ ih =>
    intro Γ h
    let ⟨d₁', hd₁'⟩ := ih ((List.Perm.swap ψ₁ a Γ).trans (h.cons ψ₁))
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight (List.perm_middle (a := ψ₁) (l₁ := L) (l₂ := Γ))
    exact ⟨.impR d₁'', Nat.add_le_add_right (hd₁''.trans hd₁') 1⟩
  | @boxImpL Δ₀ Δ₁ ψ₁ ψ₂ χ _ d₂ ih₁ ih₂ =>
    intro Γ h
    by_cases hab : a = .imp (.box ψ₁) ψ₂
    · exact liftPermLe d₂ (by simp; omega) (perm_principal₁ h hab (hBoxImp ψ₁ ψ₂ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      have h₁ : (a :: .box ψ₁ :: ψ₂ :: unboxContext Γ').Perm
          (.box ψ₁ :: (unboxContext Δ₀ ++ ψ₂ :: unboxContext Δ₁)) := by
        simpa [ha_unbox] using perm_step_unbox (φ₀ := ψ₁) (ψ₀ := ψ₂) hΔ
      let ⟨d₁', hd₁'⟩ := ih₁ h₁
      let ⟨d₁'', hd₁''⟩ := d₁'.unboxLPrefixWithHeight
      let ⟨d₁''', hd₁'''⟩ := d₁''.permWithHeight
        (List.perm_middle (a := ISLFormula.box ψ₁) (l₁ := unboxContext L)
          (l₂ := ψ₂ :: unboxContext Γ'))
      let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
      exact liftPermLe (.boxImpL (Γ₀ := L) d₁''' d₂')
        (Nat.add_le_add_right (nat_max_le_max (hd₁'''.trans (hd₁''.trans hd₁')) hd₂') 1)
        (hΓ.symm.append_left L)
  | @sltR Δ ψ _ ih =>
    intro Γ h
    have h₁ : (a :: .box ψ :: unboxContext Γ).Perm (.box ψ :: unboxContext Δ) := by
      have hmap : (a :: unboxContext Γ).Perm (unboxContext Δ) := by
        simpa [unboxContext_def, ha_unbox] using h.map unbox
      exact (List.Perm.swap (.box ψ) a (unboxContext Γ)).trans (hmap.cons (.box ψ))
    let ⟨d₁', hd₁'⟩ := ih h₁
    let ⟨d₁'', hd₁''⟩ := d₁'.unboxLPrefixWithHeight
    have h₂ : (unboxContext L ++ ISLFormula.box ψ :: unboxContext Γ).Perm
        (ISLFormula.box ψ :: unboxContext (L ++ Γ)) := by
      rw [unboxContext_append]
      exact List.perm_middle (a := ISLFormula.box ψ) (l₁ := unboxContext L) (l₂ := unboxContext Γ)
    let ⟨d₁''', hd₁'''⟩ := d₁''.permWithHeight h₂
    exact ⟨.sltR d₁''', Nat.add_le_add_right (hd₁'''.trans (hd₁''.trans hd₁')) 1⟩
  | @andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ d₁ ih =>
    intro Γ h
    by_cases hab : a = .imp (.and ψ₁ ψ₂) ψ₃
    · exact liftPermLe d₁ (Nat.le_succ _) (perm_principal₁ h hab (hAndImp ψ₁ ψ₂ ψ₃ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih (perm_step₁ hΔ)
      exact liftPermLe (.andImpL (Γ₀ := L) d₁')
        (Nat.add_le_add_right hd₁' 1) (hΓ.symm.append_left L)
  | @orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ d₁ ih =>
    intro Γ h
    by_cases hab : a = .imp (.or ψ₁ ψ₂) ψ₃
    · exact liftPermLe d₁ (Nat.le_succ _) (perm_principal₂ h hab (hOrImp ψ₁ ψ₂ ψ₃ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih (perm_step₂ hΔ)
      exact liftPermLe (.orImpL (Γ₀ := L) d₁')
        (Nat.add_le_add_right hd₁' 1) (hΓ.symm.append_left L)
  | @impImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ δ _ d₂ ih₁ ih₂ =>
    intro Γ h
    by_cases hab : a = .imp (.imp ψ₁ ψ₂) ψ₃
    · exact liftPermLe d₂ (by simp; omega) (perm_principal₁ h hab (hImpImp ψ₁ ψ₂ ψ₃ hab))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      let ⟨d₁', hd₁'⟩ := ih₁ (perm_step₁ hΔ); let ⟨d₂', hd₂'⟩ := ih₂ (perm_step₁ hΔ)
      exact liftPermLe (.impImpL (Γ₀ := L) d₁' d₂')
        (Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1) (hΓ.symm.append_left L)

/-- Height-preserving admissibility of the right-premise invertibility rule
$(\Box{\to}\mathrm{LIR})$: from $\Gamma_0, \Box\varphi \to \psi, \Gamma_1 \Rightarrow \chi$ infer
$\Gamma_0, \psi, \Gamma_1 \Rightarrow \chi$ without increasing height. -/
noncomputable def boxImpLInvRightWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ :=
    leftInvAux (.imp (.box φ) ψ) [ψ] rfl nofun (fun _ ↦ nofun)
      (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
      (by intro _ _ h; cases h; rfl)
      (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle ψ Γ₀ Γ₁)

/-- Right-premise invertibility $(\Box{\to}\mathrm{LIR})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def boxImpLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ := d.boxImpLInvRightWithHeight.1

/-- Height-preserving admissibility of the right-premise invertibility rule
$({\to}{\to}\mathrm{LIR})$: from
$\Gamma_0, (\varphi \to \psi) \to \chi, \Gamma_1 \Rightarrow \delta$ infer
$\Gamma_0, \chi, \Gamma_1 \Rightarrow \delta$ without increasing height. -/
noncomputable def impImpLInvRightWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ) :
    { d' : G4iSLtProof (Γ₀ ++ χ :: Γ₁) δ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.imp (.imp φ ψ) χ) [χ] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (by intro _ _ _ h; cases h; rfl)
    d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle χ Γ₀ Γ₁)

/-- Right-premise invertibility $({\to}{\to}\mathrm{LIR})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def impImpLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ) :
    G4iSLtProof (Γ₀ ++ χ :: Γ₁) δ := d.impImpLInvRightWithHeight.1

/-- Height-preserving invertibility of $(\land\mathrm{L})$, from
$\Gamma_0, \varphi \land \psi, \Gamma_1 \Rightarrow \chi$ to
$\Gamma_0, \varphi, \psi, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def andLInvWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .and φ ψ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ φ :: ψ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.and φ ψ) [φ, ψ] rfl nofun (fun _ ↦ nofun)
    (by intro _ _ h; cases h; rfl) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_pair_middle φ ψ Γ₀ Γ₁)

/-- Invertibility of $(\land\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def andLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .and φ ψ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ φ :: ψ :: Γ₁) χ := d.andLInvWithHeight.1

/-- Height-preserving left-premise invertibility of $(\lor\mathrm{L})$, from
$\Gamma_0, \varphi \lor \psi, \Gamma_1 \Rightarrow \chi$ to
$\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def orLInvLeftWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.or φ ψ) [φ] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (by intro _ _ h; cases h; exact .inl rfl)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle φ Γ₀ Γ₁)

/-- Left-premise invertibility of $(\lor\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def orLInvLeft {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ := d.orLInvLeftWithHeight.1

/-- Height-preserving right-premise invertibility of $(\lor\mathrm{L})$, from
$\Gamma_0, \varphi \lor \psi, \Gamma_1 \Rightarrow \chi$ to
$\Gamma_0, \psi, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def orLInvRightWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.or φ ψ) [ψ] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (by intro _ _ h; cases h; exact .inr rfl)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle ψ Γ₀ Γ₁)

/-- Right-premise invertibility of $(\lor\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def orLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ := d.orLInvRightWithHeight.1

/-- Height-preserving invertibility of $(p{\to}\mathrm{L})$, from
$\Gamma_0, p \to \varphi, \Gamma_1 \Rightarrow \chi$ to
$\Gamma_0, \varphi, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def impVarLInvWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {p : α} {φ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ) :
    { d' : G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.imp (.var p) φ) [φ] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (by intro _ _ h; cases h; rfl) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun) d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle φ Γ₀ Γ₁)

/-- Invertibility of $(p{\to}\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def impVarLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {p : α} {φ χ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ φ :: Γ₁) χ := d.impVarLInvWithHeight.1

/-- Height-preserving invertibility of $(\land{\to}\mathrm{L})$, from
$\Gamma_0, (\varphi \land \psi) \to \chi, \Gamma_1 \Rightarrow \delta$ to
$\Gamma_0, \varphi \to (\psi \to \chi), \Gamma_1 \Rightarrow \delta$. -/
noncomputable def andImpLInvWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ) :
    { d' : G4iSLtProof (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.imp (.and φ ψ) χ) [.imp φ (.imp ψ χ)] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (by intro _ _ _ h; cases h; rfl) (fun _ _ _ ↦ nofun) (fun _ _ _ ↦ nofun)
    d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_singleton_middle (.imp φ (.imp ψ χ)) Γ₀ Γ₁)

/-- Invertibility of $(\land{\to}\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def andImpLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ) :
    G4iSLtProof (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ := d.andImpLInvWithHeight.1

/-- Height-preserving invertibility of $(\lor{\to}\mathrm{L})$, from
$\Gamma_0, (\varphi \lor \psi) \to \chi, \Gamma_1 \Rightarrow \delta$ to
$\Gamma_0, \varphi \to \chi, \psi \to \chi, \Gamma_1 \Rightarrow \delta$. -/
noncomputable def orImpLInvWithHeight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ) :
    { d' : G4iSLtProof (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ // d'.height ≤ d.height } :=
  let ⟨d₁, hd₁⟩ := leftInvAux (.imp (.or φ ψ) χ) [.imp φ χ, .imp ψ χ] rfl nofun (fun _ ↦ nofun)
    (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun) (fun _ _ ↦ nofun)
    (fun _ _ _ ↦ nofun) (by intro _ _ _ h; cases h; rfl) (fun _ _ _ ↦ nofun)
    d List.perm_middle.symm
  liftPermLe d₁ hd₁ (perm_pair_middle (.imp φ χ) (.imp ψ χ) Γ₀ Γ₁)

/-- Invertibility of $(\lor{\to}\mathrm{L})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def orImpLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (d : G4iSLtProof (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ) :
    G4iSLtProof (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ := d.orImpLInvWithHeight.1

private noncomputable def andRInvAux {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    ∀ {φ ψ : ISLFormula α}, χ = .and φ ψ →
      { d₁ : G4iSLtProof Γ φ // d₁.height ≤ d.height } ×
        { d₂ : G4iSLtProof Γ ψ // d₂.height ≤ d.height } := by
  induction d with
  | botL Γ₀ Γ₁ _ => intro φ ψ _; exact (⟨.botL Γ₀ Γ₁ φ, le_rfl⟩, ⟨.botL Γ₀ Γ₁ ψ, le_rfl⟩)
  | idP _ _ _ | orR1 _ _ | orR2 _ _ | impR _ _ | sltR _ _ => intro _ _ h; nomatch h
  | andL _ ih =>
    intro φ ψ h; let ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := ih h
    exact (⟨.andL d₁, Nat.add_le_add_right hd₁ 1⟩, ⟨.andL d₂, Nat.add_le_add_right hd₂ 1⟩)
  | andR d₁ d₂ _ _ => intro φ ψ h; cases h; exact (⟨d₁, by simp; omega⟩, ⟨d₂, by simp; omega⟩)
  | orL _ _ ih₁ ih₂ =>
    intro φ ψ h; let ⟨⟨d₁₁, hd₁₁⟩, ⟨d₁₂, hd₁₂⟩⟩ := ih₁ h; let ⟨⟨d₂₁, hd₂₁⟩, ⟨d₂₂, hd₂₂⟩⟩ := ih₂ h
    exact (⟨.orL d₁₁ d₂₁, Nat.add_le_add_right (nat_max_le_max hd₁₁ hd₂₁) 1⟩,
      ⟨.orL d₁₂ d₂₂, Nat.add_le_add_right (nat_max_le_max hd₁₂ hd₂₂) 1⟩)
  | impVarL hp _ ih =>
    intro φ ψ h; let ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := ih h
    exact (⟨.impVarL hp d₁, Nat.add_le_add_right hd₁ 1⟩,
      ⟨.impVarL hp d₂, Nat.add_le_add_right hd₂ 1⟩)
  | boxImpL d₁ _ _ ih₂ =>
    intro φ ψ h; let ⟨⟨d₂₁, hd₂₁⟩, ⟨d₂₂, hd₂₂⟩⟩ := ih₂ h
    exact (⟨.boxImpL d₁ d₂₁, Nat.add_le_add_right (nat_max_le_max le_rfl hd₂₁) 1⟩,
      ⟨.boxImpL d₁ d₂₂, Nat.add_le_add_right (nat_max_le_max le_rfl hd₂₂) 1⟩)
  | andImpL _ ih =>
    intro φ ψ h; let ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := ih h
    exact (⟨.andImpL d₁, Nat.add_le_add_right hd₁ 1⟩, ⟨.andImpL d₂, Nat.add_le_add_right hd₂ 1⟩)
  | orImpL _ ih =>
    intro φ ψ h; let ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := ih h
    exact (⟨.orImpL d₁, Nat.add_le_add_right hd₁ 1⟩, ⟨.orImpL d₂, Nat.add_le_add_right hd₂ 1⟩)
  | impImpL d₁ _ _ ih₂ =>
    intro φ ψ h; let ⟨⟨d₂₁, hd₂₁⟩, ⟨d₂₂, hd₂₂⟩⟩ := ih₂ h
    exact (⟨.impImpL d₁ d₂₁, Nat.add_le_add_right (nat_max_le_max le_rfl hd₂₁) 1⟩,
      ⟨.impImpL d₁ d₂₂, Nat.add_le_add_right (nat_max_le_max le_rfl hd₂₂) 1⟩)

/-- Height-preserving left-conjunct invertibility of $(\land\mathrm{R})$, from
$\Gamma \Rightarrow \varphi \land \psi$ to $\Gamma \Rightarrow \varphi$. -/
noncomputable def andRInvLeftWithHeight {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.and φ ψ)) :
    { d' : G4iSLtProof Γ φ // d'.height ≤ d.height } := (d.andRInvAux rfl).1

/-- Left-conjunct invertibility of $(\land\mathrm{R})$ on $\mathsf{G4iSLt}$ proofs. -/
noncomputable def andRInvLeft {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.and φ ψ)) : G4iSLtProof Γ φ := d.andRInvLeftWithHeight.1

/-- Height-preserving right-conjunct invertibility of $(\land\mathrm{R})$, from
$\Gamma \Rightarrow \varphi \land \psi$ to $\Gamma \Rightarrow \psi$. -/
noncomputable def andRInvRightWithHeight {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.and φ ψ)) :
    { d' : G4iSLtProof Γ ψ // d'.height ≤ d.height } := (d.andRInvAux rfl).2

/-- Right-conjunct invertibility of $(\land\mathrm{R})$ on $\mathsf{G4iSLt}$ proofs. -/
noncomputable def andRInvRight {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.and φ ψ)) : G4iSLtProof Γ ψ := d.andRInvRightWithHeight.1

private noncomputable def impRInvAux {Γ : List (ISLFormula α)} {χ : ISLFormula α}
    (d : G4iSLtProof Γ χ) :
    ∀ {φ ψ : ISLFormula α}, χ = .imp φ ψ →
      { d' : G4iSLtProof (φ :: Γ) ψ // d'.height ≤ d.height } := by
  induction d with
  | botL Γ₀ Γ₁ _ => intro φ ψ _; exact ⟨.botL (φ :: Γ₀) Γ₁ ψ, le_rfl⟩
  | idP _ _ _ | andR _ _ _ _ | orR1 _ _ | orR2 _ _ | sltR _ _ => intro _ _ h; nomatch h
  | @andL Γ₀ Γ₁ ψ₁ ψ₂ _ _ ih =>
    intro φ ψ h; let ⟨d₁', hd₁'⟩ := ih h
    exact ⟨.andL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @orL Γ₀ Γ₁ ψ₁ ψ₂ _ _ _ ih₁ ih₂ =>
    intro φ ψ h; let ⟨d₁', hd₁'⟩ := ih₁ h; let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.orL (Γ₀ := φ :: Γ₀) d₁' d₂', Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩
  | @impVarL Γ₀ Γ₁ p ψ₁ _ hp _ ih =>
    intro φ ψ h; let ⟨d₁', hd₁'⟩ := ih h
    exact ⟨.impVarL (Γ₀ := φ :: Γ₀) (List.mem_cons_of_mem φ hp) d₁',
      Nat.add_le_add_right hd₁' 1⟩
  | impR d₁ _ => intro φ ψ h; cases h; exact ⟨d₁, Nat.le_succ _⟩
  | @boxImpL Γ₀ Γ₁ ψ₁ ψ₂ _ d₁ _ _ ih₂ =>
    intro φ ψ h
    let ⟨d₁', hd₁'⟩ := d₁.wknConsWithHeight φ.unbox
    let ⟨d₁'', hd₁''⟩ := d₁'.permWithHeight
      (List.Perm.swap (.box ψ₁) φ.unbox (unboxContext Γ₀ ++ ψ₂ :: unboxContext Γ₁))
    let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.boxImpL (Γ₀ := φ :: Γ₀) d₁'' d₂',
      Nat.add_le_add_right (nat_max_le_max (hd₁''.trans hd₁') hd₂') 1⟩
  | @andImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ _ _ ih =>
    intro φ ψ h; let ⟨d₁', hd₁'⟩ := ih h
    exact ⟨.andImpL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @orImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ _ _ ih =>
    intro φ ψ h; let ⟨d₁', hd₁'⟩ := ih h
    exact ⟨.orImpL (Γ₀ := φ :: Γ₀) d₁', Nat.add_le_add_right hd₁' 1⟩
  | @impImpL Γ₀ Γ₁ ψ₁ ψ₂ ψ₃ _ d₁ _ _ ih₂ =>
    intro φ ψ h
    let ⟨d₁', hd₁'⟩ := d₁.wknConsWithHeight φ; let ⟨d₂', hd₂'⟩ := ih₂ h
    exact ⟨.impImpL (Γ₀ := φ :: Γ₀) d₁' d₂',
      Nat.add_le_add_right (nat_max_le_max hd₁' hd₂') 1⟩

/-- Height-preserving invertibility of $({\to}\mathrm{R})$, from
$\Gamma \Rightarrow \varphi \to \psi$ to $\varphi, \Gamma \Rightarrow \psi$. -/
noncomputable def impRInvWithHeight {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.imp φ ψ)) :
    { d' : G4iSLtProof (φ :: Γ) ψ // d'.height ≤ d.height } := d.impRInvAux rfl

/-- Invertibility of $({\to}\mathrm{R})$ on $\mathsf{G4iSLt}$ proof trees. -/
noncomputable def impRInv {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (d : G4iSLtProof Γ (.imp φ ψ)) : G4iSLtProof (φ :: Γ) ψ := d.impRInvWithHeight.1

end G4iSLtProof

/-- Right-premise invertibility $(\Box{\to}\mathrm{LIR})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.boxImpLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .imp (.box φ) ψ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ ψ :: Γ₁) χ := let ⟨d⟩ := hprv; ⟨d.boxImpLInvRight⟩

/-- Right-premise invertibility $({\to}{\to}\mathrm{LIR})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impImpLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .imp (.imp φ ψ) χ :: Γ₁) δ) :
    G4iSLtPrv (Γ₀ ++ χ :: Γ₁) δ := let ⟨d⟩ := hprv; ⟨d.impImpLInvRight⟩

/-- Invertibility of $(\land\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.andLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .and φ ψ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ φ :: ψ :: Γ₁) χ := let ⟨d⟩ := hprv; ⟨d.andLInv⟩

/-- Left-premise invertibility of $(\lor\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.orLInvLeft {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ := let ⟨d⟩ := hprv; ⟨d.orLInvLeft⟩

/-- Right-premise invertibility of $(\lor\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.orLInvRight {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .or φ ψ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ ψ :: Γ₁) χ := let ⟨d⟩ := hprv; ⟨d.orLInvRight⟩

/-- Invertibility of $(p{\to}\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impVarLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {p : α} {φ χ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .imp (.var p) φ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ φ :: Γ₁) χ := let ⟨d⟩ := hprv; ⟨d.impVarLInv⟩

/-- Invertibility of $(\land{\to}\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.andImpLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .imp (.and φ ψ) χ :: Γ₁) δ) :
    G4iSLtPrv (Γ₀ ++ .imp φ (.imp ψ χ) :: Γ₁) δ := let ⟨d⟩ := hprv; ⟨d.andImpLInv⟩

/-- Invertibility of $(\lor{\to}\mathrm{L})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.orImpLInv {Γ₀ Γ₁ : List (ISLFormula α)}
    {φ ψ χ δ : ISLFormula α} (hprv : G4iSLtPrv (Γ₀ ++ .imp (.or φ ψ) χ :: Γ₁) δ) :
    G4iSLtPrv (Γ₀ ++ .imp φ χ :: .imp ψ χ :: Γ₁) δ := let ⟨d⟩ := hprv; ⟨d.orImpLInv⟩

/-- Left-conjunct invertibility of $(\land\mathrm{R})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.andRInvLeft {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (hprv : G4iSLtPrv Γ (.and φ ψ)) : G4iSLtPrv Γ φ := let ⟨d⟩ := hprv; ⟨d.andRInvLeft⟩

/-- Right-conjunct invertibility of $(\land\mathrm{R})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.andRInvRight {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (hprv : G4iSLtPrv Γ (.and φ ψ)) : G4iSLtPrv Γ ψ := let ⟨d⟩ := hprv; ⟨d.andRInvRight⟩

/-- Invertibility of $({\to}\mathrm{R})$ for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impRInv {Γ : List (ISLFormula α)} {φ ψ : ISLFormula α}
    (hprv : G4iSLtPrv Γ (.imp φ ψ)) : G4iSLtPrv (φ :: Γ) ψ := let ⟨d⟩ := hprv; ⟨d.impRInv⟩

end ISLFormula

end Papers.arxiv_2309_00486

end
