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

public import Papers.arxiv_2309_00486.Invertibility

/-!
# Admissible Structural and Logical Rules in $\mathsf{G4iSLt}$

This module formalizes the admissible rules of the sequent calculus $\mathsf{G4iSLt}$ from
Section 3 and Figure 3 (bottom block) of Shillito, van der Giessen, Goré, and Iemhoff,
*A new calculus for intuitionistic Strong Löb logic: strong termination and cut-elimination,
formalised* (`arXiv:2309.00486v1`), proved under standard Lean axioms:

1. **Generalized identity rule $(\mathrm{Id})$**:
   Admissibility of $\varphi, \Gamma \Rightarrow \varphi$ for arbitrary modal formulas $\varphi$,
   proved by strong induction on the Dyckhoff weight $w(\varphi)$
   (`ISLFormula.G4iSLtProof.idCons`, `ISLFormula.G4iSLtProof.idAt`).
2. **Traditional left-implication rule $({\to}\mathrm{L})$**:
   Admissibility of inferring $\Gamma, \varphi \to \psi \Rightarrow \chi$ from
   $\Gamma \Rightarrow \varphi$ and $\Gamma, \psi \Rightarrow \chi$, proved by primary induction
   on $w(\varphi)$ and secondary structural induction on the derivation of
   $\Gamma \Rightarrow \varphi$ (`ISLFormula.G4iSLtProof.impLCons`,
   `ISLFormula.G4iSLtProof.impL`).
3. **Left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$**:
   Admissibility of inferring
   $\Gamma, \varphi, \psi \to \delta, \psi \to \delta \Rightarrow \chi$ from
   $\Gamma, (\varphi \to \psi) \to \delta \Rightarrow \chi$ using $({\to}\mathrm{L})$ and
   invertibility of $({\to}\mathrm{R})$ (`ISLFormula.G4iSLtProof.impImpLInvLeftCons`,
   `ISLFormula.G4iSLtProof.impImpLInvLeft`).
4. **Contraction rule $(\mathrm{Ctr})$**:
   Admissibility of inferring $\varphi, \Gamma \Rightarrow \chi$ from
   $\varphi, \varphi, \Gamma \Rightarrow \chi$, proved by primary strong induction on
   $w(\varphi)$ and secondary strong induction on derivation height
   (`ISLFormula.G4iSLtProof.ctrCons`, `ISLFormula.G4iSLtProof.ctr`,
   `ISLFormula.G4iSLtProof.ctrMem`).
5. **Rule schema admissibility instances**:
   Rule schemas `ISLFormula.idRuleSchema`, `ISLFormula.impLRuleSchema`,
   `ISLFormula.impImpLILRuleSchema`, and `ISLFormula.ctrRuleSchema`, together with their
   `ISLFormula.IsAdmissibleRule` proofs.

## Main declarations

* `ISLFormula.G4iSLtProof.idCons`, `ISLFormula.G4iSLtProof.idAt`,
  `ISLFormula.G4iSLtPrv.idCons`, `ISLFormula.G4iSLtPrv.idAt`: generalized identity rule
  $(\mathrm{Id})$.
* `ISLFormula.G4iSLtProof.impLCons`, `ISLFormula.G4iSLtProof.impL`,
  `ISLFormula.G4iSLtPrv.impLCons`, `ISLFormula.G4iSLtPrv.impL`: traditional left-implication
  rule $({\to}\mathrm{L})$.
* `ISLFormula.G4iSLtProof.impImpLInvLeftCons`, `ISLFormula.G4iSLtProof.impImpLInvLeft`,
  `ISLFormula.G4iSLtPrv.impImpLInvLeftCons`, `ISLFormula.G4iSLtPrv.impImpLInvLeft`:
  left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$.
* `ISLFormula.G4iSLtProof.ctrCons`, `ISLFormula.G4iSLtProof.ctr`,
  `ISLFormula.G4iSLtProof.ctrMem`, `ISLFormula.G4iSLtPrv.ctrCons`,
  `ISLFormula.G4iSLtPrv.ctr`, `ISLFormula.G4iSLtPrv.ctrMem`: contraction rule $(\mathrm{Ctr})$.
* `ISLFormula.idRuleSchema`, `ISLFormula.impLRuleSchema`, `ISLFormula.impImpLILRuleSchema`,
  `ISLFormula.ctrRuleSchema`, `ISLFormula.isAdmissibleRule_idRuleSchema`,
  `ISLFormula.isAdmissibleRule_impLRuleSchema`,
  `ISLFormula.isAdmissibleRule_impImpLILRuleSchema`,
  `ISLFormula.isAdmissibleRule_ctrRuleSchema`: rule schemas and `IsAdmissibleRule` theorems.

## Source correspondence

* Section 3, Figure 3 `\label{fig:adm}`, bottom block $(\mathrm{Id})$ (lines 625–635)
  $\leftrightarrow$ `ISLFormula.G4iSLtProof.idCons`, `ISLFormula.idRuleSchema`,
  `ISLFormula.isAdmissibleRule_idRuleSchema`.
* Section 3, Figure 3 `\label{fig:adm}`, bottom block $({\to}\mathrm{L})$ and prose line 668
  (lines 637–641, 668) $\leftrightarrow$ `ISLFormula.G4iSLtProof.impLCons`,
  `ISLFormula.G4iSLtProof.impL`, `ISLFormula.impLRuleSchema`,
  `ISLFormula.isAdmissibleRule_impLRuleSchema`.
* Section 3, Figure 3 `\label{fig:adm}`, bottom block $({\to}{\to}\mathrm{LIL})$ and prose
  lines 669–670 (lines 647–650, 669–670) $\leftrightarrow$
  `ISLFormula.G4iSLtProof.impImpLInvLeftCons`, `ISLFormula.G4iSLtProof.impImpLInvLeft`,
  `ISLFormula.impImpLILRuleSchema`, `ISLFormula.isAdmissibleRule_impImpLILRuleSchema`.
* Section 3, Figure 3 `\label{fig:adm}`, bottom block $(\mathrm{Ctr})$ and prose lines 574,
  662, 670 (lines 652–655, 662, 670) $\leftrightarrow$ `ISLFormula.G4iSLtProof.ctrCons`,
  `ISLFormula.G4iSLtProof.ctr`, `ISLFormula.ctrRuleSchema`,
  `ISLFormula.isAdmissibleRule_ctrRuleSchema`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2309_00486

namespace ISLFormula

variable {α : Type u}

/-! ### Generalized Identity Rule $(\mathrm{Id})$ -/

namespace G4iSLtProof

private noncomputable def idConsAux :
    ∀ (n : ℕ) (φ : ISLFormula α), φ.weight ≤ n →
      ∀ (Γ : List (ISLFormula α)), G4iSLtProof (φ :: Γ) φ
  | 0, φ, h, _ => False.elim (by have := φ.one_le_weight; omega)
  | n + 1, .var p, _, Γ => .idP [] Γ p
  | n + 1, .bot, _, Γ => .botL [] Γ .bot
  | n + 1, .and ψ₁ ψ₂, h, Γ =>
    let d₁ := idConsAux n ψ₁ (by simp at h; omega) (ψ₂ :: Γ)
    let d₂ := (idConsAux n ψ₂ (by simp at h; omega) Γ).wknCons ψ₁
    .andL (Γ₀ := []) (.andR d₁ d₂)
  | n + 1, .or ψ₁ ψ₂, h, Γ =>
    let d₁ := .orR1 (idConsAux n ψ₁ (by have := ψ₂.one_le_weight; simp at h; omega) Γ)
    let d₂ := .orR2 (idConsAux n ψ₂ (by have := ψ₁.one_le_weight; simp at h; omega) Γ)
    .orL (Γ₀ := []) d₁ d₂
  | n + 1, .box ψ, h, Γ =>
    .sltR ((idConsAux n ψ (by simp at h; omega) (unboxContext Γ)).wknCons (.box ψ))
  | n + 1, .imp ψ₁ ψ₂, h, Γ =>
    .impR <|
      match ψ₁ with
      | .var p =>
        .impVarL (Γ₀ := [.var p]) List.mem_cons_self
          ((idConsAux n ψ₂ (by simp at h; omega) Γ).wknCons (.var p))
      | .bot => .botL [] (.imp .bot ψ₂ :: Γ) ψ₂
      | .and δ₁ δ₂ =>
        let e₀ := idConsAux n (.imp δ₁ (.imp δ₂ ψ₂)) (by simp at h ⊢; omega) Γ
        let e₁ := e₀.impRInv.impRInv.perm (List.Perm.swap δ₁ δ₂ _)
        .andImpL (Γ₀ := [.and δ₁ δ₂]) (.andL (Γ₀ := []) e₁)
      | .or δ₁ δ₂ =>
        let hw₁ : (ISLFormula.imp δ₁ ψ₂).weight ≤ n := by
          have := δ₂.one_le_weight; simp at h ⊢; omega
        let hw₂ : (ISLFormula.imp δ₂ ψ₂).weight ≤ n := by
          have := δ₁.one_le_weight; simp at h ⊢; omega
        let e₁ := (idConsAux n (.imp δ₁ ψ₂) hw₁ (.imp δ₂ ψ₂ :: Γ)).impRInv
        let e₂ := ((idConsAux n (.imp δ₂ ψ₂) hw₂ Γ).wknCons (.imp δ₁ ψ₂)).impRInv
        .orImpL (Γ₀ := [.or δ₁ δ₂]) (.orL (Γ₀ := []) e₁ e₂)
      | .imp δ₁ δ₂ =>
        let hw₁ : (ISLFormula.imp δ₁ δ₂).weight ≤ n := by
          have := ψ₂.one_le_weight; simp at h ⊢; omega
        let hw₂ : ψ₂.weight ≤ n := by simp at h; omega
        let e₁ := idConsAux n (.imp δ₁ δ₂) hw₁ (.imp δ₂ ψ₂ :: Γ)
        let e₂ := (idConsAux n ψ₂ hw₂ Γ).wknCons (.imp δ₁ δ₂)
        .impImpL (Γ₀ := [.imp δ₁ δ₂]) e₁ e₂
      | .box δ =>
        let e₁ := (idConsAux n δ (by simp at h; omega) (ψ₂ :: unboxContext Γ)).wknCons (.box δ)
        let e₂ := (idConsAux n ψ₂ (by simp at h; omega) Γ).wknCons (.box δ)
        .boxImpL (Γ₀ := [.box δ]) e₁ e₂

/-- Generalized identity rule $(\mathrm{Id})$ at the head of the antecedent context: for every
modal formula $\varphi$ and context $\Gamma$, construct a $\mathsf{G4iSLt}$ proof tree of
$\varphi, \Gamma \Rightarrow \varphi$. -/
noncomputable def idCons (φ : ISLFormula α) (Γ : List (ISLFormula α)) :
    G4iSLtProof (φ :: Γ) φ :=
  idConsAux φ.weight φ le_rfl Γ

/-- Generalized identity rule $(\mathrm{Id})$ at an arbitrary context split: construct a
$\mathsf{G4iSLt}$ proof tree of $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \varphi$. -/
noncomputable def idAt (φ : ISLFormula α) (Γ₀ Γ₁ : List (ISLFormula α)) :
    G4iSLtProof (Γ₀ ++ φ :: Γ₁) φ :=
  (idCons φ (Γ₀ ++ Γ₁)).perm List.perm_middle.symm

end G4iSLtProof

/-- Generalized identity rule $(\mathrm{Id})$ at the head of the antecedent context for
$\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.idCons (φ : ISLFormula α) (Γ : List (ISLFormula α)) :
    G4iSLtPrv (φ :: Γ) φ :=
  ⟨G4iSLtProof.idCons φ Γ⟩

/-- Generalized identity rule $(\mathrm{Id})$ at an arbitrary context split for
$\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.idAt (φ : ISLFormula α) (Γ₀ Γ₁ : List (ISLFormula α)) :
    G4iSLtPrv (Γ₀ ++ φ :: Γ₁) φ :=
  ⟨G4iSLtProof.idAt φ Γ₀ Γ₁⟩

/-! ### Traditional Left-Implication Rule $({\to}\mathrm{L})$ -/

namespace G4iSLtProof

private noncomputable def impLConsAux :
    ∀ (n : ℕ) {Γ : List (ISLFormula α)} {φ : ISLFormula α},
      φ.weight ≤ n → G4iSLtProof Γ φ →
      ∀ {ψ χ : ISLFormula α}, G4iSLtProof (ψ :: Γ) χ →
      G4iSLtProof (.imp φ ψ :: Γ) χ
  | 0, _, φ, h, _, _, _, _ => False.elim (by have := φ.one_le_weight; omega)
  | n + 1, _, _, h, d₁, ψ, χ, d₂ => by
    induction d₁ with
    | botL Δ₀ Δ₁ φ => exact .botL (.imp φ ψ :: Δ₀) Δ₁ χ
    | idP Δ₀ Δ₁ p => exact .impVarL (Γ₀ := []) (by simp) d₂
    | @andL Δ₀ Δ₁ α₁ α₂ φ _ ih =>
      exact .andL (Γ₀ := .imp φ ψ :: Δ₀) (ih h (d₂.andLInv (Γ₀ := ψ :: Δ₀)))
    | @andR Γ φ₁ φ₂ d₁₁ d₁₂ _ _ =>
      have hw₁ : φ₁.weight ≤ n := by simp at h; omega
      have hw₂ : φ₂.weight ≤ n := by simp at h; omega
      exact .andImpL (Γ₀ := []) (impLConsAux n hw₁ d₁₁ (impLConsAux n hw₂ d₁₂ d₂))
    | @orL Δ₀ Δ₁ α₁ α₂ φ _ _ ih₁ ih₂ =>
      exact .orL (Γ₀ := .imp φ ψ :: Δ₀)
        (ih₁ h (d₂.orLInvLeft (Γ₀ := ψ :: Δ₀)))
        (ih₂ h (d₂.orLInvRight (Γ₀ := ψ :: Δ₀)))
    | @orR1 Γ φ₁ φ₂ d₁₀ _ =>
      have hw₁ : φ₁.weight ≤ n := by have := φ₂.one_le_weight; simp at h; omega
      exact .orImpL (Γ₀ := []) ((impLConsAux n hw₁ d₁₀ d₂).wkn (Γ₀ := [.imp φ₁ ψ]) (.imp φ₂ ψ))
    | @orR2 Γ φ₁ φ₂ d₁₀ _ =>
      have hw₂ : φ₂.weight ≤ n := by have := φ₁.one_le_weight; simp at h; omega
      exact .orImpL (Γ₀ := []) ((impLConsAux n hw₂ d₁₀ d₂).wknCons (.imp φ₁ ψ))
    | @impVarL Δ₀ Δ₁ p α₁ φ hp _ ih =>
      exact .impVarL (Γ₀ := .imp φ ψ :: Δ₀) (by simp [hp]) (ih h (d₂.impVarLInv (Γ₀ := ψ :: Δ₀)))
    | @impR Γ φ₁ φ₂ d₁₀ _ =>
      exact .impImpL (Γ₀ := []) (.impR (d₁₀.wkn (Γ₀ := [φ₁]) (.imp φ₂ _))) d₂
    | @boxImpL Δ₀ Δ₁ α₁ α₂ φ d₁₁ _ _ ih₂ =>
      exact .boxImpL (Γ₀ := _ :: Δ₀)
        (d₁₁.wkn (Γ₀ := [.box α₁]) (.imp φ _))
        (ih₂ h (d₂.boxImpLInvRight (Γ₀ := _ :: Δ₀)))
    | @sltR Γ φ₀ d₁₀ _ =>
      exact .boxImpL (Γ₀ := []) (d₁₀.wkn (Γ₀ := [.box φ₀]) _) d₂
    | @andImpL Δ₀ Δ₁ α₁ α₂ α₃ φ _ ih =>
      exact .andImpL (Γ₀ := _ :: Δ₀) (ih h (d₂.andImpLInv (Γ₀ := _ :: Δ₀)))
    | @orImpL Δ₀ Δ₁ α₁ α₂ α₃ φ _ ih =>
      exact .orImpL (Γ₀ := _ :: Δ₀) (ih h (d₂.orImpLInv (Γ₀ := _ :: Δ₀)))
    | @impImpL Δ₀ Δ₁ α₁ α₂ α₃ φ d₁₁ _ _ ih₂ =>
      exact .impImpL (Γ₀ := _ :: Δ₀)
        (d₁₁.wknCons (.imp φ _))
        (ih₂ h (d₂.impImpLInvRight (Γ₀ := _ :: Δ₀)))

/-- Traditional left-implication rule $({\to}\mathrm{L})$ at the head of the antecedent context:
from $\Gamma \Rightarrow \varphi$ and $\psi, \Gamma \Rightarrow \chi$ construct a
$\mathsf{G4iSLt}$ proof tree of $\varphi \to \psi, \Gamma \Rightarrow \chi$. -/
noncomputable def impLCons {Γ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (d₁ : G4iSLtProof Γ φ) (d₂ : G4iSLtProof (ψ :: Γ) χ) :
    G4iSLtProof (.imp φ ψ :: Γ) χ :=
  impLConsAux φ.weight le_rfl d₁ d₂

/-- Traditional left-implication rule $({\to}\mathrm{L})$ at an arbitrary context split: from
$\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and $\Gamma_0, \psi, \Gamma_1 \Rightarrow \chi$
construct a $\mathsf{G4iSLt}$ proof tree of
$\Gamma_0, \varphi \to \psi, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def impL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (d₁ : G4iSLtProof (Γ₀ ++ Γ₁) φ) (d₂ : G4iSLtProof (Γ₀ ++ ψ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ .imp φ ψ :: Γ₁) χ :=
  (impLCons d₁ (d₂.perm List.perm_middle)).perm List.perm_middle.symm

end G4iSLtProof

/-- Traditional left-implication rule $({\to}\mathrm{L})$ at the head of the antecedent context
for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impLCons {Γ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (h₁ : G4iSLtPrv Γ φ) (h₂ : G4iSLtPrv (ψ :: Γ) χ) :
    G4iSLtPrv (.imp φ ψ :: Γ) χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.impLCons d₂⟩

/-- Traditional left-implication rule $({\to}\mathrm{L})$ at an arbitrary context split for
$\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impL {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ χ : ISLFormula α}
    (h₁ : G4iSLtPrv (Γ₀ ++ Γ₁) φ) (h₂ : G4iSLtPrv (Γ₀ ++ ψ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ .imp φ ψ :: Γ₁) χ :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨d₁.impL d₂⟩

/-! ### Left-Premise Pseudo-Invertibility Rule $({\to}{\to}\mathrm{LIL})$ -/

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

private theorem perm_triple_middle {β : Type u} (c₁ c₂ c₃ : β) (Γ₀ Γ₁ : List β) :
    ([c₁, c₂, c₃] ++ (Γ₀ ++ Γ₁)).Perm (Γ₀ ++ c₁ :: c₂ :: c₃ :: Γ₁) := by
  have h₃ : (c₃ :: (Γ₀ ++ Γ₁)).Perm (Γ₀ ++ c₃ :: Γ₁) := List.perm_middle.symm
  have h₂ : (c₂ :: c₃ :: (Γ₀ ++ Γ₁)).Perm (Γ₀ ++ c₂ :: c₃ :: Γ₁) :=
    (h₃.cons c₂).trans List.perm_middle.symm
  exact (h₂.cons c₁).trans List.perm_middle.symm

namespace G4iSLtProof

private noncomputable def impImpLInvLeftAux (φ ψ δ : ISLFormula α)
    {Δ : List (ISLFormula α)} {χ : ISLFormula α} (d : G4iSLtProof Δ χ) :
    ∀ {Γ : List (ISLFormula α)},
      (ISLFormula.imp (.imp φ ψ) δ :: Γ).Perm Δ →
      G4iSLtProof ([φ, .imp ψ δ, .imp ψ δ] ++ Γ) χ := by
  classical
  induction d with
  | botL Δ₀ Δ₁ χ =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, _⟩
    exact (botL [φ, .imp ψ δ, .imp ψ δ] Γ' χ).perm (hΓ.symm.append_left _)
  | idP Δ₀ Δ₁ p =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, _⟩
    exact (idP [φ, .imp ψ δ, .imp ψ δ] Γ' p).perm (hΓ.symm.append_left _)
  | @andL Δ₀ Δ₁ ψ₁ ψ₂ χ _ ih =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    exact (andL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) (ih (perm_step₂ hΔ))).perm
      (hΓ.symm.append_left _)
  | andR _ _ ih₁ ih₂ => intro Γ h; exact .andR (ih₁ h) (ih₂ h)
  | @orL Δ₀ Δ₁ ψ₁ ψ₂ χ _ _ ih₁ ih₂ =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    exact (orL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) (ih₁ (perm_step₁ hΔ))
      (ih₂ (perm_step₁ hΔ))).perm (hΓ.symm.append_left _)
  | orR1 _ ih => intro Γ h; exact .orR1 (ih h)
  | orR2 _ ih => intro Γ h; exact .orR2 (ih h)
  | @impVarL Δ₀ Δ₁ p ψ₁ χ hp _ ih =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    have hp' : .var p ∈ [φ, .imp ψ δ, .imp ψ δ] ++ Γ' :=
      List.mem_append_right _ (mem_of_perm_cons_ne hp hΔ nofun)
    exact (impVarL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) hp' (ih (perm_step₁ hΔ))).perm
      (hΓ.symm.append_left _)
  | @impR Δ ψ₁ ψ₂ _ ih =>
    intro Γ h
    let d₁' := ih ((List.Perm.swap ψ₁ (.imp (.imp φ ψ) δ) Γ).trans (h.cons ψ₁))
    exact .impR (d₁'.perm
      (List.perm_middle (a := ψ₁) (l₁ := [φ, .imp ψ δ, .imp ψ δ]) (l₂ := Γ)))
  | @boxImpL Δ₀ Δ₁ ψ₁ ψ₂ χ _ _ ih₁ ih₂ =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    have h₁ : (ISLFormula.imp (.imp φ ψ) δ :: .box ψ₁ :: ψ₂ :: unboxContext Γ').Perm
        (.box ψ₁ :: (unboxContext Δ₀ ++ ψ₂ :: unboxContext Δ₁)) :=
      perm_step_unbox hΔ
    let d₁' := (ih₁ h₁).unboxLPrefix.perm
      (List.perm_middle (a := ISLFormula.box ψ₁)
        (l₁ := unboxContext [φ, .imp ψ δ, .imp ψ δ]) (l₂ := ψ₂ :: unboxContext Γ'))
    exact (boxImpL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) d₁' (ih₂ (perm_step₁ hΔ))).perm
      (hΓ.symm.append_left _)
  | @sltR Δ ψ₁ _ ih =>
    intro Γ h
    have h₁ : (ISLFormula.imp (.imp φ ψ) δ :: .box ψ₁ :: unboxContext Γ).Perm
        (.box ψ₁ :: unboxContext Δ) := by
      have hmap : (ISLFormula.imp (.imp φ ψ) δ :: unboxContext Γ).Perm (unboxContext Δ) := by
        simpa [unboxContext_def] using h.map unbox
      exact (List.Perm.swap (.box ψ₁) (.imp (.imp φ ψ) δ) (unboxContext Γ)).trans
        (hmap.cons (.box ψ₁))
    have h₂ : (unboxContext [φ, .imp ψ δ, .imp ψ δ] ++ ISLFormula.box ψ₁ :: unboxContext Γ).Perm
        (ISLFormula.box ψ₁ :: unboxContext ([φ, .imp ψ δ, .imp ψ δ] ++ Γ)) := by
      rw [unboxContext_append]
      exact List.perm_middle (a := ISLFormula.box ψ₁)
        (l₁ := unboxContext [φ, .imp ψ δ, .imp ψ δ]) (l₂ := unboxContext Γ)
    exact .sltR ((ih h₁).unboxLPrefix.perm h₂)
  | @andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ _ ih =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    exact (andImpL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) (ih (perm_step₁ hΔ))).perm
      (hΓ.symm.append_left _)
  | @orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ _ ih =>
    intro Γ h; rcases splitOfPermConsNe h nofun with ⟨Γ', hΓ, hΔ⟩
    exact (orImpL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) (ih (perm_step₂ hΔ))).perm
      (hΓ.symm.append_left _)
  | @impImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ χ d₁ d₂ ih₁ ih₂ =>
    intro Γ h
    by_cases hab : ISLFormula.imp (.imp φ ψ) δ = .imp (.imp ψ₁ ψ₂) ψ₃
    · cases hab
      have hΓ : (Δ₀ ++ Δ₁).Perm Γ := (h.trans List.perm_middle).cons_inv.symm
      let e₁ := (d₁.perm (List.perm_middle.trans (hΓ.cons (.imp ψ δ)))).impRInv
      let f₁ := d₂.perm (List.perm_middle.trans (hΓ.cons δ))
      let f₂ := (f₁.wkn (Γ₀ := [δ]) (.imp ψ δ)).wkn (Γ₀ := [δ]) φ
      exact (e₁.impLCons f₂).perm (List.Perm.swap φ (.imp ψ δ) (.imp ψ δ :: Γ))
    · rcases splitOfPermConsNe h hab with ⟨Γ', hΓ, hΔ⟩
      exact (impImpL (Γ₀ := [φ, .imp ψ δ, .imp ψ δ]) (ih₁ (perm_step₁ hΔ))
        (ih₂ (perm_step₁ hΔ))).perm (hΓ.symm.append_left _)

/-- Left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$ at the head of the
antecedent context: from $(\varphi \to \psi) \to \delta, \Gamma \Rightarrow \chi$ construct a
$\mathsf{G4iSLt}$ proof tree of
$\varphi, \psi \to \delta, \psi \to \delta, \Gamma \Rightarrow \chi$. -/
noncomputable def impImpLInvLeftCons {Γ : List (ISLFormula α)} {φ ψ δ χ : ISLFormula α}
    (d : G4iSLtProof (.imp (.imp φ ψ) δ :: Γ) χ) :
    G4iSLtProof (φ :: .imp ψ δ :: .imp ψ δ :: Γ) χ :=
  impImpLInvLeftAux φ ψ δ d List.Perm.rfl

/-- Left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$ at an arbitrary context
split: from $\Gamma_0, (\varphi \to \psi) \to \delta, \Gamma_1 \Rightarrow \chi$ construct a
$\mathsf{G4iSLt}$ proof tree of
$\Gamma_0, \varphi, \psi \to \delta, \psi \to \delta, \Gamma_1 \Rightarrow \chi$. -/
noncomputable def impImpLInvLeft {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ δ χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁) χ) :
    G4iSLtProof (Γ₀ ++ φ :: .imp ψ δ :: .imp ψ δ :: Γ₁) χ :=
  (impImpLInvLeftAux φ ψ δ d List.perm_middle.symm).perm
    (perm_triple_middle φ (.imp ψ δ) (.imp ψ δ) Γ₀ Γ₁)

end G4iSLtProof

/-- Left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$ at the head of the
antecedent context for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impImpLInvLeftCons {Γ : List (ISLFormula α)} {φ ψ δ χ : ISLFormula α}
    (hprv : G4iSLtPrv (.imp (.imp φ ψ) δ :: Γ) χ) :
    G4iSLtPrv (φ :: .imp ψ δ :: .imp ψ δ :: Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.impImpLInvLeftCons⟩

/-- Left-premise pseudo-invertibility rule $({\to}{\to}\mathrm{LIL})$ at an arbitrary context
split for $\mathsf{G4iSLt}$ provability. -/
theorem G4iSLtPrv.impImpLInvLeft {Γ₀ Γ₁ : List (ISLFormula α)} {φ ψ δ χ : ISLFormula α}
    (hprv : G4iSLtPrv (Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁) χ) :
    G4iSLtPrv (Γ₀ ++ φ :: .imp ψ δ :: .imp ψ δ :: Γ₁) χ :=
  let ⟨d⟩ := hprv; ⟨d.impImpLInvLeft⟩

/-! ### Contraction Rule $(\mathrm{Ctr})$ -/

private theorem exists_split_of_perm_cons₂_ne {β : Type u} {φ b : β} {Γ Δ₀ Δ₁ : List β}
    (h : (φ :: φ :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hne : φ ≠ b) :
    ∃ Γ' : List β, Γ.Perm (b :: Γ') ∧ (Δ₀ ++ Δ₁).Perm (φ :: φ :: Γ') := by
  rcases exists_split_of_perm_cons_ne h hne with ⟨M, hM₁, hM₂⟩
  rcases exists_split_of_perm_cons_ne (Δ₀ := []) hM₁ hne with ⟨Γ', hΓ', hM⟩
  exact ⟨Γ', hΓ', hM₂.trans (hM.cons φ)⟩

private noncomputable def splitOfPermCons₂Ne {β : Type u} {φ b : β} {Γ Δ₀ Δ₁ : List β}
    (h : (φ :: φ :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (hne : φ ≠ b) :
    Σ' Γ' : List β, Γ.Perm (b :: Γ') ∧ (Δ₀ ++ Δ₁).Perm (φ :: φ :: Γ') :=
  let hsplit := exists_split_of_perm_cons₂_ne h hne
  ⟨hsplit.choose, hsplit.choose_spec⟩

private theorem perm_of_perm_cons₂_eq {β : Type u} {φ b : β} {Γ Δ₀ Δ₁ : List β}
    (h : (φ :: φ :: Γ).Perm (Δ₀ ++ b :: Δ₁)) (heq : φ = b) :
    (φ :: Γ).Perm (Δ₀ ++ Δ₁) := by
  subst heq
  exact (h.trans List.perm_middle).cons_inv

private theorem perm_step₂_one {β : Type u} {φ c : β} {Δ₀ Δ₁ Γ' : List β}
    (h : (Δ₀ ++ Δ₁).Perm (φ :: φ :: Γ')) :
    (φ :: φ :: c :: Γ').Perm (Δ₀ ++ c :: Δ₁) :=
  ((List.Perm.swap c φ Γ').cons φ).trans
    ((List.Perm.swap c φ (φ :: Γ')).trans ((h.symm.cons c).trans List.perm_middle.symm))

private theorem perm_step₂_two {β : Type u} {φ c₁ c₂ : β} {Δ₀ Δ₁ Γ' : List β}
    (h : (Δ₀ ++ Δ₁).Perm (φ :: φ :: Γ')) :
    (φ :: φ :: c₁ :: c₂ :: Γ').Perm (Δ₀ ++ c₁ :: c₂ :: Δ₁) :=
  perm_step₂_one (perm_step₂_one h).symm

private theorem perm_step₂_unbox {φ ψ₁ ψ₂ : ISLFormula α} {Δ₀ Δ₁ Γ' : List (ISLFormula α)}
    (h : (Δ₀ ++ Δ₁).Perm (φ :: φ :: Γ')) :
    (φ.unbox :: φ.unbox :: .box ψ₁ :: ψ₂ :: unboxContext Γ').Perm
      (.box ψ₁ :: (unboxContext Δ₀ ++ ψ₂ :: unboxContext Δ₁)) := by
  have hunbox :
      (unboxContext Δ₀ ++ unboxContext Δ₁).Perm (φ.unbox :: φ.unbox :: unboxContext Γ') := by
    simpa [unboxContext_def] using h.map unbox
  have h₁ :
      (ISLFormula.box ψ₁ :: φ.unbox :: φ.unbox :: ψ₂ :: unboxContext Γ').Perm
        (.box ψ₁ :: (unboxContext Δ₀ ++ ψ₂ :: unboxContext Δ₁)) :=
    (perm_step₂_one hunbox).cons (.box ψ₁)
  exact ((List.Perm.swap (.box ψ₁) φ.unbox (ψ₂ :: unboxContext Γ')).cons φ.unbox).trans
    ((List.Perm.swap (.box ψ₁) φ.unbox (φ.unbox :: ψ₂ :: unboxContext Γ')).trans h₁)

private theorem perm_prin_one {β : Type u} {φ c : β} {Γ Δ₀ Δ₁ : List β}
    (hΓ : (φ :: Γ).Perm (Δ₀ ++ Δ₁)) :
    (Δ₀ ++ c :: Δ₁).Perm (φ :: c :: Γ) :=
  List.perm_middle.trans ((hΓ.symm.cons c).trans (List.Perm.swap φ c Γ))

private theorem perm_prin_two {β : Type u} {φ c₁ c₂ : β} {Γ Δ₀ Δ₁ : List β}
    (hΓ : (φ :: Γ).Perm (Δ₀ ++ Δ₁)) :
    (Δ₀ ++ c₁ :: c₂ :: Δ₁).Perm (φ :: c₁ :: c₂ :: Γ) := by
  have h1 : (Δ₀ ++ c₁ :: c₂ :: Δ₁).Perm (c₁ :: (Δ₀ ++ c₂ :: Δ₁)) := List.perm_middle
  have h2 : (c₁ :: (Δ₀ ++ c₂ :: Δ₁)).Perm (c₁ :: c₂ :: (Δ₀ ++ Δ₁)) :=
    List.perm_middle.cons c₁
  have h3 : (c₁ :: c₂ :: (Δ₀ ++ Δ₁)).Perm (c₁ :: c₂ :: φ :: Γ) :=
    (hΓ.symm.cons c₂).cons c₁
  have h4 : (c₁ :: c₂ :: φ :: Γ).Perm (φ :: c₁ :: c₂ :: Γ) :=
    ((List.Perm.swap φ c₂ Γ).cons c₁).trans (List.Perm.swap φ c₁ (c₂ :: Γ))
  exact h1.trans (h2.trans (h3.trans h4))

private theorem perm_interleave₂ {β : Type u} (c₁ c₂ : β) (Γ : List β) :
    (c₁ :: c₂ :: c₁ :: c₂ :: Γ).Perm (c₁ :: c₁ :: c₂ :: c₂ :: Γ) :=
  (List.Perm.swap c₁ c₂ (c₂ :: Γ)).cons c₁

private theorem mem_cons_of_mem_perm_cons₂ {β : Type u} {x φ : β} {Δ Γ' : List β}
    (hx : x ∈ Δ) (hperm : Δ.Perm (φ :: φ :: Γ')) : x ∈ φ :: Γ' := by
  rcases List.mem_cons.mp (hperm.subset hx) with rfl | hmem
  · exact List.mem_cons_self
  · exact hmem

private noncomputable def splitOfMem {β : Type u} {a : β} {Γ : List β} (ha : a ∈ Γ) :
    Σ' (Γ₀ Γ₁ : List β), Γ = Γ₀ ++ a :: Γ₁ :=
  let h := List.append_of_mem ha
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

private theorem perm_ctr_split {β : Type u} (Γ₀ Γ₁ Γ₂ : List β) (φ : β) :
    (Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂).Perm (φ :: φ :: (Γ₀ ++ Γ₁ ++ Γ₂)) := by
  have h₁ : ((Γ₀ ++ φ :: Γ₁) ++ φ :: Γ₂).Perm (φ :: ((Γ₀ ++ φ :: Γ₁) ++ Γ₂)) :=
    List.perm_middle
  have h₂ : ((Γ₀ ++ φ :: Γ₁) ++ Γ₂).Perm (φ :: (Γ₀ ++ Γ₁ ++ Γ₂)) := by
    simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle (a := φ) (l₁ := Γ₀) (l₂ := Γ₁ ++ Γ₂)
  exact h₁.trans (h₂.cons φ)

private theorem perm_ctr_unsplit {β : Type u} (Γ₀ Γ₁ Γ₂ : List β) (φ : β) :
    (φ :: (Γ₀ ++ Γ₁ ++ Γ₂)).Perm (Γ₀ ++ φ :: Γ₁ ++ Γ₂) := by
  simp only [List.append_assoc, List.cons_append]
  exact (List.perm_middle (a := φ) (l₁ := Γ₀) (l₂ := Γ₁ ++ Γ₂)).symm

private theorem perm_swap_one_two {β : Type u} (a b : β) (Γ : List β) :
    (a :: b :: b :: Γ).Perm (b :: b :: a :: Γ) :=
  (List.Perm.swap b a (b :: Γ)).trans ((List.Perm.swap b a Γ).cons b)

namespace G4iSLtProof

private noncomputable def ctrAuxHeight {w : ℕ}
    (pih : ∀ {ψ : ISLFormula α} {Γ : List (ISLFormula α)} {χ : ISLFormula α},
      ψ.weight ≤ w → G4iSLtProof (ψ :: ψ :: Γ) χ → G4iSLtProof (ψ :: Γ) χ) :
    ∀ (h : ℕ) {Δ : List (ISLFormula α)} {χ : ISLFormula α}
      (d : G4iSLtProof Δ χ) {φ : ISLFormula α} {Γ : List (ISLFormula α)},
      φ.weight ≤ w + 1 → d.height ≤ h → (φ :: φ :: Γ).Perm Δ →
      G4iSLtProof (φ :: Γ) χ
  | 0, _, _, d, _, _, _, hh, _ => False.elim (by have := d.one_le_height; omega)
  | h + 1, Δ, χ, d, φ, Γ, hw, hh, hperm => by
    classical
    cases d with
    | botL Δ₀ Δ₁ _ =>
      by_cases hφ : φ = .bot
      · subst hφ; exact .botL [] Γ χ
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, _⟩
        exact (botL [φ] Γ' χ).perm (hΓ.symm.cons φ)
    | idP Δ₀ Δ₁ p =>
      by_cases hφ : φ = .var p
      · subst hφ; exact .idP [] Γ p
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, _⟩
        exact (idP [φ] Γ' p).perm (hΓ.symm.cons φ)
    | andR d₁ d₂ =>
      exact .andR
        (ctrAuxHeight pih h d₁ hw (by simp at hh; omega) hperm)
        (ctrAuxHeight pih h d₂ hw (by simp at hh; omega) hperm)
    | orR1 d₁ =>
      exact .orR1 (ctrAuxHeight pih h d₁ hw (by simp at hh; omega) hperm)
    | orR2 d₁ =>
      exact .orR2 (ctrAuxHeight pih h d₁ hw (by simp at hh; omega) hperm)
    | @impR _ ψ₁ ψ₂ d₁ =>
      have h₁ : (φ :: φ :: ψ₁ :: Γ).Perm (ψ₁ :: Δ) :=
        ((List.Perm.swap ψ₁ φ Γ).cons φ).trans
          ((List.Perm.swap ψ₁ φ (φ :: Γ)).trans (hperm.cons ψ₁))
      let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) h₁
      exact .impR (e₁.perm (List.Perm.swap ψ₁ φ Γ))
    | @sltR _ ψ d₁ =>
      have h₁ : (φ.unbox :: φ.unbox :: .box ψ :: unboxContext Γ).Perm
          (.box ψ :: unboxContext Δ) := by
        have hmap : (φ.unbox :: φ.unbox :: unboxContext Γ).Perm (unboxContext Δ) := by
          simpa [unboxContext_def] using hperm.map unbox
        exact ((List.Perm.swap (.box ψ) φ.unbox (unboxContext Γ)).cons φ.unbox).trans
          ((List.Perm.swap (.box ψ) φ.unbox (φ.unbox :: unboxContext Γ)).trans
            (hmap.cons (.box ψ)))
      let e₁ := ctrAuxHeight pih h d₁ (φ.weight_unbox_le.trans hw) (by simp at hh; omega) h₁
      exact .sltR (e₁.perm (List.Perm.swap (.box ψ) φ.unbox (unboxContext Γ)))
    | @andL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁ =>
      by_cases hφ : φ = .and ψ₁ ψ₂
      · subst hφ
        have hΓ : (ISLFormula.and ψ₁ ψ₂ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₁ : ψ₁.weight ≤ w := by simp at hw; omega
        have hw₂ : ψ₂.weight ≤ w := by simp at hw; omega
        let e₀ : G4iSLtProof (ψ₁ :: ψ₂ :: ψ₁ :: ψ₂ :: Γ) χ :=
          (d₁.perm (perm_prin_two hΓ)).andLInv (Γ₀ := [])
        let e₁ := e₀.perm (perm_interleave₂ ψ₁ ψ₂ Γ)
        let e₂ := (pih hw₁ e₁).perm (perm_swap_one_two ψ₁ ψ₂ Γ)
        exact .andL (Γ₀ := []) ((pih hw₂ e₂).perm (List.Perm.swap ψ₁ ψ₂ Γ))
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_two hΔ)
        exact (andL (Γ₀ := [φ]) e₁).perm (hΓ.symm.cons φ)
    | @orL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁ d₂ =>
      by_cases hφ : φ = .or ψ₁ ψ₂
      · subst hφ
        have hΓ : (ISLFormula.or ψ₁ ψ₂ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₁ : ψ₁.weight ≤ w := by have := ψ₂.one_le_weight; simp at hw; omega
        have hw₂ : ψ₂.weight ≤ w := by have := ψ₁.one_le_weight; simp at hw; omega
        let e₁ := pih hw₁ ((d₁.perm (perm_prin_one hΓ)).orLInvLeft (Γ₀ := []))
        let e₂ := pih hw₂ ((d₂.perm (perm_prin_one hΓ)).orLInvRight (Γ₀ := []))
        exact .orL (Γ₀ := []) e₁ e₂
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        let e₂ := ctrAuxHeight pih h d₂ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        exact (orL (Γ₀ := [φ]) e₁ e₂).perm (hΓ.symm.cons φ)
    | @impVarL Δ₀ Δ₁ p ψ₁ _ hp d₁ =>
      by_cases hφ : φ = .imp (.var p) ψ₁
      · subst hφ
        have hΓ : (ISLFormula.imp (.var p) ψ₁ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hp' : .var p ∈ [] ++ Γ := mem_of_perm_cons_ne hp hΓ.symm nofun
        have hw₁ : ψ₁.weight ≤ w := by simp at hw; omega
        let e₁ := pih hw₁ ((d₁.perm (perm_prin_one hΓ)).impVarLInv (Γ₀ := []))
        exact .impVarL (Γ₀ := []) hp' e₁
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        have hp' : .var p ∈ [φ] ++ Γ' := mem_cons_of_mem_perm_cons₂ hp hΔ
        let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        exact (impVarL (Γ₀ := [φ]) hp' e₁).perm (hΓ.symm.cons φ)
    | @boxImpL Δ₀ Δ₁ ψ₁ ψ₂ _ d₁ d₂ =>
      by_cases hφ : φ = .imp (.box ψ₁) ψ₂
      · subst hφ
        have hΓ : (ISLFormula.imp (.box ψ₁) ψ₂ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₂ : ψ₂.weight ≤ w := by simp at hw; omega
        have hunbox : (ISLFormula.imp (.box ψ₁) ψ₂ :: unboxContext Γ).Perm
            (unboxContext Δ₀ ++ unboxContext Δ₁) := by
          simpa [unboxContext_def] using hΓ.map unbox
        let f₁ : G4iSLtProof (.box ψ₁ :: ψ₂ :: ψ₂ :: unboxContext Γ) ψ₁ :=
          (d₁.perm ((perm_prin_one hunbox).cons (.box ψ₁))).boxImpLInvRight (Γ₀ := [.box ψ₁])
        let f₂ := f₁.perm (perm_swap_one_two (.box ψ₁) ψ₂ (unboxContext Γ))
        let f₃ := (pih hw₂ f₂).perm (List.Perm.swap (.box ψ₁) ψ₂ (unboxContext Γ))
        let e₂ := pih hw₂ ((d₂.perm (perm_prin_one hΓ)).boxImpLInvRight (Γ₀ := []))
        exact .boxImpL (Γ₀ := []) f₃ e₂
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let f₁ := (ctrAuxHeight pih h d₁ (φ.weight_unbox_le.trans hw) (by simp at hh; omega)
          (perm_step₂_unbox hΔ)).perm
          (List.Perm.swap (.box ψ₁) φ.unbox (ψ₂ :: unboxContext Γ'))
        let e₂ := ctrAuxHeight pih h d₂ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        exact (boxImpL (Γ₀ := [φ]) f₁ e₂).perm (hΓ.symm.cons φ)
    | @andImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁ =>
      by_cases hφ : φ = .imp (.and ψ₁ ψ₂) ψ₃
      · subst hφ
        have hΓ : (ISLFormula.imp (.and ψ₁ ψ₂) ψ₃ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₁ : (ISLFormula.imp ψ₁ (.imp ψ₂ ψ₃)).weight ≤ w := by
          simp at hw ⊢; omega
        let e₁ := pih hw₁ ((d₁.perm (perm_prin_one hΓ)).andImpLInv (Γ₀ := []))
        exact .andImpL (Γ₀ := []) e₁
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        exact (andImpL (Γ₀ := [φ]) e₁).perm (hΓ.symm.cons φ)
    | @orImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁ =>
      by_cases hφ : φ = .imp (.or ψ₁ ψ₂) ψ₃
      · subst hφ
        have hΓ : (ISLFormula.imp (.or ψ₁ ψ₂) ψ₃ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₁ : (ISLFormula.imp ψ₁ ψ₃).weight ≤ w := by
          have := ψ₂.one_le_weight; simp at hw ⊢; omega
        have hw₂ : (ISLFormula.imp ψ₂ ψ₃).weight ≤ w := by
          have := ψ₁.one_le_weight; simp at hw ⊢; omega
        let e₀ : G4iSLtProof (.imp ψ₁ ψ₃ :: .imp ψ₂ ψ₃ :: .imp ψ₁ ψ₃ :: .imp ψ₂ ψ₃ :: Γ) χ :=
          (d₁.perm (perm_prin_two hΓ)).orImpLInv (Γ₀ := [])
        let e₁ := e₀.perm (perm_interleave₂ (.imp ψ₁ ψ₃) (.imp ψ₂ ψ₃) Γ)
        let e₂ := (pih hw₁ e₁).perm (perm_swap_one_two (.imp ψ₁ ψ₃) (.imp ψ₂ ψ₃) Γ)
        exact .orImpL (Γ₀ := [])
          ((pih hw₂ e₂).perm (List.Perm.swap (.imp ψ₁ ψ₃) (.imp ψ₂ ψ₃) Γ))
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let e₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_two hΔ)
        exact (orImpL (Γ₀ := [φ]) e₁).perm (hΓ.symm.cons φ)
    | @impImpL Δ₀ Δ₁ ψ₁ ψ₂ ψ₃ _ d₁ d₂ =>
      by_cases hφ : φ = .imp (.imp ψ₁ ψ₂) ψ₃
      · subst hφ
        have hΓ : (ISLFormula.imp (.imp ψ₁ ψ₂) ψ₃ :: Γ).Perm (Δ₀ ++ Δ₁) :=
          perm_of_perm_cons₂_eq hperm rfl
        have hw₁ : ψ₁.weight ≤ w := by simp at hw; omega
        have hw₂₃ : (ISLFormula.imp ψ₂ ψ₃).weight ≤ w := by
          have := ψ₁.one_le_weight; simp at hw ⊢; omega
        have hw₃ : ψ₃.weight ≤ w := by simp at hw; omega
        let f₁ := (d₁.perm (perm_prin_one hΓ)).impRInv.impImpLInvLeft (Γ₀ := [ψ₁])
        let f₂ := pih hw₂₃ (pih hw₂₃ (pih hw₁ f₁).impR)
        let e₂ := pih hw₃ ((d₂.perm (perm_prin_one hΓ)).impImpLInvRight (Γ₀ := []))
        exact .impImpL (Γ₀ := []) f₂ e₂
      · rcases splitOfPermCons₂Ne hperm hφ with ⟨Γ', hΓ, hΔ⟩
        let f₁ := ctrAuxHeight pih h d₁ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        let e₂ := ctrAuxHeight pih h d₂ hw (by simp at hh; omega) (perm_step₂_one hΔ)
        exact (impImpL (Γ₀ := [φ]) f₁ e₂).perm (hΓ.symm.cons φ)

private noncomputable def ctrAux :
    ∀ (w : ℕ) {φ : ISLFormula α} {Γ : List (ISLFormula α)} {χ : ISLFormula α},
      φ.weight ≤ w → G4iSLtProof (φ :: φ :: Γ) χ → G4iSLtProof (φ :: Γ) χ
  | 0, φ, _, _, hw, _ => False.elim (by have := φ.one_le_weight; omega)
  | w + 1, _, _, _, hw, d => ctrAuxHeight (@ctrAux w) d.height d hw le_rfl List.Perm.rfl

/-- Contraction rule $(\mathrm{Ctr})$ at the head of the antecedent context: from
$\varphi, \varphi, \Gamma \Rightarrow \chi$ construct a $\mathsf{G4iSLt}$ proof tree of
$\varphi, \Gamma \Rightarrow \chi$. -/
noncomputable def ctrCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d : G4iSLtProof (φ :: φ :: Γ) χ) : G4iSLtProof (φ :: Γ) χ :=
  ctrAux φ.weight le_rfl d

/-- Contraction rule $(\mathrm{Ctr})$ across arbitrary context splits: from
$\Gamma_0, \varphi, \Gamma_1, \varphi, \Gamma_2 \Rightarrow \chi$ construct a $\mathsf{G4iSLt}$
proof tree of $\Gamma_0, \varphi, \Gamma_1, \Gamma_2 \Rightarrow \chi$. -/
noncomputable def ctr {Γ₀ Γ₁ Γ₂ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (d : G4iSLtProof (Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂) χ) :
    G4iSLtProof (Γ₀ ++ φ :: Γ₁ ++ Γ₂) χ :=
  (d.perm (perm_ctr_split Γ₀ Γ₁ Γ₂ φ)).ctrCons.perm (perm_ctr_unsplit Γ₀ Γ₁ Γ₂ φ)

/-- Membership-based contraction on $\mathsf{G4iSLt}$ proof trees: if $\varphi \in \Gamma$, then
from $\varphi, \Gamma \Rightarrow \chi$ construct a $\mathsf{G4iSLt}$ proof tree of
$\Gamma \Rightarrow \chi$. -/
noncomputable def ctrMem {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (hφ : φ ∈ Γ) (d : G4iSLtProof (φ :: Γ) χ) : G4iSLtProof Γ χ := by
  rcases splitOfMem hφ with ⟨Γ₀, Γ₁, rfl⟩
  exact (d.perm (List.perm_middle.cons φ)).ctrCons.perm List.perm_middle.symm

end G4iSLtProof

/-- Contraction rule $(\mathrm{Ctr})$ at the head of the antecedent context for $\mathsf{G4iSLt}$
provability. -/
theorem G4iSLtPrv.ctrCons {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (hprv : G4iSLtPrv (φ :: φ :: Γ) χ) : G4iSLtPrv (φ :: Γ) χ :=
  let ⟨d⟩ := hprv; ⟨d.ctrCons⟩

/-- Contraction rule $(\mathrm{Ctr})$ across arbitrary context splits for $\mathsf{G4iSLt}$
provability. -/
theorem G4iSLtPrv.ctr {Γ₀ Γ₁ Γ₂ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (hprv : G4iSLtPrv (Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂) χ) :
    G4iSLtPrv (Γ₀ ++ φ :: Γ₁ ++ Γ₂) χ :=
  let ⟨d⟩ := hprv; ⟨d.ctr⟩

/-- Membership-based contraction for $\mathsf{G4iSLt}$ provability: if $\varphi \in \Gamma$ and
$\varphi, \Gamma \Rightarrow \chi$ is provable, then $\Gamma \Rightarrow \chi$ is provable. -/
theorem G4iSLtPrv.ctrMem {Γ : List (ISLFormula α)} {φ χ : ISLFormula α}
    (hφ : φ ∈ Γ) (hprv : G4iSLtPrv (φ :: Γ) χ) : G4iSLtPrv Γ χ :=
  let ⟨d⟩ := hprv; ⟨d.ctrMem hφ⟩

/-! ### Rule Schemas and Admissibility Theorems -/

/-- The generalized identity rule schema $(\mathrm{Id})$ consisting of initial rule instances
with empty premise list and conclusion $\Gamma_0, \varphi, \Gamma_1 \Rightarrow \varphi$. -/
def idRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ : ISLFormula α),
      r = ⟨[], (Γ₀ ++ φ :: Γ₁, φ)⟩ }

theorem idRuleSchema_def :
    (@idRuleSchema α) =
      { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ : ISLFormula α),
          r = ⟨[], (Γ₀ ++ φ :: Γ₁, φ)⟩ } := by rfl

@[simp]
theorem mem_idRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ (@idRuleSchema α) ↔
      ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ : ISLFormula α),
        r = ⟨[], (Γ₀ ++ φ :: Γ₁, φ)⟩ := by rfl

/-- The generalized identity rule schema $(\mathrm{Id})$ is admissible in $\mathsf{G4iSLt}$. -/
theorem isAdmissibleRule_idRuleSchema : IsAdmissibleRule (@idRuleSchema α) := by
  rw [isAdmissibleRule_def]
  rintro _ ⟨Γ₀, Γ₁, φ, rfl⟩ _
  exact G4iSLtPrv.idAt φ Γ₀ Γ₁

/-- The traditional left-implication rule schema $({\to}\mathrm{L})$ with premises
$\Gamma_0, \Gamma_1 \Rightarrow \varphi$ and $\Gamma_0, \psi, \Gamma_1 \Rightarrow \chi$ and
conclusion $\Gamma_0, \varphi \to \psi, \Gamma_1 \Rightarrow \chi$. -/
def impLRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
      r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ ψ :: Γ₁, χ)], (Γ₀ ++ .imp φ ψ :: Γ₁, χ)⟩ }

theorem impLRuleSchema_def :
    (@impLRuleSchema α) =
      { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
          r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ ψ :: Γ₁, χ)], (Γ₀ ++ .imp φ ψ :: Γ₁, χ)⟩ } := by rfl

@[simp]
theorem mem_impLRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ (@impLRuleSchema α) ↔
      ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ χ : ISLFormula α),
        r = ⟨[(Γ₀ ++ Γ₁, φ), (Γ₀ ++ ψ :: Γ₁, χ)], (Γ₀ ++ .imp φ ψ :: Γ₁, χ)⟩ := by rfl

/-- The traditional left-implication rule schema $({\to}\mathrm{L})$ is admissible in
$\mathsf{G4iSLt}$. -/
theorem isAdmissibleRule_impLRuleSchema : IsAdmissibleRule (@impLRuleSchema α) := by
  rw [isAdmissibleRule_def]
  rintro _ ⟨Γ₀, Γ₁, φ, ψ, χ, rfl⟩ hprem
  exact G4iSLtPrv.impL
    (hprem (Γ₀ ++ Γ₁, φ) (by simp))
    (hprem (Γ₀ ++ ψ :: Γ₁, χ) (by simp))

/-- The left-premise pseudo-invertibility rule schema $({\to}{\to}\mathrm{LIL})$ with premise
$\Gamma_0, (\varphi \to \psi) \to \delta, \Gamma_1 \Rightarrow \chi$ and conclusion
$\Gamma_0, \varphi, \psi \to \delta, \psi \to \delta, \Gamma_1 \Rightarrow \chi$. -/
def impImpLILRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ δ χ : ISLFormula α),
      r = ⟨[(Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁, χ)],
        (Γ₀ ++ φ :: .imp ψ δ :: .imp ψ δ :: Γ₁, χ)⟩ }

theorem impImpLILRuleSchema_def :
    (@impImpLILRuleSchema α) =
      { r | ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ δ χ : ISLFormula α),
          r = ⟨[(Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁, χ)],
            (Γ₀ ++ φ :: .imp ψ δ :: .imp ψ δ :: Γ₁, χ)⟩ } := by rfl

@[simp]
theorem mem_impImpLILRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ (@impImpLILRuleSchema α) ↔
      ∃ (Γ₀ Γ₁ : List (ISLFormula α)) (φ ψ δ χ : ISLFormula α),
        r = ⟨[(Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁, χ)],
          (Γ₀ ++ φ :: .imp ψ δ :: .imp ψ δ :: Γ₁, χ)⟩ := by rfl

/-- The left-premise pseudo-invertibility rule schema $({\to}{\to}\mathrm{LIL})$ is admissible in
$\mathsf{G4iSLt}$. -/
theorem isAdmissibleRule_impImpLILRuleSchema : IsAdmissibleRule (@impImpLILRuleSchema α) := by
  rw [isAdmissibleRule_def]
  rintro _ ⟨Γ₀, Γ₁, φ, ψ, δ, χ, rfl⟩ hprem
  exact G4iSLtPrv.impImpLInvLeft (hprem (Γ₀ ++ .imp (.imp φ ψ) δ :: Γ₁, χ) (by simp))

/-- The contraction rule schema $(\mathrm{Ctr})$ with premise
$\Gamma_0, \varphi, \Gamma_1, \varphi, \Gamma_2 \Rightarrow \chi$ and conclusion
$\Gamma_0, \varphi, \Gamma_1, \Gamma_2 \Rightarrow \chi$. -/
def ctrRuleSchema : SequentRuleSchema α :=
  { r | ∃ (Γ₀ Γ₁ Γ₂ : List (ISLFormula α)) (φ χ : ISLFormula α),
      r = ⟨[(Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂, χ)], (Γ₀ ++ φ :: Γ₁ ++ Γ₂, χ)⟩ }

theorem ctrRuleSchema_def :
    (@ctrRuleSchema α) =
      { r | ∃ (Γ₀ Γ₁ Γ₂ : List (ISLFormula α)) (φ χ : ISLFormula α),
          r = ⟨[(Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂, χ)], (Γ₀ ++ φ :: Γ₁ ++ Γ₂, χ)⟩ } := by rfl

@[simp]
theorem mem_ctrRuleSchema_iff {r : SequentRuleInstance α} :
    r ∈ (@ctrRuleSchema α) ↔
      ∃ (Γ₀ Γ₁ Γ₂ : List (ISLFormula α)) (φ χ : ISLFormula α),
        r = ⟨[(Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂, χ)], (Γ₀ ++ φ :: Γ₁ ++ Γ₂, χ)⟩ := by rfl

/-- The contraction rule schema $(\mathrm{Ctr})$ is admissible in $\mathsf{G4iSLt}$. -/
theorem isAdmissibleRule_ctrRuleSchema : IsAdmissibleRule (@ctrRuleSchema α) := by
  rw [isAdmissibleRule_def]
  rintro _ ⟨Γ₀, Γ₁, Γ₂, φ, χ, rfl⟩ hprem
  exact G4iSLtPrv.ctr (hprem (Γ₀ ++ φ :: Γ₁ ++ φ :: Γ₂, χ) (by simp))

end ISLFormula

end Papers.arxiv_2309_00486

end
