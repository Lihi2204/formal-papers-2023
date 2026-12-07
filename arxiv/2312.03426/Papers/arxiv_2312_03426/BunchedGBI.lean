module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03426.BunchedDefs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Set.Finite.Basic

/-!
# Bunched Implications Logic BI: Label Algebra and the Labeled Calculus `GBI`

This module formalizes the labeling algebra and labeled sequent calculus `GBI` from Section 3.6
of Lyon et al. (`arXiv:2312.03426`):

- The label algebra `BILabel` over label letters $L$, units $\{\mathrm{m}, \mathrm{a}, \varpi\}$,
  and binary functors $\mathfrak{m}, \mathfrak{a}$, together with label letter sets, substitution,
  and resource-monoid evaluation.
- Labeled sequents `GBISeq`, semantic validity (`GBISeq.HoldsAt`, `GBISeq.Valid`), the unified
  calculus family `GBIDerivGen` (parameterized by whether absorbing multiplicative projection
  `projMAbs₁`/`projMAbs₂` for $\infty \sqsubseteq \infty \otimes w$ is enabled), yielding
  repaired `GBI` (`GBIDeriv := GBIDerivGen true`) and the exact printed Figures 14–15 calculus
  (`PrintedGBIDeriv := GBIDerivGen false`), theoremhood (`GBIProvable`), and soundness
  (`GBIDeriv.sound`, `GBIProvable.sound`).
- Formalization of the Figure 15 projection discrepancy: a 3-element countermodel on `Fin 3`
  satisfies all axioms mirrored by printed `GBI` (including $x \sqsubseteq x \otimes \infty$)
  while refuting $\infty \sqsubseteq \infty \otimes 0$, proving that
  $\mathfrak{m}(\ell_0, \ell_1) \leqslant \ell, \bot : \ell_0, q : \ell_1 \Rightarrow p : \ell$
  is unprovable in `PrintedGBIDeriv` (`not_printedGBIDeriv_bot_mComb`) whereas `LBI` and
  repaired `GBI` derive it (`lbiDerivBotMComb`, `gbiDerivBotMComb`).
- Height-preserving label substitution (`GBIDeriv.subst_exists`).
- The worked `GBI` derivation `gbiExampleDeriv` from Figure 16 (`main_BSL.tex:3770-4056`).

## Main declarations

- `Papers.arxiv_2312_03426.BIOp`, `Papers.arxiv_2312_03426.BILabel`,
  `Papers.arxiv_2312_03426.GBISeq`, `Papers.arxiv_2312_03426.GBISeq.HoldsAt`,
  `Papers.arxiv_2312_03426.GBISeq.Valid`.
- `Papers.arxiv_2312_03426.GBIDerivGen`, `Papers.arxiv_2312_03426.GBIDeriv`,
  `Papers.arxiv_2312_03426.PrintedGBIDeriv`, `Papers.arxiv_2312_03426.GBIProvableOver`,
  `Papers.arxiv_2312_03426.GBIProvable`, `Papers.arxiv_2312_03426.GBIDeriv.sound`,
  `Papers.arxiv_2312_03426.GBIProvable.sound`.
- `Papers.arxiv_2312_03426.PrintedGBIDeriv.sound_erratumCountermodel`,
  `Papers.arxiv_2312_03426.not_printedGBIDeriv_bot_mComb`,
  `Papers.arxiv_2312_03426.lbiDerivBotMComb`,
  `Papers.arxiv_2312_03426.gbiDerivBotMComb`.
- `Papers.arxiv_2312_03426.GBIDerivGen.subst_exists`,
  `Papers.arxiv_2312_03426.GBIDeriv.subst_exists`,
  `Papers.arxiv_2312_03426.gbiExampleDeriv`, `Papers.arxiv_2312_03426.gbiProvable_example`.

## Source correspondence

- `main_BSL.tex` (§3.6, lines 3404–3766): `BILabel`, `GBISeq`,
  `GBIDerivGen`, `GBIDeriv`, `PrintedGBIDeriv`, `GBIProvable`, `GBIDeriv.sound`.
- `main_BSL.tex` (§3.6, Figure 16, lines 3770–4056): `gbiExampleDeriv`, `gbiProvable_example`.

## Formalization Notes

- In Figure `fig:gbi-structural-rules` (`main_BSL.tex:3659-3666, 3738-3739`), the
  multiplicative projection rules $(P^i_{\mathfrak{m}})$ are printed with the side condition
  $\ell_{3-i} \in \{\mathrm{m}, \varpi\}$, capturing $w \sqsubseteq w \otimes \infty$ but
  omitting absorbing projection for $\ell_i = \varpi$ ($\infty \sqsubseteq \infty \otimes w$).
  `not_printedGBIDeriv_bot_mComb` witnesses that the `BTOL`-translated sequent for
  $\bot , q \Rightarrow p$ is unprovable in `PrintedGBIDeriv`, whereas `lbiDerivBotMComb` and
  `gbiDerivBotMComb` derive it in `LBI` and repaired `GBI`.
- Figure `fig:gbi-structural-rules` (`main_BSL.tex:3741-3744`) also imposes the syntactic
  occurrence side condition that $\ell$ in $(R)$ and $(I_{\mathfrak{a}})$ (as well as
  $\ell_1, \ell_2$ in $(P^i_{\mathfrak{a}})$ and $\ell_i$ in $(P^i_{\mathfrak{m}})$, which
  automatically hold since the functor label occurs in the conclusion) must occur in $\Gamma,
  \Delta$ or $\{\mathrm{m}, \mathrm{a}, \varpi\}$. `GBIDerivGen.refl` and `GBIDerivGen.idemA`
  omit this occurrence side condition: this is semantically sound in every `dmKRS`
  (`GBIDerivGen.sound`), strengthens the `PrintedGBIDeriv` refutation
  (`IsEmpty (PrintedGBIDeriv ...)` holds even without the restriction), and is used for
  intermediate eliminated/cut labels in `GBIDeriv.elim_bot` and `GBIDeriv.cut`.
-/
public section
namespace Papers.arxiv_2312_03426
universe u v v' w
/-! ### Label Algebra and Labeled Sequents -/
/-- Polarity tag $\mathfrak{r} \in \{\mathfrak{m}, \mathfrak{a}\}$ distinguishing multiplicative
and additive functors, units, and connectives as in Figure 15 (`main_BSL.tex:3560-3747`). -/
inductive BIOp : Type where
  /-- Multiplicative mode $\mathfrak{m}$ ($\otimes, 1, \ast, -\!\ast$). -/
  | mul
  /-- Additive mode $\mathfrak{a}$ ($\oplus, 0, \land, \supset$). -/
  | add
  deriving DecidableEq

/-- Conjunction connective ($\ast$ or $\land$) selected by `BIOp`. -/
@[expose] def BIFormula.opAnd {P : Type u} : BIOp → BIFormula P → BIFormula P → BIFormula P
  | .mul => .mAnd | .add => .aAnd
/-- Implication connective ($-\!\ast$ or $\supset$) selected by `BIOp`. -/
@[expose] def BIFormula.opImp {P : Type u} : BIOp → BIFormula P → BIFormula P → BIFormula P
  | .mul => .mImp | .add => .aImp
/-- Resource monoid binary operation ($\otimes$ or $\oplus$) selected by `BIOp`. -/
def ResourceMonoid.opBin {W : Type w} (M : ResourceMonoid W) : BIOp → W → W → W
  | .mul => M.mul | .add => M.add
/-- Resource monoid unit ($1$ or $0$) selected by `BIOp`. -/
def ResourceMonoid.opUnit {W : Type w} (M : ResourceMonoid W) : BIOp → W
  | .mul => M.one | .add => M.zero

/-- Labels of the `BI` labeling algebra over label letters `L`, generated by letters, the three
label units $\mathrm{m}, \mathrm{a}, \varpi$, and the binary functors $\mathfrak{m},
\mathfrak{a}$. -/
inductive BILabel (L : Type v) : Type v where
  | letter (l : L)
  | mUnit
  | aUnit
  | bot
  | mApp (ℓ₁ ℓ₂ : BILabel L)
  | aApp (ℓ₁ ℓ₂ : BILabel L)
  deriving DecidableEq

namespace BILabel
variable {L : Type v} {L' : Type v'} {W : Type w}

/-- Binary label functor $\mathfrak{r}(\ell_1, \ell_2)$ selected by `BIOp`. -/
@[expose] def opApp : BIOp → BILabel L → BILabel L → BILabel L
  | .mul => .mApp | .add => .aApp
/-- Unit label $\mathrm{r} \in \{\mathrm{m}, \mathrm{a}\}$ selected by `BIOp`. -/
@[expose] def opUnit : BIOp → BILabel L
  | .mul => .mUnit | .add => .aUnit
/-- Atomic labels $\mathcal{L}^0_L = L \cup \{\mathrm{m}, \mathrm{a}, \varpi\}$. -/
@[expose, simp] def isAtomic : BILabel L → Prop
  | .letter _ | .mUnit | .aUnit | .bot => True | .mApp _ _ | .aApp _ _ => False
/-- The set of label letters occurring in a label. -/
@[expose, simp] def letters : BILabel L → Set L
  | .letter l => {l} | .mUnit | .aUnit | .bot => ∅
  | .mApp ℓ₁ ℓ₂ | .aApp ℓ₁ ℓ₂ => ℓ₁.letters ∪ ℓ₂.letters
@[simp] lemma letters_opApp (op : BIOp) (ℓ₁ ℓ₂ : BILabel L) :
    (opApp op ℓ₁ ℓ₂).letters = ℓ₁.letters ∪ ℓ₂.letters := by cases op <;> rfl
/-- Every label contains only finitely many label letters. -/
theorem letters_finite (ℓ : BILabel L) : ℓ.letters.Finite := by
  induction ℓ with
  | letter l => exact Set.finite_singleton l | mUnit | aUnit | bot => exact Set.finite_empty
  | mApp _ _ ih₁ ih₂ | aApp _ _ ih₁ ih₂ => exact ih₁.union ih₂
/-- Simultaneous substitution of label letters by labels. -/
@[expose, simp] def subst (σ : L → BILabel L') : BILabel L → BILabel L'
  | .letter l => σ l | .mUnit => .mUnit | .aUnit => .aUnit | .bot => .bot
  | .mApp ℓ₁ ℓ₂ => .mApp (ℓ₁.subst σ) (ℓ₂.subst σ)
  | .aApp ℓ₁ ℓ₂ => .aApp (ℓ₁.subst σ) (ℓ₂.subst σ)
@[simp] lemma subst_opApp (σ : L → BILabel L') (op : BIOp) (ℓ₁ ℓ₂ : BILabel L) :
    (opApp op ℓ₁ ℓ₂).subst σ = opApp op (ℓ₁.subst σ) (ℓ₂.subst σ) := by cases op <;> rfl
@[simp] lemma subst_opUnit (σ : L → BILabel L') (op : BIOp) :
    (opUnit op : BILabel L).subst σ = opUnit op := by cases op <;> rfl
/-- Substituting the identity letter map leaves every label unchanged. -/
@[simp] theorem subst_id (ℓ : BILabel L) : ℓ.subst .letter = ℓ := by
  induction ℓ with
  | letter _ | mUnit | aUnit | bot => rfl | mApp _ _ ih₁ ih₂ | aApp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Substitutions agreeing on all letters of a label produce the same result. -/
theorem subst_congr {σ₁ σ₂ : L → BILabel L'} {ℓ : BILabel L}
    (h : ∀ x ∈ ℓ.letters, σ₁ x = σ₂ x) : ℓ.subst σ₁ = ℓ.subst σ₂ := by
  induction ℓ with
  | letter l => exact h l rfl | mUnit | aUnit | bot => rfl
  | mApp _ _ ih₁ ih₂ | aApp _ _ ih₁ ih₂ =>
    simp only [subst, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
/-- Evaluation of a label in a resource monoid `M` under a letter assignment `ρ : L → W`. -/
@[simp] def eval (M : ResourceMonoid W) (ρ : L → W) : BILabel L → W
  | .letter l => ρ l | .mUnit => M.one | .aUnit => M.zero | .bot => M.top
  | .mApp ℓ₁ ℓ₂ => M.mul (ℓ₁.eval M ρ) (ℓ₂.eval M ρ)
  | .aApp ℓ₁ ℓ₂ => M.add (ℓ₁.eval M ρ) (ℓ₂.eval M ρ)
@[simp] lemma eval_opApp (M : ResourceMonoid W) (ρ : L → W) (op : BIOp) (ℓ₁ ℓ₂ : BILabel L) :
    (opApp op ℓ₁ ℓ₂).eval M ρ = M.opBin op (ℓ₁.eval M ρ) (ℓ₂.eval M ρ) := by
  cases M; cases op <;> rfl
@[simp] lemma eval_opUnit (M : ResourceMonoid W) (ρ : L → W) (op : BIOp) :
    (opUnit op : BILabel L).eval M ρ = M.opUnit op := by cases M; cases op <;> rfl
/-- Evaluations agreeing on all letters of a label coincide. -/
theorem eval_congr (M : ResourceMonoid W) {ρ₁ ρ₂ : L → W} {ℓ : BILabel L}
    (h : ∀ x ∈ ℓ.letters, ρ₁ x = ρ₂ x) : ℓ.eval M ρ₁ = ℓ.eval M ρ₂ := by
  cases M
  induction ℓ with
  | letter l => exact h l rfl | mUnit | aUnit | bot => rfl
  | mApp _ _ ih₁ ih₂ | aApp _ _ ih₁ ih₂ =>
    simp only [eval, ih₁ (fun x hx ↦ h x (Or.inl hx)), ih₂ (fun x hx ↦ h x (Or.inr hx))]
end BILabel

/-- A labeled sequent $\Gamma \Rightarrow \Delta$ of `GBI`, separating the antecedent multiset
into label constraints `cons` ($\ell_1 \leqslant \ell_2$) and labeled formulas `ant` ($A : \ell$),
with succedent labeled formulas `suc`. -/
@[ext]
structure GBISeq (P : Type u) (L : Type v) where
  /-- Multiset of label ordering constraints $\ell_1 \leqslant \ell_2$. -/
  cons : Multiset (BILabel L × BILabel L)
  /-- Antecedent multiset of labeled formulas $A : \ell$. -/
  ant : Multiset (BIFormula P × BILabel L)
  /-- Succedent multiset of labeled formulas $A : \ell$. -/
  suc : Multiset (BIFormula P × BILabel L)
namespace GBISeq
variable {P : Type u} {L : Type v} {L' : Type v'} {W : Type w}
/-- The set of all label letters occurring in a `GBI` sequent. -/
def letters (S : GBISeq P L) : Set L :=
  {l | (∃ c ∈ S.cons, l ∈ c.1.letters ∨ l ∈ c.2.letters) ∨
       (∃ f ∈ S.ant, l ∈ f.2.letters) ∨ (∃ f ∈ S.suc, l ∈ f.2.letters)}

/-- Characterization of membership in `GBISeq.letters`. -/
@[simp] lemma mem_letters_iff (S : GBISeq P L) (l : L) :
    l ∈ S.letters ↔ (∃ c ∈ S.cons, l ∈ c.1.letters ∨ l ∈ c.2.letters) ∨
      (∃ f ∈ S.ant, l ∈ f.2.letters) ∨ (∃ f ∈ S.suc, l ∈ f.2.letters) := by rfl

private lemma multiset_letters_finite {α : Type*} (M : Multiset α) (f : α → Set L)
    (hf : ∀ x ∈ M, (f x).Finite) : {l | ∃ x ∈ M, l ∈ f x}.Finite := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have heq : {l | ∃ x ∈ a ::ₘ s, l ∈ f x} = f a ∪ {l | ∃ x ∈ s, l ∈ f x} := by
      ext l; simp only [Set.mem_ofPred_eq, Multiset.mem_cons, Set.mem_union, exists_eq_or_imp]
    rw [heq]; exact (hf a (Multiset.mem_cons_self _ _)).union
      (ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))

/-- Every `GBI` sequent mentions only finitely many label letters. -/
theorem letters_finite (S : GBISeq P L) : S.letters.Finite :=
  (multiset_letters_finite S.cons _ fun c _ ↦ c.1.letters_finite.union c.2.letters_finite).union
    ((multiset_letters_finite S.ant _ fun f _ ↦ f.2.letters_finite).union
      (multiset_letters_finite S.suc _ fun f _ ↦ f.2.letters_finite))

/-- Apply a label substitution `σ` componentwise to a `GBI` sequent. -/
@[expose] def subst (σ : L → BILabel L') (S : GBISeq P L) : GBISeq P L' where
  cons := S.cons.map (fun c ↦ (c.1.subst σ, c.2.subst σ))
  ant := S.ant.map (fun f ↦ (f.1, f.2.subst σ))
  suc := S.suc.map (fun f ↦ (f.1, f.2.subst σ))

@[simp] lemma subst_cons (σ : L → BILabel L') (S : GBISeq P L) :
    (S.subst σ).cons = S.cons.map (fun c ↦ (c.1.subst σ, c.2.subst σ)) := by rfl

@[simp] lemma subst_ant (σ : L → BILabel L') (S : GBISeq P L) :
    (S.subst σ).ant = S.ant.map (fun f ↦ (f.1, f.2.subst σ)) := by rfl

@[simp] lemma subst_suc (σ : L → BILabel L') (S : GBISeq P L) :
    (S.subst σ).suc = S.suc.map (fun f ↦ (f.1, f.2.subst σ)) := by rfl

/-- Substituting the identity letter map leaves a `GBI` sequent unchanged. -/
@[simp] theorem subst_id (S : GBISeq P L) : S.subst .letter = S := by
  cases S; refine GBISeq.ext ?_ ?_ ?_ <;> simp

/-- Semantic satisfaction of a `GBI` sequent at a resource monoid model `(M, I)` and assignment
`ρ`. -/
def HoldsAt (M : ResourceMonoid W) (I : ResourceInterp P M) (ρ : L → W)
    (S : GBISeq P L) : Prop :=
  (∀ c ∈ S.cons, M.le (c.1.eval M ρ) (c.2.eval M ρ)) →
  (∀ f ∈ S.ant, BIFormula.Forces M I (f.2.eval M ρ) f.1) →
  ∃ f ∈ S.suc, BIFormula.Forces M I (f.2.eval M ρ) f.1

/-- Validity of a `GBI` sequent across all `dmKRS` models in universe `w`. -/
def Valid (S : GBISeq P L) : Prop :=
  ∀ (W : Type w) (M : ResourceMonoid W) (I : ResourceInterp P M) (ρ : L → W), S.HoldsAt M I ρ

end GBISeq

/-! ### The Labeled Sequent Calculus `GBI` (Repaired and Printed) -/

/-- Unified labeled sequent calculus `GBIDerivGen absProj`. Setting `absProj = true` enables
absorbing multiplicative
projection (`projMAbs₁`, `projMAbs₂`) for $\infty \sqsubseteq \infty \otimes w$, yielding the
repaired calculus `GBIDeriv`; setting `absProj = false` yields the exact printed Figures 14–15
calculus `PrintedGBIDeriv`. -/
inductive GBIDerivGen (absProj : Bool) {P : Type u} {L : Type v} :
    GBISeq P L → Type (max u v) where
  /-- Falsity right axiom $(\bot_r)$. -/
  | aBotR {C Γ Δ ℓ A} : GBIDerivGen absProj ⟨(.bot, ℓ) ::ₘ C, Γ, (A, ℓ) ::ₘ Δ⟩
  /-- Identity axiom `(id)`. -/
  | id {C Γ Δ ℓ A} : GBIDerivGen absProj ⟨C, (A, ℓ) ::ₘ Γ, (A, ℓ) ::ₘ Δ⟩
  /-- Multiplicative truth right axiom $(\top_{\mathfrak{m}r})$. -/
  | mTopR {C Γ Δ ℓ} : GBIDerivGen absProj ⟨(.mUnit, ℓ) ::ₘ C, Γ, (.mTop, ℓ) ::ₘ Δ⟩
  /-- Additive truth right axiom $(\top_{\mathfrak{a}r})$. -/
  | aTopR {C Γ Δ ℓ} : GBIDerivGen absProj ⟨(.aUnit, ℓ) ::ₘ C, Γ, (.aTop, ℓ) ::ₘ Δ⟩
  /-- Falsity left rule $(\bot_l)$. -/
  | aBotL {C Γ Δ ℓ} :
      GBIDerivGen absProj ⟨(.bot, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (.aBot, ℓ) ::ₘ Γ, Δ⟩
  /-- Multiplicative truth left rule $(\top_{\mathfrak{m}l})$. -/
  | mTopL {C Γ Δ ℓ} :
      GBIDerivGen absProj ⟨(.mUnit, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (.mTop, ℓ) ::ₘ Γ, Δ⟩
  /-- Additive truth left rule $(\top_{\mathfrak{a}l})$. -/
  | aTopL {C Γ Δ ℓ} :
      GBIDerivGen absProj ⟨(.aUnit, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (.aTop, ℓ) ::ₘ Γ, Δ⟩
  /-- Implication left rules $(-\!\ast_l)$ and $(\supset_l)$ indexed by `op : BIOp`. -/
  | impL (op : BIOp) {C Γ Δ ℓ ℓ₁ ℓ₂ A B} :
      GBIDerivGen absProj ⟨(.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C, (.opImp op A B, ℓ) ::ₘ Γ, (A, ℓ₁) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C,
        (.opImp op A B, ℓ) ::ₘ (B, ℓ₂) ::ₘ Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.opApp op ℓ ℓ₁, ℓ₂) ::ₘ C, (.opImp op A B, ℓ) ::ₘ Γ, Δ⟩
  /-- Implication right rules $(-\!\ast_r)$ and $(\supset_r)$ with fresh distinct `l₁, l₂`. -/
  | impR (op : BIOp) {C Γ Δ ℓ A B} {l₁ l₂ : L} :
      l₁ ≠ l₂ →
      l₁ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L).letters →
      l₂ ∉ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L).letters →
      GBIDerivGen absProj ⟨(.opApp op ℓ (.letter l₁), .letter l₂) ::ₘ C,
        (A, .letter l₁) ::ₘ Γ, (B, .letter l₂) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩
  /-- Conjunction left rules $(\ast_l)$ and $(\land_l)$ with fresh distinct `l₁, l₂`. -/
  | andL (op : BIOp) {C Γ Δ ℓ A B} {l₁ l₂ : L} :
      l₁ ≠ l₂ →
      l₁ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L).letters →
      l₂ ∉ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L).letters →
      GBIDerivGen absProj ⟨(.opApp op (.letter l₁) (.letter l₂), ℓ) ::ₘ C,
        (A, .letter l₁) ::ₘ (B, .letter l₂) ::ₘ Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩
  /-- Additive conjunction right rule $(\land_r)$. -/
  | aAndR {C Γ Δ ℓ ℓ₁ ℓ₂ A B} :
      GBIDerivGen absProj ⟨(.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (A, ℓ₁) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (B, ℓ₂) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (.aAnd A B, ℓ) ::ₘ Δ⟩
  /-- Multiplicative conjunction right rule $(\ast_r)$. -/
  | mAndR {C Γ Δ ℓ ℓ₁ ℓ₂ A B} :
      GBIDerivGen absProj ⟨(.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (.mAnd A B, ℓ) ::ₘ (A, ℓ₁) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (.mAnd A B, ℓ) ::ₘ (B, ℓ₂) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, (.mAnd A B, ℓ) ::ₘ Δ⟩
  /-- Additive disjunction left rule $(\lor_l)$. -/
  | aOrL {C Γ Δ ℓ A B} :
      GBIDerivGen absProj ⟨C, (A, ℓ) ::ₘ Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (B, ℓ) ::ₘ Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, (.aOr A B, ℓ) ::ₘ Γ, Δ⟩
  /-- First additive disjunction right rule $(\lor^1_r)$. -/
  | aOrR₁ {C Γ Δ ℓ A B} :
      GBIDerivGen absProj ⟨C, Γ, (A, ℓ) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨C, Γ, (.aOr A B, ℓ) ::ₘ Δ⟩
  /-- Second additive disjunction right rule $(\lor^2_r)$. -/
  | aOrR₂ {C Γ Δ ℓ A B} :
      GBIDerivGen absProj ⟨C, Γ, (B, ℓ) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨C, Γ, (.aOr A B, ℓ) ::ₘ Δ⟩
  /-- Reflexivity rule `(R)` (syntactic occurrence side condition on `ℓ` from `main_BSL.tex:3741`
  omitted; see module Formalization Notes). -/
  | refl {C Γ Δ} (ℓ : BILabel L) :
      GBIDerivGen absProj ⟨(ℓ, ℓ) ::ₘ C, Γ, Δ⟩ → GBIDerivGen absProj ⟨C, Γ, Δ⟩
  /-- Transitivity rule `(T)`. -/
  | trans {C Γ Δ ℓ₀ ℓ₁ ℓ} :
      GBIDerivGen absProj ⟨(ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (ℓ₁, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(ℓ₀, ℓ₁) ::ₘ (ℓ₁, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Additive idempotence rule $(I_{\mathfrak{a}})$ (syntactic occurrence side condition on `ℓ`
  from `main_BSL.tex:3741` omitted; see module Formalization Notes). -/
  | idemA {C Γ Δ} (ℓ : BILabel L) :
      GBIDerivGen absProj ⟨(.aApp ℓ ℓ, ℓ) ::ₘ C, Γ, Δ⟩ → GBIDerivGen absProj ⟨C, Γ, Δ⟩
  /-- Right unit rule $(U^1_{\mathfrak{r}})$. -/
  | unit₁ (op : BIOp) {C Γ Δ} (ℓ : BILabel L) :
      GBIDerivGen absProj ⟨(.opApp op ℓ (.opUnit op), ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, Γ, Δ⟩
  /-- Left unit rule $(U^2_{\mathfrak{r}})$. -/
  | unit₂ (op : BIOp) {C Γ Δ} (ℓ : BILabel L) :
      GBIDerivGen absProj ⟨(.opApp op (.opUnit op) ℓ, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨C, Γ, Δ⟩
  /-- Exchange rule $(E_{\mathfrak{r}})$. -/
  | exch (op : BIOp) {C Γ Δ ℓ₁ ℓ₂ ℓ} :
      GBIDerivGen absProj ⟨(.opApp op ℓ₂ ℓ₁, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- First associativity rule $(A^1_{\mathfrak{r}})$ with fresh letter `l₀`. -/
  | assoc₁ (op : BIOp) {C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ} {l₀ : L} :
      l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters →
      GBIDerivGen absProj
        ⟨(.opApp op ℓ₃ ℓ₂, .letter l₀) ::ₘ (.opApp op ℓ₄ (.letter l₀), ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.opApp op ℓ₄ ℓ₃, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Second associativity rule $(A^2_{\mathfrak{r}})$ with fresh letter `l₀`. -/
  | assoc₂ (op : BIOp) {C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ} {l₀ : L} :
      l₀ ∉ (⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters →
      GBIDerivGen absProj
        ⟨(.opApp op ℓ₁ ℓ₄, .letter l₀) ::ₘ (.opApp op (.letter l₀) ℓ₃, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.opApp op ℓ₄ ℓ₃, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- First additive projection rule $(P^1_{\mathfrak{a}})$. -/
  | projA₁ {C Γ Δ ℓ₁ ℓ₂ ℓ} :
      GBIDerivGen absProj ⟨(ℓ₁, ℓ) ::ₘ (.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Second additive projection rule $(P^2_{\mathfrak{a}})$. -/
  | projA₂ {C Γ Δ ℓ₁ ℓ₂ ℓ} :
      GBIDerivGen absProj ⟨(ℓ₂, ℓ) ::ₘ (.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.aApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- First multiplicative projection rule $(P^1_{\mathfrak{m}})$ for $\ell_2 \in \{\mathrm{m},
  \varpi\}$. -/
  | projM₁ {C Γ Δ ℓ₁ ℓ₂ ℓ} :
      (ℓ₂ = .mUnit ∨ ℓ₂ = .bot) →
      GBIDerivGen absProj ⟨(ℓ₁, ℓ) ::ₘ (.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Second multiplicative projection rule $(P^2_{\mathfrak{m}})$ for $\ell_1 \in \{\mathrm{m},
  \varpi\}$. -/
  | projM₂ {C Γ Δ ℓ₁ ℓ₂ ℓ} :
      (ℓ₁ = .mUnit ∨ ℓ₁ = .bot) →
      GBIDerivGen absProj ⟨(ℓ₂, ℓ) ::ₘ (.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- First absorbing multiplicative projection rule for $\infty \sqsubseteq \infty \otimes w$
  (enabled only when `absProj = true`). -/
  | projMAbs₁ {C Γ Δ ℓ₂ ℓ} (habs : absProj = true) :
      GBIDerivGen absProj ⟨(.bot, ℓ) ::ₘ (.mApp .bot ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp .bot ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Second absorbing multiplicative projection rule for $\infty \sqsubseteq w \otimes \infty$
  (enabled only when `absProj = true`). -/
  | projMAbs₂ {C Γ Δ ℓ₁ ℓ} (habs : absProj = true) :
      GBIDerivGen absProj ⟨(.bot, ℓ) ::ₘ (.mApp ℓ₁ .bot, ℓ) ::ₘ C, Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(.mApp ℓ₁ .bot, ℓ) ::ₘ C, Γ, Δ⟩
  /-- First compatibility rule $(C^1_{\mathfrak{r}})$. -/
  | compat₁ (op : BIOp) {C Γ Δ ℓ₀ ℓ₁ ℓ₂ ℓ} :
      GBIDerivGen absProj ⟨(.opApp op ℓ₀ ℓ₂, ℓ) ::ₘ (ℓ₀, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C,
        Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(ℓ₀, ℓ₁) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Second compatibility rule $(C^2_{\mathfrak{r}})$. -/
  | compat₂ (op : BIOp) {C Γ Δ ℓ₀ ℓ₁ ℓ₂ ℓ} :
      GBIDerivGen absProj ⟨(.opApp op ℓ₁ ℓ₀, ℓ) ::ₘ (ℓ₀, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C,
        Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(ℓ₀, ℓ₂) ::ₘ (.opApp op ℓ₁ ℓ₂, ℓ) ::ₘ C, Γ, Δ⟩
  /-- Left Kripke monotonicity rule $(K_l)$. -/
  | kL {C Γ Δ ℓ ℓ₁ A} :
      GBIDerivGen absProj ⟨(ℓ, ℓ₁) ::ₘ C, (A, ℓ₁) ::ₘ Γ, Δ⟩ →
      GBIDerivGen absProj ⟨(ℓ, ℓ₁) ::ₘ C, (A, ℓ) ::ₘ Γ, Δ⟩
  /-- Right Kripke monotonicity rule $(K_r)$. -/
  | kR {C Γ Δ ℓ ℓ₁ A} :
      GBIDerivGen absProj ⟨(ℓ₁, ℓ) ::ₘ C, Γ, (A, ℓ₁) ::ₘ Δ⟩ →
      GBIDerivGen absProj ⟨(ℓ₁, ℓ) ::ₘ C, Γ, (A, ℓ) ::ₘ Δ⟩
  /-- Left weakening rule $(W_l)$. -/
  | wkL {C₀ C₁ Γ₀ Γ₁ Δ} :
      GBIDerivGen absProj ⟨C₀, Γ₀, Δ⟩ → GBIDerivGen absProj ⟨C₀ + C₁, Γ₀ + Γ₁, Δ⟩
  /-- Right weakening rule $(W_r)$. -/
  | wkR {C Γ Δ₀ Δ₁} : GBIDerivGen absProj ⟨C, Γ, Δ₀⟩ → GBIDerivGen absProj ⟨C, Γ, Δ₀ + Δ₁⟩
  /-- Left contraction rule $(C_l)$. -/
  | ctrL {C₀ C₁ Γ₀ Γ₁ Δ} :
      GBIDerivGen absProj ⟨C₀ + C₁ + C₁, Γ₀ + Γ₁ + Γ₁, Δ⟩ →
      GBIDerivGen absProj ⟨C₀ + C₁, Γ₀ + Γ₁, Δ⟩
  /-- Right contraction rule $(C_r)$. -/
  | ctrR {C Γ Δ₀ Δ₁} :
      GBIDerivGen absProj ⟨C, Γ, Δ₀ + Δ₁ + Δ₁⟩ → GBIDerivGen absProj ⟨C, Γ, Δ₀ + Δ₁⟩

/-- Repaired `GBI` calculus with absorbing multiplicative projection enabled. -/
abbrev GBIDeriv {P : Type u} {L : Type v} (S : GBISeq P L) : Type (max u v) := GBIDerivGen true S

/-- Exact printed Figures 14–15 `GBI` calculus without absorbing multiplicative projection. -/
abbrev PrintedGBIDeriv {P : Type u} {L : Type v} (S : GBISeq P L) : Type (max u v) :=
  GBIDerivGen false S

/-- Height of a `GBI` derivation tree. -/
@[expose, simp] def GBIDerivGen.height {absProj : Bool} {P : Type u} {L : Type v} :
    ∀ {S : GBISeq P L}, GBIDerivGen absProj S → ℕ
  | _, .aBotR | _, .id | _, .mTopR | _, .aTopR => 0
  | _, .impL _ d₁ d₂ | _, .aAndR d₁ d₂ | _, .mAndR d₁ d₂ | _, .aOrL d₁ d₂ =>
    1 + max d₁.height d₂.height
  | _, .aBotL d | _, .mTopL d | _, .aTopL d | _, .impR _ _ _ _ d | _, .andL _ _ _ _ d
  | _, .aOrR₁ d | _, .aOrR₂ d | _, .refl _ d | _, .trans d | _, .idemA _ d
  | _, .unit₁ _ _ d | _, .unit₂ _ _ d | _, .exch _ d | _, .assoc₁ _ _ d | _, .assoc₂ _ _ d
  | _, .projA₁ d | _, .projA₂ d | _, .projM₁ _ d | _, .projM₂ _ d | _, .projMAbs₁ _ d
  | _, .projMAbs₂ _ d | _, .compat₁ _ d | _, .compat₂ _ d | _, .kL d | _, .kR d
  | _, .wkL d | _, .wkR d | _, .ctrL d | _, .ctrR d => 1 + d.height

/-- Transporting a derivation along a sequent equality preserves its height. -/
@[simp] theorem GBIDerivGen.height_cast {absProj : Bool} {P : Type u} {L : Type v}
    {S₁ S₂ : GBISeq P L} (h : S₁ = S₂) (d : GBIDerivGen absProj S₁) :
    (h ▸ d).height = d.height := by subst h; rfl

/-- Formula theoremhood in `GBI` over label letters `L`:
$\mathrm{m} \leqslant \ell \Rightarrow A : \ell$ is provable for some label letter $\ell \in L$. -/
@[expose] def GBIProvableOver {P : Type u} (L : Type v) (A : BIFormula P) : Prop :=
  ∃ l : L, Nonempty (GBIDeriv ⟨{(.mUnit, .letter l)}, 0, {(A, .letter l)}⟩)

/-- Canonical `GBI` theoremhood over the countable label letter type `ℕ`. -/
@[expose] def GBIProvable {P : Type u} (A : BIFormula P) : Prop := GBIProvableOver ℕ A

/-! ### Soundness of `GBI` with respect to `dmKRS` -/

section Soundness

variable {P : Type u} {L : Type v} {W : Type w}

private lemma opBin_assoc (M : ResourceMonoid W) (op : BIOp) (x y z : W) :
    M.opBin op (M.opBin op x y) z = M.opBin op x (M.opBin op y z) := by
  cases op <;> simp [ResourceMonoid.opBin, M.mul_assoc, M.add_assoc]

private lemma opBin_comm (M : ResourceMonoid W) (op : BIOp) (x y : W) :
    M.opBin op x y = M.opBin op y x := by
  cases op <;> simp [ResourceMonoid.opBin, M.mul_comm, M.add_comm]

private lemma opBin_unit_right (M : ResourceMonoid W) (op : BIOp) (x : W) :
    M.opBin op x (M.opUnit op) = x := by
  cases op <;> simp [ResourceMonoid.opBin, ResourceMonoid.opUnit, M.mul_one, M.add_zero]

private lemma opBin_unit_left (M : ResourceMonoid W) (op : BIOp) (x : W) :
    M.opBin op (M.opUnit op) x = x := by
  cases op <;> simp [ResourceMonoid.opBin, ResourceMonoid.opUnit, M.one_mul, M.zero_add]

private lemma opBin_mono (M : ResourceMonoid W) (op : BIOp) {x y x' y' : W}
    (h₁ : M.le x y) (h₂ : M.le x' y') : M.le (M.opBin op x x') (M.opBin op y y') := by
  cases op <;> simp [ResourceMonoid.opBin, M.mul_mono h₁ h₂, M.add_mono h₁ h₂]

private lemma forces_opImp_iff (M : ResourceMonoid W) (I : ResourceInterp P M) (op : BIOp)
    (w : W) (A B : BIFormula P) :
    BIFormula.Forces M I w (.opImp op A B) ↔
      ∀ u u', BIFormula.Forces M I u A → M.le (M.opBin op w u) u' → BIFormula.Forces M I u' B := by
  cases op <;> rfl

private lemma forces_opAnd_iff (M : ResourceMonoid W) (I : ResourceInterp P M) (op : BIOp)
    (w : W) (A B : BIFormula P) :
    BIFormula.Forces M I w (.opAnd op A B) ↔
      ∃ u u', M.le (M.opBin op u u') w ∧ BIFormula.Forces M I u A ∧ BIFormula.Forces M I u' B := by
  cases op <;> rfl

private lemma eval_upd1 (M : ResourceMonoid W) (ρ : L → W) [DecidableEq L]
    (x : L) (v : W) {ℓ : BILabel L} (h : x ∉ ℓ.letters) :
    ℓ.eval M (fun y ↦ if y = x then v else ρ y) = ℓ.eval M ρ :=
  BILabel.eval_congr M fun y hy ↦ by
    have hne : y ≠ x := fun hxy ↦ h (hxy ▸ hy); simp [hne]

private lemma eval_upd2 (M : ResourceMonoid W) (ρ : L → W) [DecidableEq L]
    (x₁ x₂ : L) (v₁ v₂ : W) {ℓ : BILabel L} (h₁ : x₁ ∉ ℓ.letters) (h₂ : x₂ ∉ ℓ.letters) :
    ℓ.eval M (fun y ↦ if y = x₁ then v₁ else if y = x₂ then v₂ else ρ y) = ℓ.eval M ρ :=
  BILabel.eval_congr M fun y hy ↦ by
    have hne₁ : y ≠ x₁ := fun hxy ↦ h₁ (hxy ▸ hy)
    have hne₂ : y ≠ x₂ := fun hxy ↦ h₂ (hxy ▸ hy)
    simp [hne₁, hne₂]

private lemma sound_fresh2_upd (M : ResourceMonoid W) (I : ResourceInterp P M) (ρ : L → W)
    [DecidableEq L] {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {l₁ l₂ : L} (u u' : W)
    (h₁ : l₁ ∉ (⟨C, Γ, Δ⟩ : GBISeq P L).letters)
    (h₂ : l₂ ∉ (⟨C, Γ, Δ⟩ : GBISeq P L).letters)
    (hC : ∀ c ∈ C, M.le (c.1.eval M ρ) (c.2.eval M ρ))
    (hΓ : ∀ f ∈ Γ, BIFormula.Forces M I (f.2.eval M ρ) f.1)
    {c' : BILabel L × BILabel L} {Γ' Δ' : Multiset (BIFormula P × BILabel L)}
    (hc' : M.le (c'.1.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y))
      (c'.2.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y)))
    (hΓ' : ∀ f ∈ Γ', BIFormula.Forces M I
      (f.2.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y)) f.1)
    (ih : ∀ ρ',
      (∀ c ∈ c' ::ₘ C, M.le (c.1.eval M ρ') (c.2.eval M ρ')) →
      (∀ f ∈ Γ' + Γ, BIFormula.Forces M I (f.2.eval M ρ') f.1) →
      ∃ f ∈ Δ', BIFormula.Forces M I (f.2.eval M ρ') f.1) :
    ∃ f ∈ Δ', BIFormula.Forces M I
      (f.2.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y)) f.1 :=
  ih _
    (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ hc') fun hc₂ ↦ by
      rw [eval_upd2 M ρ l₁ l₂ u u' (fun hx ↦ h₁ (Or.inl ⟨c, hc₂, Or.inl hx⟩))
            (fun hx ↦ h₂ (Or.inl ⟨c, hc₂, Or.inl hx⟩)),
          eval_upd2 M ρ l₁ l₂ u u' (fun hx ↦ h₁ (Or.inl ⟨c, hc₂, Or.inr hx⟩))
            (fun hx ↦ h₂ (Or.inl ⟨c, hc₂, Or.inr hx⟩))]
      exact hC c hc₂)
    (fun f hf ↦ (Multiset.mem_add.mp hf).elim (hΓ' f) fun hf₂ ↦ by
      rw [eval_upd2 M ρ l₁ l₂ u u' (fun hx ↦ h₁ (Or.inr (Or.inl ⟨f, hf₂, hx⟩)))
            (fun hx ↦ h₂ (Or.inr (Or.inl ⟨f, hf₂, hx⟩)))]
      exact hΓ f hf₂)

private lemma sound_assoc_upd (M : ResourceMonoid W) (I : ResourceInterp P M) (ρ : L → W)
    [DecidableEq L] {C : Multiset (BILabel L × BILabel L)}
    {Γ Δ : Multiset (BIFormula P × BILabel L)} {c₁ c₂ d₁ d₂ : BILabel L × BILabel L}
    {l₀ : L} (v : W)
    (h₀ : l₀ ∉ (⟨c₁ ::ₘ c₂ ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters)
    (hC : ∀ c ∈ c₁ ::ₘ c₂ ::ₘ C, M.le (c.1.eval M ρ) (c.2.eval M ρ))
    (hΓ : ∀ f ∈ Γ, BIFormula.Forces M I (f.2.eval M ρ) f.1)
    (hd₁ : M.le (d₁.1.eval M (fun y ↦ if y = l₀ then v else ρ y))
      (d₁.2.eval M (fun y ↦ if y = l₀ then v else ρ y)))
    (hd₂ : M.le (d₂.1.eval M (fun y ↦ if y = l₀ then v else ρ y))
      (d₂.2.eval M (fun y ↦ if y = l₀ then v else ρ y)))
    (ih : ∀ ρ',
      (∀ c ∈ d₁ ::ₘ d₂ ::ₘ C, M.le (c.1.eval M ρ') (c.2.eval M ρ')) →
      (∀ f ∈ Γ, BIFormula.Forces M I (f.2.eval M ρ') f.1) →
      ∃ f ∈ Δ, BIFormula.Forces M I (f.2.eval M ρ') f.1) :
    ∃ f ∈ Δ, BIFormula.Forces M I (f.2.eval M ρ) f.1 := by
  let ρ' : L → W := fun y ↦ if y = l₀ then v else ρ y
  obtain ⟨f, hf, hfor⟩ := ih ρ' (fun c hc ↦
    (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ hd₁) fun hc' ↦
      (Multiset.mem_cons.mp hc').elim (fun h ↦ h ▸ hd₂) fun hc'' ↦ by
        rw [eval_upd1 M ρ l₀ v (fun hx ↦ h₀ (Or.inl ⟨c,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''), Or.inl hx⟩)),
            eval_upd1 M ρ l₀ v (fun hx ↦ h₀ (Or.inl ⟨c,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''), Or.inr hx⟩))]
        exact hC c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc'')))
    (fun f hf ↦ by
      rw [eval_upd1 M ρ l₀ v (fun hx ↦ h₀ (Or.inr (Or.inl ⟨f, hf, hx⟩)))]
      exact hΓ f hf)
  rw [eval_upd1 M ρ l₀ v (fun hx ↦ h₀ (Or.inr (Or.inr ⟨f, hf, hx⟩)))] at hfor
  exact ⟨f, hf, hfor⟩

/-- Soundness of `GBIDerivGen` (hence both repaired `GBI` and printed `GBI`) with respect to
double-monoid Kripke resource semantics (`dmKRS`). -/
theorem GBIDerivGen.sound {absProj : Bool} {S : GBISeq P L} (d : GBIDerivGen absProj S) :
    S.Valid.{u, v, w} := by
  intro W M I
  induction d with
  | aBotR =>
    intro ρ hC _
    exact ⟨(_, _), Multiset.mem_cons_self _ _,
      (BIFormula.Forces.top_forces M I _).mono (hC _ (Multiset.mem_cons_self _ _))⟩
  | id =>
    intro ρ _ hΓ
    exact ⟨(_, _), Multiset.mem_cons_self _ _, hΓ _ (Multiset.mem_cons_self _ _)⟩
  | mTopR | aTopR =>
    intro ρ hC _
    exact ⟨(_, _), Multiset.mem_cons_self _ _, hC _ (Multiset.mem_cons_self _ _)⟩
  | aBotL _ ih | mTopL _ ih | aTopL _ ih =>
    intro ρ hC hΓ
    refine ih ρ (fun c hc ↦ ?_) (fun f hf ↦ hΓ f (Multiset.mem_cons_of_mem hf))
    rcases Multiset.mem_cons.mp hc with rfl | hc'
    · exact hΓ _ (Multiset.mem_cons_self _ _)
    · exact hC c hc'
  | @impL op C Γ Δ ℓ ℓ₁ ℓ₂ A B _ _ ih₁ ih₂ =>
    intro ρ hC hΓ
    rcases ih₁ ρ hC hΓ with ⟨f, hf, hfor⟩
    rcases Multiset.mem_cons.mp hf with rfl | hf'
    · have himp := (forces_opImp_iff M I op (ℓ.eval M ρ) A B).mp
        (hΓ (.opImp op A B, ℓ) (Multiset.mem_cons_self _ _))
      have hle : M.le (M.opBin op (ℓ.eval M ρ) (ℓ₁.eval M ρ)) (ℓ₂.eval M ρ) := by
        simpa using hC (.opApp op ℓ ℓ₁, ℓ₂) (Multiset.mem_cons_self _ _)
      have hB := himp (ℓ₁.eval M ρ) (ℓ₂.eval M ρ) hfor hle
      refine ih₂ ρ hC fun g hg ↦ ?_
      rcases Multiset.mem_cons.mp hg with rfl | hg'
      · exact hΓ _ (Multiset.mem_cons_self _ _)
      · rcases Multiset.mem_cons.mp hg' with rfl | hg''
        · exact hB
        · exact hΓ g (Multiset.mem_cons_of_mem hg'')
    · exact ⟨f, hf', hfor⟩
  | @impR op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ _ ih =>
    classical
    intro ρ hC hΓ
    by_cases hΔ : ∃ f ∈ Δ, BIFormula.Forces M I (f.2.eval M ρ) f.1
    · obtain ⟨f, hf, hfor⟩ := hΔ
      exact ⟨f, Multiset.mem_cons_of_mem hf, hfor⟩
    · refine ⟨(.opImp op A B, ℓ), Multiset.mem_cons_self _ _,
        (forces_opImp_iff M I op _ _ _).mpr ?_⟩
      intro u u' hA hle
      have hℓ : ℓ.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y) =
          ℓ.eval M ρ := eval_upd2 M ρ l₁ l₂ u u'
        (fun hx ↦ h₁ (Or.inr (Or.inr ⟨(_, ℓ), Multiset.mem_cons_self _ _, hx⟩)))
        (fun hx ↦ h₂ (Or.inr (Or.inr ⟨(_, ℓ), Multiset.mem_cons_self _ _, hx⟩)))
      obtain ⟨f, hf, hfor⟩ := sound_fresh2_upd M I ρ u u' h₁ h₂ hC hΓ
        (c' := (.opApp op ℓ (.letter l₁), .letter l₂)) (Γ' := {(A, .letter l₁)})
        (by simpa [hne.symm, hℓ] using hle)
        (fun f hf ↦ by rw [Multiset.mem_singleton.mp hf]; simpa using hA)
        (fun ρ' hC' hΓ' ↦ ih ρ' hC' fun f hf ↦ (Multiset.mem_cons.mp hf).elim
          (fun h ↦ h ▸ hΓ' _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
          (fun h ↦ hΓ' f (Multiset.mem_add.mpr (Or.inr h))))
      rcases Multiset.mem_cons.mp hf with rfl | hf'
      · simpa [hne.symm] using hfor
      · rw [eval_upd2 M ρ l₁ l₂ u u'
              (fun hx ↦ h₁ (Or.inr (Or.inr ⟨f, Multiset.mem_cons_of_mem hf', hx⟩)))
              (fun hx ↦ h₂ (Or.inr (Or.inr ⟨f, Multiset.mem_cons_of_mem hf', hx⟩)))] at hfor
        exact False.elim (hΔ ⟨f, hf', hfor⟩)
  | @andL op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ _ ih =>
    classical
    intro ρ hC hΓ
    obtain ⟨u, u', hle, hA, hB⟩ :=
      (forces_opAnd_iff M I op _ _ _).mp (hΓ _ (Multiset.mem_cons_self _ _))
    have hℓ : ℓ.eval M (fun y ↦ if y = l₁ then u else if y = l₂ then u' else ρ y) =
        ℓ.eval M ρ := eval_upd2 M ρ l₁ l₂ u u'
      (fun hx ↦ h₁ (Or.inr (Or.inl ⟨(_, ℓ), Multiset.mem_cons_self _ _, hx⟩)))
      (fun hx ↦ h₂ (Or.inr (Or.inl ⟨(_, ℓ), Multiset.mem_cons_self _ _, hx⟩)))
    obtain ⟨f, hf, hfor⟩ := sound_fresh2_upd M I ρ u u' h₁ h₂
      hC hΓ
      (c' := (.opApp op (.letter l₁) (.letter l₂), ℓ))
      (Γ' := {(A, .letter l₁), (B, .letter l₂)})
      (by simpa [hne.symm, hℓ] using hle)
      (fun g hg ↦ (Multiset.mem_cons.mp hg).elim
        (fun h ↦ by subst h; simpa using hA)
        (fun h ↦ by rw [Multiset.mem_singleton.mp h]; simpa [hne.symm] using hB))
      (fun ρ' hC' hΓ' ↦ ih ρ' hC' fun g hg ↦ (Multiset.mem_cons.mp hg).elim
        (fun h ↦ h ▸ hΓ' _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
        (fun h ↦ (Multiset.mem_cons.mp h).elim
          (fun h' ↦ h' ▸ hΓ' _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
            (Multiset.mem_singleton_self _)))))
          (fun h' ↦ hΓ' g (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h'))))))
    rw [eval_upd2 M ρ l₁ l₂ u u' (fun hx ↦ h₁ (Or.inr (Or.inr ⟨f, hf, hx⟩)))
          (fun hx ↦ h₂ (Or.inr (Or.inr ⟨f, hf, hx⟩)))] at hfor
    exact ⟨f, hf, hfor⟩
  | aAndR _ _ ih₁ ih₂ =>
    intro ρ hC hΓ
    rcases ih₁ ρ hC hΓ with ⟨f, hf, hA⟩
    rcases Multiset.mem_cons.mp hf with rfl | hf'
    · rcases ih₂ ρ hC hΓ with ⟨g, hg, hB⟩
      rcases Multiset.mem_cons.mp hg with rfl | hg'
      · exact ⟨(_, _), Multiset.mem_cons_self _ _,
          ⟨_, _, hC _ (Multiset.mem_cons_self _ _), hA, hB⟩⟩
      · exact ⟨g, Multiset.mem_cons_of_mem hg', hB⟩
    · exact ⟨f, Multiset.mem_cons_of_mem hf', hA⟩
  | mAndR _ _ ih₁ ih₂ =>
    intro ρ hC hΓ
    rcases ih₁ ρ hC hΓ with ⟨f, hf, hfor⟩
    rcases Multiset.mem_cons.mp hf with rfl | hf'
    · exact ⟨(_, _), Multiset.mem_cons_self _ _, hfor⟩
    · rcases Multiset.mem_cons.mp hf' with rfl | hf''
      · rcases ih₂ ρ hC hΓ with ⟨g, hg, hgfor⟩
        rcases Multiset.mem_cons.mp hg with rfl | hg'
        · exact ⟨(_, _), Multiset.mem_cons_self _ _, hgfor⟩
        · rcases Multiset.mem_cons.mp hg' with rfl | hg''
          · exact ⟨(_, _), Multiset.mem_cons_self _ _,
              ⟨_, _, hC _ (Multiset.mem_cons_self _ _), hfor, hgfor⟩⟩
          · exact ⟨g, Multiset.mem_cons_of_mem hg'', hgfor⟩
      · exact ⟨f, Multiset.mem_cons_of_mem hf'', hfor⟩
  | aOrL _ _ ih₁ ih₂ =>
    intro ρ hC hΓ
    rcases hΓ _ (Multiset.mem_cons_self _ _) with hA | hB
    · exact ih₁ ρ hC fun f hf ↦ (Multiset.mem_cons.mp hf).elim (fun h ↦ h ▸ hA)
        (fun h ↦ hΓ f (Multiset.mem_cons_of_mem h))
    · exact ih₂ ρ hC fun f hf ↦ (Multiset.mem_cons.mp hf).elim (fun h ↦ h ▸ hB)
        (fun h ↦ hΓ f (Multiset.mem_cons_of_mem h))
  | aOrR₁ _ ih =>
    exact fun ρ hC hΓ ↦ let ⟨f, hf, hfor⟩ := ih ρ hC hΓ
    (Multiset.mem_cons.mp hf).elim
      (fun h ↦ by subst h; exact ⟨(_, _), Multiset.mem_cons_self _ _, Or.inl hfor⟩)
      (fun h ↦ ⟨f, Multiset.mem_cons_of_mem h, hfor⟩)
  | aOrR₂ _ ih =>
    exact fun ρ hC hΓ ↦ let ⟨f, hf, hfor⟩ := ih ρ hC hΓ
    (Multiset.mem_cons.mp hf).elim
      (fun h ↦ by subst h; exact ⟨(_, _), Multiset.mem_cons_self _ _, Or.inr hfor⟩)
      (fun h ↦ ⟨f, Multiset.mem_cons_of_mem h, hfor⟩)
  | refl _ _ ih =>
    exact fun ρ hC hΓ ↦
      ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ M.le_refl _) (hC c)) hΓ
  | @trans C Γ Δ ℓ₀ ℓ₁ ℓ _ ih =>
    intro ρ hC hΓ
    refine ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl
    exact M.le_trans (hC (ℓ₀, ℓ₁) (Multiset.mem_cons_self _ _))
      (hC (ℓ₁, ℓ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | idemA _ _ ih =>
    exact fun ρ hC hΓ ↦
      ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ M.add_self_le _) (hC c)) hΓ
  | unit₁ op _ _ ih =>
    exact fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
      (fun h ↦ by subst h; simp [opBin_unit_right, M.le_refl]) (hC c)) hΓ
  | unit₂ op _ _ ih =>
    exact fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
      (fun h ↦ by subst h; simp [opBin_unit_left, M.le_refl]) (hC c)) hΓ
  | exch op _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_
      (fun h ↦ hC c (Multiset.mem_cons_of_mem h))) hΓ
    rintro rfl; simpa [opBin_comm] using hC _ (Multiset.mem_cons_self _ _)
  | @assoc₁ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ _ ih =>
    classical
    intro ρ hC hΓ
    let v : W := M.opBin op (ℓ₃.eval M ρ) (ℓ₂.eval M ρ)
    have h4 := eval_upd1 M ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have h3 := eval_upd1 M ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have h2 := eval_upd1 M ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have hℓ := eval_upd1 M ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hx⟩)
    refine sound_assoc_upd M I ρ v h₀ hC hΓ
      (d₁ := (.opApp op ℓ₃ ℓ₂, .letter l₀)) (d₂ := (.opApp op ℓ₄ (.letter l₀), ℓ))
      (by simp [v, h3, h2, M.le_refl]) ?_ ih
    simp only [BILabel.eval_opApp, BILabel.eval, ite_true, v, h4, hℓ, ← opBin_assoc]
    exact M.le_trans
      (opBin_mono M op (by simpa using hC _ (Multiset.mem_cons_self _ _)) (M.le_refl _))
      (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | @assoc₂ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ _ ih =>
    classical
    intro ρ hC hΓ
    let v : W := M.opBin op (ℓ₁.eval M ρ) (ℓ₄.eval M ρ)
    have h4 := eval_upd1 M ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have h3 := eval_upd1 M ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have h1 := eval_upd1 M ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have hℓ := eval_upd1 M ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hx⟩)
    refine sound_assoc_upd M I ρ v h₀ hC hΓ
      (d₁ := (.opApp op ℓ₁ ℓ₄, .letter l₀)) (d₂ := (.opApp op (.letter l₀) ℓ₃, ℓ))
      (by simp [v, h1, h4, M.le_refl]) ?_ ih
    simp only [BILabel.eval_opApp, BILabel.eval, ite_true, v, h3, hℓ, opBin_assoc]
    exact M.le_trans
      (opBin_mono M op (M.le_refl _) (by simpa using hC _ (Multiset.mem_cons_self _ _)))
      (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | projA₁ _ ih | projA₂ _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl; first
    | exact M.le_trans (M.le_add _ _) (hC _ (Multiset.mem_cons_self _ _))
    | exact M.le_trans (M.le_add_right _ _) (hC _ (Multiset.mem_cons_self _ _))
  | projM₁ hside _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl; rcases hside with rfl | rfl
    · simpa [M.mul_one] using hC _ (Multiset.mem_cons_self _ _)
    · exact M.le_trans (M.le_trans (M.le_top _) (M.top_le_mul_right _))
        (hC _ (Multiset.mem_cons_self _ _))
  | projM₂ hside _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl; rcases hside with rfl | rfl
    · simpa [M.one_mul] using hC _ (Multiset.mem_cons_self _ _)
    · exact M.le_trans (M.le_trans (M.le_top _) (M.top_le_mul _))
        (hC _ (Multiset.mem_cons_self _ _))
  | projMAbs₁ _ _ ih | projMAbs₂ _ _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl; first
    | exact M.le_trans (M.top_le_mul _) (hC _ (Multiset.mem_cons_self _ _))
    | exact M.le_trans (M.top_le_mul_right _) (hC _ (Multiset.mem_cons_self _ _))
  | compat₁ op _ ih | compat₂ op _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hΓ
    rintro rfl; simp only [BILabel.eval_opApp]; first
    | exact M.le_trans (opBin_mono M op (hC _ (Multiset.mem_cons_self _ _)) (M.le_refl _))
        (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
    | exact M.le_trans (opBin_mono M op (M.le_refl _) (hC _ (Multiset.mem_cons_self _ _)))
        (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | kL _ ih =>
    refine fun ρ hC hΓ ↦ ih ρ hC fun f hf ↦ (Multiset.mem_cons.mp hf).elim ?_
      (fun h ↦ hΓ f (Multiset.mem_cons_of_mem h))
    rintro rfl; exact (hΓ _ (Multiset.mem_cons_self _ _)).mono (hC _ (Multiset.mem_cons_self _ _))
  | kR _ ih =>
    refine fun ρ hC hΓ ↦ let ⟨f, hf, hfor⟩ := ih ρ hC hΓ; (Multiset.mem_cons.mp hf).elim ?_
      (fun h ↦ ⟨f, Multiset.mem_cons_of_mem h, hfor⟩)
    rintro rfl
    exact ⟨(_, _), Multiset.mem_cons_self _ _, hfor.mono (hC _ (Multiset.mem_cons_self _ _))⟩
  | wkL _ ih =>
    exact fun ρ hC hΓ ↦ ih ρ (fun c hc ↦ hC c (Multiset.mem_add.mpr (Or.inl hc)))
      (fun f hf ↦ hΓ f (Multiset.mem_add.mpr (Or.inl hf)))
  | wkR _ ih =>
    exact fun ρ hC hΓ ↦ let ⟨f, hf, hfor⟩ := ih ρ hC hΓ; ⟨f, Multiset.mem_add.mpr (Or.inl hf), hfor⟩
  | ctrL _ ih =>
    exact fun ρ hC hΓ ↦ ih ρ
      (fun c hc ↦ (Multiset.mem_add.mp hc).elim (hC c)
        (fun h ↦ hC c (Multiset.mem_add.mpr (.inr h))))
      (fun f hf ↦ (Multiset.mem_add.mp hf).elim (hΓ f)
        (fun h ↦ hΓ f (Multiset.mem_add.mpr (.inr h))))
  | ctrR _ ih =>
    exact fun ρ hC hΓ ↦ let ⟨f, hf, hfor⟩ := ih ρ hC hΓ
    (Multiset.mem_add.mp hf).elim (fun h ↦ ⟨f, h, hfor⟩)
      (fun h ↦ ⟨f, Multiset.mem_add.mpr (Or.inr h), hfor⟩)

/-- Soundness of repaired `GBI` (`GBIDeriv`) with respect to `dmKRS`. -/
theorem GBIDeriv.sound {S : GBISeq P L} (d : GBIDeriv S) : S.Valid.{u, v, w} :=
  GBIDerivGen.sound (absProj := true) d

/-- Every theorem of `GBI` is valid in double-monoid Kripke resource semantics (`dmKRS`). -/
theorem GBIProvable.sound {A : BIFormula P} (h : GBIProvable A) : BIFormula.IsDMValid.{u, w} A := by
  obtain ⟨l, ⟨d⟩⟩ := h; intro W M I
  obtain ⟨f, hf, hfor⟩ := GBIDeriv.sound d W M I (fun _ ↦ M.one)
    (fun c hc ↦ by rw [Multiset.mem_singleton.mp hc]; exact M.le_refl M.one)
    (fun _ hf ↦ False.elim (Multiset.notMem_zero _ hf))
  rw [Multiset.mem_singleton.mp hf] at hfor; exact hfor

end Soundness

/-! ### Figure 15 Projection Discrepancy (`Fin 3` Countermodel) -/

section ErratumCountermodel

variable {P : Type u} {L : Type v}

/-- Multiplicative operation on the 3-element countermodel `Fin 3 = {0 < 1 < 2}` (representing
$0 < 1 < \infty$): $1$ is the unit, $0$ is multiplicatively absorbing ($0 \otimes x = 0$), and
$2 \otimes 2 = 2$. Every `ResourceMonoid` axiom except $\infty \sqsubseteq \infty \otimes w$
holds, together with $x \sqsubseteq x \otimes \infty$. -/
def erratumMul : Fin 3 → Fin 3 → Fin 3
  | 0, _ => 0
  | _, 0 => 0
  | x, y => max x y

/-- Binary operation on `Fin 3` selected by `BIOp`: `erratumMul` for `.mul` and `max` for
`.add`. -/
def erratumOp : BIOp → Fin 3 → Fin 3 → Fin 3
  | .mul => erratumMul
  | .add => max

/-- Label evaluation into the 3-element countermodel `Fin 3` ($0 = \mathrm{a}$, $1 = \mathrm{m}$,
$2 = \varpi$, $\oplus = \max$, $\otimes =$ `erratumMul`). -/
@[simp] def erratumEval (ρ : L → Fin 3) : BILabel L → Fin 3
  | .letter l => ρ l
  | .mUnit => 1
  | .aUnit => 0
  | .bot => 2
  | .mApp ℓ₁ ℓ₂ => erratumMul (erratumEval ρ ℓ₁) (erratumEval ρ ℓ₂)
  | .aApp ℓ₁ ℓ₂ => max (erratumEval ρ ℓ₁) (erratumEval ρ ℓ₂)

@[simp] private lemma erratumEval_opApp (ρ : L → Fin 3) (op : BIOp) (ℓ₁ ℓ₂ : BILabel L) :
    erratumEval ρ (.opApp op ℓ₁ ℓ₂) = erratumOp op (erratumEval ρ ℓ₁) (erratumEval ρ ℓ₂) := by
  cases op <;> rfl

private lemma erratumOp_assoc :
    ∀ op : BIOp, ∀ x y z : Fin 3,
      erratumOp op (erratumOp op x y) z = erratumOp op x (erratumOp op y z) := by
  intro op; cases op <;> decide

private lemma erratumOp_comm :
    ∀ op : BIOp, ∀ x y : Fin 3, erratumOp op x y = erratumOp op y x := by
  intro op; cases op <;> decide

private lemma erratumOp_mono :
    ∀ op : BIOp, ∀ x y x' y' : Fin 3,
      x ≤ y → x' ≤ y' → erratumOp op x x' ≤ erratumOp op y y' := by
  intro op; cases op <;> decide

private lemma erratumEval_upd1 (ρ : L → Fin 3) [DecidableEq L]
    (x : L) (v : Fin 3) {ℓ : BILabel L} (h : x ∉ ℓ.letters) :
    erratumEval (fun y ↦ if y = x then v else ρ y) ℓ = erratumEval ρ ℓ := by
  induction ℓ with
  | letter l => have hne : l ≠ x := fun hl ↦ h (hl ▸ rfl); simp [hne]
  | mUnit | aUnit | bot => rfl
  | mApp _ _ ih₁ ih₂ | aApp _ _ ih₁ ih₂ =>
    simp only [erratumEval, ih₁ (fun hx ↦ h (Or.inl hx)), ih₂ (fun hx ↦ h (Or.inr hx))]

/-- Invariant satisfied by sequents whose antecedent formulas belong to $\{\bot, q\}$ and whose
succedent formulas are all $p$. -/
def OnlyBotAndDistinctAtoms (p q : P) (S : GBISeq P L) : Prop :=
  (∀ f ∈ S.ant, f.1 = .aBot ∨ f.1 = .atom q) ∧ (∀ f ∈ S.suc, f.1 = .atom p)

private lemma erratum_assoc_upd (ρ : L → Fin 3) [DecidableEq L]
    {C : Multiset (BILabel L × BILabel L)} {Γ Δ : Multiset (BIFormula P × BILabel L)}
    {c₁ c₂ d₁ d₂ : BILabel L × BILabel L} {l₀ : L} (v : Fin 3)
    (h₀ : l₀ ∉ (⟨c₁ ::ₘ c₂ ::ₘ C, Γ, Δ⟩ : GBISeq P L).letters)
    (hC : ∀ c ∈ c₁ ::ₘ c₂ ::ₘ C, erratumEval ρ c.1 ≤ erratumEval ρ c.2)
    (hBot : ∀ f ∈ Γ, f.1 = .aBot → (2 : Fin 3) ≤ erratumEval ρ f.2)
    (hSuc : ∀ f ∈ Δ, ¬ ((2 : Fin 3) ≤ erratumEval ρ f.2))
    (hd₁ : erratumEval (fun y ↦ if y = l₀ then v else ρ y) d₁.1 ≤
      erratumEval (fun y ↦ if y = l₀ then v else ρ y) d₁.2)
    (hd₂ : erratumEval (fun y ↦ if y = l₀ then v else ρ y) d₂.1 ≤
      erratumEval (fun y ↦ if y = l₀ then v else ρ y) d₂.2)
    (ih : ∀ ρ',
      (∀ c ∈ d₁ ::ₘ d₂ ::ₘ C, erratumEval ρ' c.1 ≤ erratumEval ρ' c.2) →
      (∀ f ∈ Γ, f.1 = .aBot → (2 : Fin 3) ≤ erratumEval ρ' f.2) →
      (∀ f ∈ Δ, ¬ ((2 : Fin 3) ≤ erratumEval ρ' f.2)) → False) : False :=
  ih (fun y ↦ if y = l₀ then v else ρ y)
    (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ hd₁) fun hc' ↦
      (Multiset.mem_cons.mp hc').elim (fun h ↦ h ▸ hd₂) fun hc'' ↦ by
        rw [erratumEval_upd1 ρ l₀ v (fun hx ↦ h₀ (Or.inl ⟨c,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''), Or.inl hx⟩)),
            erratumEval_upd1 ρ l₀ v (fun hx ↦ h₀ (Or.inl ⟨c,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc''), Or.inr hx⟩))]
        exact hC c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc'')))
    (fun f hf hB ↦ by
      rw [erratumEval_upd1 ρ l₀ v (fun hx ↦ h₀ (Or.inr (Or.inl ⟨f, hf, hx⟩)))]
      exact hBot f hf hB)
    (fun f hf ↦ by
      rw [erratumEval_upd1 ρ l₀ v (fun hx ↦ h₀ (Or.inr (Or.inr ⟨f, hf, hx⟩)))]
      exact hSuc f hf)

/-- Every `PrintedGBIDeriv` derivation of an `OnlyBotAndDistinctAtoms` sequent with $p \neq q$ is
sound on the 3-element countermodel `Fin 3`. -/
theorem PrintedGBIDeriv.sound_erratumCountermodel {p q : P} (hpq : p ≠ q)
    {S : GBISeq P L} (d : PrintedGBIDeriv S)
    (hform : OnlyBotAndDistinctAtoms p q S) (ρ : L → Fin 3)
    (hC : ∀ c ∈ S.cons, erratumEval ρ c.1 ≤ erratumEval ρ c.2)
    (hBot : ∀ f ∈ S.ant, f.1 = .aBot → (2 : Fin 3) ≤ erratumEval ρ f.2)
    (hSuc : ∀ f ∈ S.suc, ¬ ((2 : Fin 3) ≤ erratumEval ρ f.2)) : False := by
  induction d generalizing ρ with
  | aBotR => exact hSuc _ (Multiset.mem_cons_self _ _) (hC _ (Multiset.mem_cons_self _ _))
  | id =>
    have h1 := hform.1 _ (Multiset.mem_cons_self _ _)
    rw [hform.2 _ (Multiset.mem_cons_self _ _)] at h1
    rcases h1 with h | h; · cases h
    · exact hpq (BIFormula.atom.inj h)
  | mTopR | aTopR | aAndR _ _ _ _ | mAndR _ _ _ _ | aOrR₁ _ _ | aOrR₂ _ _ =>
    have h := hform.2 _ (Multiset.mem_cons_self _ _); cases h
  | impR op _ _ _ _ _ =>
    have h := hform.2 _ (Multiset.mem_cons_self _ _); cases op <;> cases h
  | mTopL _ _ | aTopL _ _ | aOrL _ _ _ _ =>
    rcases hform.1 _ (Multiset.mem_cons_self _ _) with h | h <;> cases h
  | impL op _ _ _ _ | andL op _ _ _ _ _ =>
    rcases hform.1 _ (Multiset.mem_cons_self _ _) with h | h <;> (cases op <;> cases h)
  | projMAbs₁ habs _ _ | projMAbs₂ habs _ _ => cases habs
  | aBotL _ ih =>
    refine ih ⟨fun f hf ↦ hform.1 f (Multiset.mem_cons_of_mem hf), hform.2⟩ ρ
      (fun c hc ↦ (Multiset.mem_cons.mp hc).elim
        (fun h ↦ h ▸ hBot _ (Multiset.mem_cons_self _ _) rfl) (hC c))
      (fun f hf hB ↦ hBot f (Multiset.mem_cons_of_mem hf) hB) hSuc
  | refl _ _ ih =>
    exact ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ h ▸ le_rfl) (hC c))
      hBot hSuc
  | @trans C Γ Δ ℓ₀ ℓ₁ ℓ _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl
    exact le_trans (hC (ℓ₀, ℓ₁) (Multiset.mem_cons_self _ _))
      (hC (ℓ₁, ℓ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | idemA _ _ ih =>
    exact ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim (fun h ↦ by subst h; simp) (hC c))
      hBot hSuc
  | unit₁ op _ _ ih =>
    have hm : ∀ x : Fin 3, erratumMul x 1 = x := by decide
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl; cases op <;> simp [BILabel.opApp, BILabel.opUnit, hm]
  | unit₂ op _ _ ih =>
    have hm : ∀ x : Fin 3, erratumMul 1 x = x := by decide
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl; cases op <;> simp [BILabel.opApp, BILabel.opUnit, hm]
  | exch op _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_
      (fun h ↦ hC c (Multiset.mem_cons_of_mem h))) hBot hSuc
    rintro rfl; simpa [erratumOp_comm] using hC _ (Multiset.mem_cons_self _ _)
  | @assoc₁ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ _ ih =>
    classical
    let v : Fin 3 := erratumOp op (erratumEval ρ ℓ₃) (erratumEval ρ ℓ₂)
    have h4 := erratumEval_upd1 ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have h3 := erratumEval_upd1 ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have h2 := erratumEval_upd1 ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have hℓ := erratumEval_upd1 ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hx⟩)
    refine erratum_assoc_upd ρ v h₀ hC hBot hSuc
      (d₁ := (.opApp op ℓ₃ ℓ₂, .letter l₀)) (d₂ := (.opApp op ℓ₄ (.letter l₀), ℓ))
      (by simp [v, h3, h2]) ?_ (ih hform)
    simp only [erratumEval_opApp, erratumEval, ite_true, v, h4, hℓ, ← erratumOp_assoc]
    exact le_trans
      (erratumOp_mono op _ _ _ _ (by simpa using hC _ (Multiset.mem_cons_self _ _)) le_rfl)
      (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | @assoc₂ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ _ ih =>
    classical
    let v : Fin 3 := erratumOp op (erratumEval ρ ℓ₁) (erratumEval ρ ℓ₄)
    have h4 := erratumEval_upd1 ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have h3 := erratumEval_upd1 ρ l₀ v fun hx ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr hx)⟩)
    have h1 := erratumEval_upd1 ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl hx)⟩)
    have hℓ := erratumEval_upd1 ρ l₀ v fun hx ↦
      h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr hx⟩)
    refine erratum_assoc_upd ρ v h₀ hC hBot hSuc
      (d₁ := (.opApp op ℓ₁ ℓ₄, .letter l₀)) (d₂ := (.opApp op (.letter l₀) ℓ₃, ℓ))
      (by simp [v, h1, h4]) ?_ (ih hform)
    simp only [erratumEval_opApp, erratumEval, ite_true, v, h3, hℓ, erratumOp_assoc]
    exact le_trans
      (erratumOp_mono op _ _ _ _ le_rfl (by simpa using hC _ (Multiset.mem_cons_self _ _)))
      (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | projA₁ _ ih | projA₂ _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl
    first
    | exact le_trans (le_max_left _ _) (hC _ (Multiset.mem_cons_self _ _))
    | exact le_trans (le_max_right _ _) (hC _ (Multiset.mem_cons_self _ _))
  | projM₁ hside _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl; rcases hside with rfl | rfl
    · simpa [show ∀ x : Fin 3, erratumMul x 1 = x by decide] using hC _ (Multiset.mem_cons_self _ _)
    · exact le_trans ((by decide : ∀ x : Fin 3, x ≤ erratumMul x 2) _)
        (hC _ (Multiset.mem_cons_self _ _))
  | projM₂ hside _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl; rcases hside with rfl | rfl
    · simpa [show ∀ x : Fin 3, erratumMul 1 x = x by decide] using hC _ (Multiset.mem_cons_self _ _)
    · exact le_trans ((by decide : ∀ x : Fin 3, x ≤ erratumMul 2 x) _)
        (hC _ (Multiset.mem_cons_self _ _))
  | compat₁ op _ ih | compat₂ op _ ih =>
    refine ih hform ρ (fun c hc ↦ (Multiset.mem_cons.mp hc).elim ?_ (hC c)) hBot hSuc
    rintro rfl; rw [erratumEval_opApp]
    first
    | exact le_trans (erratumOp_mono op _ _ _ _ (hC _ (Multiset.mem_cons_self _ _)) le_rfl)
        (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
    | exact le_trans (erratumOp_mono op _ _ _ _ le_rfl (hC _ (Multiset.mem_cons_self _ _)))
        (by simpa using hC _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  | kL _ ih =>
    refine ih ⟨fun f hf ↦ ?_, hform.2⟩ ρ hC (fun f hf hB ↦ ?_) hSuc
    · rcases Multiset.mem_cons.mp hf with rfl | hf'
      · simpa using hform.1 (_, _) (Multiset.mem_cons_self _ _)
      · exact hform.1 f (Multiset.mem_cons_of_mem hf')
    · rcases Multiset.mem_cons.mp hf with rfl | hf'
      · exact le_trans (hBot _ (Multiset.mem_cons_self _ _) hB) (hC _ (Multiset.mem_cons_self _ _))
      · exact hBot f (Multiset.mem_cons_of_mem hf') hB
  | kR _ ih =>
    refine ih ⟨hform.1, fun f hf ↦ ?_⟩ ρ hC hBot (fun f hf hle ↦ ?_)
    · rcases Multiset.mem_cons.mp hf with rfl | hf'
      · simpa using hform.2 (_, _) (Multiset.mem_cons_self _ _)
      · exact hform.2 f (Multiset.mem_cons_of_mem hf')
    · rcases Multiset.mem_cons.mp hf with rfl | hf'
      · exact hSuc _ (Multiset.mem_cons_self _ _) (le_trans hle (hC _ (Multiset.mem_cons_self _ _)))
      · exact hSuc f (Multiset.mem_cons_of_mem hf') hle
  | wkL _ ih =>
    exact ih ⟨fun f hf ↦ hform.1 f (Multiset.mem_add.mpr (Or.inl hf)), hform.2⟩ ρ
      (fun c hc ↦ hC c (Multiset.mem_add.mpr (Or.inl hc)))
      (fun f hf hB ↦ hBot f (Multiset.mem_add.mpr (Or.inl hf)) hB) hSuc
  | wkR _ ih =>
    exact ih ⟨hform.1, fun f hf ↦ hform.2 f (Multiset.mem_add.mpr (Or.inl hf))⟩ ρ
      hC hBot (fun f hf ↦ hSuc f (Multiset.mem_add.mpr (Or.inl hf)))
  | ctrL _ ih =>
    exact ih ⟨fun f hf ↦ (Multiset.mem_add.mp hf).elim (hform.1 f)
        (fun h ↦ hform.1 f (Multiset.mem_add.mpr (Or.inr h))), hform.2⟩ ρ
      (fun c hc ↦ (Multiset.mem_add.mp hc).elim (hC c)
        (fun h ↦ hC c (Multiset.mem_add.mpr (Or.inr h))))
      (fun f hf hB ↦ (Multiset.mem_add.mp hf).elim (fun h ↦ hBot f h hB)
        (fun h ↦ hBot f (Multiset.mem_add.mpr (Or.inr h)) hB)) hSuc
  | ctrR _ ih =>
    exact ih ⟨hform.1, fun f hf ↦ (Multiset.mem_add.mp hf).elim (hform.2 f)
      (fun h ↦ hform.2 f (Multiset.mem_add.mpr (Or.inr h)))⟩ ρ hC hBot
      (fun f hf ↦ (Multiset.mem_add.mp hf).elim (hSuc f)
        (fun h ↦ hSuc f (Multiset.mem_add.mpr (Or.inr h))))

/-- Witness of the Figure 15 discrepancy: for distinct atoms $p \neq q$ and distinct labels
$l_0 \neq l_1, l_0 \neq l$, the `BTOL`-translated sequent
$\mathfrak{m}(l_0, l_1) \leqslant l, \bot : l_0, q : l_1 \Rightarrow p : l$ has no derivation in
`PrintedGBIDeriv`. -/
theorem not_printedGBIDeriv_bot_mComb {p q : P} (hpq : p ≠ q)
    {l₀ l₁ l : L} (h01 : l₀ ≠ l₁) (h0l : l₀ ≠ l) :
    ¬ Nonempty (PrintedGBIDeriv ⟨{(.mApp (.letter l₀) (.letter l₁), .letter l)},
      {(.aBot, .letter l₀), (.atom q, .letter l₁)}, {(.atom p, .letter l)}⟩) := by
  classical
  rintro ⟨d⟩
  let ρ : L → Fin 3 := fun x ↦ if x = l₀ then 2 else 0
  refine PrintedGBIDeriv.sound_erratumCountermodel hpq d ?_ ρ ?_ ?_ ?_
  · refine ⟨fun f hf ↦ ?_, fun f hf ↦ by rw [Multiset.mem_singleton.mp hf]⟩
    dsimp only at hf; rcases Multiset.mem_cons.mp hf with rfl | hf''
    · exact Or.inl rfl
    · rw [Multiset.mem_singleton.mp hf'']; exact Or.inr rfl
  · intro c hc; rw [Multiset.mem_singleton.mp hc]; simp [ρ, h01.symm, h0l.symm, erratumMul]
  · intro f hf hB
    dsimp only at hf; rcases Multiset.mem_cons.mp hf with rfl | hf''
    · simp [ρ]
    · rw [Multiset.mem_singleton.mp hf''] at hB; cases hB
  · intro f hf; rw [Multiset.mem_singleton.mp hf]; simp [ρ, h0l.symm]

/-- Contrast in `LBI`: $\bot , q \Rightarrow p$ is derivable in a single $(\bot_l)$ step. -/
def lbiDerivBotMComb (p q : P) : LBIDeriv (.mComb (.form .aBot) (.form (.atom q))) (.atom p) :=
  .aBotL (.mLeft .hole (.form (.atom q))) (.atom p)

/-- Contrast in repaired `GBI`: $\mathfrak{m}(l_0, l_1) \leqslant l, \bot : l_0, q : l_1
\Rightarrow p : l$ is derivable via $(\bot_l)$, $(C^1_{\mathfrak{m}})$, `projMAbs₁`, and
$(\bot_r)$. -/
def gbiDerivBotMComb (p q : P) (l₀ l₁ l : L) :
    GBIDeriv ⟨{(.mApp (.letter l₀) (.letter l₁), .letter l)},
      {(.aBot, .letter l₀), (.atom q, .letter l₁)}, {(.atom p, .letter l)}⟩ :=
  GBIDerivGen.aBotL (.compat₁ .mul (.projMAbs₁ rfl .aBotR))

end ErratumCountermodel

/-! ### Height-Preserving Label Substitution in `GBI` -/

section Substitution

variable {P : Type u} {L₁ : Type v} {L₂ : Type v'}

/-- Every finite set in an infinite type avoids two distinct fresh elements. -/
lemma exists_fresh_two [Infinite L₂] (S : Set L₂) (hS : S.Finite) :
    ∃ l₁ l₂ : L₂, l₁ ≠ l₂ ∧ l₁ ∉ S ∧ l₂ ∉ S := by
  obtain ⟨l₁, h₁⟩ := hS.exists_notMem
  obtain ⟨l₂, h₂⟩ := (hS.insert l₁).exists_notMem
  exact ⟨l₁, l₂, fun heq ↦ h₂ (heq ▸ Set.mem_insert l₁ S), h₁,
    fun hm ↦ h₂ (Set.mem_insert_of_mem l₁ hm)⟩

/-- Congruence for constraint multiset substitution on letters occurring in the multiset. -/
lemma map_cons_congr {σ₁ σ₂ : L₁ → BILabel L₂}
    {C : Multiset (BILabel L₁ × BILabel L₁)}
    (h : ∀ c ∈ C, ∀ x, (x ∈ c.1.letters ∨ x ∈ c.2.letters) → σ₁ x = σ₂ x) :
    C.map (fun c ↦ (c.1.subst σ₁, c.2.subst σ₁)) =
      C.map (fun c ↦ (c.1.subst σ₂, c.2.subst σ₂)) :=
  Multiset.map_congr rfl fun c hc ↦
    Prod.ext (BILabel.subst_congr fun x hx ↦ h c hc x (Or.inl hx))
      (BILabel.subst_congr fun x hx ↦ h c hc x (Or.inr hx))

/-- Congruence for labeled-formula multiset substitution on letters occurring in the multiset. -/
lemma map_form_congr {σ₁ σ₂ : L₁ → BILabel L₂}
    {Γ : Multiset (BIFormula P × BILabel L₁)}
    (h : ∀ f ∈ Γ, ∀ x ∈ f.2.letters, σ₁ x = σ₂ x) :
    Γ.map (fun f ↦ (f.1, f.2.subst σ₁)) = Γ.map (fun f ↦ (f.1, f.2.subst σ₂)) :=
  Multiset.map_congr rfl fun f hf ↦
    Prod.ext rfl (BILabel.subst_congr fun x hx ↦ h f hf x hx)

private lemma cast_subst_step {absProj : Bool} {S₁ S₂ : GBISeq P L₂} (heq : S₁ = S₂)
    (d : GBIDerivGen absProj S₁) {k : ℕ} (hk : d.height ≤ k) :
    ∃ d' : GBIDerivGen absProj S₂, d'.height ≤ k :=
  ⟨heq ▸ d, by rw [GBIDerivGen.height_cast]; exact hk⟩

private lemma subst_assoc_step {absProj : Bool} [DecidableEq L₁] [Infinite L₂]
    {C : Multiset (BILabel L₁ × BILabel L₁)} {Γ Δ : Multiset (BIFormula P × BILabel L₁)}
    {a₁ b₁ a₂ b₂ c₁ c₂ d₂ : BILabel L₁} {l₀ : L₁} (σ : L₁ → BILabel L₂)
    (d₀ : GBIDerivGen absProj ⟨(c₁, .letter l₀) ::ₘ (c₂, d₂) ::ₘ C, Γ, Δ⟩)
    (step : ∀ σ₀ : L₁ → BILabel L₂, ∃ d₀' : GBIDerivGen absProj
      ((⟨(c₁, .letter l₀) ::ₘ (c₂, d₂) ::ₘ C, Γ, Δ⟩ : GBISeq P L₁).subst σ₀),
      d₀'.height ≤ d₀.height)
    (hl₀ : l₀ ∉ (⟨(a₁, b₁) ::ₘ (a₂, b₂) ::ₘ C, Γ, Δ⟩ : GBISeq P L₁).letters)
    (hc₁ : l₀ ∉ c₁.letters) (hd₂ : l₀ ∉ d₂.letters)
    (c₂' : L₂ → BILabel L₂)
    (hc₂ : ∀ l₀' : L₂, c₂.subst (fun x ↦ if x = l₀ then .letter l₀' else σ x) = c₂' l₀')
    (f : ∀ {l₀' : L₂} {C' Γ' Δ'},
      l₀' ∉ (⟨(a₁.subst σ, b₁.subst σ) ::ₘ (a₂.subst σ, b₂.subst σ) ::ₘ C', Γ', Δ'⟩ :
        GBISeq P L₂).letters →
      GBIDerivGen absProj ⟨(c₁.subst σ, .letter l₀') ::ₘ (c₂' l₀', d₂.subst σ) ::ₘ C', Γ', Δ'⟩ →
      GBIDerivGen absProj ⟨(a₁.subst σ, b₁.subst σ) ::ₘ (a₂.subst σ, b₂.subst σ) ::ₘ C', Γ', Δ'⟩)
    (hf : ∀ {l₀' : L₂} {C' Γ' Δ'} h d',
      (f (l₀' := l₀') (C' := C') (Γ' := Γ') (Δ' := Δ') h d').height = 1 + d'.height) :
    ∃ d' : GBIDerivGen absProj
      ((⟨(a₁, b₁) ::ₘ (a₂, b₂) ::ₘ C, Γ, Δ⟩ : GBISeq P L₁).subst σ),
      d'.height ≤ 1 + d₀.height := by
  let S₀ : GBISeq P L₁ := ⟨(a₁, b₁) ::ₘ (a₂, b₂) ::ₘ C, Γ, Δ⟩
  obtain ⟨l₀', h₀'⟩ := (S₀.subst σ).letters_finite.exists_notMem
  let σ' : L₁ → BILabel L₂ := fun x ↦ if x = l₀ then .letter l₀' else σ x
  obtain ⟨d₀', hd₀⟩ := step σ'
  have hag : ∀ x ∈ S₀.letters, σ' x = σ x := fun x hx ↦ by
    have hne : x ≠ l₀ := fun h ↦ hl₀ (h ▸ hx); simp [σ', hne]
  have hseq : (⟨(c₁, .letter l₀) ::ₘ (c₂, d₂) ::ₘ C, Γ, Δ⟩ : GBISeq P L₁).subst σ' =
      ⟨(c₁.subst σ, .letter l₀') ::ₘ (c₂' l₀', d₂.subst σ) ::ₘ
        C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
       Γ.map (fun g ↦ (g.1, g.2.subst σ)), Δ.map (fun g ↦ (g.1, g.2.subst σ))⟩ := by
    refine GBISeq.ext ?_ ?_ ?_
    · simp only [GBISeq.subst_cons, Multiset.map_cons, BILabel.subst, σ', ite_true]
      refine congrArg₂ (· ::ₘ ·) (Prod.ext (BILabel.subst_congr fun x hx ↦ by
        simp [show x ≠ l₀ from fun h ↦ hc₁ (h ▸ hx)]) rfl)
        (congrArg₂ (· ::ₘ ·) (Prod.ext (hc₂ l₀') (BILabel.subst_congr fun x hx ↦ by
          simp [show x ≠ l₀ from fun h ↦ hd₂ (h ▸ hx)]))
          (map_cons_congr fun c hc x hx ↦ hag x (Or.inl ⟨c, Multiset.mem_cons_of_mem
            (Multiset.mem_cons_of_mem hc), hx⟩)))
    · exact map_form_congr fun g hfg x hx ↦ hag x (Or.inr (Or.inl ⟨g, hfg, hx⟩))
    · exact map_form_congr fun g hfg x hx ↦ hag x (Or.inr (Or.inr ⟨g, hfg, hx⟩))
  have hS₀ : S₀.subst σ = ⟨(a₁.subst σ, b₁.subst σ) ::ₘ (a₂.subst σ, b₂.subst σ) ::ₘ
      C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
      Γ.map (fun g ↦ (g.1, g.2.subst σ)), Δ.map (fun g ↦ (g.1, g.2.subst σ))⟩ :=
    GBISeq.ext (by simp [S₀]) rfl rfl
  have hcast : (hseq ▸ d₀').height = d₀'.height := GBIDerivGen.height_cast hseq d₀'
  exact cast_subst_step hS₀.symm (f (hS₀ ▸ h₀') (hseq ▸ d₀')) (by rw [hf, hcast]; omega)

/-- Height-preserving label substitution in `GBIDerivGen` (hence `GBIDeriv`): any derivation over
`L₁` transforms along any label substitution `σ : L₁ → BILabel L₂` into a derivation of at most
the same height over an infinite target letter type `L₂`. -/
theorem GBIDerivGen.subst_exists {absProj : Bool} [Infinite L₂] (σ : L₁ → BILabel L₂)
    {S : GBISeq P L₁} (d : GBIDerivGen absProj S) :
    ∃ d' : GBIDerivGen absProj (S.subst σ), d'.height ≤ d.height := by
  classical
  suffices ∀ n : ℕ, ∀ {S : GBISeq P L₁} (d : GBIDerivGen absProj S), d.height = n →
      ∀ σ : L₁ → BILabel L₂, ∃ d' : GBIDerivGen absProj (S.subst σ), d'.height ≤ d.height from
    this d.height d rfl σ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hd σ
    have step₁ : ∀ {S₀ : GBISeq P L₁} (d₀ : GBIDerivGen absProj S₀) (σ₀ : L₁ → BILabel L₂),
        d₀.height < d.height → ∃ d₀' : GBIDerivGen absProj (S₀.subst σ₀), d₀'.height ≤ d₀.height :=
      fun d₀ σ₀ hlt ↦ ih d₀.height (by omega) d₀ rfl σ₀
    have ax0 : ∀ {S₃ : GBISeq P L₂} (d' : GBIDerivGen absProj S₃)
        (_ : S₃ = S.subst σ := by
          simp only [GBISeq.subst, Multiset.map_cons, BILabel.subst]; try rfl)
        (_ : d'.height = 0 := by rfl),
        ∃ d₀ : GBIDerivGen absProj (S.subst σ), d₀.height ≤ d.height :=
      fun d' h₂ h0 ↦ ⟨h₂ ▸ d', by rw [GBIDerivGen.height_cast, h0]; exact Nat.zero_le _⟩
    have u1 : ∀ {S₀ : GBISeq P L₁} {S₂ S₃ : GBISeq P L₂} (d₀ : GBIDerivGen absProj S₀)
        (f : GBIDerivGen absProj S₂ → GBIDerivGen absProj S₃)
        (_ : S₀.subst σ = S₂ := by
          simp only [GBISeq.subst, Multiset.map_cons, Multiset.map_add, BILabel.subst,
            BILabel.subst_opApp, BILabel.subst_opUnit]; try rfl)
        (_ : S₃ = S.subst σ := by
          simp only [GBISeq.subst, Multiset.map_cons, Multiset.map_add, BILabel.subst,
            BILabel.subst_opApp, BILabel.subst_opUnit]; try rfl)
        (_ : d₀.height < d.height := by dsimp [GBIDerivGen.height]; omega)
        (_ : ∀ x, (f x).height = 1 + x.height := by intro _; rfl),
        ∃ d' : GBIDerivGen absProj (S.subst σ), d'.height ≤ d.height := by
      intro S₀ S₂ S₃ d₀ f h₁ h₂ hlt hf; obtain ⟨d₀', h₀⟩ := step₁ d₀ σ hlt
      exact ⟨h₂ ▸ f (h₁ ▸ d₀'), by
        rw [GBIDerivGen.height_cast, hf, GBIDerivGen.height_cast]; omega⟩
    have b2 : ∀ {S₀ U₀ : GBISeq P L₁} {S₂ U₂ S₃ : GBISeq P L₂}
        (d₁ : GBIDerivGen absProj S₀) (d₂ : GBIDerivGen absProj U₀)
        (f : GBIDerivGen absProj S₂ → GBIDerivGen absProj U₂ → GBIDerivGen absProj S₃)
        (_ : S₀.subst σ = S₂ := by
          simp only [GBISeq.subst, Multiset.map_cons, Multiset.map_add, BILabel.subst,
            BILabel.subst_opApp, BILabel.subst_opUnit]; try rfl)
        (_ : U₀.subst σ = U₂ := by
          simp only [GBISeq.subst, Multiset.map_cons, Multiset.map_add, BILabel.subst,
            BILabel.subst_opApp, BILabel.subst_opUnit]; try rfl)
        (_ : S₃ = S.subst σ := by
          simp only [GBISeq.subst, Multiset.map_cons, Multiset.map_add, BILabel.subst,
            BILabel.subst_opApp, BILabel.subst_opUnit]; try rfl)
        (_ : d₁.height < d.height := by dsimp [GBIDerivGen.height]; omega)
        (_ : d₂.height < d.height := by dsimp [GBIDerivGen.height]; omega)
        (_ : ∀ x y, (f x y).height = 1 + max x.height y.height := by intro _ _; rfl),
        ∃ d' : GBIDerivGen absProj (S.subst σ), d'.height ≤ d.height := by
      intro S₀ U₀ S₂ U₂ S₃ d₁ d₂ f h₁ h₂ h₃ hlt₁ hlt₂ hf
      obtain ⟨d₁', h₁'⟩ := step₁ d₁ σ hlt₁; obtain ⟨d₂', h₂'⟩ := step₁ d₂ σ hlt₂
      exact ⟨h₃ ▸ f (h₁ ▸ d₁') (h₂ ▸ d₂'), by
        rw [GBIDerivGen.height_cast, hf, GBIDerivGen.height_cast, GBIDerivGen.height_cast]; omega⟩
    cases d with
    | aBotR => exact ax0 .aBotR
    | id => exact ax0 .id
    | mTopR => exact ax0 .mTopR
    | aTopR => exact ax0 .aTopR
    | @impR op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      let S₃ : GBISeq P L₂ := ⟨C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
        Γ.map (fun f ↦ (f.1, f.2.subst σ)),
        (.opImp op A B, ℓ.subst σ) ::ₘ Δ.map (fun f ↦ (f.1, f.2.subst σ))⟩
      obtain ⟨l₁', l₂', hne', h₁', h₂'⟩ := exists_fresh_two S₃.letters S₃.letters_finite
      let σ' : L₁ → BILabel L₂ :=
        fun x ↦ if x = l₁ then .letter l₁' else if x = l₂ then .letter l₂' else σ x
      obtain ⟨d₀', h₀'⟩ := step₁ d₀ σ' (by dsimp [GBIDerivGen.height]; omega)
      have hag : ∀ x ∈ (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L₁).letters, σ' x = σ x :=
        fun x hx ↦ by
          simp [σ', show x ≠ l₁ from fun h ↦ h₁ (h ▸ hx), show x ≠ l₂ from fun h ↦ h₂ (h ▸ hx)]
      have hseq : (⟨(.opApp op ℓ (.letter l₁), .letter l₂) ::ₘ C, (A, .letter l₁) ::ₘ Γ,
          (B, .letter l₂) ::ₘ Δ⟩ : GBISeq P L₁).subst σ' =
          ⟨(.opApp op (ℓ.subst σ) (.letter l₁'), .letter l₂') ::ₘ
            C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
           (A, .letter l₁') ::ₘ Γ.map (fun f ↦ (f.1, f.2.subst σ)),
           (B, .letter l₂') ::ₘ Δ.map (fun f ↦ (f.1, f.2.subst σ))⟩ := by
        refine GBISeq.ext ?_ ?_ ?_
        · simp only [GBISeq.subst_cons, Multiset.map_cons, BILabel.subst_opApp, BILabel.subst,
            σ', ite_true, hne.symm, ite_false]
          rw [BILabel.subst_congr fun x hx ↦ hag x (Or.inr (Or.inr ⟨(_, ℓ),
                Multiset.mem_cons_self _ _, hx⟩)),
              map_cons_congr fun c hc x hx ↦ hag x (Or.inl ⟨c, hc, hx⟩)]
        · simp only [GBISeq.subst_ant, Multiset.map_cons, BILabel.subst, σ', ite_true]
          rw [map_form_congr fun f hf x hx ↦ hag x (Or.inr (Or.inl ⟨f, hf, hx⟩))]
        · simp only [GBISeq.subst_suc, Multiset.map_cons, BILabel.subst, σ', ite_true,
            hne.symm, ite_false]
          rw [map_form_congr fun f hf x hx ↦
            hag x (Or.inr (Or.inr ⟨f, Multiset.mem_cons_of_mem hf, hx⟩))]
      have hS₃ : S₃ = (⟨C, Γ, (.opImp op A B, ℓ) ::ₘ Δ⟩ : GBISeq P L₁).subst σ :=
        GBISeq.ext rfl rfl (by simp [S₃])
      exact cast_subst_step hS₃ (.impR op hne' h₁' h₂' (hseq ▸ d₀'))
        (by rw [GBIDerivGen.height, GBIDerivGen.height, GBIDerivGen.height_cast]; omega)
    | @andL op C Γ Δ ℓ A B l₁ l₂ hne h₁ h₂ d₀ =>
      let S₃ : GBISeq P L₂ := ⟨C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
        (.opAnd op A B, ℓ.subst σ) ::ₘ Γ.map (fun f ↦ (f.1, f.2.subst σ)),
        Δ.map (fun f ↦ (f.1, f.2.subst σ))⟩
      obtain ⟨l₁', l₂', hne', h₁', h₂'⟩ := exists_fresh_two S₃.letters S₃.letters_finite
      let σ' : L₁ → BILabel L₂ :=
        fun x ↦ if x = l₁ then .letter l₁' else if x = l₂ then .letter l₂' else σ x
      obtain ⟨d₀', h₀'⟩ := step₁ d₀ σ' (by dsimp [GBIDerivGen.height]; omega)
      have hag : ∀ x ∈ (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L₁).letters, σ' x = σ x :=
        fun x hx ↦ by
          simp [σ', show x ≠ l₁ from fun h ↦ h₁ (h ▸ hx), show x ≠ l₂ from fun h ↦ h₂ (h ▸ hx)]
      have hseq : (⟨(.opApp op (.letter l₁) (.letter l₂), ℓ) ::ₘ C,
          (A, .letter l₁) ::ₘ (B, .letter l₂) ::ₘ Γ, Δ⟩ : GBISeq P L₁).subst σ' =
          ⟨(.opApp op (.letter l₁') (.letter l₂'), ℓ.subst σ) ::ₘ
            C.map (fun c ↦ (c.1.subst σ, c.2.subst σ)),
           (A, .letter l₁') ::ₘ (B, .letter l₂') ::ₘ Γ.map (fun f ↦ (f.1, f.2.subst σ)),
           Δ.map (fun f ↦ (f.1, f.2.subst σ))⟩ := by
        refine GBISeq.ext ?_ ?_ ?_
        · simp only [GBISeq.subst_cons, Multiset.map_cons, BILabel.subst_opApp, BILabel.subst,
            σ', ite_true, hne.symm, ite_false]
          rw [BILabel.subst_congr fun x hx ↦ hag x (Or.inr (Or.inl ⟨(_, ℓ),
                Multiset.mem_cons_self _ _, hx⟩)),
              map_cons_congr fun c hc x hx ↦ hag x (Or.inl ⟨c, hc, hx⟩)]
        · simp only [GBISeq.subst_ant, Multiset.map_cons, BILabel.subst, σ', ite_true,
            hne.symm, ite_false]
          rw [map_form_congr fun f hf x hx ↦
            hag x (Or.inr (Or.inl ⟨f, Multiset.mem_cons_of_mem hf, hx⟩))]
        · exact map_form_congr fun f hf x hx ↦ hag x (Or.inr (Or.inr ⟨f, hf, hx⟩))
      have hS₃ : S₃ = (⟨C, (.opAnd op A B, ℓ) ::ₘ Γ, Δ⟩ : GBISeq P L₁).subst σ :=
        GBISeq.ext rfl (by simp [S₃]) rfl
      exact cast_subst_step hS₃ (.andL op hne' h₁' h₂' (hseq ▸ d₀'))
        (by rw [GBIDerivGen.height, GBIDerivGen.height, GBIDerivGen.height_cast]; omega)
    | @assoc₁ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      have hl₄ : l₀ ∉ ℓ₄.letters := fun h ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl h)⟩)
      exact subst_assoc_step σ d₀ (fun σ₀ ↦ step₁ d₀ σ₀ (by dsimp [GBIDerivGen.height]; omega)) h₀
        (fun hx ↦ by
          rw [BILabel.letters_opApp] at hx; rcases hx with h | h
          · exact h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
              Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr h)⟩)
          · exact h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr h)⟩))
        (fun h ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr h⟩))
        (fun l₀' ↦ .opApp op (ℓ₄.subst σ) (.letter l₀'))
        (fun l₀' ↦ by
          simp only [BILabel.subst_opApp, BILabel.subst, ite_true]
          congr 1; exact BILabel.subst_congr fun x hx ↦ by
            simp [show x ≠ l₀ from fun h ↦ hl₄ (h ▸ hx)])
        (fun hf d' ↦ by
          simpa only [BILabel.subst_opApp] using
            (GBIDerivGen.assoc₁ op (by simpa only [BILabel.subst_opApp] using hf)
              (by simpa only [BILabel.subst_opApp] using d')))
        (by intro l₀' C' Γ' Δ' h d'; cases op <;> rfl)
    | @assoc₂ op C Γ Δ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ l₀ h₀ d₀ =>
      have hl₃ : l₀ ∉ ℓ₃.letters := fun h ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
        Or.inl (by rw [BILabel.letters_opApp]; exact Or.inr h)⟩)
      exact subst_assoc_step σ d₀ (fun σ₀ ↦ step₁ d₀ σ₀ (by dsimp [GBIDerivGen.height]; omega)) h₀
        (fun hx ↦ by
          rw [BILabel.letters_opApp] at hx; rcases hx with h | h
          · exact h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
              Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl h)⟩)
          · exact h₀ (Or.inl ⟨_, Multiset.mem_cons_self _ _,
              Or.inl (by rw [BILabel.letters_opApp]; exact Or.inl h)⟩))
        (fun h ↦ h₀ (Or.inl ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Or.inr h⟩))
        (fun l₀' ↦ .opApp op (.letter l₀') (ℓ₃.subst σ))
        (fun l₀' ↦ by
          simp only [BILabel.subst_opApp, BILabel.subst, ite_true]
          congr 1; exact BILabel.subst_congr fun x hx ↦ by
            simp [show x ≠ l₀ from fun h ↦ hl₃ (h ▸ hx)])
        (fun hf d' ↦ by
          simpa only [BILabel.subst_opApp] using
            (GBIDerivGen.assoc₂ op (by simpa only [BILabel.subst_opApp] using hf)
              (by simpa only [BILabel.subst_opApp] using d')))
        (by intro l₀' C' Γ' Δ' h d'; cases op <;> rfl)
    | impL op d₁ d₂ => exact b2 d₁ d₂ (.impL op)
    | aAndR d₁ d₂ => exact b2 d₁ d₂ .aAndR
    | mAndR d₁ d₂ => exact b2 d₁ d₂ .mAndR
    | aOrL d₁ d₂ => exact b2 d₁ d₂ .aOrL
    | aBotL d₀ => exact u1 d₀ .aBotL
    | mTopL d₀ => exact u1 d₀ .mTopL
    | aTopL d₀ => exact u1 d₀ .aTopL
    | aOrR₁ d₀ => exact u1 d₀ .aOrR₁
    | aOrR₂ d₀ => exact u1 d₀ .aOrR₂
    | refl ℓ d₀ => exact u1 d₀ (.refl (ℓ.subst σ))
    | trans d₀ => exact u1 d₀ .trans
    | idemA ℓ d₀ => exact u1 d₀ (.idemA (ℓ.subst σ))
    | unit₁ op ℓ d₀ => exact u1 d₀ (.unit₁ op (ℓ.subst σ))
    | unit₂ op ℓ d₀ => exact u1 d₀ (.unit₂ op (ℓ.subst σ))
    | exch op d₀ => exact u1 d₀ (.exch op)
    | projA₁ d₀ => exact u1 d₀ .projA₁
    | projA₂ d₀ => exact u1 d₀ .projA₂
    | projM₁ hside d₀ =>
      rcases hside with rfl | rfl
      · exact u1 d₀ (.projM₁ (Or.inl rfl))
      · exact u1 d₀ (.projM₁ (Or.inr rfl))
    | projM₂ hside d₀ =>
      rcases hside with rfl | rfl
      · exact u1 d₀ (.projM₂ (Or.inl rfl))
      · exact u1 d₀ (.projM₂ (Or.inr rfl))
    | projMAbs₁ habs d₀ => exact u1 d₀ (.projMAbs₁ habs)
    | projMAbs₂ habs d₀ => exact u1 d₀ (.projMAbs₂ habs)
    | compat₁ op d₀ => exact u1 d₀ (.compat₁ op)
    | compat₂ op d₀ => exact u1 d₀ (.compat₂ op)
    | kL d₀ => exact u1 d₀ .kL
    | kR d₀ => exact u1 d₀ .kR
    | wkL d₀ => exact u1 d₀ .wkL
    | wkR d₀ => exact u1 d₀ .wkR
    | ctrL d₀ => exact u1 d₀ .ctrL
    | ctrR d₀ => exact u1 d₀ .ctrR

/-- Height-preserving label substitution specialized to repaired `GBI`. -/
theorem GBIDeriv.subst_exists [Infinite L₂] (σ : L₁ → BILabel L₂)
    {S : GBISeq P L₁} (d : GBIDeriv S) :
    ∃ d' : GBIDeriv (S.subst σ), GBIDerivGen.height d' ≤ GBIDerivGen.height d :=
  GBIDerivGen.subst_exists (absProj := true) σ d

end Substitution

/-! ### Worked `GBI` Derivation Example -/
section GBIExample

/-- Worked `GBI` derivation of $((p -\!\ast (q \supset r) \land p -\!\ast q) \ast p) -\!\ast r$
from Figure 16 (`main_BSL.tex:3770-4056`) over label letters `ℕ`. -/
def gbiExampleDeriv {P : Type u} (p q r : P) :
    GBIDeriv ⟨{(.mUnit, .letter (0 : ℕ))}, 0, {(lbiExampleFormula p q r, .letter 0)}⟩ := by
  let l : ℕ → BILabel ℕ := .letter
  let P_ := BIFormula.atom p; let Q_ := BIFormula.atom q; let R_ := BIFormula.atom r
  let c0 : BILabel ℕ × BILabel ℕ := (.mUnit, l 0); let c5 : BILabel ℕ × BILabel ℕ := (l 5, l 3)
  let c2 : BILabel ℕ × BILabel ℕ := ((l 0).mApp (l 1), l 2)
  let c1 : BILabel ℕ × BILabel ℕ := ((l 3).mApp (l 4), l 1)
  let c3 : BILabel ℕ × BILabel ℕ := ((l 5).aApp (l 6), l 3)
  let c6 : BILabel ℕ × BILabel ℕ := (l 6, l 3)
  let c61 : BILabel ℕ × BILabel ℕ := ((l 6).mApp (l 4), l 1)
  let c51 : BILabel ℕ × BILabel ℕ := ((l 5).mApp (l 4), l 1)
  let c01 : BILabel ℕ × BILabel ℕ := (.mApp .mUnit (l 1), l 2)
  let c12 : BILabel ℕ × BILabel ℕ := (l 1, l 2)
  let f5 : BIFormula P × BILabel ℕ := (.mImp P_ (.aImp Q_ R_), l 5)
  let f6 : BIFormula P × BILabel ℕ := (.mImp P_ Q_, l 6)
  let f4 : BIFormula P × BILabel ℕ := (P_, l 4); let fQ : BIFormula P × BILabel ℕ := (Q_, l 1)
  let fR : BIFormula P × BILabel ℕ := (R_, l 1); let fR2 : BIFormula P × BILabel ℕ := (R_, l 2)
  let fQR : BIFormula P × BILabel ℕ := (.aImp Q_ R_, l 1)
  have : Std.Associative (α := Multiset (BILabel ℕ × BILabel ℕ)) (· + ·) := ⟨Multiset.add_assoc⟩
  have : Std.Commutative (α := Multiset (BILabel ℕ × BILabel ℕ)) (· + ·) := ⟨Multiset.add_comm⟩
  have : Std.Associative (α := Multiset (BIFormula P × BILabel ℕ)) (· + ·) := ⟨Multiset.add_assoc⟩
  have : Std.Commutative (α := Multiset (BIFormula P × BILabel ℕ)) (· + ·) := ⟨Multiset.add_comm⟩
  have perm : ∀ {S₁ S₂ : GBISeq P ℕ}, GBIDeriv S₁ →
      (h : S₁ = S₂ := by
        refine GBISeq.ext ?_ ?_ ?_
        all_goals
          try dsimp only [c0, c1, c2, c3, c5, c6, c61, c51, c01, c12, f5, f6, f4, fQ, fQR, fR, fR2,
            l, BILabel.opApp, BILabel.mApp, BILabel.aApp, BIFormula.opImp, BIFormula.mImp,
            BIFormula.aImp]
          try simp only [← Multiset.singleton_add, Multiset.add_zero, Multiset.zero_add]
          try ac_rfl) →
      GBIDeriv S₂ := fun d h ↦ h ▸ d
  refine GBIDerivGen.impR .mul (l₁ := 1) (l₂ := 2) (by decide)
    (by simp [GBISeq.letters]) (by simp [GBISeq.letters]) ?_
  refine GBIDerivGen.andL .mul (l₁ := 3) (l₂ := 4) (by decide)
    (by simp [GBISeq.letters]) (by simp [GBISeq.letters]) ?_
  refine GBIDerivGen.andL .add (l₁ := 5) (l₂ := 6) (by decide)
    (by simp [GBISeq.letters]) (by simp [GBISeq.letters]) ?_
  refine GBIDerivGen.projA₁ ?_
  refine (Multiset.cons_swap c5 c3 _) ▸ GBIDerivGen.projA₂ (ℓ₁ := l 5) (ℓ₂ := l 6) (ℓ := l 3) ?_
  refine perm (GBIDerivGen.compat₁ .mul (C := c3 ::ₘ c5 ::ₘ c2 ::ₘ {c0})
    (ℓ₀ := l 6) (ℓ₁ := l 3) (ℓ₂ := l 4) (ℓ := l 1) ?_)
  refine perm (GBIDerivGen.compat₁ .mul (C := c61 ::ₘ c6 ::ₘ c3 ::ₘ c2 ::ₘ {c0})
    (ℓ₀ := l 5) (ℓ₁ := l 3) (ℓ₂ := l 4) (ℓ := l 1) ?_)
  refine perm (GBIDerivGen.impL .mul (C := c5 ::ₘ c1 ::ₘ c61 ::ₘ c6 ::ₘ c3 ::ₘ c2 ::ₘ {c0})
    (Γ := f6 ::ₘ {f4}) (Δ := {fR2}) (ℓ := l 5) (ℓ₁ := l 4) (ℓ₂ := l 1) (A := P_)
    (B := .aImp Q_ R_) (perm (.id (Γ := f5 ::ₘ {f6}) (Δ := {fR2}))) ?_)
  refine perm (GBIDerivGen.impL .mul (C := c51 ::ₘ c5 ::ₘ c1 ::ₘ c6 ::ₘ c3 ::ₘ c2 ::ₘ {c0})
    (Γ := f5 ::ₘ fQR ::ₘ {f4}) (Δ := {fR2}) (ℓ := l 6) (ℓ₁ := l 4) (ℓ₂ := l 1) (A := P_) (B := Q_)
    (perm (.id (Γ := f6 ::ₘ f5 ::ₘ {fQR}) (Δ := {fR2}))) ?_)
  refine perm (GBIDerivGen.compat₁ .mul (C := c61 ::ₘ c51 ::ₘ c5 ::ₘ c1 ::ₘ c6 ::ₘ {c3})
    (ℓ₀ := .mUnit) (ℓ₁ := l 0) (ℓ₂ := l 1) (ℓ := l 2) ?_)
  refine GBIDerivGen.projM₂ (Or.inl rfl) ?_
  refine GBIDerivGen.idemA (l 1) ?_
  refine perm (GBIDerivGen.impL .add
    (C := c12 ::ₘ c01 ::ₘ c0 ::ₘ c2 ::ₘ c61 ::ₘ c51 ::ₘ c5 ::ₘ c1 ::ₘ c6 ::ₘ {c3})
    (Γ := fQ ::ₘ f6 ::ₘ f5 ::ₘ {f4}) (Δ := {fR2}) (ℓ := l 1) (ℓ₁ := l 1) (ℓ₂ := l 1)
    (A := Q_) (B := R_) (perm (.id (Γ := fQR ::ₘ f6 ::ₘ f5 ::ₘ {f4}) (Δ := {fR2}))) ?_)
  exact perm (GBIDerivGen.kR
    (C := ((l 1).aApp (l 1), l 1) ::ₘ c01 ::ₘ c0 ::ₘ c2 ::ₘ c61 ::ₘ c51 ::ₘ c5 ::ₘ c1 ::ₘ c6 ::ₘ
      {c3})
    (Γ := fQR ::ₘ fR ::ₘ fQ ::ₘ f6 ::ₘ f5 ::ₘ {f4}) (Δ := 0) (ℓ₁ := l 1) (ℓ := l 2) (A := R_)
    (perm (.id (Γ := fQR ::ₘ fQ ::ₘ f6 ::ₘ f5 ::ₘ {f4}) (Δ := 0))))

/-- The benchmark formula `lbiExampleFormula p q r` is a theorem of `GBI`. -/
theorem gbiProvable_example {P : Type u} (p q r : P) : GBIProvable (lbiExampleFormula p q r) :=
  ⟨0, ⟨gbiExampleDeriv p q r⟩⟩
end GBIExample
end Papers.arxiv_2312_03426
