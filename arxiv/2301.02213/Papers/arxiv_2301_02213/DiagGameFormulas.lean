module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.DiagonalWRAs
public import PaperLib.Algebra.Universal.CongruenceIntersection

/-!
# Diagonal Representation Game Formulas and Equational Axiomatization

Formalization of the diagonal representation game formulas, their discriminator-term translation,
and soundness on discrete weakening relation algebras for Section 5 of Peter Jipsen and Jaš Šemrl,
*Representable and diagonally representable weakening relation algebras* (`arXiv:2301.02213v1`).

## Main declarations

- `IsGeneralDiagonalRepresentable`, `representableDiagonalWkRAClass`: general diagonal
  representability via embeddings into indexed products of discrete weakening relation algebras.
- `isRepresentableDiagonal_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible`,
  `isDiscriminatorTermOn_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible`:
  subdirectly irreducible members embed into a single discrete component and admit the discriminator
  term.
- `QFFormula`, `QFFormula.eval`, `QFFormula.toTerm`, `realize_toTerm_eq_top_iff`: quantifier-free
  formulas over `wkRALang` and their discriminator-term translation.
- `diagGameFormula`, `diagGameRootFormula`, `diagGameFinEquation`, `basicAlgEquations`,
  `diagWkRAFinEquations`: finite-round game equations characterizing
  `representableDiagonalWkRAClass`.
- `weakeningRel_satisfies_diagWkRAFinEquations`: soundness of the equational axiomatization on
  every discrete weakening relation algebra.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 5
(`main.tex:669-677`):
- `main.tex:669-671`: `IsGeneralDiagonalRepresentable`, `representableDiagonalWkRAClass`,
  `isDiscriminatorTermOn_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible`.
- `main.tex:671-677`: `diagGameFormula`, `diagGameRootFormula`, `diagGameFinEquation`,
  `basicAlgEquations`, `diagWkRAFinEquations`, `weakeningRel_satisfies_diagWkRAFinEquations`.
-/

public section

universe u v

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2301_02213

/-! ### General Diagonal Representability and Subdirectly Irreducible Algebras -/

section GeneralDiagonalRepresentability

/-- General diagonal representability: `A` embeds in `wkRALang` into an indexed product of
weakening relation algebras over discrete posets (equivalently, admits a representation in
$\mathbf{wk}(X, =)$ whose top maps to an equivalence relation on $X$). -/
def IsGeneralDiagonalRepresentable (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  ∃ (ι : Type u) (X : ι → Type u) (_ : ∀ i, PartialOrder (X i)),
    (∀ i (x y : X i), x ≤ y ↔ x = y) ∧
    Nonempty (A ↪[wkRALang] ∀ i, WeakeningRel (X i))

/-- Definitional unfolding of `IsGeneralDiagonalRepresentable`. -/
theorem isGeneralDiagonalRepresentable_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsGeneralDiagonalRepresentable A =
      ∃ (ι : Type u) (X : ι → Type u) (_ : ∀ i, PartialOrder (X i)),
        (∀ i (x y : X i), x ≤ y ↔ x = y) ∧
        Nonempty (A ↪[wkRALang] ∀ i, WeakeningRel (X i)) := by
  unfold IsGeneralDiagonalRepresentable; rfl

/-- Single-component discrete-poset representability implies general diagonal
representability. -/
theorem IsRepresentableDiagonal.isGeneralDiagonalRepresentable {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] (h : IsRepresentableDiagonal A) :
    IsGeneralDiagonalRepresentable A := by
  obtain ⟨X, instPO, f, hf, hdisc⟩ := (isRepresentableDiagonal_def A).mp h
  refine ⟨PUnit.{u + 1}, fun _ ↦ X, fun _ ↦ instPO, fun _ ↦ hdisc, ⟨?_⟩⟩
  refine
    { toFun := fun a _ ↦ f a
      inj' := fun a b hab ↦ hf.injective (congrFun hab PUnit.unit)
      map_fun' := fun {_} g v ↦ funext fun _ ↦ by
        cases g
        · exact f.map_bot
        · exact f.map_top
        · exact f.map_one
        · exact f.map_tilde (v 0)
        · exact f.map_inf (v 0) (v 1)
        · exact f.map_sup (v 0) (v 1)
        · exact f.map_mul (v 0) (v 1)
      map_rel' := fun {_} r ↦ Empty.elim r }

/-- The class `representableDiagonalWkRAClass` of associative bounded cyclic involutive unital
$d\ell$-magmas that are diagonally representable. -/
def representableDiagonalWkRAClass : Set (Bundled.{u} wkRALang.Structure) :=
  {M : Bundled.{u} wkRALang.Structure |
    ∃ (_ : CyclicInvolutiveUnitalDLatticeMagma M),
      instWkRALangStructure M = M.str ∧
      (∀ a b c : M, (a * b) * c = a * (b * c)) ∧
      IsGeneralDiagonalRepresentable M}

/-- Definitional unfolding of `representableDiagonalWkRAClass`. -/
theorem representableDiagonalWkRAClass_def :
    representableDiagonalWkRAClass.{u} =
      {M : Bundled.{u} wkRALang.Structure |
        ∃ (_ : CyclicInvolutiveUnitalDLatticeMagma M),
          instWkRALangStructure M = M.str ∧
          (∀ a b c : M, (a * b) * c = a * (b * c)) ∧
          IsGeneralDiagonalRepresentable M} := by
  unfold representableDiagonalWkRAClass; rfl

/-- Membership characterization for `representableDiagonalWkRAClass`. -/
@[simp, grind =]
theorem mem_representableDiagonalWkRAClass_iff {M : Bundled.{u} wkRALang.Structure} :
    M ∈ representableDiagonalWkRAClass.{u} ↔
      ∃ (_ : CyclicInvolutiveUnitalDLatticeMagma M),
        instWkRALangStructure M = M.str ∧
        (∀ a b c : M, (a * b) * c = a * (b * c)) ∧
        IsGeneralDiagonalRepresentable M := by
  unfold representableDiagonalWkRAClass; rfl

/-- Every subdirectly irreducible member of `representableDiagonalWkRAClass` embeds injectively into
`WeakeningRel E` for a single discrete equivalence class `E` (with `h ⊤ = ⊤`). -/
theorem isRepresentableDiagonal_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible
    {M : Bundled.{u} wkRALang.Structure}
    (hM : M ∈ representableDiagonalWkRAClass.{u})
    (hSI : IsSubdirectlyIrreducible wkRALang M) :
    ∃ (_ : CyclicInvolutiveUnitalDLatticeMagma M),
      instWkRALangStructure M = M.str ∧ IsRepresentableDiagonal M := by
  obtain ⟨_inst, hstr, _, ι, X, instPO, hdisc, ⟨e⟩⟩ := hM
  refine ⟨_inst, hstr, ?_⟩
  rcases M with ⟨α, str⟩
  dsimp only at hstr _inst e hSI
  rw [← hstr] at hSI
  subst hstr
  let projCong : ι → wkRALang.Congruence α := fun i ↦
    Congruence.ker ((Language.Hom.proj wkRALang (fun j ↦ WeakeningRel (X j)) i).comp e.toHom)
  have hinf : (⨅ i : ι, projCong i) = ⊥ := by
    ext a b
    simp only [projCong, Congruence.iInf_rel, Congruence.bot_rel]
    exact ⟨fun h ↦ e.injective (funext h), fun h i ↦ h ▸ rfl⟩
  obtain ⟨i₀, hi₀⟩ :=
    (isSubdirectlyIrreducible_iff.mp hSI) (Set.range projCong)
      ((sInf_range (f := projCong)).trans hinf)
  let f : α →[wkRALang] WeakeningRel (X i₀) :=
    (Language.Hom.proj wkRALang (fun j ↦ WeakeningRel (X j)) i₀).comp e.toHom
  let h : CyclicInvolutiveUnitalDLatticeMagma.Hom α (WeakeningRel (X i₀)) :=
    { toFun := f
      map_inf' := fun a b ↦ f.map_fun WkRAFunc.inf ![a, b]
      map_sup' := fun a b ↦ f.map_fun WkRAFunc.sup ![a, b]
      map_bot' := f.map_fun WkRAFunc.bot Fin.elim0
      map_top' := f.map_fun WkRAFunc.top Fin.elim0
      map_mul' := fun a b ↦ f.map_fun WkRAFunc.mul ![a, b]
      map_one' := f.map_fun WkRAFunc.one Fin.elim0
      map_tilde' := fun a ↦ f.map_fun WkRAFunc.tilde ![a] }
  refine (isRepresentableDiagonal_def α).mpr ⟨X i₀, instPO i₀, h, ⟨fun a b hab ↦ ?_, ?_⟩, hdisc i₀⟩
  · have hrel : projCong i₀ a b := hab
    rwa [hi₀, Congruence.bot_rel] at hrel
  · rw [h.map_top]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Every subdirectly irreducible member of `representableDiagonalWkRAClass` admits
`diagDiscriminatorTerm` as a discriminator term (and is simple). -/
theorem isDiscriminatorTermOn_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible
    {M : Bundled.{u} wkRALang.Structure}
    (hM : M ∈ representableDiagonalWkRAClass.{u})
    (hSI : IsSubdirectlyIrreducible wkRALang M) :
    IsDiscriminatorTermOn wkRALang M diagDiscriminatorTerm := by
  have hnt : Nontrivial M := hSI.nontrivial
  obtain ⟨inst, hstr, hrep⟩ :=
    isRepresentableDiagonal_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible hM hSI
  exact (@isDiscriminatorTermOn_iff wkRALang M M.str diagDiscriminatorTerm).mpr
    (hstr ▸ isDiscriminatorTermOn_iff.mp (isDiscriminatorTermOn_of_representableDiagonal hrep))

end GeneralDiagonalRepresentability

/-! ### Discriminator Translation and the Diagonal Representation Game -/

section GameFormulas

/-- Quantifier-free propositional formulas over atomic equations in `wkRALang.Term (Fin n)`. -/
inductive QFFormula : ℕ → Type
  | eq {n : ℕ} (t₁ t₂ : wkRALang.Term (Fin n)) : QFFormula n
  | neg {n : ℕ} (φ : QFFormula n) : QFFormula n
  | and {n : ℕ} (φ ψ : QFFormula n) : QFFormula n
  | or {n : ℕ} (φ ψ : QFFormula n) : QFFormula n
  | imp {n : ℕ} (φ ψ : QFFormula n) : QFFormula n

/-- Truth evaluation of a quantifier-free formula in a `wkRALang`-structure under a variable
assignment `v : Fin n → M`. -/
def QFFormula.eval (M : Type*) [wkRALang.Structure M] :
    {n : ℕ} → QFFormula n → (Fin n → M) → Prop
  | _, .eq t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, .neg φ, v => ¬ φ.eval M v
  | _, .and φ ψ, v => φ.eval M v ∧ ψ.eval M v
  | _, .or φ ψ, v => φ.eval M v ∨ ψ.eval M v
  | _, .imp φ ψ, v => φ.eval M v → ψ.eval M v

/-- Evaluation of an atomic equality formula. -/
@[simp] theorem eval_eq {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (t₁ t₂ : wkRALang.Term (Fin n)) (v : Fin n → M) :
    (QFFormula.eq t₁ t₂).eval M v ↔ t₁.realize v = t₂.realize v := by
  simp [QFFormula.eval]

/-- Evaluation of a negated formula. -/
@[simp] theorem eval_neg {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (φ : QFFormula n) (v : Fin n → M) :
    (QFFormula.neg φ).eval M v ↔ ¬ φ.eval M v := by
  simp [QFFormula.eval]

/-- Evaluation of a conjunction formula. -/
@[simp] theorem eval_and {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (φ ψ : QFFormula n) (v : Fin n → M) :
    (QFFormula.and φ ψ).eval M v ↔ φ.eval M v ∧ ψ.eval M v := by
  simp [QFFormula.eval]

/-- Evaluation of a disjunction formula. -/
@[simp] theorem eval_or {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (φ ψ : QFFormula n) (v : Fin n → M) :
    (QFFormula.or φ ψ).eval M v ↔ φ.eval M v ∨ ψ.eval M v := by
  simp [QFFormula.eval]

/-- Evaluation of an implication formula. -/
@[simp] theorem eval_imp {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (φ ψ : QFFormula n) (v : Fin n → M) :
    (QFFormula.imp φ ψ).eval M v ↔ (φ.eval M v → ψ.eval M v) := by
  simp [QFFormula.eval]

/-- Transport of `QFFormula.eval` across an index equality `V₁ = V₂`. -/
theorem eval_cast {M : Type*} [wkRALang.Structure M] {V₁ V₂ : ℕ}
    (h : V₁ = V₂) (φ : QFFormula V₁) (v : Fin V₂ → M) :
    (h ▸ φ).eval M v ↔ φ.eval M (v ∘ Fin.cast h) := by
  subst h; rfl

private def diagSubstTerm {n : ℕ} (t₁ t₂ t₃ : wkRALang.Term (Fin n)) : wkRALang.Term (Fin n) :=
  diagDiscriminatorTerm.subst ![t₁, t₂, t₃]

private def diagEqTerm {n : ℕ} (t₁ t₂ : wkRALang.Term (Fin n)) : wkRALang.Term (Fin n) :=
  diagSubstTerm (diagSubstTerm t₁ t₂ wkTermTop) (diagSubstTerm t₁ t₂ wkTermBot) wkTermBot

/-- Translation of a quantifier-free formula into an algebraic `wkRALang` term using the
ternary discriminator term `diagDiscriminatorTerm`. -/
def QFFormula.toTerm : {n : ℕ} → QFFormula n → wkRALang.Term (Fin n)
  | _, .eq t₁ t₂ => diagEqTerm t₁ t₂
  | _, .neg φ => wkTermTilde φ.toTerm
  | _, .and φ ψ => wkTermInf φ.toTerm ψ.toTerm
  | _, .or φ ψ => wkTermSup φ.toTerm ψ.toTerm
  | _, .imp φ ψ => wkTermSup (wkTermTilde φ.toTerm) ψ.toTerm

private lemma realize_diagSubstTerm {M : Type u} [CyclicInvolutiveUnitalDLatticeMagma M]
    {n : ℕ} (t₁ t₂ t₃ : wkRALang.Term (Fin n)) (v : Fin n → M) :
    (diagSubstTerm t₁ t₂ t₃).realize v =
      diagDiscriminatorTerm.realize ![t₁.realize v, t₂.realize v, t₃.realize v] := by
  simp only [diagSubstTerm, Term.realize_subst]
  congr 1; ext i; fin_cases i <;> rfl

private lemma realize_toTerm_dichotomy {M : Type u} [CyclicInvolutiveUnitalDLatticeMagma M]
    [Nontrivial M]
    (hdisc : IsDiscriminatorTermOn wkRALang M diagDiscriminatorTerm)
    {n : ℕ} (φ : QFFormula n) (v : Fin n → M) :
    (φ.eval M v ∧ φ.toTerm.realize v = ⊤) ∨ (¬ φ.eval M v ∧ φ.toTerm.realize v = ⊥) := by
  induction φ with
  | eq t₁ t₂ =>
    simp only [eval_eq, QFFormula.toTerm, diagEqTerm, realize_diagSubstTerm,
      realize_wkTermTop, realize_wkTermBot]
    by_cases heq : t₁.realize v = t₂.realize v
    · left; exact ⟨heq, by rw [heq, hdisc.1, hdisc.1, hdisc.2 _ _ _ top_ne_bot]⟩
    · right; exact ⟨heq, by rw [hdisc.2 _ _ _ heq, hdisc.2 _ _ _ heq, hdisc.1]⟩
  | neg φ ih =>
    rcases ih with ⟨hp, ht⟩ | ⟨hnp, hb⟩
    · right; simp [QFFormula.toTerm, ht, hp]
    · left; simp [QFFormula.toTerm, hb, hnp]
  | and φ ψ ihφ ihψ =>
    rcases ihφ with ⟨hp, ht⟩ | ⟨hnp, hb⟩ <;> rcases ihψ with ⟨hq, ht'⟩ | ⟨hnq, hb'⟩
    · left; simp [QFFormula.toTerm, ht, ht', hp, hq]
    · right; simp [QFFormula.toTerm, ht, hb', hnq]
    · right; simp [QFFormula.toTerm, hb, ht', hnp]
    · right; simp [QFFormula.toTerm, hb, hb', hnp]
  | or φ ψ ihφ ihψ =>
    rcases ihφ with ⟨hp, ht⟩ | ⟨hnp, hb⟩ <;> rcases ihψ with ⟨hq, ht'⟩ | ⟨hnq, hb'⟩
    · left; simp [QFFormula.toTerm, ht, ht', hp]
    · left; simp [QFFormula.toTerm, ht, hb', hp]
    · left; simp [QFFormula.toTerm, hb, ht', hq]
    · right; simp [QFFormula.toTerm, hb, hb', hnp, hnq]
  | imp φ ψ ihφ ihψ =>
    rcases ihφ with ⟨hp, ht⟩ | ⟨hnp, hb⟩ <;> rcases ihψ with ⟨hq, ht'⟩ | ⟨hnq, hb'⟩
    · left; simp [QFFormula.toTerm, ht, ht', hq]
    · right; simp [QFFormula.toTerm, ht, hb', hp, hnq]
    · left; simp [QFFormula.toTerm, hb, ht', hnp]
    · left; simp [QFFormula.toTerm, hb, hb', hnp]

/-- On any nontrivial algebra where `diagDiscriminatorTerm` is a discriminator term, `φ.toTerm`
evaluates to `⊤` if and only if `φ` holds. -/
theorem realize_toTerm_eq_top_iff {M : Type u} [CyclicInvolutiveUnitalDLatticeMagma M]
    [Nontrivial M]
    (hdisc : IsDiscriminatorTermOn wkRALang M diagDiscriminatorTerm)
    {n : ℕ} (φ : QFFormula n) (v : Fin n → M) :
    φ.toTerm.realize v = ⊤ ↔ φ.eval M v := by
  rcases realize_toTerm_dichotomy hdisc φ v with ⟨hp, ht⟩ | ⟨hnp, hb⟩
  · exact ⟨fun _ ↦ hp, fun _ ↦ ht⟩
  · exact ⟨fun h ↦ absurd (hb.symm.trans h) bot_ne_top, fun h ↦ absurd h hnp⟩

/-- Tautological atomic formula $\top = \top$. -/
def qfTrue {n : ℕ} : QFFormula n := .eq wkTermTop wkTermTop

/-- Finite conjunction of a list of quantifier-free formulas. -/
def qfAndList {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => qfTrue
  | φ :: rest => .and φ (qfAndList rest)

/-- Finite disjunction of a list of quantifier-free formulas. -/
def qfOrList {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .neg qfTrue
  | φ :: rest => .or φ (qfOrList rest)

/-- Evaluation of `qfAndList`. -/
theorem eval_qfAndList {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (l : List (QFFormula n)) (v : Fin n → M) :
    (qfAndList l).eval M v ↔ ∀ φ ∈ l, φ.eval M v := by
  induction l with
  | nil => simp [qfAndList, qfTrue]
  | cons φ rest ih => simp [qfAndList, ih]

/-- Evaluation of `qfOrList`. -/
theorem eval_qfOrList {M : Type*} [wkRALang.Structure M] {n : ℕ}
    (l : List (QFFormula n)) (v : Fin n → M) :
    (qfOrList l).eval M v ↔ ∃ φ ∈ l, φ.eval M v := by
  induction l with
  | nil => simp [qfOrList, qfTrue]
  | cons φ rest ih => simp [qfOrList, ih]

/-- Edge label `(i, j, t)` in an `m`-node term-labeled network over `V` variables. -/
abbrev TermNetLabel (m V : ℕ) := Fin m × Fin m × wkRALang.Term (Fin V)

/-- Reindex a network label from `V` variables to `V + 2` variables. -/
@[expose] def liftLabel {m V : ℕ} (e : TermNetLabel m V) : TermNetLabel m (V + 2) :=
  (e.1, e.2.1, e.2.2.relabel (Fin.castAdd 2))

/-- Definitional unfolding of `liftLabel`. -/
theorem liftLabel_def {m V : ℕ} (e : TermNetLabel m V) :
    liftLabel e = (e.1, e.2.1, e.2.2.relabel (Fin.castAdd 2)) := rfl

/-- Embed a network label from `m` nodes into `m + 1` nodes. -/
@[expose] def extendNodeLabel {m V : ℕ} (e : TermNetLabel m V) : TermNetLabel (m + 1) V :=
  (e.1.castSucc, e.2.1.castSucc, e.2.2)

/-- Definitional unfolding of `extendNodeLabel`. -/
theorem extendNodeLabel_def {m V : ℕ} (e : TermNetLabel m V) :
    extendNodeLabel e = (e.1.castSucc, e.2.1.castSucc, e.2.2) := rfl

/-- Default reflexive and universal labels attached to a newly added witness node `Fin.last m`. -/
@[expose] def freshNodeLabels (m V : ℕ) : List (TermNetLabel (m + 1) V) :=
  (Fin.last m, Fin.last m, wkTermOne) ::
    (List.finRange (m + 1)).flatMap fun k ↦
      [(Fin.last m, k, wkTermTop), (k, Fin.last m, wkTermTop)]

/-- Definitional unfolding of `freshNodeLabels`. -/
theorem freshNodeLabels_def (m V : ℕ) :
    freshNodeLabels m V =
      (Fin.last m, Fin.last m, wkTermOne) ::
        (List.finRange (m + 1)).flatMap fun k ↦
          [(Fin.last m, k, wkTermTop), (k, Fin.last m, wkTermTop)] := rfl

/-- Finite-horizon quantifier-free formula encoding `n` rounds of the diagonal representation
game starting from `labels`. -/
@[expose] def diagGameFormula : (n V m : ℕ) → List (TermNetLabel m V) → QFFormula (V + 2 * n)
  | 0, _, _, labels =>
    qfAndList <| labels.flatMap fun e₁ ↦
      labels.filterMap fun e₂ ↦
        if e₁.1 = e₂.2.1 ∧ e₁.2.1 = e₂.1 then
          some (.neg (.eq e₁.2.2 (wkTermTilde e₂.2.2)))
        else none
  | n + 1, V, m, labels =>
    have hEq : (V + 2) + 2 * n = V + 2 * (n + 1) := by omega
    let emb : Fin (V + 2) → Fin (V + 2 * (n + 1)) := Fin.castLE (by omega)
    let liftEnd (t : wkRALang.Term (Fin (V + 2))) : wkRALang.Term (Fin (V + 2 * (n + 1))) :=
      t.relabel emb
    let x₀ : wkRALang.Term (Fin (V + 2)) := Term.var (Fin.natAdd V 0)
    let x₁ : wkRALang.Term (Fin (V + 2)) := Term.var (Fin.natAdd V 1)
    let lbl' := labels.map liftLabel
    let joinMoves := labels.map fun e ↦
      let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
      QFFormula.imp (.eq (wkTermInf t' (wkTermSup (liftEnd x₀) (liftEnd x₁))) t')
        (.or (hEq ▸ diagGameFormula n (V + 2) m ((e.1, e.2.1, x₀) :: lbl'))
          (hEq ▸ diagGameFormula n (V + 2) m ((e.1, e.2.1, x₁) :: lbl')))
    let invMoves := (List.finRange m).flatMap fun i ↦
      (List.finRange m).map fun j ↦
        QFFormula.or (hEq ▸ diagGameFormula n (V + 2) m ((i, j, x₀) :: lbl'))
          (hEq ▸ diagGameFormula n (V + 2) m ((j, i, wkTermTilde x₀) :: lbl'))
    let compMoves := labels.flatMap fun e₁ ↦
      labels.filterMap fun e₂ ↦
        if e₁.2.1 = e₂.1 then
          let t₁ := e₁.2.2.relabel (Fin.castAdd 2)
          let t₂ := e₂.2.2.relabel (Fin.castAdd 2)
          some (hEq ▸ diagGameFormula n (V + 2) m ((e₁.1, e₂.2.1, wkTermMul t₁ t₂) :: lbl'))
        else none
    let symOneMoves := labels.map fun e ↦
      let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
      QFFormula.imp (.eq t' wkTermOne)
        (hEq ▸ diagGameFormula n (V + 2) m ((e.2.1, e.1, wkTermOne) :: lbl'))
    let witMoves := labels.map fun e ↦
      let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
      let oldBranches := (List.finRange m).map fun k ↦
        hEq ▸ diagGameFormula n (V + 2) m ((e.1, k, x₀) :: (k, e.2.1, x₁) :: lbl')
      let newBranch := hEq ▸ diagGameFormula n (V + 2) (m + 1)
        ((e.1.castSucc, Fin.last m, x₀) :: (Fin.last m, e.2.1.castSucc, x₁) ::
          (freshNodeLabels m (V + 2) ++ lbl'.map extendNodeLabel))
      QFFormula.imp (.eq t' (wkTermMul (liftEnd x₀) (liftEnd x₁)))
        (.or (qfOrList oldBranches) newBranch)
    qfAndList (joinMoves ++ invMoves ++ compMoves ++ symOneMoves ++ witMoves)

/-- Definitional unfolding of `diagGameFormula` at `0`. -/
theorem diagGameFormula_zero (V m : ℕ) (labels : List (TermNetLabel m V)) :
    diagGameFormula 0 V m labels =
      qfAndList (labels.flatMap fun e₁ ↦
        labels.filterMap fun e₂ ↦
          if e₁.1 = e₂.2.1 ∧ e₁.2.1 = e₂.1 then
            some (.neg (.eq e₁.2.2 (wkTermTilde e₂.2.2)))
          else none) := rfl

/-- Definitional unfolding of `diagGameFormula` at `n + 1`. -/
theorem diagGameFormula_succ (n V m : ℕ) (labels : List (TermNetLabel m V)) :
    diagGameFormula (n + 1) V m labels =
      have hEq : (V + 2) + 2 * n = V + 2 * (n + 1) := by omega
      let emb : Fin (V + 2) → Fin (V + 2 * (n + 1)) := Fin.castLE (by omega)
      let liftEnd (t : wkRALang.Term (Fin (V + 2))) : wkRALang.Term (Fin (V + 2 * (n + 1))) :=
        t.relabel emb
      let x₀ : wkRALang.Term (Fin (V + 2)) := Term.var (Fin.natAdd V 0)
      let x₁ : wkRALang.Term (Fin (V + 2)) := Term.var (Fin.natAdd V 1)
      let lbl' := labels.map liftLabel
      let joinMoves := labels.map fun e ↦
        let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
        QFFormula.imp (.eq (wkTermInf t' (wkTermSup (liftEnd x₀) (liftEnd x₁))) t')
          (.or (hEq ▸ diagGameFormula n (V + 2) m ((e.1, e.2.1, x₀) :: lbl'))
            (hEq ▸ diagGameFormula n (V + 2) m ((e.1, e.2.1, x₁) :: lbl')))
      let invMoves := (List.finRange m).flatMap fun i ↦
        (List.finRange m).map fun j ↦
          QFFormula.or (hEq ▸ diagGameFormula n (V + 2) m ((i, j, x₀) :: lbl'))
            (hEq ▸ diagGameFormula n (V + 2) m ((j, i, wkTermTilde x₀) :: lbl'))
      let compMoves := labels.flatMap fun e₁ ↦
        labels.filterMap fun e₂ ↦
          if e₁.2.1 = e₂.1 then
            let t₁ := e₁.2.2.relabel (Fin.castAdd 2)
            let t₂ := e₂.2.2.relabel (Fin.castAdd 2)
            some (hEq ▸ diagGameFormula n (V + 2) m ((e₁.1, e₂.2.1, wkTermMul t₁ t₂) :: lbl'))
          else none
      let symOneMoves := labels.map fun e ↦
        let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
        QFFormula.imp (.eq t' wkTermOne)
          (hEq ▸ diagGameFormula n (V + 2) m ((e.2.1, e.1, wkTermOne) :: lbl'))
      let witMoves := labels.map fun e ↦
        let t' := liftEnd (e.2.2.relabel (Fin.castAdd 2))
        let oldBranches := (List.finRange m).map fun k ↦
          hEq ▸ diagGameFormula n (V + 2) m ((e.1, k, x₀) :: (k, e.2.1, x₁) :: lbl')
        let newBranch := hEq ▸ diagGameFormula n (V + 2) (m + 1)
          ((e.1.castSucc, Fin.last m, x₀) :: (Fin.last m, e.2.1.castSucc, x₁) ::
            (freshNodeLabels m (V + 2) ++ lbl'.map extendNodeLabel))
        QFFormula.imp (.eq t' (wkTermMul (liftEnd x₀) (liftEnd x₁)))
          (.or (qfOrList oldBranches) newBranch)
      qfAndList (joinMoves ++ invMoves ++ compMoves ++ symOneMoves ++ witMoves) := rfl

/-- One-point initial network labels for the diagonal witness case $x = y$. -/
@[expose] def initLabels1 : List (TermNetLabel 1 2) :=
  [(0, 0, wkTermOne), (0, 0, wkTermTop), (0, 0, Term.var 0), (0, 0, wkTermTilde (Term.var 1))]

/-- Definitional unfolding of `initLabels1`. -/
theorem initLabels1_def :
    initLabels1 =
      [(0, 0, wkTermOne), (0, 0, wkTermTop), (0, 0, Term.var 0),
        (0, 0, wkTermTilde (Term.var 1))] := rfl

/-- Two-point initial network labels for the off-diagonal witness case $x \neq y$. -/
@[expose] def initLabels2 : List (TermNetLabel 2 2) :=
  [(0, 0, wkTermOne), (1, 1, wkTermOne), (0, 0, wkTermTop), (0, 1, wkTermTop),
   (1, 0, wkTermTop), (1, 1, wkTermTop), (0, 1, Term.var 0), (1, 0, wkTermTilde (Term.var 1))]

/-- Definitional unfolding of `initLabels2`. -/
theorem initLabels2_def :
    initLabels2 =
      [(0, 0, wkTermOne), (1, 1, wkTermOne), (0, 0, wkTermTop), (0, 1, wkTermTop),
       (1, 0, wkTermTop), (1, 1, wkTermTop), (0, 1, Term.var 0),
       (1, 0, wkTermTilde (Term.var 1))] := rfl

/-- Root `n`-round diagonal representation game formula asserting that if $a \not\le b$, then
either the 1-node or 2-node initial network extends for `n` steps. -/
@[expose] def diagGameRootFormula (n : ℕ) : QFFormula (2 + 2 * n) :=
  let a : wkRALang.Term (Fin (2 + 2 * n)) := Term.var ⟨0, by omega⟩
  let b : wkRALang.Term (Fin (2 + 2 * n)) := Term.var ⟨1, by omega⟩
  .imp (.neg (.eq (wkTermInf a b) a))
    (.or (diagGameFormula n 2 1 initLabels1) (diagGameFormula n 2 2 initLabels2))

/-- Definitional unfolding of `diagGameRootFormula`. -/
theorem diagGameRootFormula_def (n : ℕ) :
    diagGameRootFormula n =
      let a : wkRALang.Term (Fin (2 + 2 * n)) := Term.var ⟨0, by omega⟩
      let b : wkRALang.Term (Fin (2 + 2 * n)) := Term.var ⟨1, by omega⟩
      .imp (.neg (.eq (wkTermInf a b) a))
        (.or (diagGameFormula n 2 1 initLabels1) (diagGameFormula n 2 2 initLabels2)) := rfl

/-- Algebraic equation `(diagGameRootFormula n).toTerm = ⊤` for the `n`-round game. -/
def diagGameFinEquation (n : ℕ) : wkRALang.FinEquation :=
  ⟨2 + 2 * n, (diagGameRootFormula n).toTerm, wkTermTop⟩

/-- Finite set of base algebraic and discriminator equations for diagonal weakening relation
algebras. -/
def basicAlgEquations : Set wkRALang.FinEquation :=
  { ⟨3, wkTermSup (wkTermSup (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermSup (Term.var 0) (wkTermSup (Term.var 1) (Term.var 2))⟩,
    ⟨2, wkTermSup (Term.var 0) (Term.var 1), wkTermSup (Term.var 1) (Term.var 0)⟩,
    ⟨1, wkTermSup (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨3, wkTermInf (wkTermInf (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermInf (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2))⟩,
    ⟨2, wkTermInf (Term.var 0) (Term.var 1), wkTermInf (Term.var 1) (Term.var 0)⟩,
    ⟨1, wkTermInf (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨2, wkTermSup (Term.var 0) (wkTermInf (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨2, wkTermInf (Term.var 0) (wkTermSup (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨3, wkTermInf (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 0) (Term.var 2)),
        wkTermSup (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2))⟩,
    ⟨1, wkTermSup wkTermBot (Term.var 0), Term.var 0⟩,
    ⟨1, wkTermInf wkTermTop (Term.var 0), Term.var 0⟩,
    ⟨3, wkTermMul (wkTermMul (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermMul (Term.var 0) (wkTermMul (Term.var 1) (Term.var 2))⟩,
    ⟨4, wkTermMul (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 2) (Term.var 3)),
        wkTermSup
          (wkTermSup (wkTermMul (Term.var 0) (Term.var 2)) (wkTermMul (Term.var 0) (Term.var 3)))
          (wkTermSup (wkTermMul (Term.var 1) (Term.var 2)) (wkTermMul (Term.var 1) (Term.var 3)))⟩,
    ⟨1, wkTermMul (Term.var 0) wkTermBot, wkTermBot⟩,
    ⟨1, wkTermMul wkTermBot (Term.var 0), wkTermBot⟩,
    ⟨1, wkTermMul (Term.var 0) wkTermOne, Term.var 0⟩,
    ⟨1, wkTermMul wkTermOne (Term.var 0), Term.var 0⟩,
    ⟨1, wkTermTilde (wkTermTilde (Term.var 0)), Term.var 0⟩,
    ⟨2, wkTermTilde (wkTermInf (Term.var 0) (Term.var 1)),
        wkTermSup (wkTermTilde (Term.var 0)) (wkTermTilde (Term.var 1))⟩,
    ⟨0, wkTermInf wkTermOne (wkTermTilde wkTermOne), wkTermBot⟩,
    ⟨1, wkTermInf (Term.var 0) (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop),
        Term.var 0⟩,
    ⟨1, wkTermInf (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)),
        wkTermBot⟩,
    ⟨1, wkTermSup (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)),
        wkTermTop⟩,
    ⟨1, wkTermMul (wkTermMul wkTermTop
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop))) wkTermTop,
        wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)⟩,
    ⟨1, termDelta (Term.var 0) (Term.var 0), wkTermBot⟩,
    ⟨2, wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 0),
        wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 1)⟩ }

/-- Complete equational basis for `representableDiagonalWkRAClass`: the base algebraic axioms
together with all finite-round diagonal representation game equations. -/
def diagWkRAFinEquations : Set wkRALang.FinEquation :=
  basicAlgEquations ∪ Set.range diagGameFinEquation

private def IsRealizable {X : Type u} [PartialOrder X] {m V : ℕ}
    (labels : List (TermNetLabel m V)) (v : Fin V → WeakeningRel X) : Prop :=
  ∃ p : Fin m → X, ∀ e ∈ labels, (p e.1, p e.2.1) ∈ e.2.2.realize v

private lemma diagGameFormula_sound_on_weakeningRel {X : Type u} [PartialOrder X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ∀ (n V m : ℕ) (labels : List (TermNetLabel m V)) (v : Fin (V + 2 * n) → WeakeningRel X),
      IsRealizable labels (v ∘ Fin.castLE (by omega)) →
        (diagGameFormula n V m labels).eval (WeakeningRel X) v
  | 0, V, m, labels, v, ⟨p, hp⟩ => by
    rw [diagGameFormula, eval_qfAndList]
    intro φ hφ
    rw [List.mem_flatMap] at hφ; obtain ⟨e₁, he₁, hφ⟩ := hφ
    rw [List.mem_filterMap] at hφ; obtain ⟨e₂, he₂, hφ⟩ := hφ
    split_ifs at hφ with hidx
    obtain ⟨rfl⟩ := Option.some.inj hφ
    rw [eval_neg, eval_eq]
    intro heq
    have h1 := hp e₁ he₁
    have h2 := hp e₂ he₂
    have hv : (v ∘ Fin.castLE (by omega)) = v := funext fun k ↦ congrArg v (Fin.ext rfl)
    rw [hv] at h1 h2
    rw [heq, realize_wkTermTilde, WeakeningRel.mem_tilde] at h1
    rw [hidx.1, hidx.2] at h1
    exact h1 h2
  | n + 1, V, m, labels, v, ⟨p, hp⟩ => by
    rw [diagGameFormula, eval_qfAndList]
    have hEq : (V + 2) + 2 * n = V + 2 * (n + 1) := by omega
    let v₂ : Fin (V + 2) → WeakeningRel X := v ∘ Fin.castLE (by omega)
    let v' : Fin ((V + 2) + 2 * n) → WeakeningRel X := v ∘ Fin.cast hEq
    have hv' : (v' ∘ Fin.castLE (by omega)) = v₂ :=
      funext fun k ↦ congrArg v (Fin.ext rfl)
    have hp_v₂ : ∀ e ∈ labels, (p e.1, p e.2.1) ∈ e.2.2.realize (v₂ ∘ Fin.castAdd 2) := by
      intro e he
      have hc : (v₂ ∘ Fin.castAdd 2) = (v ∘ Fin.castLE (by omega)) :=
        funext fun k ↦ congrArg v (Fin.ext rfl)
      rw [hc]; exact hp e he
    have hp₀ : ∀ e ∈ labels.map liftLabel, (p e.1, p e.2.1) ∈ e.2.2.realize v₂ := by
      intro e he; rw [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
      simpa [liftLabel, Term.realize_relabel] using hp_v₂ e' he'
    intro φ hφ
    simp only [List.mem_append] at hφ
    rcases hφ with (((hjoin | hinv) | hcomp) | hsym) | hwit
    · rw [List.mem_map] at hjoin
      obtain ⟨e, he, rfl⟩ := hjoin
      rw [eval_imp, eval_eq, eval_or]
      intro hle
      have hmem : (p e.1, p e.2.1) ∈
          ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
        simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
      rw [← hle, realize_wkTermInf, realize_wkTermSup, WeakeningRel.mem_inf] at hmem
      rcases (WeakeningRel.mem_sup _ _ _).mp hmem.2 with h0 | h1
      · left; rw [eval_cast]
        refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [v₂, Term.realize_relabel, Function.comp_assoc] using h0
        · exact hp₀ e' he'
      · right; rw [eval_cast]
        refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [v₂, Term.realize_relabel, Function.comp_assoc] using h1
        · exact hp₀ e' he'
    · rw [List.mem_flatMap] at hinv; obtain ⟨i, _, hinv⟩ := hinv
      rw [List.mem_map] at hinv; obtain ⟨j, _, rfl⟩ := hinv
      rw [eval_or]
      by_cases hmem : (p i, p j) ∈ v₂ (Fin.natAdd V 0)
      · left; rw [eval_cast]
        refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'; exacts [hmem, hp₀ e' he']
      · right; rw [eval_cast]
        refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [realize_wkTermTilde, WeakeningRel.mem_tilde] using hmem
        · exact hp₀ e' he'
    · rw [List.mem_flatMap] at hcomp; obtain ⟨e₁, he₁, hcomp⟩ := hcomp
      rw [List.mem_filterMap] at hcomp; obtain ⟨e₂, he₂, hcomp⟩ := hcomp
      split_ifs at hcomp with hmid; obtain ⟨rfl⟩ := Option.some.inj hcomp
      rw [eval_cast]
      refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
      rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
      · simp only [realize_wkTermMul, Term.realize_relabel, WeakeningRel.mem_mul]
        exact ⟨p e₁.2.1, hp_v₂ e₁ he₁, hmid ▸ hp_v₂ e₂ he₂⟩
      · exact hp₀ e' he'
    · rw [List.mem_map] at hsym
      obtain ⟨e, he, rfl⟩ := hsym
      rw [eval_imp, eval_eq]
      intro heq1; rw [eval_cast]
      refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v' ⟨p, fun e' he' ↦ ?_⟩
      rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
      · have hmem : (p e.1, p e.2.1) ∈
            ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
          simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
        rw [heq1, realize_wkTermOne, WeakeningRel.mem_one, hdisc] at hmem
        simp only [realize_wkTermOne, WeakeningRel.mem_one]
        exact le_of_eq hmem.symm
      · exact hp₀ e' he'
    · rw [List.mem_map] at hwit
      obtain ⟨e, he, rfl⟩ := hwit
      rw [eval_imp, eval_eq, eval_or]
      intro heqMul
      have hmem : (p e.1, p e.2.1) ∈
          ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
        simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
      rw [heqMul, realize_wkTermMul, WeakeningRel.mem_mul] at hmem
      obtain ⟨z, hxz, hzy⟩ := hmem
      right; rw [eval_cast]
      refine diagGameFormula_sound_on_weakeningRel hdisc n (V + 2) (m + 1) _ v'
        ⟨Fin.snoc p z, fun e' he' ↦ ?_⟩
      rw [hv']; simp only [List.mem_cons, List.mem_append, List.mem_map] at he'
      rcases he' with rfl | rfl | hfresh | ⟨e'', he'', rfl⟩
      · simpa [v₂, Fin.snoc_castSucc, Fin.snoc_last, Term.realize_relabel,
          Function.comp_assoc] using hxz
      · simpa [v₂, Fin.snoc_castSucc, Fin.snoc_last, Term.realize_relabel,
          Function.comp_assoc] using hzy
      · simp only [freshNodeLabels, List.mem_cons, List.mem_flatMap] at hfresh
        rcases hfresh with rfl | ⟨k, _, hpair⟩
        · simp
        · simp only [List.not_mem_nil, or_false] at hpair
          rcases hpair with rfl | rfl <;> simp
      · obtain ⟨a, ha, rfl⟩ := he''
        simpa [extendNodeLabel, Fin.snoc_castSucc] using
          hp₀ (liftLabel a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Every discrete weakening relation algebra `WeakeningRel X` satisfies all equations in
`diagWkRAFinEquations`. -/
theorem weakeningRel_satisfies_diagWkRAFinEquations {X : Type u} [PartialOrder X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ∀ e ∈ diagWkRAFinEquations, SatisfiesEquation (WeakeningRel X) e.2.1 e.2.2 := by
  have hrepW : IsRepresentableDiagonal (WeakeningRel X) :=
    (isRepresentableDiagonal_def (WeakeningRel X)).mpr
      ⟨X, ‹_›, CyclicInvolutiveUnitalDLatticeMagma.Hom.id, ⟨Function.injective_id,
        ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩, hdisc⟩
  intro e he
  rcases he with hbasic | ⟨n, rfl⟩
  · simp only [basicAlgEquations, Set.mem_insert_iff, Set.mem_singleton_iff] at hbasic
    rcases hbasic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [satisfiesEquation_iff]; intro v; dsimp only
    · simp only [realize_wkTermSup, sup_assoc]
    · simp only [realize_wkTermSup, sup_comm]
    · simp only [realize_wkTermSup, sup_idem]
    · simp only [realize_wkTermInf, inf_assoc]
    · simp only [realize_wkTermInf, inf_comm]
    · simp only [realize_wkTermInf, inf_idem]
    · simp only [realize_wkTermSup, realize_wkTermInf, sup_inf_self]
    · simp only [realize_wkTermSup, realize_wkTermInf, inf_sup_self]
    · simp only [realize_wkTermSup, realize_wkTermInf]
      exact (@sup_inf_left (WeakeningRel X) _ _ _ _).symm
    · simp only [realize_wkTermSup, realize_wkTermBot, bot_sup_eq]
    · simp only [realize_wkTermInf, realize_wkTermTop, top_inf_eq]
    · simp only [realize_wkTermMul, WeakeningRel.mul_assoc]
    · simp only [realize_wkTermMul, realize_wkTermSup,
        CyclicInvolutiveUnitalDLatticeMagma.sup_mul_sup, sup_assoc]
    · simp only [realize_wkTermMul, realize_wkTermBot, CyclicInvolutiveUnitalDLatticeMagma.mul_bot]
    · simp only [realize_wkTermMul, realize_wkTermBot, CyclicInvolutiveUnitalDLatticeMagma.bot_mul]
    · simp only [realize_wkTermMul, realize_wkTermOne, CyclicInvolutiveUnitalDLatticeMagma.mul_one]
    · simp only [realize_wkTermMul, realize_wkTermOne, CyclicInvolutiveUnitalDLatticeMagma.one_mul]
    · simp only [realize_wkTermTilde, CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde]
    · simp only [realize_wkTermTilde, realize_wkTermInf, realize_wkTermSup,
        CyclicInvolutiveUnitalDLatticeMagma.tilde_inf]
    · simp only [realize_wkTermInf, realize_wkTermOne, realize_wkTermTilde, realize_wkTermBot]
      ext ⟨x, y⟩
      change (x, y) ∈ (1 : WeakeningRel X) ⊓ ~(1 : WeakeningRel X) ↔ (x, y) ∈ (⊥ : WeakeningRel X)
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_one, WeakeningRel.mem_tilde,
        WeakeningRel.mem_bot, hdisc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1.symm, False.elim⟩
    · simp only [realize_wkTermInf, realize_wkTermMul, realize_wkTermTop, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ v 0 ⊓ (⊤ * v 0 * ⊤) ↔ (x, y) ∈ v 0
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_mul, WeakeningRel.mem_top, true_and,
        and_iff_left_iff_imp]
      exact fun hxy ↦ ⟨y, ⟨x, hxy⟩, trivial⟩
    · simp only [realize_wkTermInf, realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde,
        realize_wkTermBot, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ (⊤ * v 0 * ⊤) ⊓ ~(⊤ * v 0 * ⊤) ↔ (x, y) ∈ (⊥ : WeakeningRel X)
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_mul, WeakeningRel.mem_top,
        WeakeningRel.mem_tilde, WeakeningRel.mem_bot, true_and, iff_false, not_and, not_not]
      rintro ⟨b, ⟨a, hab⟩, _⟩
      exact ⟨b, ⟨a, hab⟩, trivial⟩
    · simp only [realize_wkTermSup, realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde,
        Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ (⊤ * v 0 * ⊤) ⊔ ~(⊤ * v 0 * ⊤) ↔ (x, y) ∈ (⊤ : WeakeningRel X)
      simp only [WeakeningRel.mem_sup, WeakeningRel.mem_mul, WeakeningRel.mem_top,
        WeakeningRel.mem_tilde, true_and, iff_true]
      by_cases hex : ∃ a b : X, (a, b) ∈ v 0
      · obtain ⟨a, b, hab⟩ := hex
        exact Or.inl ⟨b, ⟨a, hab⟩, trivial⟩
      · right
        push Not at hex
        rintro ⟨b, ⟨a, hab⟩, _⟩
        exact hex a b hab
    · simp only [realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ ⊤ * ~(⊤ * v 0 * ⊤) * ⊤ ↔ (x, y) ∈ ~(⊤ * v 0 * ⊤)
      simp only [WeakeningRel.mem_mul, WeakeningRel.mem_top, WeakeningRel.mem_tilde, true_and]
      refine ⟨fun ⟨_, ⟨a, h⟩, _⟩ ⟨b, ⟨c, hab⟩, _⟩ ↦ h ⟨b, ⟨c, hab⟩, trivial⟩, fun h ↦ ?_⟩
      by_cases hex : ∃ a b : X, (a, b) ∈ v 0
      · obtain ⟨a, b, hab⟩ := hex
        exact absurd ⟨b, ⟨a, hab⟩, trivial⟩ h
      · exact ⟨y, ⟨x, fun ⟨b, ⟨a, hab⟩, _⟩ ↦ hex ⟨a, b, hab⟩⟩, trivial⟩
    · rw [realize_termDelta, realize_wkTermBot]
      exact algDelta_eq_bot_of_eq hrepW rfl
    · simp only [realize_wkTermInf, realize_wkTermTilde, realize_termDelta, Term.realize_var]
      by_cases hnt : Nontrivial (WeakeningRel X)
      · by_cases heq : v 0 = v 1
        · rw [heq]
        · have htop := algDelta_eq_top_of_ne hrepW heq
          simp [htop]
      · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
  · dsimp only [diagGameFinEquation]
    rw [satisfiesEquation_iff]; intro v
    rw [realize_wkTermTop]
    by_cases hnt : Nontrivial (WeakeningRel X)
    · rw [realize_toTerm_eq_top_iff (isDiscriminatorTermOn_of_representableDiagonal hrepW)]
      rw [diagGameRootFormula, eval_imp, eval_neg, eval_eq, eval_or]
      intro hnot
      simp only [realize_wkTermInf, Term.realize_var] at hnot
      let a := v ⟨0, by omega⟩
      let b := v ⟨1, by omega⟩
      have hv0 : v (Fin.castLE (by omega) (0 : Fin 2)) = a := rfl
      have hv1 : v (Fin.castLE (by omega) (1 : Fin 2)) = b := rfl
      have hsub : ¬ ((a : Set (X × X)) ⊆ b) := fun hsub ↦ hnot <| SetLike.ext fun ⟨x, y⟩ ↦
        ⟨fun h1 ↦ (WeakeningRel.mem_inf _ _ _).mp h1 |>.1,
         fun h1 ↦ (WeakeningRel.mem_inf _ _ _).mpr ⟨h1, hsub h1⟩⟩
      rw [Set.not_subset] at hsub; obtain ⟨⟨x, y⟩, hxa, hxb⟩ := hsub
      by_cases hxy : x = y
      · left; refine diagGameFormula_sound_on_weakeningRel hdisc n 2 1 initLabels1 v
          ⟨fun _ ↦ x, fun e he ↦ ?_⟩
        simp only [initLabels1, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simpa [hv0, hxy] using hxa
        · simpa [hv1, hxy, realize_wkTermTilde, WeakeningRel.mem_tilde] using hxb
      · right; refine diagGameFormula_sound_on_weakeningRel hdisc n 2 2 initLabels2 v
          ⟨![x, y], fun e he ↦ ?_⟩
        simp only [initLabels2, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            realize_wkTermOne, realize_wkTermTop, realize_wkTermTilde, Term.realize_var,
            WeakeningRel.mem_one, WeakeningRel.mem_top, WeakeningRel.mem_tilde, hdisc]
        · exact hxa
        · exact hxb
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

end GameFormulas

end Papers.arxiv_2301_02213
