module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Schwartzentruber, Brigitte Pientka,
   "Semi-Automation of Meta-Theoretic Proofs in Beluga", arXiv:2311.10439,
   https://arxiv.org/abs/2311.10439, DOI: https://doi.org/10.4204/EPTCS.396.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10439.Typing

/-!
# Sequent and Focusing Calculi for Contextual LF and Beluga Computation Logic

This module formalizes Figures 1–4 of `arXiv:2311.10439` and the deterministic context-unboxing
operators (`Δ⁺_{Δ,Γ}` and `Γ⁻_{Δ,Γ}`):
* Figure 1 (`main.tex:619-660`): contextual LF sequent calculus (`LFSeq`, `LFSeqSub`) and its
  literal paper transcription (`LFSeqLit`, `LFSeqSubLit`) for counterexamples.
* Figure 2 (`main.tex:682-706`): computation-level sequent calculus with explicit `CompExpr` proof
  terms (`CompSeqTerm`) and proof-term-erased form (`CompSeq`), with proved equivalence.
* Figure 3 (`main.tex:734-770`): contextual LF focusing calculus (`LFUnif`, `LFUnifSub`,
  `LFFocSpine`, `LFFocPsi`, `LFFocDelta`) and its literal paper transcription (`LFUnifLit`).
* Figure 4 (`main.tex:778-809`): computation-level focusing calculus (`CompUnifR`, `CompUnifL`,
  `CompFocus`) and deterministic context unboxing (`boxCount`, `negD`, `posG`, `rotToFront`,
  `rotToBack`).
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Meta-Shift Helpers for LF and Computation Contexts -/

/-- Shift all meta-variables in an LF context by `k`. -/
@[expose] def shiftMetaLFCtx (k : Nat) : LFCtx → LFCtx := renMetaLFCtx (· + k)

/-- Shift all meta-variables in an atomic LF type by `k`. -/
@[expose] def shiftMetaAtom (k : Nat) : Atom → Atom := renMetaAtom (· + k)

/-- Shift all meta-variables in an LF substitution by `k`. -/
@[expose] def shiftMetaSubst (k : Nat) : LFSubst → LFSubst := renMetaSubst (· + k)

/-- Shifting an LF context by `0` meta-variables is the identity. -/
@[simp] theorem shiftMetaLFCtx_zero (Ψ : LFCtx) : shiftMetaLFCtx 0 Ψ = Ψ :=
  renMetaLFCtx_id Ψ

/-- Shifting an atomic LF type by `0` meta-variables is the identity. -/
@[simp] theorem shiftMetaAtom_zero (P : Atom) : shiftMetaAtom 0 P = P :=
  renMetaAtom_id P

/-- Shifting a meta-type by `0` meta-variables is the identity. -/
@[simp] theorem shiftMetaType_zero (U : MetaType) : shiftMetaType 0 U = U :=
  renMetaType_id U

/-- Lifting commutes with iterated lifting: `liftRenN k (liftRen μ) = liftRen (liftRenN k μ)`. -/
theorem liftRenN_liftRen (k : Nat) (μ : Nat → Nat) :
    liftRenN k (liftRen μ) = liftRen (liftRenN k μ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [liftRenN_succ_eq, ih]

/-- Identity meta renaming fixes computation contexts. -/
@[simp] theorem renMetaCompCtx_id (Γ : CompCtx) : renMetaCompCtx _root_.id Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons τ Γ ih =>
    simp [ih]

/-- Meta renaming preserves computation-context length. -/
@[simp] theorem renMetaCompCtx_length (μ : Nat → Nat) (Γ : CompCtx) :
    (renMetaCompCtx μ Γ).length = Γ.length :=
  List.length_map _

/-- Shifting a computation context by `0` is the identity. -/
@[simp] theorem shiftMetaCompCtx_zero (Γ : CompCtx) : shiftMetaCompCtx 0 Γ = Γ :=
  renMetaCompCtx_id Γ

/-- Meta renaming on computation types preserves `isBox`. -/
theorem CompType.isBox_renMeta (μ : Nat → Nat) (τ : CompType) :
    (renMetaCompType μ τ).isBox = τ.isBox :=
  renMetaCompType_isBox μ τ

/-- Meta renaming preserves canonicality of computation contexts. -/
theorem CanonCompCtx.renMeta {sig : Signature} {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat}
    (hμ : MetaRen μ Δ₁ Δ₂) {Γ : CompCtx} (hΓ : CanonCompCtx sig Δ₁ Γ) :
    CanonCompCtx sig Δ₂ (renMetaCompCtx μ Γ) := by
  intro τ hmem
  simp only [mem_renMetaCompCtx] at hmem
  rcases hmem with ⟨τ₀, hmem₀, rfl⟩
  exact (hΓ τ₀ hmem₀).renMeta hμ

/-! ## Figure 1: Sequent Calculus for Contextual LF -/

mutual
  /-- Sequent calculus for contextual LF `Δ; Ψ ⟹ M : A` (Figure 1, `main.tex:619-660`),
  including canonical η-expanded `initPsi`/`initSig` and global-signature left rules
  `piLSig`/`impLSig` completing the implicit `Σ` signature (`main.tex:593`). -/
  inductive LFSeq (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Normal → LFType → Prop where
    | initPsi {Ψ : LFCtx} {x : Nat} {A : LFType} :
        Ψ.lookup x = some ⟨.proof, A⟩ →
        LFSeq sig Δ Ψ (etaExpand A.erase (.var x)) A
    | initSig {Ψ : LFCtx} {c : Nat} {A : LFType} :
        sig.constTy c = some A →
        LFSeq sig Δ Ψ (etaExpand A.erase (.const c)) A
    | piR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFSeq sig Δ (Ψ.cons ⟨.param, A⟩) M B →
        LFSeq sig Δ Ψ (.lam M) (.pi A B)
    | piL {Ψ : LFCtx} {x : Nat} {M N : Normal} {A B A' : LFType} :
        Ψ.lookup x = some ⟨.proof, .pi A B⟩ →
        LFCheck sig Δ Ψ M A →
        LFSeq sig Δ (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩) N (shiftLFType 1 A') →
        LFSeq sig Δ Ψ (nsubstNorm 0 (.app (.var x) M) N) A'
    | piLSig {Ψ : LFCtx} {c : Nat} {M N : Normal} {A B A' : LFType} :
        sig.constTy c = some (.pi A B) →
        LFCheck sig Δ Ψ M A →
        LFSeq sig Δ (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩) N (shiftLFType 1 A') →
        LFSeq sig Δ Ψ (nsubstNorm 0 (.app (.const c) M) N) A'
    | impR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFSeq sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 B) →
        LFSeq sig Δ Ψ (.lam M) (.imp A B)
    | impL {Ψ : LFCtx} {x : Nat} {M N : Normal} {A B A' : LFType} :
        Ψ.lookup x = some ⟨.proof, .imp A B⟩ →
        LFSeq sig Δ Ψ M A →
        LFSeq sig Δ (Ψ.cons ⟨.proof, B⟩) N (shiftLFType 1 A') →
        LFSeq sig Δ Ψ (nsubstNorm 0 (.app (.var x) M) N) A'
    | impLSig {Ψ : LFCtx} {c : Nat} {M N : Normal} {A B A' : LFType} :
        sig.constTy c = some (.imp A B) →
        LFSeq sig Δ Ψ M A →
        LFSeq sig Δ (Ψ.cons ⟨.proof, B⟩) N (shiftLFType 1 A') →
        LFSeq sig Δ Ψ (nsubstNorm 0 (.app (.const c) M) N) A'
    | reflect {Ψ Φ : LFCtx} {u : Nat} {σ : LFSubst} {M : Normal} {P : Atom} {A : LFType} :
        MetaCtx.lookup Δ u = some (.ctxObj Φ P) →
        LFSeqSub sig Δ Ψ σ Φ →
        LFSeq sig Δ (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ P)⟩) M (shiftLFType 1 A) →
        LFSeq sig Δ Ψ (nsubstNorm 0 (.mvar u σ) M) A

  /-- Substitution sequent calculus for contextual LF `Δ; Ψ ⟹ σ : Φ`
  (Figure 1, `main.tex:642-654`). -/
  inductive LFSeqSub (sig : Signature) (Δ : MetaCtx) :
      LFCtx → LFSubst → LFCtx → Prop where
    | empty {Ψ : LFCtx} :
        LFSeqSub sig Δ Ψ .empty LFCtx.empty
    | wk {Ψ : LFCtx} {ψ : Nat} {G : ContextSchema} :
        Ψ.base = .cvar ψ →
        MetaCtx.lookup Δ ψ = some (.schema G) →
        LFSeqSub sig Δ Ψ (.wk ψ) (LFCtx.ofCVar ψ)
    | sub_p {Ψ Φ : LFCtx} {σ : LFSubst} {N : Normal} {B : LFType} :
        LFSeqSub sig Δ Ψ σ Φ →
        LFSeq sig Δ Ψ N (applySubstType Φ σ B) →
        LFSeqSub sig Δ Ψ (.snoc σ N) (Φ.cons ⟨.proof, B⟩)
    | sub_u {Ψ Φ : LFCtx} {σ : LFSubst} {M : Normal} {B : LFType} :
        LFSeqSub sig Δ Ψ σ Φ →
        LFCheck sig Δ Ψ M (applySubstType Φ σ B) →
        LFSeqSub sig Δ Ψ (.snoc σ M) (Φ.cons ⟨.param, B⟩)
end

private theorem lfSeq_atom_is_neut_aux {sig : Signature} {Δ : MetaCtx} :
    ∀ {Ψ : LFCtx} {M : Normal} {A : LFType},
      LFSeq sig Δ Ψ M A → ∀ {P : Atom}, A = .atom P → ∃ r, M = .neut r
  | _, _, _, .initPsi _, _, rfl => ⟨_, rfl⟩
  | _, _, _, .initSig _, _, rfl => ⟨_, rfl⟩
  | _, _, _, .piR _, _, h => nomatch h
  | _, _, _, .impR _, _, h => nomatch h
  | _, _, _, .piL _ _ hN, _, rfl => by
      rcases lfSeq_atom_is_neut_aux hN rfl with ⟨r, rfl⟩
      exact ⟨_, rfl⟩
  | _, _, _, .piLSig _ _ hN, _, rfl => by
      rcases lfSeq_atom_is_neut_aux hN rfl with ⟨r, rfl⟩
      exact ⟨_, rfl⟩
  | _, _, _, .impL _ _ hN, _, rfl => by
      rcases lfSeq_atom_is_neut_aux hN rfl with ⟨r, rfl⟩
      exact ⟨_, rfl⟩
  | _, _, _, .impLSig _ _ hN, _, rfl => by
      rcases lfSeq_atom_is_neut_aux hN rfl with ⟨r, rfl⟩
      exact ⟨_, rfl⟩
  | _, _, _, .reflect _ _ hM, _, rfl => by
      rcases lfSeq_atom_is_neut_aux hM rfl with ⟨r, rfl⟩
      exact ⟨_, rfl⟩

/-- Every LF sequent proof of an atomic type `P` produces a neutral term `R`. -/
theorem LFSeq.atom_is_neut {sig : Signature} {Δ : MetaCtx} {Ψ : LFCtx}
    {M : Normal} {P : Atom} (h : LFSeq sig Δ Ψ M (.atom P)) :
    ∃ r, M = .neut r :=
  lfSeq_atom_is_neut_aux h rfl

/-! ### Literal Figure 1 Transcription (for Counterexamples) -/

mutual
  /-- Literal transcription of Figure 1 (`main.tex:625-640`): unexpanded `initSig`/`initPsi`
  and no left rules `ΠL^Σ`/`→L^Σ` for global signature constants. Used to prove public
  counterexamples documenting the `Σ` and η-longness omissions in the source preprint. -/
  inductive LFSeqLit (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Normal → LFType → Prop where
    | initSig {Ψ : LFCtx} {c : Nat} {A : LFType} :
        sig.constTy c = some A →
        LFSeqLit sig Δ Ψ (.neut (.const c)) A
    | initPsi {Ψ : LFCtx} {x : Nat} {A : LFType} :
        Ψ.lookup x = some ⟨.proof, A⟩ →
        LFSeqLit sig Δ Ψ (.neut (.var x)) A
    | piR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFSeqLit sig Δ (Ψ.cons ⟨.param, A⟩) M B →
        LFSeqLit sig Δ Ψ (.lam M) (.pi A B)
    | piL {Ψ : LFCtx} {x : Nat} {M N : Normal} {A B A' : LFType} :
        Ψ.lookup x = some ⟨.proof, .pi A B⟩ →
        LFCheck sig Δ Ψ M A →
        LFSeqLit sig Δ (Ψ.cons ⟨.proof, hsubstType A.erase 0 M B⟩) N (shiftLFType 1 A') →
        LFSeqLit sig Δ Ψ (nsubstNorm 0 (.app (.var x) M) N) A'
    | impR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFSeqLit sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 B) →
        LFSeqLit sig Δ Ψ (.lam M) (.imp A B)
    | impL {Ψ : LFCtx} {x : Nat} {M N : Normal} {A B A' : LFType} :
        Ψ.lookup x = some ⟨.proof, .imp A B⟩ →
        LFSeqLit sig Δ Ψ M A →
        LFSeqLit sig Δ (Ψ.cons ⟨.proof, B⟩) N (shiftLFType 1 A') →
        LFSeqLit sig Δ Ψ (nsubstNorm 0 (.app (.var x) M) N) A'
    | reflect {Ψ Φ : LFCtx} {u : Nat} {σ : LFSubst} {M : Normal} {P : Atom} {A : LFType} :
        MetaCtx.lookup Δ u = some (.ctxObj Φ P) →
        LFSeqSubLit sig Δ Ψ σ Φ →
        LFSeqLit sig Δ (Ψ.cons ⟨.proof, .atom (applySubstAtom Φ σ P)⟩) M (shiftLFType 1 A) →
        LFSeqLit sig Δ Ψ (nsubstNorm 0 (.mvar u σ) M) A

  /-- Literal Figure 1 substitution sequent judgment (`main.tex:644-653`). -/
  inductive LFSeqSubLit (sig : Signature) (Δ : MetaCtx) :
      LFCtx → LFSubst → LFCtx → Prop where
    | empty {Ψ : LFCtx} :
        LFSeqSubLit sig Δ Ψ .empty LFCtx.empty
    | wk {Ψ : LFCtx} {ψ : Nat} {G : ContextSchema} :
        Ψ.base = .cvar ψ →
        MetaCtx.lookup Δ ψ = some (.schema G) →
        LFSeqSubLit sig Δ Ψ (.wk ψ) (LFCtx.ofCVar ψ)
    | sub_p {Ψ Φ : LFCtx} {σ : LFSubst} {N : Normal} {B : LFType} :
        LFSeqSubLit sig Δ Ψ σ Φ →
        LFSeqLit sig Δ Ψ N (applySubstType Φ σ B) →
        LFSeqSubLit sig Δ Ψ (.snoc σ N) (Φ.cons ⟨.proof, B⟩)
    | sub_u {Ψ Φ : LFCtx} {σ : LFSubst} {M : Normal} {B : LFType} :
        LFSeqSubLit sig Δ Ψ σ Φ →
        LFCheck sig Δ Ψ M (applySubstType Φ σ B) →
        LFSeqSubLit sig Δ Ψ (.snoc σ M) (Φ.cons ⟨.param, B⟩)
end

/-! ## Figure 2: Sequent Calculus for Computation Logic -/

/-- Proof-term-carrying sequent calculus for the computation logic `Δ; Γ ⟹ E : τ`
(Figure 2, `main.tex:682-706`). -/
inductive CompSeqTerm (sig : Signature) :
    MetaCtx → CompCtx → CompExpr → CompType → Prop where
  | init {Δ : MetaCtx} {Γ : CompCtx} {y : Nat} {τ : CompType} :
      Γ[y]? = some τ →
      CompSeqTerm sig Δ Γ (.var y) τ
  | piBoxR {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {E : CompExpr} {τ : CompType} :
      CompSeqTerm sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) E τ →
      CompSeqTerm sig Δ Γ (.mlam E) (.piBox U τ)
  | piBoxL {Δ : MetaCtx} {Γ : CompCtx} {y : Nat} {U : MetaType} {τ' τ : CompType}
      {C : MetaTerm} {E : CompExpr} :
      Γ[y]? = some (.piBox U τ') →
      MetaCheck sig Δ C U →
      CompSeqTerm sig Δ (applyMetaSubst C U τ' :: Γ) E τ →
      CompSeqTerm sig Δ Γ (compSubst 0 (.mapp (.var y) C) E) τ
  | impR {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} {E : CompExpr} :
      CompSeqTerm sig Δ (τ₁ :: Γ) E τ₂ →
      CompSeqTerm sig Δ Γ (.fn E) (.arr τ₁ τ₂)
  | impL {Δ : MetaCtx} {Γ : CompCtx} {y : Nat} {τ₁ τ₂ τ : CompType} {E₁ E₂ : CompExpr} :
      Γ[y]? = some (.arr τ₁ τ₂) →
      CompSeqTerm sig Δ Γ E₁ τ₁ →
      CompSeqTerm sig Δ (τ₂ :: Γ) E₂ τ →
      CompSeqTerm sig Δ Γ (compSubst 0 (.app (.var y) E₁) E₂) τ
  | boxR {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {r : Neutral} {P : Atom} :
      LFSeq sig Δ Ψ (.neut r) (.atom P) →
      CompSeqTerm sig Δ Γ (.box Ψ.eraseCtx r) (.box Ψ P)
  | boxL {Δ : MetaCtx} {Γ : CompCtx} {y : Nat} {Φ : LFCtx} {Q : Atom}
      {E : CompExpr} {τ : CompType} :
      Γ[y]? = some (.box Φ Q) →
      CompSeqTerm sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) E
        (renMetaCompType Nat.succ τ) →
      CompSeqTerm sig Δ Γ (.letBox (.var y) E) τ

/-- Proof-term-erased sequent calculus for the computation logic `Δ; Γ ⟹ τ`
(used in Lemma 1 and Theorems 1–2, `main.tex:710-722, 816-833`). -/
inductive CompSeq (sig : Signature) : MetaCtx → CompCtx → CompType → Prop where
  | init {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} :
      τ ∈ Γ →
      CompSeq sig Δ Γ τ
  | piBoxR {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType} :
      CompSeq sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) τ →
      CompSeq sig Δ Γ (.piBox U τ)
  | piBoxL {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ' τ : CompType} {C : MetaTerm} :
      .piBox U τ' ∈ Γ →
      MetaCheck sig Δ C U →
      CompSeq sig Δ (applyMetaSubst C U τ' :: Γ) τ →
      CompSeq sig Δ Γ τ
  | impR {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} :
      CompSeq sig Δ (τ₁ :: Γ) τ₂ →
      CompSeq sig Δ Γ (.arr τ₁ τ₂)
  | impL {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ τ : CompType} :
      .arr τ₁ τ₂ ∈ Γ →
      CompSeq sig Δ Γ τ₁ →
      CompSeq sig Δ (τ₂ :: Γ) τ →
      CompSeq sig Δ Γ τ
  | boxR {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {r : Neutral} {P : Atom} :
      LFSeq sig Δ Ψ (.neut r) (.atom P) →
      CompSeq sig Δ Γ (.box Ψ P)
  | boxL {Δ : MetaCtx} {Γ : CompCtx} {Φ : LFCtx} {Q : Atom} {τ : CompType} :
      .box Φ Q ∈ Γ →
      CompSeq sig (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ) (renMetaCompType Nat.succ τ) →
      CompSeq sig Δ Γ τ

/-- Proof-term-erased `CompSeq` is equivalent to the existence of a Figure 2 `CompExpr` proof term
in `CompSeqTerm`. -/
theorem compSeq_iff_exists_term {sig : Signature} {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} :
    CompSeq sig Δ Γ τ ↔ ∃ E, CompSeqTerm sig Δ Γ E τ := by
  constructor
  · intro h
    induction h with
    | init hmem =>
      rcases List.mem_iff_getElem?.mp hmem with ⟨y, hy⟩
      exact ⟨.var y, .init hy⟩
    | piBoxR _ ih =>
      rcases ih with ⟨E, hE⟩
      exact ⟨.mlam E, .piBoxR hE⟩
    | piBoxL hmem hC _ ih =>
      rcases List.mem_iff_getElem?.mp hmem with ⟨y, hy⟩
      rcases ih with ⟨E, hE⟩
      exact ⟨_, .piBoxL hy hC hE⟩
    | impR _ ih =>
      rcases ih with ⟨E, hE⟩
      exact ⟨.fn E, .impR hE⟩
    | impL hmem _ _ ih₁ ih₂ =>
      rcases List.mem_iff_getElem?.mp hmem with ⟨y, hy⟩
      rcases ih₁ with ⟨E₁, hE₁⟩
      rcases ih₂ with ⟨E₂, hE₂⟩
      exact ⟨_, .impL hy hE₁ hE₂⟩
    | boxR hlf =>
      exact ⟨_, .boxR hlf⟩
    | boxL hmem _ ih =>
      rcases List.mem_iff_getElem?.mp hmem with ⟨y, hy⟩
      rcases ih with ⟨E, hE⟩
      exact ⟨_, .boxL hy hE⟩
  · rintro ⟨E, hE⟩
    induction hE with
    | init hy => exact .init (List.mem_iff_getElem?.mpr ⟨_, hy⟩)
    | piBoxR _ ih => exact .piBoxR ih
    | piBoxL hy hC _ ih => exact .piBoxL (List.mem_iff_getElem?.mpr ⟨_, hy⟩) hC ih
    | impR _ ih => exact .impR ih
    | impL hy _ _ ih₁ ih₂ => exact .impL (List.mem_iff_getElem?.mpr ⟨_, hy⟩) ih₁ ih₂
    | boxR hlf => exact .boxR hlf
    | boxL hy _ ih => exact .boxL (List.mem_iff_getElem?.mpr ⟨_, hy⟩) ih

/-! ## Figure 3: Focusing Calculus for Contextual LF -/

mutual
  /-- Uniform proof judgment `Δ; Ψ ⟹ᵤ M : A` for contextual LF (Figure 3, `main.tex:738-745`,
  including `transitionSig` for global signature constants `c : A ∈ Σ`). -/
  inductive LFUnif (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Normal → LFType → Prop where
    | piR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFUnif sig Δ (Ψ.cons ⟨.param, A⟩) M B →
        LFUnif sig Δ Ψ (.lam M) (.pi A B)
    | impR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFUnif sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 B) →
        LFUnif sig Δ Ψ (.lam M) (.imp A B)
    | transitionDelta {Ψ : LFCtx} {u : Nat} {U : MetaType} {σ : LFSubst} {P : Atom} :
        MetaCtx.lookup Δ u = some U →
        LFFocDelta sig Δ U Ψ σ P →
        LFUnif sig Δ Ψ (.neut (.mvar u σ)) (.atom P)
    | transitionPsi {Ψ : LFCtx} {x : Nat} {A : LFType} {r_out : Neutral} {P : Atom} :
        Ψ.lookup x = some ⟨.proof, A⟩ →
        LFFocSpine sig Δ Ψ (.var x) A r_out P →
        LFUnif sig Δ Ψ (.neut r_out) (.atom P)
    | transitionSig {Ψ : LFCtx} {c : Nat} {A : LFType} {r_out : Neutral} {P : Atom} :
        sig.constTy c = some A →
        LFFocSpine sig Δ Ψ (.const c) A r_out P →
        LFUnif sig Δ Ψ (.neut r_out) (.atom P)

  /-- Uniform substitution proof judgment `Δ; Ψ ⟹ᵤ σ : Φ` (Figure 3, `main.tex:747-756`). -/
  inductive LFUnifSub (sig : Signature) (Δ : MetaCtx) :
      LFCtx → LFSubst → LFCtx → Prop where
    | empty {Ψ : LFCtx} :
        LFUnifSub sig Δ Ψ .empty LFCtx.empty
    | wk {Ψ : LFCtx} {ψ : Nat} {G : ContextSchema} :
        Ψ.base = .cvar ψ →
        MetaCtx.lookup Δ ψ = some (.schema G) →
        LFUnifSub sig Δ Ψ (.wk ψ) (LFCtx.ofCVar ψ)
    | sub_p {Ψ Φ : LFCtx} {σ : LFSubst} {N : Normal} {B : LFType} :
        LFUnifSub sig Δ Ψ σ Φ →
        LFUnif sig Δ Ψ N (applySubstType Φ σ B) →
        LFUnifSub sig Δ Ψ (.snoc σ N) (Φ.cons ⟨.proof, B⟩)
    | sub_u {Ψ Φ : LFCtx} {σ : LFSubst} {M : Normal} {B : LFType} :
        LFUnifSub sig Δ Ψ σ Φ →
        LFCheck sig Δ Ψ M (applySubstType Φ σ B) →
        LFUnifSub sig Δ Ψ (.snoc σ M) (Φ.cons ⟨.param, B⟩)

  /-- Focused LF spine judgment `Δ; Ψ > r : A ⇉ r_out : P` (Figure 3, `main.tex:758-764`,
  generalized over neutral head `r`). -/
  inductive LFFocSpine (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Neutral → LFType → Neutral → Atom → Prop where
    | init {Ψ : LFCtx} {r : Neutral} {P : Atom} :
        LFFocSpine sig Δ Ψ r (.atom P) r P
    | impL {Ψ : LFCtx} {r r_out : Neutral} {M : Normal} {A B : LFType} {P : Atom} :
        LFUnif sig Δ Ψ M A →
        LFFocSpine sig Δ Ψ (.app r M) B r_out P →
        LFFocSpine sig Δ Ψ r (.imp A B) r_out P
    | piL {Ψ : LFCtx} {r r_out : Neutral} {M : Normal} {A B : LFType} {P : Atom} :
        LFCheck sig Δ Ψ M A →
        LFFocSpine sig Δ Ψ (.app r M) (hsubstType A.erase 0 M B) r_out P →
        LFFocSpine sig Δ Ψ r (.pi A B) r_out P

  /-- Focused meta-assumption judgment `Δ > X:U ; Ψ ⇉ σ : P` (`main.tex:56, 743, 820, 829`). -/
  inductive LFFocDelta (sig : Signature) (Δ : MetaCtx) :
      MetaType → LFCtx → LFSubst → Atom → Prop where
    | ctxObj {Φ Ψ : LFCtx} {Q P : Atom} {σ : LFSubst} :
        LFUnifSub sig Δ Ψ σ Φ →
        applySubstAtom Φ σ Q = P →
        LFFocDelta sig Δ (.ctxObj Φ Q) Ψ σ P
end

/-- Focused LF proof on a local variable `x : A` (`Δ; Ψ > x:A ⇉ P`, Figure 3). -/
@[expose] def LFFocPsi (sig : Signature) (Δ : MetaCtx) (Ψ : LFCtx) (x : Nat) (A : LFType)
    (r_out : Neutral) (P : Atom) : Prop :=
  LFFocSpine sig Δ Ψ (.var x) A r_out P

/-! ### Literal Figure 3 Transcription (for Counterexamples) -/

mutual
  /-- Literal Figure 3 uniform LF judgment omitting `transitionSig` (`main.tex:738-745`). -/
  inductive LFUnifLit (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Normal → LFType → Prop where
    | piR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFUnifLit sig Δ (Ψ.cons ⟨.param, A⟩) M B →
        LFUnifLit sig Δ Ψ (.lam M) (.pi A B)
    | impR {Ψ : LFCtx} {M : Normal} {A B : LFType} :
        LFUnifLit sig Δ (Ψ.cons ⟨.proof, A⟩) M (shiftLFType 1 B) →
        LFUnifLit sig Δ Ψ (.lam M) (.imp A B)
    | transitionDelta {Ψ Φ : LFCtx} {u : Nat} {σ : LFSubst} {Q P : Atom} :
        MetaCtx.lookup Δ u = some (.ctxObj Φ Q) →
        LFUnifSubLit sig Δ Ψ σ Φ →
        applySubstAtom Φ σ Q = P →
        LFUnifLit sig Δ Ψ (.neut (.mvar u σ)) (.atom P)
    | transitionPsi {Ψ : LFCtx} {x : Nat} {A : LFType} {r_out : Neutral} {P : Atom} :
        Ψ.lookup x = some ⟨.proof, A⟩ →
        LFFocSpineLit sig Δ Ψ (.var x) A r_out P →
        LFUnifLit sig Δ Ψ (.neut r_out) (.atom P)

  /-- Literal Figure 3 uniform LF substitution judgment (`main.tex:747-756`). -/
  inductive LFUnifSubLit (sig : Signature) (Δ : MetaCtx) :
      LFCtx → LFSubst → LFCtx → Prop where
    | empty {Ψ : LFCtx} :
        LFUnifSubLit sig Δ Ψ .empty LFCtx.empty
    | wk {Ψ : LFCtx} {ψ : Nat} {G : ContextSchema} :
        Ψ.base = .cvar ψ →
        MetaCtx.lookup Δ ψ = some (.schema G) →
        LFUnifSubLit sig Δ Ψ (.wk ψ) (LFCtx.ofCVar ψ)
    | sub_p {Ψ Φ : LFCtx} {σ : LFSubst} {N : Normal} {B : LFType} :
        LFUnifSubLit sig Δ Ψ σ Φ →
        LFUnifLit sig Δ Ψ N (applySubstType Φ σ B) →
        LFUnifSubLit sig Δ Ψ (.snoc σ N) (Φ.cons ⟨.proof, B⟩)
    | sub_u {Ψ Φ : LFCtx} {σ : LFSubst} {M : Normal} {B : LFType} :
        LFUnifSubLit sig Δ Ψ σ Φ →
        LFCheck sig Δ Ψ M (applySubstType Φ σ B) →
        LFUnifSubLit sig Δ Ψ (.snoc σ M) (Φ.cons ⟨.param, B⟩)

  /-- Literal Figure 3 focused LF spine judgment (`main.tex:758-764`). -/
  inductive LFFocSpineLit (sig : Signature) (Δ : MetaCtx) :
      LFCtx → Neutral → LFType → Neutral → Atom → Prop where
    | init {Ψ : LFCtx} {r : Neutral} {P : Atom} :
        LFFocSpineLit sig Δ Ψ r (.atom P) r P
    | impL {Ψ : LFCtx} {r r_out : Neutral} {M : Normal} {A B : LFType} {P : Atom} :
        LFUnifLit sig Δ Ψ M A →
        LFFocSpineLit sig Δ Ψ (.app r M) B r_out P →
        LFFocSpineLit sig Δ Ψ r (.imp A B) r_out P
    | piL {Ψ : LFCtx} {r r_out : Neutral} {M : Normal} {A B : LFType} {P : Atom} :
        LFCheck sig Δ Ψ M A →
        LFFocSpineLit sig Δ Ψ (.app r M) (hsubstType A.erase 0 M B) r_out P →
        LFFocSpineLit sig Δ Ψ r (.pi A B) r_out P
end

/-! ## Figure 4: Focusing Calculus for Computation Logic -/

mutual
  /-- Uniform right proof judgment `Δ; Γ ⟹_R τ` (Figure 4, `main.tex:782-787`). -/
  inductive CompUnifR (sig : Signature) : MetaCtx → CompCtx → CompType → Prop where
    | impR {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} :
        CompUnifR sig Δ (τ₁ :: Γ) τ₂ →
        CompUnifR sig Δ Γ (.arr τ₁ τ₂)
    | piBoxR {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType} :
        CompUnifR sig (U :: Δ) (renMetaCompCtx Nat.succ Γ) τ →
        CompUnifR sig Δ Γ (.piBox U τ)
    | leftToRight {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {P : Atom} :
        CompUnifL sig Δ [] Γ Ψ P →
        CompUnifR sig Δ Γ (.box Ψ P)

  /-- Uniform left proof judgment `Δ; Γ ≫ Γ' ⟹_L ⌈Ψ ⊢ P⌉` (Figure 4, `main.tex:789-796`). -/
  inductive CompUnifL (sig : Signature) :
      MetaCtx → CompCtx → CompCtx → LFCtx → Atom → Prop where
    | boxL {Δ : MetaCtx} {Γ Γ' : CompCtx} {Φ Ψ : LFCtx} {Q P : Atom} :
        CompUnifL sig (.ctxObj Φ Q :: Δ)
          (renMetaCompCtx Nat.succ Γ) (renMetaCompCtx Nat.succ Γ')
          (shiftMetaLFCtx 1 Ψ) (shiftMetaAtom 1 P) →
        CompUnifL sig Δ Γ (.box Φ Q :: Γ') Ψ P
    | shift {Δ : MetaCtx} {Γ Γ' : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom} :
        τ.isBox = false →
        CompUnifL sig Δ (τ :: Γ) Γ' Ψ P →
        CompUnifL sig Δ Γ (τ :: Γ') Ψ P
    | level {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {P : Atom} {M : Normal} :
        LFUnif sig Δ Ψ M (.atom P) →
        CompUnifL sig Δ Γ [] Ψ P
    | focusToUniform {Δ : MetaCtx} {Γ : CompCtx} {τ : CompType} {Ψ : LFCtx} {P : Atom} :
        τ ∈ Γ →
        CompFocus sig Δ Γ τ Ψ P →
        CompUnifL sig Δ Γ [] Ψ P

  /-- Left-focused proof judgment `Δ; Γ > y:τ ⇒ ⌈Ψ ⊢ P⌉` (Figure 4, `main.tex:798-803`). -/
  inductive CompFocus (sig : Signature) :
      MetaCtx → CompCtx → CompType → LFCtx → Atom → Prop where
    | piBoxL {Δ : MetaCtx} {Γ : CompCtx} {U : MetaType} {τ : CompType}
        {C : MetaTerm} {Ψ : LFCtx} {P : Atom} :
        MetaCheck sig Δ C U →
        CompFocus sig Δ Γ (applyMetaSubst C U τ) Ψ P →
        CompFocus sig Δ Γ (.piBox U τ) Ψ P
    | impL {Δ : MetaCtx} {Γ : CompCtx} {τ₁ τ₂ : CompType} {Ψ : LFCtx} {P : Atom} :
        CompUnifR sig Δ Γ τ₁ →
        CompFocus sig Δ Γ τ₂ Ψ P →
        CompFocus sig Δ Γ (.arr τ₁ τ₂) Ψ P
    | blur {Δ : MetaCtx} {Γ : CompCtx} {Φ Ψ : LFCtx} {Q P : Atom} :
        CompUnifL sig Δ [] (.box Φ Q :: Γ) Ψ P →
        CompFocus sig Δ Γ (.box Φ Q) Ψ P
end

/-! ## Deterministic Context Unboxing (`Δ⁺_{Δ,Γ}` and `Γ⁻_{Δ,Γ}`) -/

/-- Number of atomic box-type assumptions in `Γ`. -/
@[expose] def boxCount : CompCtx → Nat
  | [] => 0
  | .box _ _ :: Γ => boxCount Γ + 1
  | _ :: Γ => boxCount Γ

/-- Meta renaming preserves `boxCount`. -/
@[simp] theorem boxCount_renMeta (μ : Nat → Nat) :
    ∀ Γ : CompCtx, boxCount (renMetaCompCtx μ Γ) = boxCount Γ
  | [] => rfl
  | .box _ _ :: Γ => by
      change boxCount (renMetaCompCtx μ Γ) + 1 = boxCount Γ + 1
      rw [boxCount_renMeta μ Γ]
  | .arr _ _ :: Γ => by
      change boxCount (renMetaCompCtx μ Γ) = boxCount Γ
      rw [boxCount_renMeta μ Γ]
  | .piBox _ _ :: Γ => by
      change boxCount (renMetaCompCtx μ Γ) = boxCount Γ
      rw [boxCount_renMeta μ Γ]

/-- Extended meta-context `Δ⁺_{Δ,Γ}` obtained by unboxing all boxed assumptions in `Γ` into `Δ`
(`main.tex:814`). -/
@[expose] def negD (Δ : MetaCtx) : CompCtx → MetaCtx
  | [] => Δ
  | .box Φ Q :: Γ' => negD (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ Γ')
  | .arr _ _ :: Γ' => negD Δ Γ'
  | .piBox _ _ :: Γ' => negD Δ Γ'
termination_by Γ' => Γ'.length
decreasing_by all_goals simp

/-- Accumulator computing `Γ⁻` during the uniform left traversal of `Γ'`. -/
@[expose] def posGAcc (Γ : CompCtx) : CompCtx → CompCtx
  | [] => Γ
  | .box _ _ :: Γ' => posGAcc (renMetaCompCtx Nat.succ Γ) (renMetaCompCtx Nat.succ Γ')
  | .arr τ₁ τ₂ :: Γ' => posGAcc (.arr τ₁ τ₂ :: Γ) Γ'
  | .piBox U τ :: Γ' => posGAcc (.piBox U τ :: Γ) Γ'
termination_by Γ' => Γ'.length
decreasing_by all_goals simp

/-- Non-boxed computation context `Γ⁻_{Δ,Γ}` (shifted into `Δ⁺_{Δ,Γ}`, `main.tex:814`). -/
@[expose] def posG (Γ : CompCtx) : CompCtx :=
  posGAcc [] Γ

/-- Exact deterministic reduction of `CompUnifL` across `Γ'`. -/
theorem compUnifL_iff_unboxed {sig : Signature} :
    ∀ {Γ' : CompCtx} {Δ : MetaCtx} {Γ : CompCtx} {Ψ : LFCtx} {P : Atom},
      CompUnifL sig Δ Γ Γ' Ψ P ↔
        CompUnifL sig (negD Δ Γ') (posGAcc Γ Γ') []
          (shiftMetaLFCtx (boxCount Γ') Ψ) (shiftMetaAtom (boxCount Γ') P)
  | [], _, _, _, _ => by
      simp [negD, posGAcc, boxCount]
  | .box Φ Q :: rest, Δ, Γ, Ψ, P => by
      have hΨ : shiftMetaLFCtx (boxCount rest) (shiftMetaLFCtx 1 Ψ) =
          shiftMetaLFCtx (boxCount rest + 1) Ψ := by
        simp only [shiftMetaLFCtx, renMetaLFCtx_comp]
        congr 1; funext i; simp only [Function.comp_apply]; omega
      have hP : shiftMetaAtom (boxCount rest) (shiftMetaAtom 1 P) =
          shiftMetaAtom (boxCount rest + 1) P := by
        simp only [shiftMetaAtom, renMetaAtom_comp]
        congr 1; funext i; simp only [Function.comp_apply]; omega
      constructor
      · intro h
        cases h with
        | boxL h' =>
          have hstep := (compUnifL_iff_unboxed (Γ' := renMetaCompCtx Nat.succ rest)).mp h'
          simp only [boxCount_renMeta] at hstep
          simpa [negD, posGAcc, boxCount, hΨ, hP] using hstep
        | shift hfalse _ => simp at hfalse
      · intro h
        apply CompUnifL.boxL
        apply (compUnifL_iff_unboxed (Γ' := renMetaCompCtx Nat.succ rest)).mpr
        simp only [boxCount_renMeta]
        simpa [negD, posGAcc, boxCount, hΨ, hP] using h
  | .arr τ₁ τ₂ :: rest, Δ, Γ, Ψ, P => by
      constructor
      · intro h
        cases h with
        | shift _ h' =>
          simpa [negD, posGAcc, boxCount] using (compUnifL_iff_unboxed (Γ' := rest)).mp h'
      · intro h
        exact .shift rfl
          ((compUnifL_iff_unboxed (Γ' := rest)).mpr (by simpa [negD, posGAcc, boxCount] using h))
  | .piBox U τ :: rest, Δ, Γ, Ψ, P => by
      constructor
      · intro h
        cases h with
        | shift _ h' =>
          simpa [negD, posGAcc, boxCount] using (compUnifL_iff_unboxed (Γ' := rest)).mp h'
      · intro h
        exact .shift rfl
          ((compUnifL_iff_unboxed (Γ' := rest)).mpr (by simpa [negD, posGAcc, boxCount] using h))
termination_by Γ' => Γ'.length
decreasing_by all_goals simp

/-- `posGAcc Γ Γ'` splits into `posG Γ'` appended with `Γ` shifted by `boxCount Γ'`. -/
theorem posGAcc_eq_append :
    ∀ (Γ' Γ : CompCtx),
      posGAcc Γ Γ' = posG Γ' ++ shiftMetaCompCtx (boxCount Γ') Γ
  | [], Γ => by simp [posG, posGAcc, boxCount, shiftMetaCompCtx_zero]
  | .box _ _ :: rest, Γ => by
      have ih1 := posGAcc_eq_append (renMetaCompCtx Nat.succ rest) (renMetaCompCtx Nat.succ Γ)
      have hsh : shiftMetaCompCtx (boxCount (renMetaCompCtx Nat.succ rest))
          (renMetaCompCtx Nat.succ Γ) = shiftMetaCompCtx (boxCount rest + 1) Γ := by
        simp only [boxCount_renMeta, shiftMetaCompCtx_eq, renMetaCompCtx_comp]
        congr 1; funext i; simp only [Function.comp_apply]; omega
      simp only [posG, posGAcc, boxCount]
      have hnil : renMetaCompCtx Nat.succ ([] : CompCtx) = [] := rfl
      rw [hnil, ih1, hsh]
      rfl
  | .arr τ₁ τ₂ :: rest, Γ => by
      have ih1 := posGAcc_eq_append rest (.arr τ₁ τ₂ :: Γ)
      have ih2 := posGAcc_eq_append rest [.arr τ₁ τ₂]
      simp only [posG, posGAcc, boxCount] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp [List.append_assoc]
  | .piBox U τ :: rest, Γ => by
      have ih1 := posGAcc_eq_append rest (.piBox U τ :: Γ)
      have ih2 := posGAcc_eq_append rest [.piBox U τ]
      simp only [posG, posGAcc, boxCount] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp [List.append_assoc]
termination_by Γ' => Γ'.length
decreasing_by all_goals simp

/-- Non-boxed assumptions of `posG Γ` are never box types. -/
theorem posG_no_box {Γ : CompCtx} : ∀ τ ∈ posG Γ, τ.isBox = false := by
  suffices ∀ (Γ' Γ₀ : CompCtx), (∀ τ ∈ Γ₀, τ.isBox = false) →
      ∀ τ ∈ posGAcc Γ₀ Γ', τ.isBox = false from
    this Γ [] (fun _ h ↦ nomatch h)
  intro Γ'
  induction hlen : Γ'.length using Nat.strongRecOn generalizing Γ' with
  | ind n ih =>
    intro Γ₀ h0 τ hmem
    cases Γ' with
    | nil =>
      simp only [posGAcc] at hmem
      exact h0 τ hmem
    | cons σ rest =>
      cases σ with
      | box Φ Q =>
        simp only [posGAcc] at hmem
        apply ih rest.length (by simp at hlen; omega) (renMetaCompCtx Nat.succ rest)
          (by simp) (renMetaCompCtx Nat.succ Γ₀)
        · intro x hx
          simp only [mem_renMetaCompCtx] at hx
          rcases hx with ⟨y, hy, rfl⟩
          simpa using h0 y hy
        · exact hmem
      | arr τ₁ τ₂ =>
        simp only [posGAcc] at hmem
        apply ih rest.length (by simp at hlen; omega) rest rfl (.arr τ₁ τ₂ :: Γ₀)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact h0 x hx'
        · exact hmem
      | piBox U τ' =>
        simp only [posGAcc] at hmem
        apply ih rest.length (by simp at hlen; omega) rest rfl (.piBox U τ' :: Γ₀)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact h0 x hx'
        · exact hmem

/-- `posG` on a computation context with no box assumptions preserves membership. -/
theorem posG_of_no_box {Γ : CompCtx} (h : ∀ τ ∈ Γ, τ.isBox = false) :
    boxCount Γ = 0 ∧ (∀ Δ, negD Δ Γ = Δ) ∧ (∀ τ, τ ∈ posG Γ ↔ τ ∈ Γ) := by
  induction Γ with
  | nil => simp [boxCount, negD, posG, posGAcc]
  | cons σ rest ih =>
    have hrest : ∀ τ ∈ rest, τ.isBox = false := fun τ hτ ↦ h τ (by simp [hτ])
    have ⟨hc, hneg, hmem⟩ := ih hrest
    cases σ with
    | box Φ Q =>
      have := h (.box Φ Q) (by simp)
      simp at this
    | arr τ₁ τ₂ =>
      refine ⟨by simpa [boxCount] using hc, fun Δ ↦ by simpa [negD] using hneg Δ, fun τ ↦ ?_⟩
      rw [posG, posGAcc, posGAcc_eq_append, hc, shiftMetaCompCtx_zero]
      simp [hmem, or_comm]
    | piBox U τ' =>
      refine ⟨by simpa [boxCount] using hc, fun Δ ↦ by simpa [negD] using hneg Δ, fun τ ↦ ?_⟩
      rw [posG, posGAcc, posGAcc_eq_append, hc, shiftMetaCompCtx_zero]
      simp [hmem, or_comm]

/-- Membership characterization for `posG`: `τ ∈ posG Γ` iff `τ = shiftMetaCompType (boxCount Γ) σ`
for some non-boxed `σ ∈ Γ`. -/
theorem mem_posG_iff {Γ : CompCtx} {τ : CompType} :
    τ ∈ posG Γ ↔ ∃ σ ∈ Γ, σ.isBox = false ∧ τ = shiftMetaCompType (boxCount Γ) σ := by
  induction hlen : Γ.length using Nat.strongRecOn generalizing Γ τ with
  | ind n ih =>
    cases Γ with
    | nil => simp [posG, posGAcc]
    | cons σ rest =>
      cases σ with
      | box Φ Q =>
        simp only [posG, posGAcc, boxCount]
        have hnil : renMetaCompCtx Nat.succ ([] : CompCtx) = [] := rfl
        rw [hnil]
        have hstep := ih rest.length (by simp at hlen; omega) (Γ := renMetaCompCtx Nat.succ rest)
          (τ := τ) (by simp)
        simp only [posG, boxCount_renMeta] at hstep
        rw [hstep]
        constructor
        · rintro ⟨σ', hmem, hnb, rfl⟩
          simp only [mem_renMetaCompCtx] at hmem
          rcases hmem with ⟨σ₀, hmem₀, rfl⟩
          refine ⟨σ₀, by simp [hmem₀], by simpa using hnb, ?_⟩
          simp only [shiftMetaCompType_eq, renMetaCompType_comp]
          congr 1; funext i; simp only [Function.comp_apply]; omega
        · rintro ⟨σ₀, hmem, hnb, rfl⟩
          rcases List.mem_cons.mp hmem with rfl | hmem₀
          · simp at hnb
          · refine ⟨renMetaCompType Nat.succ σ₀, by rw [mem_renMetaCompCtx]; exact ⟨σ₀, hmem₀, rfl⟩,
              by simpa using hnb, ?_⟩
            simp only [shiftMetaCompType_eq, renMetaCompType_comp]
            congr 1; funext i; simp only [Function.comp_apply]; omega
      | arr τ₁ τ₂ =>
        rw [posG, posGAcc, posGAcc_eq_append]
        have hstep := ih rest.length (by simp at hlen; omega) (Γ := rest) (τ := τ) rfl
        simp only [List.mem_append, shiftMetaCompCtx_cons, shiftMetaCompCtx_nil,
          List.mem_singleton, boxCount]
        rw [hstep]
        constructor
        · rintro (⟨σ₀, hmem₀, hnb, rfl⟩ | rfl)
          · exact ⟨σ₀, by simp [hmem₀], hnb, rfl⟩
          · exact ⟨.arr τ₁ τ₂, by simp, rfl, rfl⟩
        · rintro ⟨σ₀, hmem, hnb, rfl⟩
          rcases List.mem_cons.mp hmem with rfl | hmem₀
          · exact Or.inr rfl
          · exact Or.inl ⟨σ₀, hmem₀, hnb, rfl⟩
      | piBox U τ' =>
        rw [posG, posGAcc, posGAcc_eq_append]
        have hstep := ih rest.length (by simp at hlen; omega) (Γ := rest) (τ := τ) rfl
        simp only [List.mem_append, shiftMetaCompCtx_cons, shiftMetaCompCtx_nil,
          List.mem_singleton, boxCount]
        rw [hstep]
        constructor
        · rintro (⟨σ₀, hmem₀, hnb, rfl⟩ | rfl)
          · exact ⟨σ₀, by simp [hmem₀], hnb, rfl⟩
          · exact ⟨.piBox U τ', by simp, rfl, rfl⟩
        · rintro ⟨σ₀, hmem, hnb, rfl⟩
          rcases List.mem_cons.mp hmem with rfl | hmem₀
          · exact Or.inr rfl
          · exact Or.inl ⟨σ₀, hmem₀, hnb, rfl⟩

/-- Meta renaming lifts across `negD`: `MetaRen μ Δ₁ Δ₂` induces
`MetaRen (liftRenN (boxCount Γ) μ) (negD Δ₁ Γ) (negD Δ₂ (renMetaCompCtx μ Γ))`. -/
theorem negD_renMeta {Δ₁ Δ₂ : MetaCtx} {μ : Nat → Nat} (hμ : MetaRen μ Δ₁ Δ₂) :
    ∀ Γ : CompCtx,
      MetaRen (liftRenN (boxCount Γ) μ) (negD Δ₁ Γ) (negD Δ₂ (renMetaCompCtx μ Γ))
  | [] => by simpa [negD, renMetaCompCtx, boxCount, liftRenN] using hμ
  | .box Φ Q :: rest => by
      have hcomm : renMetaCompCtx Nat.succ (renMetaCompCtx μ rest) =
          renMetaCompCtx (liftRen μ) (renMetaCompCtx Nat.succ rest) := by
        rw [renMetaCompCtx_comp, renMetaCompCtx_comp]
        rfl
      have hstep := negD_renMeta (hμ.lift (.ctxObj Φ Q)) (renMetaCompCtx Nat.succ rest)
      simp only [boxCount_renMeta, liftRenN_liftRen] at hstep
      have h1 : renMetaCompCtx μ (.box Φ Q :: rest) =
          .box (renMetaLFCtx μ Φ) (renMetaAtom μ Q) :: renMetaCompCtx μ rest := rfl
      rw [h1, negD, negD, hcomm]
      simpa [boxCount, liftRenN_succ_eq] using hstep
  | .arr _ _ :: rest => by
      simpa [negD, boxCount] using negD_renMeta hμ rest
  | .piBox _ _ :: rest => by
      simpa [negD, boxCount] using negD_renMeta hμ rest
termination_by Γ => Γ.length
decreasing_by all_goals simp

/-- Meta renaming commutes with `posGAcc` via `liftRenN (boxCount Γ') μ`. -/
theorem posGAcc_renMeta (μ : Nat → Nat) :
    ∀ (Γ' Γ : CompCtx),
      posGAcc (renMetaCompCtx μ Γ) (renMetaCompCtx μ Γ') =
        renMetaCompCtx (liftRenN (boxCount Γ') μ) (posGAcc Γ Γ')
  | [], Γ => by simp [posGAcc, boxCount]
  | .box Φ Q :: rest, Γ => by
      have h1 : renMetaCompCtx Nat.succ (renMetaCompCtx μ Γ) =
          renMetaCompCtx (liftRen μ) (renMetaCompCtx Nat.succ Γ) := by
        rw [renMetaCompCtx_comp, renMetaCompCtx_comp]; rfl
      have h2 : renMetaCompCtx Nat.succ (renMetaCompCtx μ rest) =
          renMetaCompCtx (liftRen μ) (renMetaCompCtx Nat.succ rest) := by
        rw [renMetaCompCtx_comp, renMetaCompCtx_comp]; rfl
      have hstep := posGAcc_renMeta (liftRen μ) (renMetaCompCtx Nat.succ rest)
        (renMetaCompCtx Nat.succ Γ)
      simp only [boxCount_renMeta, liftRenN_liftRen] at hstep
      have hcons : renMetaCompCtx μ (.box Φ Q :: rest) =
          .box (renMetaLFCtx μ Φ) (renMetaAtom μ Q) :: renMetaCompCtx μ rest := rfl
      rw [hcons, posGAcc, posGAcc, h1, h2]
      simpa [boxCount, liftRenN_succ_eq] using hstep
  | .arr τ₁ τ₂ :: rest, Γ => by
      have hstep := posGAcc_renMeta μ rest (.arr τ₁ τ₂ :: Γ)
      have hcons : renMetaCompCtx μ (.arr τ₁ τ₂ :: rest) =
          .arr (renMetaCompType μ τ₁) (renMetaCompType μ τ₂) :: renMetaCompCtx μ rest := rfl
      rw [hcons, posGAcc, posGAcc]
      simpa [boxCount] using hstep
  | .piBox U τ :: rest, Γ => by
      have hstep := posGAcc_renMeta μ rest (.piBox U τ :: Γ)
      have hcons : renMetaCompCtx μ (.piBox U τ :: rest) =
          .piBox (renMetaType μ U) (renMetaCompType (liftRen μ) τ) :: renMetaCompCtx μ rest := rfl
      rw [hcons, posGAcc, posGAcc]
      simpa [boxCount] using hstep
termination_by Γ' => Γ'.length
decreasing_by all_goals simp

/-- Meta renaming commutes with `posG` via `liftRenN (boxCount Γ) μ`. -/
theorem posG_renMeta (μ : Nat → Nat) (Γ : CompCtx) :
    posG (renMetaCompCtx μ Γ) = renMetaCompCtx (liftRenN (boxCount Γ) μ) (posG Γ) :=
  posGAcc_renMeta μ Γ []

/-- Base meta-context embeds into `negD Δ Γ` by shifting up by `boxCount Γ`. -/
theorem negD_embed (Δ : MetaCtx) :
    ∀ Γ : CompCtx, MetaRen (· + boxCount Γ) Δ (negD Δ Γ)
  | [] => ⟨fun k U h ↦ by
      simp only [negD, boxCount, Nat.add_zero]
      have hid : renMetaType (fun x ↦ x) U = U := renMetaType_id U
      rwa [hid]⟩
  | .box Φ Q :: rest => by
      have hstep := negD_embed (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ rest)
      simp only [boxCount_renMeta] at hstep
      have hcomp := hstep.comp (MetaRen.weaken (.ctxObj Φ Q) Δ)
      have hfun : (· + boxCount rest) ∘ Nat.succ = (· + (boxCount rest + 1)) := by
        funext i; simp only [Function.comp_apply]; omega
      simpa [negD, boxCount, hfun] using hcomp
  | .arr _ _ :: rest => by simpa [negD, boxCount] using negD_embed Δ rest
  | .piBox _ _ :: rest => by simpa [negD, boxCount] using negD_embed Δ rest
termination_by Γ => Γ.length
decreasing_by all_goals simp

/-- Every boxed assumption `⌈Φ ⊢ Q⌉ ∈ Γ` appears unboxed inside `negD Δ Γ`. -/
theorem negD_lookup_of_box_mem {Δ : MetaCtx} :
    ∀ {Γ : CompCtx} {Φ : LFCtx} {Q : Atom},
      .box Φ Q ∈ Γ →
      ∃ k, MetaCtx.lookup (negD Δ Γ) k =
        some (.ctxObj (shiftMetaLFCtx (boxCount Γ) Φ) (shiftMetaAtom (boxCount Γ) Q))
  | [], _, _, h => nomatch h
  | .box Φ₀ Q₀ :: rest, Φ, Q, h => by
      rcases List.mem_cons.mp h with heq | hmem
      · injection heq with hΦ hQ
        subst hΦ; subst hQ
        have h0 : MetaCtx.lookup (.ctxObj Φ Q :: Δ) 0 =
            some (.ctxObj (shiftMetaLFCtx 1 Φ) (shiftMetaAtom 1 Q)) := rfl
        have hemb := negD_embed (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ rest)
        simp only [boxCount_renMeta] at hemb
        have hl := hemb.map_lookup 0 _ h0
        refine ⟨0 + boxCount rest, ?_⟩
        simp only [negD, boxCount]
        have h1 : renMetaLFCtx (· + boxCount rest) (shiftMetaLFCtx 1 Φ) =
            shiftMetaLFCtx (boxCount rest + 1) Φ := by
          simp only [shiftMetaLFCtx, renMetaLFCtx_comp]
          congr 1; funext i; simp only [Function.comp_apply]; omega
        have h2 : renMetaAtom (· + boxCount rest) (shiftMetaAtom 1 Q) =
            shiftMetaAtom (boxCount rest + 1) Q := by
          simp only [shiftMetaAtom, renMetaAtom_comp]
          congr 1; funext i; simp only [Function.comp_apply]; omega
        simpa [h1, h2] using hl
      · have hmem' : .box (shiftMetaLFCtx 1 Φ) (shiftMetaAtom 1 Q) ∈
            renMetaCompCtx Nat.succ rest := by
          rw [mem_renMetaCompCtx]
          exact ⟨.box Φ Q, hmem, rfl⟩
        rcases negD_lookup_of_box_mem (Δ := .ctxObj Φ₀ Q₀ :: Δ) hmem' with ⟨k, hk⟩
        simp only [boxCount_renMeta] at hk
        refine ⟨k, ?_⟩
        have h1 : shiftMetaLFCtx (boxCount rest) (shiftMetaLFCtx 1 Φ) =
            shiftMetaLFCtx (boxCount rest + 1) Φ := by
          simp only [shiftMetaLFCtx, renMetaLFCtx_comp]
          congr 1; funext i; simp only [Function.comp_apply]; omega
        have h2 : shiftMetaAtom (boxCount rest) (shiftMetaAtom 1 Q) =
            shiftMetaAtom (boxCount rest + 1) Q := by
          simp only [shiftMetaAtom, renMetaAtom_comp]
          congr 1; funext i; simp only [Function.comp_apply]; omega
        simpa [negD, boxCount, h1, h2] using hk
  | .arr _ _ :: rest, Φ, Q, h => by
      rcases List.mem_cons.mp h with heq | hmem
      · exact nomatch heq
      · simpa [negD, boxCount] using negD_lookup_of_box_mem (Δ := Δ) hmem
  | .piBox _ _ :: rest, Φ, Q, h => by
      rcases List.mem_cons.mp h with heq | hmem
      · exact nomatch heq
      · simpa [negD, boxCount] using negD_lookup_of_box_mem (Δ := Δ) hmem
termination_by Γ => Γ.length
decreasing_by all_goals simp

/-! ### Cyclic Meta-Index Rotations (`rotToFront` / `rotToBack`) -/

/-- Rotate meta-index `c` to the front (`0`), shifting indices `< c` up by `1`. -/
@[expose] def rotToFront (c k : Nat) : Nat :=
  if k < c then k + 1 else if k = c then 0 else k

/-- Inverse of `rotToFront c`: rotate meta-index `0` to `c`, shifting `1..c` down by `1`. -/
@[expose] def rotToBack (c k : Nat) : Nat :=
  if k = 0 then c else if k ≤ c then k - 1 else k

/-- `rotToFront c ∘ shiftAt c = Nat.succ`. -/
theorem rotToFront_comp_shiftAt (c : Nat) : rotToFront c ∘ shiftAt c = Nat.succ := by
  funext i
  simp only [Function.comp_apply, rotToFront]
  by_cases h : i < c
  · rw [shiftAt_of_lt h]
    simp [h]
  · have hge : c ≤ i := Nat.le_of_not_lt h
    rw [shiftAt_of_ge hge]
    have h1 : ¬ (i + 1 < c) := by omega
    have h2 : ¬ (i + 1 = c) := by omega
    simp [h1, h2]

/-- `rotToBack c ∘ Nat.succ = shiftAt c`. -/
theorem rotToBack_comp_succ (c : Nat) : rotToBack c ∘ Nat.succ = shiftAt c := by
  funext i
  simp only [Function.comp_apply, rotToBack]
  by_cases h : i < c
  · rw [shiftAt_of_lt h]
    have h1 : i + 1 ≤ c := by omega
    simp [h1]
  · have hge : c ≤ i := Nat.le_of_not_lt h
    rw [shiftAt_of_ge hge]
    have h1 : ¬ (i + 1 ≤ c) := by omega
    simp [h1]

/-- `rotToFront c ∘ (· + c) = liftRen (· + c)`. -/
theorem rotToFront_comp_add (c : Nat) : rotToFront c ∘ (· + c) = liftRen (· + c) := by
  funext i
  cases i with
  | zero => simp [rotToFront]
  | succ i =>
    have h1 : ¬ (i + 1 + c < c) := by omega
    have h2 : ¬ (i + 1 + c = c) := by omega
    simp only [Function.comp_apply, rotToFront, liftRen_succ, h1, h2, ite_false]
    omega

/-- `rotToBack c ∘ liftRen (· + c) = (· + c)`. -/
theorem rotToBack_comp_liftAdd (c : Nat) : rotToBack c ∘ liftRen (· + c) = (· + c) := by
  funext i
  cases i with
  | zero => simp [rotToBack]
  | succ i =>
    have h1 : ¬ (i + c + 1 = 0) := by omega
    have h2 : ¬ (i + c + 1 ≤ c) := by omega
    simp only [Function.comp_apply, rotToBack, liftRen_succ, h1, h2, ite_false]
    omega

/-- `liftRenN c Nat.succ = shiftAt c`. -/
theorem liftRenN_succ (c : Nat) : liftRenN c Nat.succ = shiftAt c := by
  funext i
  by_cases h : i < c
  · rw [liftRenN_lt _ h, shiftAt_of_lt h]
  · have hge : c ≤ i := by omega
    rw [liftRenN_ge _ hge, shiftAt_of_ge hge]
    omega

/-- `rotToFront` maps `negD (U :: Δ) (↑Γ)` into `↑^{boxCount Γ} U :: negD Δ Γ`. -/
theorem negD_rotToFront (U : MetaType) (Δ : MetaCtx) :
    ∀ Γ : CompCtx,
      MetaRen (rotToFront (boxCount Γ))
        (negD (U :: Δ) (renMetaCompCtx Nat.succ Γ))
        (shiftMetaType (boxCount Γ) U :: negD Δ Γ)
  | [] => by
      have h0 : rotToFront 0 = _root_.id := by
        funext i; cases i <;> simp [rotToFront]
      simpa [negD, boxCount, h0] using MetaRen.id (U :: Δ)
  | .box Φ Q :: rest => by
      let sw : Nat → Nat := fun | 0 => 1 | 1 => 0 | k + 2 => k + 2
      have hswap : MetaRen sw (shiftMetaType 1 (.ctxObj Φ Q) :: U :: Δ)
          (shiftMetaType 1 U :: .ctxObj Φ Q :: Δ) := MetaRen.swap01 U (.ctxObj Φ Q) Δ
      have hrest := negD_renMeta hswap (renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest))
      have hfix : renMetaCompCtx sw (renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest)) =
          renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest) := by
        rw [renMetaCompCtx_comp, renMetaCompCtx_comp, renMetaCompCtx_comp]
        congr 1
      rw [hfix] at hrest
      have hih := negD_rotToFront (shiftMetaType 1 U) (.ctxObj Φ Q :: Δ)
        (renMetaCompCtx Nat.succ rest)
      simp only [boxCount_renMeta] at hrest hih
      have hcomp := hih.comp hrest
      have hfn : rotToFront (boxCount rest) ∘ liftRenN (boxCount rest) sw =
          rotToFront (boxCount rest + 1) := by
        funext i
        simp only [Function.comp_apply]
        by_cases h1 : i < boxCount rest
        · rw [liftRenN_lt _ h1]
          have h1' : i < boxCount rest + 1 := by omega
          simp [rotToFront, h1, h1']
        · by_cases h2 : i = boxCount rest
          · subst h2
            rw [liftRenN_ge _ (Nat.le_refl _), Nat.sub_self]
            have ha : ¬ (1 + boxCount rest < boxCount rest) := by omega
            have hb : ¬ (1 + boxCount rest = boxCount rest) := by omega
            have hc : boxCount rest < boxCount rest + 1 := by omega
            simp only [sw, rotToFront, ha, hb, hc, ite_false, ite_true]
            omega
          · by_cases h3 : i = boxCount rest + 1
            · subst h3
              rw [liftRenN_ge _ (by omega), Nat.add_sub_cancel_left]
              have hc : ¬ (boxCount rest + 1 < boxCount rest + 1) := by omega
              simp [sw, rotToFront, hc]
            · have hge : boxCount rest ≤ i := by omega
              rw [liftRenN_ge _ hge]
              obtain ⟨m, hm⟩ : ∃ m, i - boxCount rest = m + 2 := ⟨i - boxCount rest - 2, by omega⟩
              rw [hm]
              have ha : ¬ (m + 2 + boxCount rest < boxCount rest) := by omega
              have hb : ¬ (m + 2 + boxCount rest = boxCount rest) := by omega
              have hc : ¬ (i < boxCount rest + 1) := by omega
              simp only [sw, rotToFront, ha, hb, hc, h3, ite_false]
              omega
      have hU : shiftMetaType (boxCount rest) (shiftMetaType 1 U) =
          shiftMetaType (boxCount rest + 1) U := by
        simp only [shiftMetaType_eq, renMetaType_comp]
        congr 1; funext i; simp only [Function.comp_apply]; omega
      have hsh1 : shiftMetaType 1 (.ctxObj Φ Q) =
          .ctxObj (renMetaLFCtx Nat.succ Φ) (renMetaAtom Nat.succ Q) := rfl
      rw [hsh1] at hcomp
      simpa [negD, boxCount, hfn, hU] using hcomp
  | .arr _ _ :: rest => by
      simpa [negD, boxCount] using negD_rotToFront U Δ rest
  | .piBox _ _ :: rest => by
      simpa [negD, boxCount] using negD_rotToFront U Δ rest
termination_by Γ => Γ.length
decreasing_by all_goals simp

/-- `rotToBack` maps `↑^{boxCount Γ} U :: negD Δ Γ` into `negD (U :: Δ) (↑Γ)`. -/
theorem negD_rotToBack (U : MetaType) (Δ : MetaCtx) :
    ∀ Γ : CompCtx,
      MetaRen (rotToBack (boxCount Γ))
        (shiftMetaType (boxCount Γ) U :: negD Δ Γ)
        (negD (U :: Δ) (renMetaCompCtx Nat.succ Γ))
  | [] => by
      have h0 : rotToBack 0 = _root_.id := by
        funext i; cases i <;> simp [rotToBack]
      simpa [negD, boxCount, h0] using MetaRen.id (U :: Δ)
  | .box Φ Q :: rest => by
      let sw : Nat → Nat := fun | 0 => 1 | 1 => 0 | k + 2 => k + 2
      have hswap : MetaRen sw (shiftMetaType 1 U :: .ctxObj Φ Q :: Δ)
          (shiftMetaType 1 (.ctxObj Φ Q) :: U :: Δ) := MetaRen.swap01 (.ctxObj Φ Q) U Δ
      have hrest := negD_renMeta hswap (renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest))
      have hfix : renMetaCompCtx sw (renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest)) =
          renMetaCompCtx Nat.succ (renMetaCompCtx Nat.succ rest) := by
        rw [renMetaCompCtx_comp, renMetaCompCtx_comp, renMetaCompCtx_comp]
        congr 1
      rw [hfix] at hrest
      have hih := negD_rotToBack (shiftMetaType 1 U) (.ctxObj Φ Q :: Δ)
        (renMetaCompCtx Nat.succ rest)
      simp only [boxCount_renMeta] at hrest hih
      have hcomp := hrest.comp hih
      have hfn : liftRenN (boxCount rest) sw ∘ rotToBack (boxCount rest) =
          rotToBack (boxCount rest + 1) := by
        funext i
        simp only [Function.comp_apply]
        cases i with
        | zero =>
          simp only [rotToBack, ite_true]
          rw [liftRenN_ge _ (Nat.le_refl _), Nat.sub_self]
          simp only [sw]
          omega
        | succ i =>
          by_cases h1 : i < boxCount rest
          · have hle1 : i + 1 ≤ boxCount rest := by omega
            have hle2 : i + 1 ≤ boxCount rest + 1 := by omega
            simp only [rotToBack, hle1, hle2, ite_true, ite_false, Nat.add_sub_cancel,
              Nat.succ_ne_zero]
            exact liftRenN_lt _ h1
          · by_cases h2 : i = boxCount rest
            · subst h2
              have hle1 : ¬ (boxCount rest + 1 ≤ boxCount rest) := by omega
              have hle2 : boxCount rest + 1 ≤ boxCount rest + 1 := by omega
              simp only [rotToBack, hle1, hle2, ite_false, ite_true, Nat.add_sub_cancel,
                Nat.succ_ne_zero]
              rw [liftRenN_ge _ (by omega), Nat.add_sub_cancel_left]
              simp only [sw]
              omega
            · have hle1 : ¬ (i + 1 ≤ boxCount rest) := by omega
              have hle2 : ¬ (i + 1 ≤ boxCount rest + 1) := by omega
              simp only [rotToBack, hle1, hle2, ite_false, Nat.succ_ne_zero]
              rw [liftRenN_ge _ (by omega)]
              obtain ⟨m, hm⟩ : ∃ m, i + 1 - boxCount rest = m + 2 :=
                ⟨i + 1 - boxCount rest - 2, by omega⟩
              rw [hm]
              simp only [sw]
              omega
      have hU : shiftMetaType (boxCount rest) (shiftMetaType 1 U) =
          shiftMetaType (boxCount rest + 1) U := by
        simp only [shiftMetaType_eq, renMetaType_comp]
        congr 1; funext i; simp only [Function.comp_apply]; omega
      have hsh1 : shiftMetaType 1 (.ctxObj Φ Q) =
          .ctxObj (renMetaLFCtx Nat.succ Φ) (renMetaAtom Nat.succ Q) := rfl
      rw [hsh1] at hcomp
      simpa [negD, boxCount, hfn, hU] using hcomp
  | .arr _ _ :: rest => by
      simpa [negD, boxCount] using negD_rotToBack U Δ rest
  | .piBox _ _ :: rest => by
      simpa [negD, boxCount] using negD_rotToBack U Δ rest
termination_by Γ => Γ.length
decreasing_by all_goals simp

/-! ## Public Semantic API Lemmas -/

/-- Characterization of `shiftMetaLFCtx` via `renMetaLFCtx`. -/
theorem shiftMetaLFCtx_eq (k : Nat) (Ψ : LFCtx) :
    shiftMetaLFCtx k Ψ = renMetaLFCtx (· + k) Ψ := rfl

/-- Characterization of `shiftMetaAtom` via `renMetaAtom`. -/
theorem shiftMetaAtom_eq (k : Nat) (P : Atom) :
    shiftMetaAtom k P = renMetaAtom (· + k) P := rfl

/-- Shifting the empty LF context returns `LFCtx.empty`. -/
@[simp] theorem shiftMetaLFCtx_empty (k : Nat) :
    shiftMetaLFCtx k LFCtx.empty = LFCtx.empty := rfl

/-- Shifting an atomic type `⟨h, args⟩` shifts its arguments. -/
@[simp] theorem shiftMetaAtom_mk (k h : Nat) (args : List Normal) :
    shiftMetaAtom k ⟨h, args⟩ = ⟨h, args.map (renMetaNorm (· + k))⟩ := rfl

/-- `boxCount` of `[]`. -/
@[simp] theorem boxCount_nil : boxCount [] = 0 := rfl

/-- `boxCount` on a boxed head. -/
@[simp] theorem boxCount_cons_box (Φ : LFCtx) (Q : Atom) (rest : CompCtx) :
    boxCount (.box Φ Q :: rest) = boxCount rest + 1 := rfl

/-- `boxCount` on an arrow head. -/
@[simp] theorem boxCount_cons_arr (τ₁ τ₂ : CompType) (rest : CompCtx) :
    boxCount (.arr τ₁ τ₂ :: rest) = boxCount rest := rfl

/-- `boxCount` on a `Π^□` head. -/
@[simp] theorem boxCount_cons_piBox (U : MetaType) (τ : CompType) (rest : CompCtx) :
    boxCount (.piBox U τ :: rest) = boxCount rest := rfl

/-- `negD` on `[]`. -/
@[simp] theorem negD_nil (Δ : MetaCtx) : negD Δ [] = Δ := by rw [negD]

/-- `negD` on a boxed head. -/
@[simp] theorem negD_cons_box (Δ : MetaCtx) (Φ : LFCtx) (Q : Atom) (rest : CompCtx) :
    negD Δ (.box Φ Q :: rest) = negD (.ctxObj Φ Q :: Δ) (renMetaCompCtx Nat.succ rest) := by
  rw [negD]

/-- `negD` on an arrow head. -/
@[simp] theorem negD_cons_arr (Δ : MetaCtx) (τ₁ τ₂ : CompType) (rest : CompCtx) :
    negD Δ (.arr τ₁ τ₂ :: rest) = negD Δ rest := by rw [negD]

/-- `negD` on a `Π^□` head. -/
@[simp] theorem negD_cons_piBox (Δ : MetaCtx) (U : MetaType) (τ : CompType) (rest : CompCtx) :
    negD Δ (.piBox U τ :: rest) = negD Δ rest := by rw [negD]

/-- `posGAcc` on `[]`. -/
@[simp] theorem posGAcc_nil (Γ : CompCtx) : posGAcc Γ [] = Γ := by rw [posGAcc]

/-- `posGAcc` on a boxed head. -/
@[simp] theorem posGAcc_cons_box (Γ : CompCtx) (Φ : LFCtx) (Q : Atom) (rest : CompCtx) :
    posGAcc Γ (.box Φ Q :: rest) =
      posGAcc (renMetaCompCtx Nat.succ Γ) (renMetaCompCtx Nat.succ rest) := by
  rw [posGAcc]

/-- `posGAcc` on an arrow head. -/
@[simp] theorem posGAcc_cons_arr (Γ : CompCtx) (τ₁ τ₂ : CompType) (rest : CompCtx) :
    posGAcc Γ (.arr τ₁ τ₂ :: rest) = posGAcc (.arr τ₁ τ₂ :: Γ) rest := by rw [posGAcc]

/-- `posGAcc` on a `Π^□` head. -/
@[simp] theorem posGAcc_cons_piBox (Γ : CompCtx) (U : MetaType) (τ : CompType) (rest : CompCtx) :
    posGAcc Γ (.piBox U τ :: rest) = posGAcc (.piBox U τ :: Γ) rest := by rw [posGAcc]

/-- `posG` on `[]`. -/
@[simp] theorem posG_nil : posG [] = [] := by simp [posG]

/-- `posG` on a boxed head. -/
@[simp] theorem posG_cons_box (Φ : LFCtx) (Q : Atom) (rest : CompCtx) :
    posG (.box Φ Q :: rest) = posG (renMetaCompCtx Nat.succ rest) := by
  simp [posG]

/-- `rotToFront c k = k + 1` when `k < c`. -/
theorem rotToFront_of_lt {c k : Nat} (h : k < c) : rotToFront c k = k + 1 := by
  simp [rotToFront, h]

/-- `rotToFront c c = 0`. -/
theorem rotToFront_of_eq (c : Nat) : rotToFront c c = 0 := by
  simp [rotToFront]

/-- `rotToFront c k = k` when `c < k`. -/
theorem rotToFront_of_gt {c k : Nat} (h : c < k) : rotToFront c k = k := by
  have h1 : ¬ (k < c) := by omega
  have h2 : ¬ (k = c) := by omega
  simp [rotToFront, h1, h2]

end Papers.arxiv_2311_10439
