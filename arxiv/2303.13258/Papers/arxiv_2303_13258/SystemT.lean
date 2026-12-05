module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastián Urciuoli, "A Formal Proof of the Strong Normalization Theorem for System T in Agda",
arXiv:2303.13258 (EPTCS 376, 2023, pp. 81-99, DOI: 10.4204/EPTCS.376.8),
https://arxiv.org/abs/2303.13258. Original paper copyright (c) 2023 Sebastián Urciuoli, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_13258/README.md. -/

public import Papers.arxiv_2303_13258.Reducibility

/-!
# Gödel's System T and Strong Normalization

This module instantiates the first-order lambda calculus framework with constants `O`, `S`, and
`Rec` and beta/recursor contraction rules `TContr` to formalize Gödel's System T and Girard's proof
of the Strong Normalization Theorem using the simplified `(ν(p), ℓ(N))` lexicographic measure.

## Main declarations

- `Papers.arxiv_2303_13258.SystemT.TConst`: constant symbols `O`, `S`, and `Rec` for System T.
- `Papers.arxiv_2303_13258.SystemT.TContr`, `Papers.arxiv_2303_13258.SystemT.TStep`:
  contraction and single-step reduction relations extending beta-contraction with `recO` and `recS`.
- `Papers.arxiv_2303_13258.SystemT.THasType`: inductive typing judgment `Γ ⊢ M : α` for
  System T.
- `Papers.arxiv_2303_13258.SystemT.condContr_TContr`,
  `Papers.arxiv_2303_13258.SystemT.preservesFresh_TContr`,
  `Papers.arxiv_2303_13258.SystemT.compatSubst_TContr`,
  `Papers.arxiv_2303_13258.SystemT.commAlpha_TContr`,
  `Papers.arxiv_2303_13258.SystemT.compatSubst_TStep`,
  `Papers.arxiv_2303_13258.SystemT.commAlpha_TStep`: regularity, freshness preservation,
  substitution compatibility, and alpha-commutativity for System T.
- `Papers.arxiv_2303_13258.SystemT.neutral_O`, `Papers.arxiv_2303_13258.SystemT.neutral_S`,
  `Papers.arxiv_2303_13258.SystemT.neutral_lam_app`,
  `Papers.arxiv_2303_13258.SystemT.neutral_rec_app`: neutrality of `O`, `S`, beta redexes,
  and fully applied recursors `Rec G H N`.
- `Papers.arxiv_2303_13258.SystemT.redAux`, `Papers.arxiv_2303_13258.SystemT.reductio`,
  `Papers.arxiv_2303_13258.SystemT.mem_reductio`: sound and complete enumeration of all one-step
  reducts of a System T term.
- `Papers.arxiv_2303_13258.SystemT.nu`, `Papers.arxiv_2303_13258.SystemT.nu_suc_eq`,
  `Papers.arxiv_2303_13258.SystemT.nu_step_lt_of_eq`,
  `Papers.arxiv_2303_13258.SystemT.nu_step_lt`, `Papers.arxiv_2303_13258.SystemT.succCount`:
  reduction-tree height `ν` on `StrongNorm TStep M`, invariance under prefixing `S`, strict
  decrease under reduction steps, and syntactic `S`-symbol count `ℓ`.
- `Papers.arxiv_2303_13258.SystemT.acc_lex_nu_succCount`,
  `Papers.arxiv_2303_13258.SystemT.rec_red_lemma`,
  `Papers.arxiv_2303_13258.SystemT.red_rec_app`,
  `Papers.arxiv_2303_13258.SystemT.red_lam_app`, `Papers.arxiv_2303_13258.SystemT.red_O`,
  `Papers.arxiv_2303_13258.SystemT.red_S`,
  `Papers.arxiv_2303_13258.SystemT.red_subst_of_hasType`,
  `Papers.arxiv_2303_13258.SystemT.strongNorm_of_hasType`: simplified lexicographic recursion
  lemma, fundamental reducibility lemma, and Strong Normalization Theorem for System T.
- `Papers.arxiv_2303_13258.SystemT.doubleTerm`,
  `Papers.arxiv_2303_13258.SystemT.hasType_double`,
  `Papers.arxiv_2303_13258.SystemT.strongNorm_double`,
  `Papers.arxiv_2303_13258.SystemT.hasType_double_two`,
  `Papers.arxiv_2303_13258.SystemT.strongNorm_double_two`,
  `Papers.arxiv_2303_13258.SystemT.not_tHasType_omega`: non-vacuity benchmark examples for
  primitive recursive functions and untypability of `Ω` in System T.

## Source correspondence

- `main.tex` (`arXiv:2303.13258`, EPTCS 376, 2023):
  -  (lines 880–925): `TConst`, `TContr`, `TStep`, `THasType`,
    `condContr_TContr`, `red_subst_of_hasType`, `strongNorm_of_hasType`.
  -  (lines 926–1056): `redAux`, `reductio`, `mem_reductio`, `nu`, `nu_suc_eq`,
    `nu_step_lt_of_eq`, `nu_step_lt`, `succCount`, `rec_red_lemma`, `red_rec_app`.
  - : `mem_reductio`.
  - : `nu_suc_eq`.
  - : `nu_step_lt_of_eq`, `nu_step_lt`.
  - : `succCount`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2303_13258.SystemT

@[expose] public section

/-! ### Constants, Contraction, Reduction, and Typing in System T -/

/-- Primitive constants of Gödel's System T: zero `O`, successor `S`, and recursor `Rec`. -/
inductive TConst : Type where
  /-- Natural number zero constant. -/
  | O : TConst
  /-- Successor constant. -/
  | S : TConst
  /-- Primitive recursion combinator. -/
  | Rec : TConst
  deriving Repr, DecidableEq

/-- Default constant inhabitant of `TConst`. -/
instance instInhabitedTConst : Inhabited TConst := ⟨.O⟩

/-- `TConst` is nontrivial since `O` and `S` are distinct. -/
instance instNontrivialTConst : Nontrivial TConst := ⟨⟨.O, .S, by decide⟩⟩

/-- Top-level contraction relation `▹T` for System T, extending `BetaContraction` with the
recursor base and step rules `recO` and `recS`. -/
inductive TContr : Term TConst → Term TConst → Prop where
  /-- Beta-contraction rule. -/
  | beta {M N : Term TConst} : BetaContraction M N → TContr M N
  /-- Zero recursor contraction `Rec G H O ▹T G`. -/
  | recO {G H : Term TConst} :
      TContr (.app (.app (.app (.k .Rec) G) H) (.k .O)) G
  /-- Successor recursor contraction `Rec G H (S N) ▹T H N (Rec G H N)`. -/
  | recS {G H N : Term TConst} :
      TContr (.app (.app (.app (.k .Rec) G) H) (.app (.k .S) N))
        (.app (.app H N) (.app (.app (.app (.k .Rec) G) H) N))

/-- One-step reduction relation in System T, defined as the syntactic closure `RedStep TContr`. -/
def TStep : Term TConst → Term TConst → Prop :=
  RedStep TContr

/-- Definitional expansion of `TStep`. -/
theorem tStep_def : TStep = RedStep TContr := rfl

/-- Inductive typing judgment `Γ ⊢ M : α` for System T over `Term TConst` and `SimpleType`. -/
inductive THasType : Cxt → Term TConst → SimpleType → Prop where
  /-- Zero constant typing rule `Γ ⊢ O : base`. -/
  | zro {Γ : Cxt} : THasType Γ (.k .O) .base
  /-- Successor constant typing rule `Γ ⊢ S : base ⇒ base`. -/
  | suc {Γ : Cxt} : THasType Γ (.k .S) (.arrow .base .base)
  /-- Recursor typing rule `Γ ⊢ Rec : α ⇒ (base ⇒ α ⇒ α) ⇒ base ⇒ α`. -/
  | recConst {Γ : Cxt} {α : SimpleType} :
      THasType Γ (.k .Rec) (.arrow α (.arrow (.arrow .base (.arrow α α)) (.arrow .base α)))
  /-- Variable lookup rule using leftmost context membership witness `k : MemCxt x Γ`. -/
  | var {Γ : Cxt} {x : ℕ} (k : MemCxt x Γ) : THasType Γ (.v x) (Γ.lookup k)
  /-- Lambda abstraction rule extending `Γ` with `(x, α)`. -/
  | abs {Γ : Cxt} {x : ℕ} {M : Term TConst} {α β : SimpleType} :
      THasType ((x, α) :: Γ) M β → THasType Γ (.lam x M) (.arrow α β)
  /-- Function application rule. -/
  | app {Γ : Cxt} {M N : Term TConst} {α β : SimpleType} :
      THasType Γ M (.arrow α β) → THasType Γ N α → THasType Γ (.app M N) β

/-! ### Framework Properties and Neutrality in System T -/

/-- `TContr` satisfies `CondContr`: no variable-headed application spine is a System T redex. -/
theorem condContr_TContr : CondContr TContr := by
  intro x N hV Q hcontr
  have hhead := hV.appHead_eq
  simp only [Term.appHead_v] at hhead
  cases hcontr with
  | beta hc =>
    rw [betaContraction_iff] at hc
    rcases hc with ⟨y, A, B, rfl, _⟩
    simp at hhead
  | recO => simp at hhead
  | recS => simp at hhead

/-- `TContr` preserves freshness. -/
theorem preservesFresh_TContr : PreservesFresh TContr := by
  intro z M N hcontr hz
  cases hcontr with
  | beta hc => exact preservesFresh_betaContraction hc hz
  | recO =>
    simp only [fresh_app_iff] at hz
    exact hz.1.1.2
  | recS =>
    simp only [fresh_app_iff, fresh_k_iff, true_and] at hz
    rcases hz with ⟨⟨hzG, hzH⟩, hzN⟩
    exact Fresh.app (Fresh.app hzH hzN)
      (Fresh.app (Fresh.app (Fresh.app (Fresh.k z TConst.Rec) hzG) hzH) hzN)

/-- `TContr` is alpha-compatible with substitution. -/
theorem compatSubst_TContr : CompatSubst TContr := by
  intro M N σ hcontr
  cases hcontr with
  | beta hc =>
    obtain ⟨P, hP, hPα⟩ := compatSubst_betaContraction hc (σ := σ)
    exact ⟨P, TContr.beta hP, hPα⟩
  | recO =>
    simp only [Term.subst_app, Term.subst_k]
    exact ⟨_, TContr.recO, Alpha.refl _⟩
  | recS =>
    simp only [Term.subst_app, Term.subst_k]
    exact ⟨_, TContr.recS, Alpha.refl _⟩

/-- `TContr` commutes with alpha-conversion. -/
theorem commAlpha_TContr : CommAlpha TContr := by
  intro M N P hα hcontr
  cases hcontr with
  | beta hc =>
    obtain ⟨Q, hQ, hQα⟩ := commAlpha_betaContraction hα hc
    exact ⟨Q, TContr.beta hQ, hQα⟩
  | recO =>
    rcases alpha_app_right_iff.mp hα with ⟨M₁, M₂, rfl, hα₁, hα₂⟩
    rcases alpha_app_right_iff.mp hα₁ with ⟨M₁₁, H', rfl, hα₁₁, hαH⟩
    rcases alpha_app_right_iff.mp hα₁₁ with ⟨R', G', rfl, hαR, hαG⟩
    rw [alpha_k_right_iff] at hαR hα₂
    subst hαR hα₂
    exact ⟨G', TContr.recO, hαG⟩
  | recS =>
    rcases alpha_app_right_iff.mp hα with ⟨M₁, M₂, rfl, hα₁, hα₂⟩
    rcases alpha_app_right_iff.mp hα₁ with ⟨M₁₁, H', rfl, hα₁₁, hαH⟩
    rcases alpha_app_right_iff.mp hα₁₁ with ⟨R', G', rfl, hαR, hαG⟩
    rcases alpha_app_right_iff.mp hα₂ with ⟨S', N', rfl, hαS, hαN⟩
    rw [alpha_k_right_iff] at hαR hαS
    subst hαR hαS
    refine ⟨_, TContr.recS, ?_⟩
    exact Alpha.app (Alpha.app hαH hαN)
      (Alpha.app (Alpha.app (Alpha.app (Alpha.k TConst.Rec) hαG) hαH) hαN)

/-- One-step reduction `TStep` in System T is alpha-compatible with substitution. -/
theorem compatSubst_TStep : CompatSubst TStep :=
  compatSubst_redStep preservesFresh_TContr compatSubst_TContr

/-- One-step reduction `TStep` in System T commutes with alpha-conversion. -/
theorem commAlpha_TStep : CommAlpha TStep :=
  commAlpha_redStep preservesFresh_TContr compatSubst_TContr commAlpha_TContr

/-- The zero constant `O` is neutral under `TContr`. -/
theorem neutral_O : Neutral TContr (.k .O) := by
  intro V hV P Q hcontr
  have hhead := hV.appHead_eq
  simp only [Term.appHead_k] at hhead
  cases hcontr with
  | beta hc =>
    cases hc
    simp at hhead
  | recO => simp at hhead
  | recS => simp at hhead

/-- The successor constant `S` is neutral under `TContr`. -/
theorem neutral_S : Neutral TContr (.k .S) := by
  intro V hV P Q hcontr
  have hhead := hV.appHead_eq
  simp only [Term.appHead_k] at hhead
  cases hcontr with
  | beta hc =>
    cases hc
    simp at hhead
  | recO => simp at hhead
  | recS => simp at hhead

/-- Every beta-redex `(λ x. M) N` is neutral under `TContr`. -/
theorem neutral_lam_app {x : ℕ} {M N : Term TConst} :
    Neutral TContr (.app (.lam x M) N) := by
  intro V hV P Q hcontr
  have hhead := hV.appHead_eq
  have harity := hV.appArity_le
  simp only [Term.appHead_app, Term.appHead_lam, Term.appArity_app, Term.appArity_lam]
    at hhead harity
  cases hcontr with
  | beta hc =>
    cases hc
    simp at harity
  | recO => simp at hhead
  | recS => simp at hhead

/-- Every fully applied recursor `Rec G H N` is neutral under `TContr`. -/
theorem neutral_rec_app {G H N : Term TConst} :
    Neutral TContr (.app (.app (.app (.k .Rec) G) H) N) := by
  intro V hV P Q hcontr
  have harity := hV.appArity_le
  simp only [Term.appArity_app, Term.appArity_k] at harity
  cases hcontr with
  | beta hc =>
    cases hc
    simp at harity
  | recO =>
    simp at harity
  | recS =>
    simp at harity

/-! ### Complete Reduct Enumeration, Reduction Height, and Successor Count -/

/-- Auxiliary function enumerating top-level System T redex contracta of a term together with
soundness proofs in `TStep`. -/
def redAux : (M : Term TConst) → List { N : Term TConst // TStep M N }
  | .app (.lam x M) N =>
      [⟨M.subst1 N x, RedStep.redex (TContr.beta BetaContraction.beta)⟩]
  | .app (.app (.app (.k .Rec) G) _) (.k .O) =>
      [⟨G, RedStep.redex TContr.recO⟩]
  | .app (.app (.app (.k .Rec) G) H) (.app (.k .S) N) =>
      [⟨.app (.app H N) (.app (.app (.app (.k .Rec) G) H) N), RedStep.redex TContr.recS⟩]
  | _ => []

/-- Soundly enumerates all one-step `TStep`-reducts of a System T term `M`. -/
def reductio : (M : Term TConst) → List { N : Term TConst // TStep M N }
  | .k _ => []
  | .v _ => []
  | .lam x M => (reductio M).map fun p ↦ ⟨.lam x p.1, RedStep.abs p.2⟩
  | .app M N =>
      redAux (.app M N) ++
        ((reductio M).map fun p ↦ ⟨.app p.1 N, RedStep.appL p.2⟩) ++
        ((reductio N).map fun p ↦ ⟨.app M p.1, RedStep.appR p.2⟩)

@[simp, grind =]
theorem reductio_k (c : TConst) : reductio (.k c) = [] := rfl

@[simp, grind =]
theorem reductio_v (x : ℕ) : reductio (.v x) = [] := rfl

@[simp, grind =]
theorem reductio_lam (x : ℕ) (M : Term TConst) :
    reductio (.lam x M) = (reductio M).map fun p ↦ ⟨.lam x p.1, RedStep.abs p.2⟩ := rfl

@[simp, grind =]
theorem reductio_app (M N : Term TConst) :
    reductio (.app M N) =
      redAux (.app M N) ++
        ((reductio M).map fun p ↦ ⟨.app p.1 N, RedStep.appL p.2⟩) ++
        ((reductio N).map fun p ↦ ⟨.app M p.1, RedStep.appR p.2⟩) := rfl

/-- Completeness of `reductio`: every one-step reduction `r : TStep M N` appears in
`reductio M`. -/
theorem mem_reductio {M N : Term TConst} (r : TStep M N) : ⟨N, r⟩ ∈ reductio M := by
  induction r with
  | @abs x M' N' r' ih =>
    simp only [reductio, List.mem_map]
    exact ⟨⟨N', r'⟩, ih, rfl⟩
  | @appL M' N' P r' ih =>
    simp only [reductio, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨⟨N', r'⟩, ih, rfl⟩)
  | @appR M' N' P r' ih =>
    simp only [reductio, List.mem_append, List.mem_map]
    exact Or.inr ⟨⟨N', r'⟩, ih, rfl⟩
  | redex hc =>
    cases hc with
    | beta hc' =>
      cases hc'
      simp [reductio, redAux]
    | recO =>
      simp [reductio, redAux]
    | recS =>
      simp [reductio, redAux]

/-- Maximum element of a list of natural numbers (defaulting to `0` on `[]`). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

@[simp, grind =]
theorem listMax_nil : listMax [] = 0 := rfl

@[simp, grind =]
theorem listMax_cons (x : ℕ) (xs : List ℕ) : listMax (x :: xs) = max x (listMax xs) := rfl

private theorem le_listMax_of_mem {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hy
    · exact Nat.le_max_left x (listMax ys)
    · exact Nat.le_trans (ih hy) (Nat.le_max_right y (listMax ys))

end

public section

private noncomputable def nuAcc {M : Term TConst} (p : Acc (fun y x ↦ TStep x y) M) : ℕ :=
  Acc.rec (motive := fun _ _ ↦ ℕ)
    (fun M _ ih ↦ 1 + listMax ((reductio M).map fun q ↦ ih q.1 q.2)) p

/-- Height `ν(p)` of the accessibility tree `p : StrongNorm TStep M`, equal to the length of the
longest reduction sequence starting at `M` (plus `1` at leaves). -/
noncomputable def nu {M : Term TConst} (p : StrongNorm TStep M) : ℕ :=
  nuAcc (Relation.isNormalizingAt_iff.mp p)

end

@[expose] public section

private theorem nuAcc_intro {M : Term TConst}
    (i : ∀ y : Term TConst, TStep M y → Acc (fun y x ↦ TStep x y) y) :
    nuAcc (Acc.intro M i) = 1 + listMax ((reductio M).map fun q ↦ nuAcc (i q.1 q.2)) :=
  rfl

/-- Recursive equation for the reduction height `nu` on `Acc.intro`. -/
theorem nu_intro {M : Term TConst}
    (i : ∀ y : Term TConst, TStep M y → Acc (fun y x ↦ TStep x y) y) :
    nu (Relation.isNormalizingAt_iff.mpr (Acc.intro M i)) =
      1 + listMax
        ((reductio M).map fun q ↦ nu (Relation.isNormalizingAt_iff.mpr (i q.1 q.2))) := by
  have h1 : nu (Relation.isNormalizingAt_iff.mpr (Acc.intro M i)) = nuAcc (Acc.intro M i) :=
    congrArg nuAcc (Subsingleton.elim _ _)
  have h2 : (fun q : { N : Term TConst // TStep M N } ↦
      nu (Relation.isNormalizingAt_iff.mpr (i q.1 q.2))) =
      fun q ↦ nuAcc (i q.1 q.2) := by
    funext q
    exact congrArg nuAcc (Subsingleton.elim _ _)
  rw [h1, h2, nuAcc_intro i]

private theorem nuAcc_suc_eq {M : Term TConst} (p : Acc (fun y x ↦ TStep x y) M)
    (q : Acc (fun y x ↦ TStep x y) (.app (.k .S) M)) : nuAcc p = nuAcc q := by
  induction p with
  | intro M ip ih =>
    cases q with
    | intro _ iq =>
      have h1 : nuAcc (Acc.intro M ip) =
          1 + listMax ((reductio M).map fun r ↦ nuAcc (ip r.1 r.2)) := rfl
      have h2 : nuAcc (Acc.intro (.app (.k .S) M) iq) =
          1 + listMax ((reductio (.app (.k .S) M)).map fun r ↦ nuAcc (iq r.1 r.2)) := rfl
      rw [h1, h2]
      have hreductio : reductio (.app (.k .S) M) =
          (reductio M).map fun r ↦ ⟨.app (.k .S) r.1, RedStep.appR r.2⟩ := by
        simp [reductio, redAux]
      rw [hreductio, List.map_map]
      congr 2
      refine List.map_congr_left fun r _ ↦ ?_
      exact ih r.1 r.2 (iq (.app (.k .S) r.1) (RedStep.appR r.2))

/-- Prefixing a term `M` with the successor constant `S` preserves the reduction height `ν`. -/
theorem nu_suc_eq {M : Term TConst} (p : StrongNorm TStep M)
    (q : StrongNorm TStep (.app (.k .S) M)) : nu p = nu q :=
  nuAcc_suc_eq (Relation.isNormalizingAt_iff.mp p) (Relation.isNormalizingAt_iff.mp q)

/-- Consumption of a reduction step `r : TStep M N` strictly decreases the height `ν` along
`Relation.isNormalizingAt_iff.mp p = Acc.intro M i`. -/
theorem nu_step_lt_of_eq {M N : Term TConst}
    {i : ∀ y : Term TConst, TStep M y → Acc (fun y x ↦ TStep x y) y}
    (p : StrongNorm TStep M) (hp : Relation.isNormalizingAt_iff.mp p = Acc.intro M i)
    (r : TStep M N) :
    nu (Relation.isNormalizingAt_iff.mpr (i N r)) < nu p := by
  have hp' : p = Relation.isNormalizingAt_iff.mpr (Acc.intro M i) := by
    rw [← hp]
  rw [hp', nu_intro i, Nat.add_comm 1]
  have hmem : nu (Relation.isNormalizingAt_iff.mpr (i N r)) ∈
      (reductio M).map fun q ↦ nu (Relation.isNormalizingAt_iff.mpr (i q.1 q.2)) :=
    List.mem_map_of_mem (mem_reductio r)
  exact Nat.lt_succ_of_le (le_listMax_of_mem hmem)

/-- Any reduction step `r : TStep M N` strictly decreases the reduction height `ν`. -/
theorem nu_step_lt {M N : Term TConst} (p : StrongNorm TStep M) (r : TStep M N)
    (q : StrongNorm TStep N) : nu q < nu p := by
  obtain ⟨i, hi⟩ : ∃ i, Relation.isNormalizingAt_iff.mp p = Acc.intro M i := by
    cases Relation.isNormalizingAt_iff.mp p with
    | intro _ i => exact ⟨i, rfl⟩
  have hEq : q = Relation.isNormalizingAt_iff.mpr (i N r) := Subsingleton.elim _ _
  rw [hEq]
  exact nu_step_lt_of_eq (i := i) p hi r

/-- Syntactic count `ℓ(M)` of occurrences of the successor symbol `S` inside `M`. -/
def succCount : Term TConst → ℕ
  | .k .S => 1
  | .k _ => 0
  | .v _ => 0
  | .lam _ M => succCount M
  | .app M N => succCount M + succCount N

@[simp, grind =]
theorem succCount_O : succCount (.k .O) = 0 := rfl

@[simp, grind =]
theorem succCount_S : succCount (.k .S) = 1 := rfl

@[simp, grind =]
theorem succCount_Rec : succCount (.k .Rec) = 0 := rfl

@[simp, grind =]
theorem succCount_v (x : ℕ) : succCount (.v x) = 0 := rfl

@[simp, grind =]
theorem succCount_lam (x : ℕ) (M : Term TConst) : succCount (.lam x M) = succCount M := rfl

@[simp, grind =]
theorem succCount_app (M N : Term TConst) :
    succCount (.app M N) = succCount M + succCount N := rfl

/-! ### Recursion Lemma, Abstraction Lemma, and Strong Normalization for System T -/

private theorem wf_prod_lex_nat :
    WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) := by
  refine WellFounded.intro fun ⟨a, b⟩ ↦ ?_
  induction a using Nat.lt_wfRel.wf.induction generalizing b with
  | h a iha =>
    induction b using Nat.lt_wfRel.wf.induction with
    | h b ihb =>
      refine Acc.intro (a, b) fun ⟨a', b'⟩ hlt ↦ ?_
      cases hlt with
      | left _ _ ha => exact iha a' ha b'
      | right _ hb => exact ihb b' hb

/-- Accessibility of `(ν(p), ℓ(N))` under the lexicographic order on `ℕ × ℕ` for any strongly
normalizing System T term `N`. -/
theorem acc_lex_nu_succCount {N : Term TConst} (p : StrongNorm TStep N) :
    Acc (Prod.Lex (· < ·) (· < ·)) (nu p, succCount N) :=
  wf_prod_lex_nat.apply (nu p, succCount N)

private theorem rec_red_aux {α : SimpleType} :
    ∀ {G : Term TConst}, StrongNorm TStep G →
    ∀ {H : Term TConst}, StrongNorm TStep H →
    ∀ (pair : ℕ × ℕ), Acc (Prod.Lex (· < ·) (· < ·)) pair →
    ∀ {N : Term TConst} (p : StrongNorm TStep N),
      pair = (nu p, succCount N) →
      Red TStep α G →
      Red TStep (.arrow .base (.arrow α α)) H →
      Red TStep α (.app (.app (.app (.k .Rec) G) H) N) := by
  intro G hsnG
  induction Relation.isNormalizingAt_iff.mp hsnG with
  | intro G ihG_arg ihG =>
    intro H hsnH
    induction Relation.isNormalizingAt_iff.mp hsnH with
    | intro H ihH_arg ihH =>
      intro pair hlex
      induction hlex with
      | intro pair ihLex_arg ihLex =>
        intro N p hpair hRedG hRedH
        refine cr3 condContr_TContr neutral_rec_app fun {R} hR ↦ ?_
        rw [redStep_app_iff] at hR
        rcases hR with hcontr | ⟨L, rfl, hL⟩ | ⟨N', rfl, hN'⟩
        · cases hcontr with
          | beta hc =>
            rw [betaContraction_iff] at hc
            rcases hc with ⟨y, A, B, hEq, _⟩
            cases hEq
          | recO =>
            exact hRedG
          | @recS _ _ N' =>
            have p' : StrongNorm TStep N' := p.inversion_app.2
            have hlt : Prod.Lex (· < ·) (· < ·) (nu p', succCount N') pair := by
              rw [hpair, nu_suc_eq p' p]
              exact Prod.Lex.right _ (by simp)
            have hrec : Red TStep α (.app (.app (.app (.k .Rec) G) H) N') :=
              ihLex (nu p', succCount N') hlt p' rfl hRedG hRedH
            exact hRedH p' hrec
        · rw [redStep_app_iff] at hL
          rcases hL with hcontr | ⟨L', rfl, hL'⟩ | ⟨H', rfl, hH'⟩
          · cases hcontr with
            | beta hc =>
              rw [betaContraction_iff] at hc
              rcases hc with ⟨y, A, B, hEq, _⟩
              cases hEq
          · rw [redStep_app_iff] at hL'
            rcases hL' with hcontr | ⟨L'', rfl, hL''⟩ | ⟨G', rfl, hG'⟩
            · cases hcontr with
              | beta hc =>
                rw [betaContraction_iff] at hc
                rcases hc with ⟨y, A, B, hEq, _⟩
                cases hEq
            · rw [redStep_k_iff] at hL''
              cases hL'' with
              | beta hc =>
                rw [betaContraction_iff] at hc
                rcases hc with ⟨y, A, B, hEq, _⟩
                cases hEq
            · exact ihG G' hG' (Relation.isNormalizingAt_iff.mpr (ihG_arg G' hG'))
                (Relation.isNormalizingAt_iff.mpr (Acc.intro H ihH_arg))
                pair (Acc.intro pair ihLex_arg) p hpair
                (cr2 condContr_TContr hRedG hG') hRedH
          · exact ihH H' hH' (Relation.isNormalizingAt_iff.mpr (ihH_arg H' hH'))
              pair (Acc.intro pair ihLex_arg) p hpair hRedG
              (cr2 condContr_TContr (α := .arrow .base (.arrow α α)) hRedH hH')
        · have p' : StrongNorm TStep N' := p.inv hN'
          have hlt : Prod.Lex (· < ·) (· < ·) (nu p', succCount N') pair := by
            rw [hpair]
            exact Prod.Lex.left _ _ (nu_step_lt p hN' p')
          exact ihLex (nu p', succCount N') hlt p' rfl hRedG hRedH

/-- Simplified lexicographic recursion lemma for System T: `Rec G H N` is reducible at `α` when
`G`, `H`, and `N` are strongly normalizing, `(ν(p), ℓ(N))` is accessible under lexicographic order
on `ℕ × ℕ`, `G` is reducible at `α`, and `H` is reducible at `base ⇒ α ⇒ α`. -/
theorem rec_red_lemma {α : SimpleType} {G H N : Term TConst}
    (hsnG : StrongNorm TStep G) (hsnH : StrongNorm TStep H) (p : StrongNorm TStep N)
    (hlex : Acc (Prod.Lex (· < ·) (· < ·)) (nu p, succCount N))
    (hRedG : Red TStep α G)
    (hRedH : Red TStep (.arrow .base (.arrow α α)) H) :
    Red TStep α (.app (.app (.app (.k .Rec) G) H) N) :=
  rec_red_aux hsnG hsnH (nu p, succCount N) hlex p rfl hRedG hRedH

/-- Derived recursor reducibility lemma without redundant accessibility arguments: `Rec G H N` is
reducible at `α` whenever `G`, `H`, and `N` are reducible at their respective types. -/
theorem red_rec_app {α : SimpleType} {G H N : Term TConst}
    (hRedG : Red TStep α G)
    (hRedH : Red TStep (.arrow .base (.arrow α α)) H)
    (hRedN : Red TStep .base N) :
    Red TStep α (.app (.app (.app (.k .Rec) G) H) N) := by
  have hsnG : StrongNorm TStep G := cr1 condContr_TContr hRedG
  have hsnH : StrongNorm TStep H :=
    cr1 condContr_TContr (α := .arrow .base (.arrow α α)) hRedH
  exact rec_red_lemma hsnG hsnH hRedN (acc_lex_nu_succCount hRedN) hRedG hRedH

/-- Abstraction reducibility lemma for System T: `(λ x. M) N` is reducible at `β` whenever `M` and
`N` are strongly normalizing, `N` is reducible at `α`, and `M [P / x]` is reducible at `β` for
every reducible argument `P` of type `α`. -/
theorem red_lam_app {x : ℕ} {M N : Term TConst} {α β : SimpleType}
    (hsnM : StrongNorm TStep M)
    (hsnN : StrongNorm TStep N)
    (hsub : ∀ {P : Term TConst}, Red TStep α P → Red TStep β (M.subst1 P x))
    (hN : Red TStep α N) :
    Red TStep β (.app (.lam x M) N) := by
  induction Relation.isNormalizingAt_iff.mp hsnM generalizing N with
  | intro M ihM_arg ihM =>
    induction Relation.isNormalizingAt_iff.mp hsnN with
    | intro N _ ihN =>
      refine cr3 condContr_TContr neutral_lam_app fun {R} hR ↦ ?_
      rw [redStep_app_iff] at hR
      rcases hR with hcontr | ⟨L, rfl, hL⟩ | ⟨N', rfl, hN'⟩
      · cases hcontr with
        | beta hc =>
          rw [betaContraction_iff] at hc
          rcases hc with ⟨y, M', N', hEq, rfl⟩
          cases hEq
          exact hsub hN
      · rw [redStep_lam_iff] at hL
        rcases hL with hcontr | ⟨M', rfl, hM'⟩
        · cases hcontr with
          | beta hc =>
            rw [betaContraction_iff] at hc
            rcases hc with ⟨_, _, _, hEq, _⟩
            cases hEq
        · refine ihM M' hM' (Relation.isNormalizingAt_iff.mpr (ihM_arg M' hM'))
            (StrongNorm.intro fun Q hQ ↦ StrongNorm.inv ?_ hQ) ?_ hN
          · exact cr1 condContr_TContr hN
          · intro P hP
            obtain ⟨Q, hQstep, hQα⟩ := compatSubst_TStep hM'
              (σ := Subst.update Subst.iota x P)
            rw [← Term.subst1_def] at hQstep hQα
            exact (cr2 condContr_TContr (hsub hP) hQstep).closure_alpha commAlpha_TStep hQα
      · exact ihN N' hN' (StrongNorm.inv (cr1 condContr_TContr hN) hN')
          (cr2 condContr_TContr hN hN')

/-- The zero constant `O` is reducible at `SimpleType.base`. -/
theorem red_O : Red TStep .base (.k .O) := by
  refine cr3 condContr_TContr neutral_O fun {Q} hQ ↦ ?_
  rw [redStep_k_iff] at hQ
  cases hQ with
  | beta hc =>
    rw [betaContraction_iff] at hc
    rcases hc with ⟨_, _, _, hEq, _⟩
    cases hEq

/-- The successor constant `S` is reducible at `SimpleType.arrow .base .base`. -/
theorem red_S : Red TStep (.arrow .base .base) (.k .S) := by
  refine @cr3 _ _ condContr_TContr (.arrow .base .base) (.k .S) neutral_S fun {Q} hQ ↦ ?_
  rw [redStep_k_iff] at hQ
  cases hQ with
  | beta hc =>
    rw [betaContraction_iff] at hc
    rcases hc with ⟨_, _, _, hEq, _⟩
    cases hEq

/-- Fundamental reducibility lemma for System T: for every derivable typing judgment `Γ ⊢ M : α`
and reducible substitution `σ` under `Γ`, `M.subst σ` is reducible at `α`. -/
theorem red_subst_of_hasType {α : SimpleType} {M : Term TConst} {σ : Subst TConst} {Γ : Cxt}
    (ht : THasType Γ M α) (hσ : RedSubst TStep σ Γ) :
    Red TStep α (M.subst σ) := by
  induction ht generalizing σ with
  | zro =>
    rw [Term.subst_k]
    exact red_O
  | suc =>
    rw [Term.subst_k]
    exact red_S
  | recConst =>
    rw [Term.subst_k]
    intro G hRedG H hRedH N hRedN
    exact red_rec_app hRedG hRedH hRedN
  | var k =>
    exact hσ _ k
  | @abs Γ x M' α β _ ih =>
    intro N hN
    simp only [Term.subst_lam]
    let y := chooseFresh σ (.lam x M')
    have hsnBody : StrongNorm TStep (M'.subst (Subst.update σ x (.v y))) := by
      apply cr1 condContr_TContr
      apply ih
      refine redSubst_update hσ x ?_
      refine cr3 condContr_TContr (fun hV _ _ hc ↦ condContr_TContr (AppVec.cons hV) hc) ?_
      intro Q hQ
      exact False.elim (condContr_TContr AppVec.nil (redStep_v_iff.mp hQ))
    have hsnN : StrongNorm TStep N := cr1 condContr_TContr hN
    refine red_lam_app hsnBody hsnN ?_ hN
    intro P hP
    have hRedBody : Red TStep β (M'.subst (Subst.update σ x P)) :=
      ih (redSubst_update hσ x hP)
    have hα : Alpha (M'.subst (Subst.update σ x P))
        ((M'.subst (Subst.update σ x (.v y))).subst1 P y) :=
      (alpha_subst_subst1_of_freshRestr (freshRestr_chooseFresh σ (.lam x M'))).symm
    exact hRedBody.closure_alpha commAlpha_TStep hα
  | app _ _ ihM ihN =>
    exact ihM hσ (ihN hσ)

/-- Strong Normalization Theorem for System T: every well-typed System T term is strongly
normalizing under `TStep`. -/
theorem strongNorm_of_hasType {Γ : Cxt} {M : Term TConst} {α : SimpleType}
    (ht : THasType Γ M α) : StrongNorm TStep M := by
  have hRed : Red TStep α (M.subst Subst.iota) :=
    red_subst_of_hasType ht (redSubst_iota condContr_TContr)
  have hsn : StrongNorm TStep (M.subst Subst.iota) := cr1 condContr_TContr hRed
  exact hsn.closure_alpha commAlpha_TStep (Alpha.subst_iota M).symm

/-! ### Non-Vacuity Benchmark Examples in System T -/

/-- Closed System T term computing the doubling function `λ x. Rec O (λ _ r. S (S r)) x`. -/
def doubleTerm : Term TConst :=
  .lam 0
    (.app (.app (.app (.k .Rec) (.k .O))
      (.lam 1 (.lam 2 (.app (.k .S) (.app (.k .S) (.v 2))))))
      (.v 0))

/-- Positive benchmark: `doubleTerm` has type `base ⇒ base` in the empty context. -/
theorem hasType_double : THasType [] doubleTerm (.arrow .base .base) := by
  refine THasType.abs ?_
  refine THasType.app (THasType.app (THasType.app THasType.recConst THasType.zro) ?_)
    (THasType.var MemCxt.here)
  refine THasType.abs (THasType.abs ?_)
  exact THasType.app THasType.suc
    (THasType.app THasType.suc (THasType.var MemCxt.here))

/-- Positive benchmark: `doubleTerm` is strongly normalizing in System T. -/
theorem strongNorm_double : StrongNorm TStep doubleTerm :=
  strongNorm_of_hasType hasType_double

/-- Positive benchmark: applying `doubleTerm` to `S (S O)` has type `base` in the empty context.
-/
theorem hasType_double_two :
    THasType [] (.app doubleTerm (.app (.k .S) (.app (.k .S) (.k .O)))) .base :=
  THasType.app hasType_double (THasType.app THasType.suc (THasType.app THasType.suc THasType.zro))

/-- Positive benchmark: `doubleTerm (S (S O))` is strongly normalizing in System T. -/
theorem strongNorm_double_two :
    StrongNorm TStep (.app doubleTerm (.app (.k .S) (.app (.k .S) (.k .O)))) :=
  strongNorm_of_hasType hasType_double_two

/-- Negative benchmark: the self-application term `(λ v₀. v₀ v₀) (λ v₀. v₀ v₀)` is untypable in
every System T context and at every simple type. -/
theorem not_tHasType_omega (Γ : Cxt) (α : SimpleType) :
    ¬ THasType Γ (.app (.lam 0 (.app (.v 0) (.v 0))) (.lam 0 (.app (.v 0) (.v 0)))) α := by
  let δ : Term TConst := .lam 0 (.app (.v 0) (.v 0))
  let Ω : Term TConst := .app δ δ
  have hstep : TStep Ω Ω := by
    have hsub : (Term.app (.v 0) (.v 0) : Term TConst).subst1 δ 0 = Ω := by
      rw [Term.subst1_def, Term.subst_app, Term.subst_v, Subst.update_self]
    change TStep (.app (.lam 0 (.app (.v 0) (.v 0))) δ) Ω
    rw [← hsub]
    exact RedStep.redex (TContr.beta BetaContraction.beta)
  intro ht
  have hsn : StrongNorm TStep Ω := strongNorm_of_hasType ht
  have hloop : ∀ T : Term TConst, StrongNorm TStep T → T = Ω → False := by
    intro T hT
    induction Relation.isNormalizingAt_iff.mp hT with
    | intro T hacc ih =>
      intro hEq
      subst hEq
      exact ih Ω hstep (Relation.isNormalizingAt_iff.mpr (hacc Ω hstep)) rfl
  exact hloop Ω hsn rfl

end

end Papers.arxiv_2303_13258.SystemT
