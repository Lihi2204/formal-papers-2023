module

public import Papers.arxiv_2310_05777.SyntaxSemantics

/-!
# Validities and Frame Laws for Unknown Truths and Unknowable Truths

This module formalizes the validity results, frame laws, and semantic interactions of Section 3
of Jie Fan, *Unknown Truths and Unknowable Truths*
(`arXiv:2310.05777v1`), comparing the unknown-truth modality $\bullet_i \varphi$ (`Formula.unknown`)
and the unknowable-truth modality $U_i \varphi$ (`Formula.unknowable`):

- **Section 3.1 (Similarities — validities & frame conditions)**:
  - Factivity: $\vDash \bullet_i \varphi \to \varphi$ and $\vDash U_i \varphi \to \varphi$.
  - Distribution over implication (Proposition 4):
    $\vDash \bullet_i(\varphi \to \psi) \to (\bullet_i \varphi \to \bullet_i \psi)$ and
    $\vDash U_i(\varphi \to \psi) \to (U_i \varphi \to U_i \psi)$.
  - Conjunction aggregation (Proposition 5):
    $\vDash (\bullet_i \varphi \land \bullet_i \psi) \to \bullet_i(\varphi \land \psi)$ and
    $\vDash (U_i \varphi \land U_i \psi) \to U_i(\varphi \land \psi)$.
  - Positive introspection and idempotence (Proposition 6):
    $\vDash \bullet_i \varphi \to \bullet_i \bullet_i \varphi$,
    $\vDash \bullet_i \varphi \leftrightarrow \bullet_i \bullet_i \varphi$,
    $\vDash U_i \varphi \to U_i U_i \varphi$, and
    $\vDash U_i \varphi \leftrightarrow U_i U_i \varphi$.
  - Unknowability of unknown and unknowable truths (Proposition 7): $\vDash \neg \textit{K}_i
    \bullet_i \varphi$ and
    $\vDash \neg \textit{K}_i U_i \varphi$.
  - Transitive and Euclidean frame validities (Remark 8): over transitive frames,
    $\neg U_i \textit{K}_i \varphi$ and $\neg \bullet_i \textit{K}_i \varphi$ are valid; over
    Euclidean frames, $\neg U_i \neg \textit{K}_i \varphi$ and
    $\neg \bullet_i \neg \textit{K}_i \varphi$ are valid.
  - Conjunction splitting for $\bullet_i$ (Section 3.1):
    $\vDash \bullet_i(\varphi \land \psi) \to (\bullet_i \varphi \lor \bullet_i \psi)$.
- **Section 3.2 (Interactions — validities & Fitch's paradox)**:
  - Unknowable truths are unknown truths (Proposition 12, first part): $\vDash U_i \varphi \to
    \bullet_i \varphi$.
  - Unknown truths are themselves unknowable truths (Proposition 13): $\vDash \bullet_i \varphi
    \to U_i \bullet_i \varphi$
    and $\vDash \bullet_i \varphi \leftrightarrow U_i \bullet_i \varphi$.
  - Consequence $\vDash U_i \varphi \to U_i \bullet_i \varphi$ (Section 3.2).
  - Unknowable truths are themselves unknown truths (Proposition 15):
    $\vDash U_i \varphi \to \bullet_i U_i \varphi$ and
    $\vDash U_i \varphi \leftrightarrow \bullet_i U_i \varphi$.
  - Semantic Fitch's paradox of knowability (Proposition 16): if $\vDash \neg U_i \varphi$ for all
    $\varphi$, then $\vDash \neg \bullet_i \varphi$ for all $\varphi$.
  - Logical validities are never unknowable truths (Proposition 17): if $\vDash \varphi$, then
    $\vDash \neg U_i \varphi$.

Explicit countermodels, invalidities, and the Proposition 10 analysis and repair are formalized in
`Papers.arxiv_2310_05777.Countermodels`.

## Main declarations

- `Papers.arxiv_2310_05777.Formula.valid_unknown_imp`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp`: factivity of $\bullet_i$ and $U_i$.
- `Papers.arxiv_2310_05777.Formula.valid_unknown_imp_distrib`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp_distrib`: distribution over implication.
- `Papers.arxiv_2310_05777.Formula.valid_unknown_and_imp`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_and_imp`: conjunction aggregation.
- `Papers.arxiv_2310_05777.Formula.valid_unknown_imp_unknown_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknown_iff_unknown_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp_unknowable_unknowable`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_iff_unknowable_unknowable`: positive
  introspection and idempotence.
- `Papers.arxiv_2310_05777.Formula.valid_neg_know_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_neg_know_unknowable`: unknowability of unknown and
  unknowable truths.
- `Papers.arxiv_2310_05777.Frame.validOnFrame_neg_unknowable_know_of_isTransitive`,
  `Papers.arxiv_2310_05777.Frame.validOnFrame_neg_unknown_know_of_isTransitive`,
  `Papers.arxiv_2310_05777.Frame.validOnFrame_neg_unknowable_neg_know_of_isEuclidean`,
  `Papers.arxiv_2310_05777.Frame.validOnFrame_neg_unknown_neg_know_of_isEuclidean`: transitive and
  Euclidean frame laws.
- `Papers.arxiv_2310_05777.Formula.valid_unknown_and_imp_or`: conjunction splitting for
  $\bullet_i$.
- `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknown_imp_unknowable_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknown_iff_unknowable_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp_unknowable_unknown`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_imp_unknown_unknowable`,
  `Papers.arxiv_2310_05777.Formula.valid_unknowable_iff_unknown_unknowable`,
  `Papers.arxiv_2310_05777.Formula.semantic_fitch_paradox`,
  `Papers.arxiv_2310_05777.Formula.Valid.neg_unknowable`: semantic interactions and Fitch's
  paradox.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (`\label{sec.logicalproperties}`, lines 269–534):
  - Table of Similarities (lines 278–300), Propositions 4–7 (lines 320–392), Remark 8
    (lines 400–403), and conjunction splitting for $\bullet_i$ (line 430).
  - Section 3.2 Interactions: Proposition 12 first part (`\label{prop.unknowabletounknown}`,
    lines 456–461), Proposition 13 (`\label{prop.unknowntruthsareunknowable}`, lines 479–487),
    consequence on line 491, Propositions 15–17 (`\label{prop.validityisknowable}`, lines 507–530).

## Formalization Notes

None in the validities proved in this module; see `README.md#formalization-notes` and
`Papers.arxiv_2310_05777.Countermodels` for Proposition 10.
-/

@[expose] public section

namespace Papers.arxiv_2310_05777

universe u v w

namespace Formula

variable {S : Type w} {P : Type u} {I : Type v}

/-! ### Validity Unfolding Helpers -/

/-- Characterization of validity of an implication $\vDash \varphi \to \psi$. -/
theorem valid_imp_iff {φ ψ : Formula P I} :
    (φ.imp ψ).Valid ↔
      ∀ ⦃S : Type (max u v)⦄ (M : Model S P I), M.IsReflexive →
        ∀ s ∈ M.states, M.Satisfies s φ → M.Satisfies s ψ := by
  simp only [valid_iff_forall_models, Model.satisfies_imp]

/-- Eliminates a valid implication $\vDash \varphi \to \psi$ at a state of a reflexive model. -/
theorem Valid.imp_satisfies {S : Type (max u v)} {φ ψ : Formula P I} (h : (φ.imp ψ).Valid)
    (M : Model S P I) (hM : M.IsReflexive) {s : S} (hs : s ∈ M.states)
    (hφ : M.Satisfies s φ) : M.Satisfies s ψ :=
  (Model.satisfies_imp.mp (h.satisfies M hM hs)) hφ

/-- Characterization of validity of a biconditional $\vDash \varphi \leftrightarrow \psi$. -/
theorem valid_iff_iff {φ ψ : Formula P I} :
    (φ.iff ψ).Valid ↔
      ∀ ⦃S : Type (max u v)⦄ (M : Model S P I), M.IsReflexive →
        ∀ s ∈ M.states, (M.Satisfies s φ ↔ M.Satisfies s ψ) := by
  simp only [valid_iff_forall_models, Model.satisfies_iff]

/-- Characterization of validity of a negation $\vDash \neg \varphi$. -/
theorem valid_neg_iff {φ : Formula P I} :
    φ.neg.Valid ↔
      ∀ ⦃S : Type (max u v)⦄ (M : Model S P I), M.IsReflexive →
        ∀ s ∈ M.states, ¬ M.Satisfies s φ := by
  simp only [valid_iff_forall_models, Model.satisfies_neg]

/-- Verum $\top$ is valid over all reflexive frames. -/
theorem valid_top [Inhabited P] : (top : Formula P I).Valid := by
  rw [valid_iff_forall_models]
  intro S M _ s _
  exact Model.satisfies_top M s

/-- If $\mathcal{M}, s \vDash U_i \varphi$, then $\mathcal{M}, s \vDash \neg \textit{K}_i \varphi$,
obtained by instantiating the $\mathbf{EL}$-announcement quantifier in $U_i \varphi$ at the
tautology `φ.verumOf ∈ EL`. -/
theorem not_satisfies_know_of_satisfies_unknowable {M : Model S P I} {s : S} {i : I}
    {φ : Formula P I} (h : M.Satisfies s (.unknowable i φ)) :
    ¬ M.Satisfies s (.know i φ) := by
  have hEL := (Model.satisfies_unknowable.mp h).2 φ.verumOf φ.isEL_verumOf
  rw [Model.satisfies_announce, Model.restrict_verumOf, Model.satisfies_neg] at hEL
  exact hEL (Model.satisfies_verumOf M s φ)

/-! ### Validities for Unknown Truths and Unknowable Truths -/

/-- Factivity of unknown truths: $\vDash \bullet_i \varphi \to \varphi$. -/
theorem valid_unknown_imp (i : I) (φ : Formula P I) :
    ((φ.unknown i).imp φ).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  exact (Model.satisfies_unknown.mp h).1

/-- Factivity of unknowable truths: $\vDash U_i \varphi \to \varphi$. -/
theorem valid_unknowable_imp (i : I) (φ : Formula P I) :
    ((φ.unknowable i).imp φ).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  exact (Model.satisfies_unknowable.mp h).1

/-- Distribution of $\bullet_i$ over implication:
$\vDash \bullet_i(\varphi \to \psi) \to (\bullet_i \varphi \to \bullet_i \psi)$. -/
theorem valid_unknown_imp_distrib (i : I) (φ ψ : Formula P I) :
    (((φ.imp ψ).unknown i).imp ((φ.unknown i).imp (ψ.unknown i))).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h₁
  rw [Model.satisfies_imp]
  intro h₂
  rw [Model.satisfies_unknown] at h₁ h₂ ⊢
  rcases h₁ with ⟨hφψ, t, ht, hst, hnot⟩
  rw [Model.satisfies_imp] at hφψ hnot
  push Not at hnot
  exact ⟨hφψ h₂.1, t, ht, hst, hnot.2⟩

/-- Distribution of $U_i$ over implication:
$\vDash U_i(\varphi \to \psi) \to (U_i \varphi \to U_i \psi)$. -/
theorem valid_unknowable_imp_distrib (i : I) (φ ψ : Formula P I) :
    (((φ.imp ψ).unknowable i).imp ((φ.unknowable i).imp (ψ.unknowable i))).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h₁
  rw [Model.satisfies_imp]
  intro h₂
  rw [Model.satisfies_unknowable] at h₁ h₂ ⊢
  rcases h₁ with ⟨hφψ, hall₁⟩
  refine ⟨(Model.satisfies_imp.mp hφψ) h₂.1, fun χ hχ ↦ ?_⟩
  have hχ₁ := hall₁ χ hχ
  rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know] at hχ₁ ⊢
  intro hsχ hKψ
  exact hχ₁ hsχ fun t ht hst ↦ Model.satisfies_imp.mpr fun _ ↦ hKψ t ht hst

/-- Conjunction aggregation for unknown truths:
$\vDash (\bullet_i \varphi \land \bullet_i \psi) \to \bullet_i(\varphi \land \psi)$. -/
theorem valid_unknown_and_imp (i : I) (φ ψ : Formula P I) :
    (((φ.unknown i).and (ψ.unknown i)).imp ((φ.and ψ).unknown i)).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  rw [Model.satisfies_and, Model.satisfies_unknown, Model.satisfies_unknown] at h
  rcases h with ⟨⟨hφ, t, ht, hst, hnotφ⟩, ⟨hψ, _⟩⟩
  rw [Model.satisfies_unknown, Model.satisfies_and]
  exact ⟨⟨hφ, hψ⟩, t, ht, hst, fun h' ↦ hnotφ (Model.satisfies_and.mp h').1⟩

/-- Conjunction aggregation for unknowable truths:
$\vDash (U_i \varphi \land U_i \psi) \to U_i(\varphi \land \psi)$. -/
theorem valid_unknowable_and_imp (i : I) (φ ψ : Formula P I) :
    (((φ.unknowable i).and (ψ.unknowable i)).imp ((φ.and ψ).unknowable i)).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  rw [Model.satisfies_and, Model.satisfies_unknowable, Model.satisfies_unknowable] at h
  rcases h with ⟨⟨hφ, hallφ⟩, ⟨hψ, _⟩⟩
  rw [Model.satisfies_unknowable, Model.satisfies_and]
  refine ⟨⟨hφ, hψ⟩, fun χ hχ ↦ ?_⟩
  have hχφ := hallφ χ hχ
  rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know] at hχφ ⊢
  intro hsχ hK
  exact hχφ hsχ fun t ht hst ↦ (Model.satisfies_and.mp (hK t ht hst)).1

/-- Positive introspection for unknown truths:
$\vDash \bullet_i \varphi \to \bullet_i \bullet_i \varphi$. -/
theorem valid_unknown_imp_unknown_unknown (i : I) (φ : Formula P I) :
    ((φ.unknown i).imp ((φ.unknown i).unknown i)).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  rcases Model.satisfies_unknown.mp h with ⟨_, t, ht, hst, hnotφ⟩
  rw [Model.satisfies_unknown]
  exact ⟨h, t, ht, hst, fun ht_unk ↦ hnotφ (Model.satisfies_unknown.mp ht_unk).1⟩

/-- Idempotence of unknown truths:
$\vDash \bullet_i \varphi \leftrightarrow \bullet_i \bullet_i \varphi$. -/
theorem valid_unknown_iff_unknown_unknown (i : I) (φ : Formula P I) :
    ((φ.unknown i).iff ((φ.unknown i).unknown i)).Valid := by
  rw [valid_iff_iff]
  intro S M hM s hs
  exact ⟨(valid_unknown_imp_unknown_unknown i φ).imp_satisfies M hM hs,
    (valid_unknown_imp i (φ.unknown i)).imp_satisfies M hM hs⟩

/-- Positive introspection for unknowable truths:
$\vDash U_i \varphi \to U_i U_i \varphi$. -/
theorem valid_unknowable_imp_unknowable_unknowable (i : I) (φ : Formula P I) :
    ((φ.unknowable i).imp ((φ.unknowable i).unknowable i)).Valid := by
  rw [valid_imp_iff]
  intro S M hM s hs hU
  rw [Model.satisfies_unknowable]
  refine ⟨hU, fun ψ _ ↦ ?_⟩
  rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know]
  intro hsψ hKU
  have hs_mem : s ∈ (M.restrict ψ).states := ⟨hs, hsψ⟩
  have hU_s : (M.restrict ψ).Satisfies s (.unknowable i φ) := hKU s hs_mem (hM i s hs)
  have hnotK : ¬ (M.restrict ψ).Satisfies s (.know i φ) :=
    not_satisfies_know_of_satisfies_unknowable hU_s
  have hK : (M.restrict ψ).Satisfies s (.know i φ) := by
    rw [Model.satisfies_know]
    intro t ht hst
    exact (Model.satisfies_unknowable.mp (hKU t ht hst)).1
  exact hnotK hK

/-- Idempotence of unknowable truths:
$\vDash U_i \varphi \leftrightarrow U_i U_i \varphi$. -/
theorem valid_unknowable_iff_unknowable_unknowable (i : I) (φ : Formula P I) :
    ((φ.unknowable i).iff ((φ.unknowable i).unknowable i)).Valid := by
  rw [valid_iff_iff]
  intro S M hM s hs
  exact ⟨(valid_unknowable_imp_unknowable_unknowable i φ).imp_satisfies M hM hs,
    (valid_unknowable_imp i (φ.unknowable i)).imp_satisfies M hM hs⟩

/-- Unknowability of unknown truths: $\vDash \neg \textit{K}_i \bullet_i \varphi$. -/
theorem valid_neg_know_unknown (i : I) (φ : Formula P I) :
    ((know i (φ.unknown i)).neg).Valid := by
  rw [valid_neg_iff]
  intro S M hM s hs hK
  rw [Model.satisfies_know] at hK
  obtain ⟨_, t, ht, hst, hnotφ⟩ := Model.satisfies_unknown.mp (hK s hs (hM i s hs))
  exact hnotφ (Model.satisfies_unknown.mp (hK t ht hst)).1

/-- One cannot know an unknowable truth: $\vDash \neg \textit{K}_i U_i \varphi$. -/
theorem valid_neg_know_unknowable (i : I) (φ : Formula P I) :
    ((know i (φ.unknowable i)).neg).Valid := by
  rw [valid_neg_iff]
  intro S M hM s hs hK
  rw [Model.satisfies_know] at hK
  have hU_s : M.Satisfies s (.unknowable i φ) := hK s hs (hM i s hs)
  have hnotK : ¬ M.Satisfies s (.know i φ) := not_satisfies_know_of_satisfies_unknowable hU_s
  have hKφ : M.Satisfies s (.know i φ) :=
    Model.satisfies_know.mpr fun t ht hst ↦ (Model.satisfies_unknowable.mp (hK t ht hst)).1
  exact hnotK hKφ

/-- Unknown truths split across conjunctions:
$\vDash \bullet_i(\varphi \land \psi) \to (\bullet_i \varphi \lor \bullet_i \psi)$. -/
theorem valid_unknown_and_imp_or (i : I) (φ ψ : Formula P I) :
    (((φ.and ψ).unknown i).imp ((φ.unknown i).or (ψ.unknown i))).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ h
  rcases Model.satisfies_unknown.mp h with ⟨hφψ, t, ht, hst, hnot⟩
  rcases Model.satisfies_and.mp hφψ with ⟨hφ, hψ⟩
  rw [Model.satisfies_and, Classical.not_and_iff_not_or_not] at hnot
  rw [Model.satisfies_or, Model.satisfies_unknown, Model.satisfies_unknown]
  rcases hnot with hnotφ | hnotψ
  · exact Or.inl ⟨hφ, t, ht, hst, hnotφ⟩
  · exact Or.inr ⟨hψ, t, ht, hst, hnotψ⟩

end Formula

/-! ### Frame Validities over Transitive and Euclidean Frames -/

namespace Frame

variable {S : Type w} {P : Type u} {I : Type v}

/-- Over any transitive frame $F$, all knowledge is not an unknowable truth
($F \vDash \neg U_i \textit{K}_i \varphi$). -/
theorem validOnFrame_neg_unknowable_know_of_isTransitive {F : Frame S I}
    (hTrans : F.IsTransitive) (i : I) (φ : Formula P I) :
    F.ValidOnFrame (((Formula.know i φ).unknowable i).neg) := by
  intro V s hs hU
  let M : Model S P I := Model.mk F V
  have hK : M.Satisfies s (.know i φ) := (Model.satisfies_unknowable.mp hU).1
  have hnotKK : ¬ M.Satisfies s (.know i (.know i φ)) :=
    Formula.not_satisfies_know_of_satisfies_unknowable hU
  apply hnotKK
  rw [Model.satisfies_know]
  intro t ht hst
  rw [Model.satisfies_know]
  intro u hu htu
  exact Model.satisfies_know.mp hK u hu (hTrans i s hs t ht u hu hst htu)

/-- Over any transitive frame $F$, all knowledge is not an unknown truth
($F \vDash \neg \bullet_i \textit{K}_i \varphi$). -/
theorem validOnFrame_neg_unknown_know_of_isTransitive {F : Frame S I}
    (hTrans : F.IsTransitive) (i : I) (φ : Formula P I) :
    F.ValidOnFrame (((Formula.know i φ).unknown i).neg) := by
  intro V s hs hunk
  let M : Model S P I := Model.mk F V
  rcases Model.satisfies_unknown.mp hunk with ⟨hK, t, ht, hst, hnotKt⟩
  apply hnotKt
  rw [Model.satisfies_know]
  intro u hu htu
  exact Model.satisfies_know.mp hK u hu (hTrans i s hs t ht u hu hst htu)

/-- Over any Euclidean frame $F$, all non-knowledge is not an unknowable truth
($F \vDash \neg U_i \neg \textit{K}_i \varphi$). -/
theorem validOnFrame_neg_unknowable_neg_know_of_isEuclidean {F : Frame S I}
    (hEucl : F.IsEuclidean) (i : I) (φ : Formula P I) :
    F.ValidOnFrame ((((Formula.know i φ).neg).unknowable i).neg) := by
  intro V s hs hU
  let M : Model S P I := Model.mk F V
  have hnotK : M.Satisfies s ((Formula.know i φ).neg) := (Model.satisfies_unknowable.mp hU).1
  have hnotKnegK : ¬ M.Satisfies s (.know i ((Formula.know i φ).neg)) :=
    Formula.not_satisfies_know_of_satisfies_unknowable hU
  apply hnotKnegK
  rw [Model.satisfies_know]
  intro t ht hst hKt
  apply Model.satisfies_neg.mp hnotK
  rw [Model.satisfies_know]
  intro u hu hsu
  exact Model.satisfies_know.mp hKt u hu (hEucl i s hs t ht u hu hst hsu)

/-- Over any Euclidean frame $F$, all non-knowledge is not an unknown truth
($F \vDash \neg \bullet_i \neg \textit{K}_i \varphi$). -/
theorem validOnFrame_neg_unknown_neg_know_of_isEuclidean {F : Frame S I}
    (hEucl : F.IsEuclidean) (i : I) (φ : Formula P I) :
    F.ValidOnFrame ((((Formula.know i φ).neg).unknown i).neg) := by
  intro V s hs hunk
  let M : Model S P I := Model.mk F V
  rcases Model.satisfies_unknown.mp hunk with ⟨hnotK, t, ht, hst, hnnKt⟩
  rw [Model.satisfies_neg, Classical.not_not] at hnnKt
  apply Model.satisfies_neg.mp hnotK
  rw [Model.satisfies_know]
  intro u hu hsu
  exact Model.satisfies_know.mp hnnKt u hu (hEucl i s hs t ht u hu hst hsu)

end Frame

/-! ### Interactions Between Unknown Truths and Unknowable Truths -/

namespace Formula

variable {S : Type w} {P : Type u} {I : Type v}

/-- Every logical validity is knowable: if $\vDash \varphi$ then $\vDash \neg U_i \varphi$. -/
theorem Valid.neg_unknowable {φ : Formula P I} (hφ : φ.Valid) (i : I) :
    ((φ.unknowable i).neg).Valid := by
  rw [valid_neg_iff]
  intro S M hM s _ hU
  have hnotK : ¬ M.Satisfies s (.know i φ) := not_satisfies_know_of_satisfies_unknowable hU
  apply hnotK
  rw [Model.satisfies_know]
  intro t ht _
  exact hφ.satisfies M hM ht

/-- Every logical validity is known in any reflexive frame: if $\vDash \varphi$ then
$\vDash \neg \bullet_i \varphi$. -/
theorem Valid.neg_unknown {φ : Formula P I} (hφ : φ.Valid) (i : I) :
    ((φ.unknown i).neg).Valid := by
  rw [valid_neg_iff]
  intro S M hM s _ hunk
  rcases Model.satisfies_unknown.mp hunk with ⟨_, t, ht, _, hnotφ⟩
  exact hnotφ (hφ.satisfies M hM ht)

/-- Every unknowable truth is an unknown truth: $\vDash U_i \varphi \to \bullet_i \varphi$. -/
theorem valid_unknowable_imp_unknown (i : I) (φ : Formula P I) :
    ((φ.unknowable i).imp (φ.unknown i)).Valid := by
  rw [valid_imp_iff]
  intro S M _ s _ hU
  rw [unknown_def, Model.satisfies_and, Model.satisfies_neg]
  exact ⟨(Model.satisfies_unknowable.mp hU).1, not_satisfies_know_of_satisfies_unknowable hU⟩

/-- Unknown truths are themselves unknowable truths:
$\vDash \bullet_i \varphi \to U_i \bullet_i \varphi$. -/
theorem valid_unknown_imp_unknowable_unknown (i : I) (φ : Formula P I) :
    ((φ.unknown i).imp ((φ.unknown i).unknowable i)).Valid := by
  rw [valid_imp_iff]
  intro S M hM s hs hunk
  rw [Model.satisfies_unknowable]
  refine ⟨hunk, fun ψ _ ↦ ?_⟩
  rw [Model.satisfies_announce, Model.satisfies_neg]
  intro hsψ hK
  have hs_mem : s ∈ (M.restrict ψ).states := ⟨hs, hsψ⟩
  exact (Model.satisfies_neg.mp
    ((valid_neg_know_unknown i φ).satisfies (M.restrict ψ) (hM.restrict ψ) hs_mem)) hK

/-- Equivalence of unknown truths and unknowable unknown truths:
$\vDash \bullet_i \varphi \leftrightarrow U_i \bullet_i \varphi$. -/
theorem valid_unknown_iff_unknowable_unknown (i : I) (φ : Formula P I) :
    ((φ.unknown i).iff ((φ.unknown i).unknowable i)).Valid := by
  rw [valid_iff_iff]
  intro S M hM s hs
  exact ⟨(valid_unknown_imp_unknowable_unknown i φ).imp_satisfies M hM hs,
    (valid_unknowable_imp i (φ.unknown i)).imp_satisfies M hM hs⟩

/-- Unknowable truths imply unknowable unknown truths:
$\vDash U_i \varphi \to U_i \bullet_i \varphi$. -/
theorem valid_unknowable_imp_unknowable_unknown (i : I) (φ : Formula P I) :
    ((φ.unknowable i).imp ((φ.unknown i).unknowable i)).Valid := by
  rw [valid_imp_iff]
  intro S M hM s hs hU
  exact (valid_unknown_imp_unknowable_unknown i φ).imp_satisfies M hM hs
    ((valid_unknowable_imp_unknown i φ).imp_satisfies M hM hs hU)

/-- Unknowable truths are themselves unknown truths:
$\vDash U_i \varphi \to \bullet_i U_i \varphi$. -/
theorem valid_unknowable_imp_unknown_unknowable (i : I) (φ : Formula P I) :
    ((φ.unknowable i).imp ((φ.unknowable i).unknown i)).Valid := by
  rw [valid_imp_iff]
  intro S M hM s hs hU
  rw [unknown_def, Model.satisfies_and]
  exact ⟨hU, (valid_neg_know_unknowable i φ).satisfies M hM hs⟩

/-- Equivalence of unknowable truths and unknown unknowable truths:
$\vDash U_i \varphi \leftrightarrow \bullet_i U_i \varphi$. -/
theorem valid_unknowable_iff_unknown_unknowable (i : I) (φ : Formula P I) :
    ((φ.unknowable i).iff ((φ.unknowable i).unknown i)).Valid := by
  rw [valid_iff_iff]
  intro S M hM s hs
  exact ⟨(valid_unknowable_imp_unknown_unknowable i φ).imp_satisfies M hM hs,
    (valid_unknown_imp i (φ.unknowable i)).imp_satisfies M hM hs⟩

/-- Semantic Fitch's paradox of knowability: if $\vDash \neg U_i \varphi$ for all
$\varphi \in \mathbf{LUT}$, then $\vDash \neg \bullet_i \varphi$ for all
$\varphi \in \mathbf{LUT}$. -/
theorem semantic_fitch_paradox (i : I)
    (h : ∀ φ : Formula P I, ((φ.unknowable i).neg).Valid) :
    ∀ φ : Formula P I, ((φ.unknown i).neg).Valid := by
  intro φ
  rw [valid_neg_iff]
  intro S M hM s hs hunk
  have hU : M.Satisfies s ((φ.unknown i).unknowable i) :=
    (valid_unknown_imp_unknowable_unknown i φ).imp_satisfies M hM hs hunk
  exact (Model.satisfies_neg.mp ((h (φ.unknown i)).satisfies M hM hs)) hU

end Formula

end Papers.arxiv_2310_05777
