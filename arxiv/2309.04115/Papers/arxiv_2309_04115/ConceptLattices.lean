module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115 (v1),
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04115.WindowKFCompleteness

/-!
# Logical Concepts, Duality Maps, and Closure Properties (Section 3, Part 1)

This module formalizes the first half of Section 3 of Howlader and Liau (*Two-sorted Modal Logic
for Formal and Rough Concepts*, `arXiv:2309.04115` v1, lines 435–519):

- **Definition 10** (`IsLogicalPropertyConcept`, `IsLogicalObjectConcept`,
  `IsLogicalFormalConcept`): logical property-oriented, object-oriented, and formal concepts of a
  context $(G, M, I)$.
- **Proposition 7** (`mapconcept`): dualities and translations relating $Fm_{PC}$, $Fm_{OC}$,
  and $Fm_{FC}$ across $(G, M, I)$ and $(G, M, I^c)$, including the repaired statement of 7(a) on
  $(G, M, I)$ and a non-degenerate counterexample (`not_prop7a_literal`) to the literal
  $\mathbb{K}^c$ wording in `arXiv:2309.04115` v1.
- **Equivalence relations $\equiv_1, \equiv_2, \equiv_3$ & Proposition 8** (`equivorder`):
  characterization of semantic equivalence on $Fm_{PC}$, $Fm_{OC}$, and $Fm_{FC}$ via the second
  coordinate, together with an unconditional non-degeneracy witness
  (`conceptEquiv_nontrivial_witness`).
- **Proposition 9** (`intentextfrom`) & **Corollary 1** (`concept`): closure properties of
  $Fm_{PC_{ext}}, Fm_{PC_{int}}, Fm_{OC_{ext}}, Fm_{OC_{int}}, Fm_{FC_{ext}}, Fm_{FC_{int}}$
  under $\wedge$ (closure-closed families) and $\vee$ (interior-closed families), together with
  counterexamples (`not_prop9a_and_not_corollary1a_literal` and
  `not_prop9a_oc_and_not_corollary1b_literal`) to the literal $\wedge$-closure claims for
  $Fm_{PC_{int}}$ and $Fm_{OC_{ext}}$.

## Main declarations

- `IsLogicalPropertyConcept`, `IsLogicalObjectConcept`, `IsLogicalFormalConcept`: Definition 10.
- `isLogicalPropertyConcept_iff_neg_isLogicalObjectConcept`, `not_prop7a_literal`,
  `isLogicalFormalConcept_iff_toRS_isLogicalPropertyConcept_compl`,
  `isLogicalFormalConcept_iff_neg_toRS_isLogicalObjectConcept_compl`: Proposition 7(a)–(c).
- `pcEquiv`, `ocEquiv`, `fcEquiv`, `pcEquiv_iff_intent`, `ocEquiv_iff_intent`,
  `fcEquiv_iff_intent`, `conceptEquiv_nontrivial_witness`: Proposition 8 and non-degeneracy.
- `fmPCExt_and_mem`, `fmPCInt_or_mem`, `fmOCExt_or_mem`, `fmOCInt_and_mem`,
  `fmFCExt_and_mem`, `fmFCInt_and_mem`: Proposition 9(a) (repaired).
- `fmPC_and_ext_and_or_int_mem`, `fmOC_or_ext_and_and_int_mem`,
  `fmFC_and_ext_and_and_int_mem`: Corollary 1(a)–(c) (repaired).
- `not_prop9a_and_not_corollary1a_literal`, `not_prop9a_oc_and_not_corollary1b_literal`:
  counterexamples to literal Proposition 9(a), Corollary 1(a)–(b), and the literal
  $\vee_1$/$\vee_2$ definitions in Theorem 7.

## Source correspondence

- `main.tex` (Section 3, lines 435–519).

## Formalization notes

All results in this module are proved under standard Lean axioms.

- Proposition 7(a) (`main.tex` line 450, `arXiv:2309.04115` v1) states
  $(\neg\phi, \neg\psi) \in Fm_{OC}(\mathbb{K}^c)$ instead of $Fm_{OC}(\mathbb{K})$
  (contradicting its own proof on lines 457–469 and line 475); witnessed on a proper nonempty
  context by `not_prop7a_literal`.
- Proposition 9(a) and Corollary 1(a)–(b) (`main.tex` lines 498, 515–516, `arXiv:2309.04115` v1)
  write conjunction $\wedge$ instead of disjunction $\vee$ for the interior-closed families
  $Fm_{PC_{int}}$ and $Fm_{OC_{ext}}$; witnessed by `not_prop9a_and_not_corollary1a_literal` and
  `not_prop9a_oc_and_not_corollary1b_literal`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u w

section DefinitionsAndBridges

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Definition 10(a): $(\phi, \psi) \in Fm(\mathbf{RS})_{s_1} \times Fm(\mathbf{RS})_{s_2}$ is a
(logical) property-oriented concept of $(G, M, I)$ if $(\phi, \psi) \in Fm_{PC}$. -/
def IsLogicalPropertyConcept (I : SetRel G M)
    (φ : RSFormula P .s₁) (ψ : RSFormula P .s₂) : Prop :=
  (φ, ψ) ∈ fmPC I

/-- Definitional expansion of `IsLogicalPropertyConcept`. -/
lemma IsLogicalPropertyConcept_def (I : SetRel G M)
    (φ : RSFormula P .s₁) (ψ : RSFormula P .s₂) :
    IsLogicalPropertyConcept I φ ψ ↔ (φ, ψ) ∈ fmPC I := Iff.rfl

/-- Definition 10(b): $(\phi, \psi) \in Fm(\mathbf{RS})_{s_1} \times Fm(\mathbf{RS})_{s_2}$ is a
(logical) object-oriented concept of $(G, M, I)$ if $(\phi, \psi) \in Fm_{OC}$. -/
def IsLogicalObjectConcept (I : SetRel G M)
    (φ : RSFormula P .s₁) (ψ : RSFormula P .s₂) : Prop :=
  (φ, ψ) ∈ fmOC I

/-- Definitional expansion of `IsLogicalObjectConcept`. -/
lemma IsLogicalObjectConcept_def (I : SetRel G M)
    (φ : RSFormula P .s₁) (ψ : RSFormula P .s₂) :
    IsLogicalObjectConcept I φ ψ ↔ (φ, ψ) ∈ fmOC I := Iff.rfl

/-- Definition 10(c): $(\eta, \gamma) \in Fm(\mathbf{KF})_{s_1} \times Fm(\mathbf{KF})_{s_2}$ is a
(logical) formal concept of $(G, M, I)$ if $(\eta, \gamma) \in Fm_{FC}$. -/
def IsLogicalFormalConcept (I : SetRel G M)
    (η : KFFormula P .s₁) (γ : KFFormula P .s₂) : Prop :=
  (η, γ) ∈ fmFC I

/-- Definitional expansion of `IsLogicalFormalConcept`. -/
lemma IsLogicalFormalConcept_def (I : SetRel G M)
    (η : KFFormula P .s₁) (γ : KFFormula P .s₂) :
    IsLogicalFormalConcept I η γ ↔ (η, γ) ∈ fmFC I := Iff.rfl

@[simp]
lemma rsTruthSet_neg (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ : RSFormula P s) :
    M₀.truthSet φ.neg = (M₀.truthSet φ)ᶜ := by
  ext x; rfl

@[simp]
lemma rsTruthSet_and (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ ψ : RSFormula P s) :
    M₀.truthSet (φ.and ψ) = M₀.truthSet φ ∩ M₀.truthSet ψ := by
  ext x; rfl

@[simp]
lemma rsTruthSet_or (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ ψ : RSFormula P s) :
    M₀.truthSet (φ.or ψ) = M₀.truthSet φ ∪ M₀.truthSet ψ := by
  ext x
  simp only [MSFormula.or_def, rsTruthSet_neg, rsTruthSet_and, Set.mem_compl_iff,
    Set.mem_inter_iff, Set.mem_union]
  tauto

@[simp]
lemma kfTruthSet_neg (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ : KFFormula P s) :
    kfTruthSet M₀ φ.neg = (kfTruthSet M₀ φ)ᶜ := by
  ext x; rfl

@[simp]
lemma kfTruthSet_and (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ ψ : KFFormula P s) :
    kfTruthSet M₀ (φ.and ψ) = kfTruthSet M₀ φ ∩ kfTruthSet M₀ ψ := by
  ext x; rfl

@[simp]
lemma kfTruthSet_or (M₀ : MSModel.{0, 0, w, u} rsSig P)
    {s : Sort₂} (φ ψ : KFFormula P s) :
    kfTruthSet M₀ (φ.or ψ) = kfTruthSet M₀ φ ∪ kfTruthSet M₀ ψ := by
  ext x
  simp only [KFFormula.or_def, kfTruthSet_neg, kfTruthSet_and, Set.mem_compl_iff,
    Set.mem_inter_iff, Set.mem_union]
  tauto

theorem rsValidOnFrame_iff_iff (F : MSFrame.{0, 0, u} rsSig)
    {s : Sort₂} (φ ψ : RSFormula P s) :
    ValidOnFrame F (φ.iff ψ) ↔
      ∀ v : MSValuation rsSig P F,
        (MSModel.mk F v).truthSet φ = (MSModel.mk F v).truthSet ψ := by
  constructor
  · intro h v
    ext w
    have hw := h v w
    simp only [MSFormula.iff_def, MSFormula.imp_def, MSModel.satisfies_neg,
      MSModel.satisfies_and] at hw
    change w ∈ (MSModel.mk F v).truthSet φ ↔ w ∈ (MSModel.mk F v).truthSet ψ
    tauto
  · intro h v w
    have hw : w ∈ (MSModel.mk F v).truthSet φ ↔ w ∈ (MSModel.mk F v).truthSet ψ := by
      rw [h v]
    simp only [MSFormula.iff_def, MSFormula.imp_def, MSModel.satisfies_neg,
      MSModel.satisfies_and]
    tauto

theorem rsValidOnFrame_imp_iff (F : MSFrame.{0, 0, u} rsSig)
    {s : Sort₂} (φ ψ : RSFormula P s) :
    ValidOnFrame F (φ.imp ψ) ↔
      ∀ v : MSValuation rsSig P F,
        (MSModel.mk F v).truthSet φ ⊆ (MSModel.mk F v).truthSet ψ := by
  constructor
  · intro h v w hw
    have hw' := h v w
    simp only [MSFormula.imp_def, MSModel.satisfies_neg, MSModel.satisfies_and] at hw'
    tauto
  · intro h v w
    have hw : w ∈ (MSModel.mk F v).truthSet φ → w ∈ (MSModel.mk F v).truthSet ψ :=
      fun hmem ↦ h v hmem
    simp only [MSFormula.imp_def, MSModel.satisfies_neg, MSModel.satisfies_and]
    tauto

theorem kfValidOnFrame_iff_iff (F : MSFrame.{0, 0, u} rsSig)
    {s : Sort₂} (φ ψ : KFFormula P s) :
    KFValidOnFrame F (φ.iff ψ) ↔
      ∀ v : MSValuation rsSig P F,
        kfTruthSet (MSModel.mk F v) φ = kfTruthSet (MSModel.mk F v) ψ := by
  constructor
  · intro h v
    ext w
    exact (kfSatisfies_iff _ w _ _).mp (h v w)
  · intro h v w
    rw [kfSatisfies_iff]
    change w ∈ kfTruthSet (MSModel.mk F v) φ ↔ w ∈ kfTruthSet (MSModel.mk F v) ψ
    rw [h v]

theorem kfValidOnFrame_imp_iff (F : MSFrame.{0, 0, u} rsSig)
    {s : Sort₂} (φ ψ : KFFormula P s) :
    KFValidOnFrame F (φ.imp ψ) ↔
      ∀ v : MSValuation rsSig P F,
        kfTruthSet (MSModel.mk F v) φ ⊆ kfTruthSet (MSModel.mk F v) ψ := by
  constructor
  · intro h v w hw
    exact (kfSatisfies_imp _ w _ _).mp (h v w) hw
  · intro h v w
    rw [kfSatisfies_imp]
    exact fun hw ↦ h v hw

lemma kfSatisfies_context_iff_compl (I : SetRel G M)
    (v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame) :
    ∀ {s : Sort₂} (w : (contextToBidirectionalFrame I).toMSFrame.W s) (φ : KFFormula P s),
      KFSatisfies (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) w φ ↔
        (MSModel.mk (contextToBidirectionalFrame Iᶜ).toMSFrame v).Satisfies w φ.toRS
  | _, w, .var p => Iff.rfl
  | _, w, .neg φ => not_iff_not.mpr (kfSatisfies_context_iff_compl I v w φ)
  | _, w, .and φ ψ =>
      and_congr (kfSatisfies_context_iff_compl I v w φ) (kfSatisfies_context_iff_compl I v w ψ)
  | _, m, .win φ => by
      rw [kfSatisfies_win, KFFormula.toRS, rsBox, satisfies_biBox]
      simp only [contextToBidirectionalFrame, BidirectionalFrame.toMSFrame]
      constructor
      · intro h g hgm hsat
        exact hgm (h g ((kfSatisfies_context_iff_compl I v g φ).mpr hsat))
      · intro h g hsat
        by_contra hgm
        exact h g hgm ((kfSatisfies_context_iff_compl I v g φ).mp hsat)
  | _, g, .winInv ψ => by
      rw [kfSatisfies_winInv, KFFormula.toRS, rsBoxInv, satisfies_biBoxInv]
      simp only [contextToBidirectionalFrame, BidirectionalFrame.toMSFrame]
      constructor
      · intro h m hgm hsat
        exact hgm (h m ((kfSatisfies_context_iff_compl I v m ψ).mpr hsat))
      · intro h m hsat
        by_contra hgm
        exact h m hgm ((kfSatisfies_context_iff_compl I v m ψ).mp hsat)

theorem kfValidOnContext_iff_rsValidOnCompl (I : SetRel G M)
    {s : Sort₂} (φ : KFFormula P s) :
    KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame φ ↔
      ValidOnFrame (contextToBidirectionalFrame Iᶜ).toMSFrame φ.toRS := by
  constructor
  · intro h v w
    exact (kfSatisfies_context_iff_compl I v w φ).mp (h v w)
  · intro h v w
    exact (kfSatisfies_context_iff_compl I v w φ).mpr (h v w)

omit [Nonempty G] [Nonempty M] in
private lemma approxDia_compl_set_eq (I : SetRel G M) (A : Set G) :
    approxDia I Aᶜ = (approxBox I A)ᶜ := by
  rw [← compl_compl (approxDia I Aᶜ), ← approxBox_compl_set_eq, compl_compl]

omit [Nonempty G] [Nonempty M] in
private lemma approxDiaInv_compl_set_eq (I : SetRel G M) (B : Set M) :
    approxDiaInv I Bᶜ = (approxBoxInv I B)ᶜ := by
  rw [← compl_compl (approxDiaInv I Bᶜ), ← approxBoxInv_compl_set_eq, compl_compl]

end DefinitionsAndBridges

section Proposition7AndCounterexample

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Proposition 7(a) (`mapconcept`, repaired to $\mathbb{K}$): $(\phi, \psi)$ is a logical
property-oriented concept of $(G, M, I)$ iff $(\neg\phi, \neg\psi)$ is a logical object-oriented
concept of $(G, M, I)$. -/
theorem isLogicalPropertyConcept_iff_neg_isLogicalObjectConcept (I : SetRel G M)
    (φ : RSFormula P .s₁) (ψ : RSFormula P .s₂) :
    IsLogicalPropertyConcept I φ ψ ↔ IsLogicalObjectConcept I φ.neg ψ.neg := by
  simp only [IsLogicalPropertyConcept, IsLogicalObjectConcept, mem_fmPC_iff, mem_fmOC_iff,
    mem_fmPCExt_iff, mem_fmPCInt_iff, mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff,
    truthSet_rsDia_eq, truthSet_rsBox_eq, truthSet_rsDiaInv_eq, truthSet_rsBoxInv_eq,
    rsTruthSet_neg]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun v ↦ ?_
    rw [approxBox_compl_set_eq, approxDiaInv_compl_set_eq]
    exact compl_inj_iff.symm
  · refine forall_congr' fun v ↦ ?_
    rw [approxDiaInv_compl_set_eq, approxBox_compl_set_eq]
    exact compl_inj_iff.symm
  · refine forall_congr' fun v ↦ ?_
    rw [approxDiaInv_compl_set_eq]
    exact compl_inj_iff.symm
  · refine forall_congr' fun v ↦ ?_
    rw [approxBox_compl_set_eq]
    exact compl_inj_iff.symm

/-- Counterexample to the literal statement of Proposition 7(a) (`main.tex` line 450,
`arXiv:2309.04115` v1), which writes $\mathbb{K}^c$ instead of $\mathbb{K}$: on the proper nonempty
context $I = \{(g, m) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \mid g = 0 \lor m = 0\}$ over any
variable family `P : Sort₂ → Type w` with `p : P .s₁` and `q : P .s₂`, the pair
$(\bot_{s_1}, \bot_{s_2}) \in Fm_{PC}(\mathbb{K})$ whereas
$(\neg\bot_{s_1}, \neg\bot_{s_2}) \notin Fm_{OC}(\mathbb{K}^c)$. -/
theorem not_prop7a_literal (p : P .s₁) (q : P .s₂) :
    let I : SetRel (Fin 2) (Fin 2) := {r | r.1 = 0 ∨ r.2 = 0}
    let φ : RSFormula P .s₁ := .and (.var p) (.neg (.var p))
    let ψ : RSFormula P .s₂ := .and (.var q) (.neg (.var q))
    I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsLogicalPropertyConcept I φ ψ ∧
      ¬ IsLogicalObjectConcept Iᶜ φ.neg ψ.neg := by
  intro I φ ψ
  have hne_bot : I ≠ ⊥ := by
    intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ I := Or.inl rfl
    rw [h] at h00
    exact h00
  have hne_top : I ≠ ⊤ := by
    intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := by
      rw [h]; trivial
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)
  have hbot1 : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet φ = ∅ := by
    intro v; ext x
    simp [φ, MSModel.truthSet_def]
  have hbot2 : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet ψ = ∅ := by
    intro v; ext x
    simp [ψ, MSModel.truthSet_def]
  have hdia_empty : approxDia I ∅ = ∅ := by
    ext m; simp
  have hboxInv_empty : approxBoxInv I ∅ = ∅ := by
    ext g
    simp only [mem_approxBoxInv_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, Or.inr rfl, id⟩
  refine ⟨hne_bot, hne_top, ?_, ?_⟩
  · simp only [IsLogicalPropertyConcept, mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff,
      rsValidOnFrame_iff_iff, truthSet_rsDia_eq, truthSet_rsBoxInv_eq]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [hbot1 v, hdia_empty, hboxInv_empty]
    · rw [hbot2 v, hboxInv_empty, hdia_empty]
    · rw [hbot1 v, hbot2 v, hboxInv_empty]
    · rw [hbot1 v, hbot2 v, hdia_empty]
  · intro hoc
    rcases hoc with ⟨_, _, h1, _⟩
    dsimp only at h1
    rw [rsValidOnFrame_iff_iff] at h1
    let v0 : MSValuation rsSig P (contextToBidirectionalFrame Iᶜ).toMSFrame := fun _ _ ↦ ∅
    have h0 := congrArg (fun S : Set (Fin 2) ↦ (0 : Fin 2) ∈ S) (h1 v0)
    have hbot1c : (MSModel.mk (contextToBidirectionalFrame Iᶜ).toMSFrame v0).truthSet φ = ∅ := by
      ext x; simp [φ, MSModel.truthSet_def]
    have hbot2c : (MSModel.mk (contextToBidirectionalFrame Iᶜ).toMSFrame v0).truthSet ψ = ∅ := by
      ext x; simp [ψ, MSModel.truthSet_def]
    rw [truthSet_rsDiaInv_eq, rsTruthSet_neg (φ := φ), rsTruthSet_neg (φ := ψ),
      hbot1c, hbot2c, Set.compl_empty] at h0
    have hmem : (0 : Fin 2) ∈ approxDiaInv Iᶜ Set.univ := h0.mp trivial
    rcases hmem with ⟨m, -, hm⟩
    exact hm (Or.inl rfl)

/-- Proposition 7(b) (`mapconcept`): $(\phi, \psi)$ is a logical formal concept of $(G, M, I)$ iff
$(\rho(\phi), \neg\rho(\psi))$ is a logical property-oriented concept of $(G, M, I^c)$. -/
theorem isLogicalFormalConcept_iff_toRS_isLogicalPropertyConcept_compl (I : SetRel G M)
    (φ : KFFormula P .s₁) (ψ : KFFormula P .s₂) :
    IsLogicalFormalConcept I φ ψ ↔ IsLogicalPropertyConcept Iᶜ φ.toRS ψ.toRS.neg := by
  simp only [IsLogicalFormalConcept, IsLogicalPropertyConcept, mem_fmFC_iff, mem_fmFCExt_iff,
    mem_fmFCInt_iff, mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff,
    kfValidOnContext_iff_rsValidOnCompl]
  have hiff1 : ((φ.win.winInv).iff φ).toRS = ((φ.win.winInv).toRS).iff φ.toRS := rfl
  have hiff2 : ((ψ.winInv.win).iff ψ).toRS = ((ψ.winInv.win).toRS).iff ψ.toRS := rfl
  have hiff3 : (φ.iff ψ.winInv).toRS = φ.toRS.iff ψ.winInv.toRS := rfl
  have hiff4 : (φ.win.iff ψ).toRS = φ.win.toRS.iff ψ.toRS := rfl
  rw [hiff1, hiff2, hiff3, hiff4]
  simp only [KFFormula.toRS_win, KFFormula.toRS_winInv,
    rsValidOnFrame_iff_iff, truthSet_rsDia_eq, truthSet_rsBox_eq,
    truthSet_rsBoxInv_eq, rsTruthSet_neg]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun v ↦ ?_
    rw [approxBox_compl_set_eq Iᶜ
      ((MSModel.mk (contextToBidirectionalFrame Iᶜ).toMSFrame v).truthSet φ.toRS), compl_compl]
  · refine forall_congr' fun v ↦ ?_
    rw [approxBox_compl_set_eq, ← compl_inj_iff, compl_compl]
  · rfl
  · refine forall_congr' fun v ↦ ?_
    rw [approxBox_compl_set_eq, ← compl_inj_iff, compl_compl]

/-- Proposition 7(c) (`mapconcept`): $(\phi, \psi)$ is a logical formal concept of $(G, M, I)$ iff
$(\neg\rho(\phi), \rho(\psi))$ is a logical object-oriented concept of $(G, M, I^c)$. -/
theorem isLogicalFormalConcept_iff_neg_toRS_isLogicalObjectConcept_compl (I : SetRel G M)
    (φ : KFFormula P .s₁) (ψ : KFFormula P .s₂) :
    IsLogicalFormalConcept I φ ψ ↔ IsLogicalObjectConcept Iᶜ φ.toRS.neg ψ.toRS := by
  rw [isLogicalFormalConcept_iff_toRS_isLogicalPropertyConcept_compl,
    isLogicalPropertyConcept_iff_neg_isLogicalObjectConcept]
  simp only [IsLogicalObjectConcept, mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff,
    rsValidOnFrame_iff_iff, rsTruthSet_neg, compl_compl, truthSet_rsDiaInv_eq, truthSet_rsBox_eq]

end Proposition7AndCounterexample

section Proposition8Proposition9AndCorollary1

variable {G M : Type u} [Nonempty G] [Nonempty M] {P : Sort₂ → Type w}

/-- Semantic equivalence $\equiv_1$ on $Fm_{PC}$: $(\phi, \psi) \equiv_1 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_1} \phi \leftrightarrow \phi'$. -/
def pcEquiv (I : SetRel G M) (x y : fmPC (P := P) I) : Prop :=
  ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1)

/-- Definitional expansion of `pcEquiv`. -/
lemma pcEquiv_def (I : SetRel G M) (x y : fmPC (P := P) I) :
    pcEquiv I x y ↔ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1) :=
  Iff.rfl

/-- Semantic equivalence $\equiv_2$ on $Fm_{OC}$: $(\phi, \psi) \equiv_2 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_1} \phi \leftrightarrow \phi'$. -/
def ocEquiv (I : SetRel G M) (x y : fmOC (P := P) I) : Prop :=
  ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1)

/-- Definitional expansion of `ocEquiv`. -/
lemma ocEquiv_def (I : SetRel G M) (x y : fmOC (P := P) I) :
    ocEquiv I x y ↔ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1) :=
  Iff.rfl

/-- Semantic equivalence $\equiv_3$ on $Fm_{FC}$: $(\phi, \psi) \equiv_3 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_1} \phi \leftrightarrow \phi'$. -/
def fcEquiv (I : SetRel G M) (x y : fmFC (P := P) I) : Prop :=
  KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1)

/-- Definitional expansion of `fcEquiv`. -/
lemma fcEquiv_def (I : SetRel G M) (x y : fmFC (P := P) I) :
    fcEquiv I x y ↔ KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.1.iff y.1.1) :=
  Iff.rfl

/-- Proposition 8 (`equivorder`), case $PC$: $(\phi, \psi) \equiv_1 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_2} \psi \leftrightarrow \psi'$. -/
theorem pcEquiv_iff_intent (I : SetRel G M) (x y : fmPC (P := P) I) :
    pcEquiv I x y ↔ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.2.iff y.1.2) := by
  simp only [pcEquiv, rsValidOnFrame_iff_iff]
  rcases x with ⟨⟨φ₁, ψ₁⟩, _, _, h1x, h2x⟩
  rcases y with ⟨⟨φ₂, ψ₂⟩, _, _, h1y, h2y⟩
  rw [rsValidOnFrame_iff_iff] at h1x h2x h1y h2y
  simp only [truthSet_rsDia_eq, truthSet_rsBoxInv_eq] at h1x h2x h1y h2y
  constructor
  · intro h v
    rw [← h2x v, ← h2y v, h v]
  · intro h v
    rw [h1x v, h1y v, h v]

/-- Proposition 8 (`equivorder`), case $OC$: $(\phi, \psi) \equiv_2 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_2} \psi \leftrightarrow \psi'$. -/
theorem ocEquiv_iff_intent (I : SetRel G M) (x y : fmOC (P := P) I) :
    ocEquiv I x y ↔ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.2.iff y.1.2) := by
  simp only [ocEquiv, rsValidOnFrame_iff_iff]
  rcases x with ⟨⟨φ₁, ψ₁⟩, _, _, h1x, h2x⟩
  rcases y with ⟨⟨φ₂, ψ₂⟩, _, _, h1y, h2y⟩
  rw [rsValidOnFrame_iff_iff] at h1x h2x h1y h2y
  simp only [truthSet_rsDiaInv_eq, truthSet_rsBox_eq] at h1x h2x h1y h2y
  constructor
  · intro h v
    rw [← h2x v, ← h2y v, h v]
  · intro h v
    rw [h1x v, h1y v, h v]

/-- Proposition 8 (`equivorder`), case $FC$: $(\phi, \psi) \equiv_3 (\phi', \psi')$ iff
$\models^{\mathfrak{C}_0}_{s_2} \psi \leftrightarrow \psi'$. -/
theorem fcEquiv_iff_intent (I : SetRel G M) (x y : fmFC (P := P) I) :
    fcEquiv I x y ↔ KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x.1.2.iff y.1.2) := by
  simp only [fcEquiv, kfValidOnFrame_iff_iff]
  rcases x with ⟨⟨φ₁, ψ₁⟩, _, _, h1x, h2x⟩
  rcases y with ⟨⟨φ₂, ψ₂⟩, _, _, h1y, h2y⟩
  rw [kfValidOnFrame_iff_iff] at h1x h2x h1y h2y
  simp only [kfTruthSet_win_eq, kfTruthSet_winInv_eq] at h1x h2x h1y h2y
  constructor
  · intro h v
    rw [← h2x v, ← h2y v, h v]
  · intro h v
    rw [h1x v, h1y v, h v]

/-- Proposition 9(a) (`intentextfrom`), closure-closed case $Fm_{PC_{ext}}$: $Fm_{PC_{ext}}$ is
closed under conjunction. -/
theorem fmPCExt_and_mem (I : SetRel G M) {φ₁ φ₂ : RSFormula P .s₁}
    (h₁ : φ₁ ∈ fmPCExt I) (h₂ : φ₂ ∈ fmPCExt I) : φ₁.and φ₂ ∈ fmPCExt I := by
  simp only [mem_fmPCExt_iff, rsValidOnFrame_iff_iff, truthSet_rsBoxInv_eq,
    truthSet_rsDia_eq, rsTruthSet_and] at h₁ h₂ ⊢
  intro v
  apply subset_antisymm
  · exact Set.subset_inter
      (((galoisConnection_approxDia_approxBoxInv I).monotone_u
        ((galoisConnection_approxDia_approxBoxInv I).monotone_l Set.inter_subset_left)).trans
        (h₁ v).subset)
      (((galoisConnection_approxDia_approxBoxInv I).monotone_u
        ((galoisConnection_approxDia_approxBoxInv I).monotone_l Set.inter_subset_right)).trans
        (h₂ v).subset)
  · exact (galoisConnection_approxDia_approxBoxInv I).le_u_l _

/-- Proposition 9(a) (`intentextfrom`), interior-closed case $Fm_{PC_{int}}$ (repaired):
$Fm_{PC_{int}}$ is closed under disjunction $\vee$ (because $\lozenge\square^{-1}$ is an interior
operator). -/
theorem fmPCInt_or_mem (I : SetRel G M) {ψ₁ ψ₂ : RSFormula P .s₂}
    (h₁ : ψ₁ ∈ fmPCInt I) (h₂ : ψ₂ ∈ fmPCInt I) : ψ₁.or ψ₂ ∈ fmPCInt I := by
  simp only [mem_fmPCInt_iff, rsValidOnFrame_iff_iff, truthSet_rsDia_eq,
    truthSet_rsBoxInv_eq, rsTruthSet_or] at h₁ h₂ ⊢
  intro v
  apply subset_antisymm
  · exact (galoisConnection_approxDia_approxBoxInv I).l_u_le _
  · exact Set.union_subset
      ((h₁ v).symm.subset.trans ((galoisConnection_approxDia_approxBoxInv I).monotone_l
        ((galoisConnection_approxDia_approxBoxInv I).monotone_u Set.subset_union_left)))
      ((h₂ v).symm.subset.trans ((galoisConnection_approxDia_approxBoxInv I).monotone_l
        ((galoisConnection_approxDia_approxBoxInv I).monotone_u Set.subset_union_right)))

/-- Proposition 9(a) (`intentextfrom`), interior-closed case $Fm_{OC_{ext}}$ (repaired):
$Fm_{OC_{ext}}$ is closed under disjunction $\vee$ (because $\lozenge^{-1}\square$ is an interior
operator). -/
theorem fmOCExt_or_mem (I : SetRel G M) {φ₁ φ₂ : RSFormula P .s₁}
    (h₁ : φ₁ ∈ fmOCExt I) (h₂ : φ₂ ∈ fmOCExt I) : φ₁.or φ₂ ∈ fmOCExt I := by
  simp only [mem_fmOCExt_iff, rsValidOnFrame_iff_iff, truthSet_rsDiaInv_eq,
    truthSet_rsBox_eq, rsTruthSet_or] at h₁ h₂ ⊢
  intro v
  apply subset_antisymm
  · exact (galoisConnection_approxDiaInv_approxBox I).l_u_le _
  · exact Set.union_subset
      ((h₁ v).symm.subset.trans ((galoisConnection_approxDiaInv_approxBox I).monotone_l
        ((galoisConnection_approxDiaInv_approxBox I).monotone_u Set.subset_union_left)))
      ((h₂ v).symm.subset.trans ((galoisConnection_approxDiaInv_approxBox I).monotone_l
        ((galoisConnection_approxDiaInv_approxBox I).monotone_u Set.subset_union_right)))

/-- Proposition 9(a) (`intentextfrom`), closure-closed case $Fm_{OC_{int}}$: $Fm_{OC_{int}}$ is
closed under conjunction. -/
theorem fmOCInt_and_mem (I : SetRel G M) {ψ₁ ψ₂ : RSFormula P .s₂}
    (h₁ : ψ₁ ∈ fmOCInt I) (h₂ : ψ₂ ∈ fmOCInt I) : ψ₁.and ψ₂ ∈ fmOCInt I := by
  simp only [mem_fmOCInt_iff, rsValidOnFrame_iff_iff, truthSet_rsBox_eq,
    truthSet_rsDiaInv_eq, rsTruthSet_and] at h₁ h₂ ⊢
  intro v
  apply subset_antisymm
  · exact Set.subset_inter
      (((galoisConnection_approxDiaInv_approxBox I).monotone_u
        ((galoisConnection_approxDiaInv_approxBox I).monotone_l Set.inter_subset_left)).trans
        (h₁ v).subset)
      (((galoisConnection_approxDiaInv_approxBox I).monotone_u
        ((galoisConnection_approxDiaInv_approxBox I).monotone_l Set.inter_subset_right)).trans
        (h₂ v).subset)
  · exact (galoisConnection_approxDiaInv_approxBox I).le_u_l _

/-- Proposition 9(a) (`intentextfrom`), case $Fm_{FC_{ext}}$: $Fm_{FC_{ext}}$ is closed under
conjunction. -/
theorem fmFCExt_and_mem (I : SetRel G M) {φ₁ φ₂ : KFFormula P .s₁}
    (h₁ : φ₁ ∈ fmFCExt I) (h₂ : φ₂ ∈ fmFCExt I) : φ₁.and φ₂ ∈ fmFCExt I := by
  simp only [mem_fmFCExt_iff, kfValidOnFrame_iff_iff, kfTruthSet_winInv_eq,
    kfTruthSet_win_eq, kfTruthSet_and] at h₁ h₂ ⊢
  intro v
  apply subset_antisymm
  · exact Set.subset_inter
      (((galoisConnection_polarPos_polarNeg I).monotone_u
        ((galoisConnection_polarPos_polarNeg I).monotone_l Set.inter_subset_left)).trans
        (h₁ v).subset)
      (((galoisConnection_polarPos_polarNeg I).monotone_u
        ((galoisConnection_polarPos_polarNeg I).monotone_l Set.inter_subset_right)).trans
        (h₂ v).subset)
  · exact (galoisConnection_polarPos_polarNeg I).le_u_l _

/-- Proposition 9(a) (`intentextfrom`), case $Fm_{FC_{int}}$: $Fm_{FC_{int}}$ is closed under
conjunction. -/
theorem fmFCInt_and_mem (I : SetRel G M) {ψ₁ ψ₂ : KFFormula P .s₂}
    (h₁ : ψ₁ ∈ fmFCInt I) (h₂ : ψ₂ ∈ fmFCInt I) : ψ₁.and ψ₂ ∈ fmFCInt I := by
  simp only [mem_fmFCInt_iff, kfValidOnFrame_iff_iff, kfTruthSet_win_eq,
    kfTruthSet_winInv_eq, kfTruthSet_and] at h₁ h₂ ⊢
  intro v
  let gc := galoisConnection_polarPos_polarNeg I
  apply subset_antisymm
  · refine Set.subset_inter (le_trans ?_ (h₁ v).subset) (le_trans ?_ (h₂ v).subset)
    · exact gc.monotone_l (gc.monotone_u (OrderDual.toDual_le_toDual.mpr Set.inter_subset_left))
    · exact gc.monotone_l (gc.monotone_u (OrderDual.toDual_le_toDual.mpr Set.inter_subset_right))
  · exact gc.l_u_le (OrderDual.toDual _)

/-- Proposition 9(b) (`intentextfrom`) for $PC$: $\phi \in Fm_{PC_{ext}} \implies \lozenge\phi
\in Fm_{PC_{int}}$ and $\psi \in Fm_{PC_{int}} \implies \square^{-1}\psi \in Fm_{PC_{ext}}$. -/
theorem fmPC_modal_closure (I : SetRel G M) :
    (∀ φ ∈ fmPCExt (P := P) I, rsDia φ ∈ fmPCInt I) ∧
    (∀ ψ ∈ fmPCInt (P := P) I, rsBoxInv ψ ∈ fmPCExt I) := by
  simp only [mem_fmPCExt_iff, mem_fmPCInt_iff, rsValidOnFrame_iff_iff, truthSet_rsDia_eq,
    truthSet_rsBoxInv_eq]
  exact ⟨fun φ _ v ↦ (galoisConnection_approxDia_approxBoxInv I).l_u_l_eq_l _,
    fun ψ _ v ↦ (galoisConnection_approxDia_approxBoxInv I).u_l_u_eq_u _⟩

/-- Proposition 9(b) (`intentextfrom`) for $OC$: $\phi \in Fm_{OC_{ext}} \implies \square\phi
\in Fm_{OC_{int}}$ and $\psi \in Fm_{OC_{int}} \implies \lozenge^{-1}\psi \in Fm_{OC_{ext}}$. -/
theorem fmOC_modal_closure (I : SetRel G M) :
    (∀ φ ∈ fmOCExt (P := P) I, rsBox φ ∈ fmOCInt I) ∧
    (∀ ψ ∈ fmOCInt (P := P) I, rsDiaInv ψ ∈ fmOCExt I) := by
  simp only [mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff, truthSet_rsDiaInv_eq,
    truthSet_rsBox_eq]
  exact ⟨fun φ _ v ↦ (galoisConnection_approxDiaInv_approxBox I).u_l_u_eq_u _,
    fun ψ _ v ↦ (galoisConnection_approxDiaInv_approxBox I).l_u_l_eq_l _⟩

/-- Proposition 9(b) (`intentextfrom`) for $FC$: $\phi \in Fm_{FC_{ext}} \implies \boxminus\phi
\in Fm_{FC_{int}}$ and $\psi \in Fm_{FC_{int}} \implies \boxminus^{-1}\psi \in Fm_{FC_{ext}}$. -/
theorem fmFC_modal_closure (I : SetRel G M) :
    (∀ φ ∈ fmFCExt (P := P) I, KFFormula.win φ ∈ fmFCInt I) ∧
    (∀ ψ ∈ fmFCInt (P := P) I, KFFormula.winInv ψ ∈ fmFCExt I) := by
  simp only [mem_fmFCExt_iff, mem_fmFCInt_iff, kfValidOnFrame_iff_iff, kfTruthSet_win_eq,
    kfTruthSet_winInv_eq]
  exact ⟨fun φ _ v ↦ (galoisConnection_polarPos_polarNeg I).l_u_l_eq_l _,
    fun ψ _ v ↦ (galoisConnection_polarPos_polarNeg I).u_l_u_eq_u _⟩

/-- Corollary 1(a) (`concept`, repaired): $(\phi_1, \psi_1), (\phi_2, \psi_2) \in Fm_{PC}$
implies $(\phi_1 \wedge \phi_2, \lozenge(\phi_1 \wedge \phi_2)) \in Fm_{PC}$ and
$(\square^{-1}(\psi_1 \vee \psi_2), \psi_1 \vee \psi_2) \in Fm_{PC}$. -/
theorem fmPC_and_ext_and_or_int_mem (I : SetRel G M)
    {φ₁ φ₂ : RSFormula P .s₁} {ψ₁ ψ₂ : RSFormula P .s₂}
    (h₁ : (φ₁, ψ₁) ∈ fmPC I) (h₂ : (φ₂, ψ₂) ∈ fmPC I) :
    (φ₁.and φ₂, rsDia (φ₁.and φ₂)) ∈ fmPC I ∧
    (rsBoxInv (ψ₁.or ψ₂), ψ₁.or ψ₂) ∈ fmPC I := by
  have hext := fmPCExt_and_mem I h₁.1 h₂.1
  have hint := fmPCInt_or_mem I h₁.2.1 h₂.2.1
  refine ⟨⟨hext, (fmPC_modal_closure I).1 _ hext, ?_, ?_⟩,
    ⟨(fmPC_modal_closure I).2 _ hint, hint, ?_, ?_⟩⟩
  · simp only [mem_fmPCExt_iff, rsValidOnFrame_iff_iff] at hext ⊢
    exact fun v ↦ (hext v).symm
  · simp [rsValidOnFrame_iff_iff]
  · simp [rsValidOnFrame_iff_iff]
  · simp only [mem_fmPCInt_iff, rsValidOnFrame_iff_iff] at hint ⊢
    exact hint

/-- Corollary 1(b) (`concept`, repaired): $(\phi_1, \psi_1), (\phi_2, \psi_2) \in Fm_{OC}$
implies $(\phi_1 \vee \phi_2, \square(\phi_1 \vee \phi_2)) \in Fm_{OC}$ and
$(\lozenge^{-1}(\psi_1 \wedge \psi_2), \psi_1 \wedge \psi_2) \in Fm_{OC}$. -/
theorem fmOC_or_ext_and_and_int_mem (I : SetRel G M)
    {φ₁ φ₂ : RSFormula P .s₁} {ψ₁ ψ₂ : RSFormula P .s₂}
    (h₁ : (φ₁, ψ₁) ∈ fmOC I) (h₂ : (φ₂, ψ₂) ∈ fmOC I) :
    (φ₁.or φ₂, rsBox (φ₁.or φ₂)) ∈ fmOC I ∧
    (rsDiaInv (ψ₁.and ψ₂), ψ₁.and ψ₂) ∈ fmOC I := by
  have hext := fmOCExt_or_mem I h₁.1 h₂.1
  have hint := fmOCInt_and_mem I h₁.2.1 h₂.2.1
  refine ⟨⟨hext, (fmOC_modal_closure I).1 _ hext, ?_, ?_⟩,
    ⟨(fmOC_modal_closure I).2 _ hint, hint, ?_, ?_⟩⟩
  · simp only [mem_fmOCExt_iff, rsValidOnFrame_iff_iff] at hext ⊢
    exact fun v ↦ (hext v).symm
  · simp [rsValidOnFrame_iff_iff]
  · simp [rsValidOnFrame_iff_iff]
  · simp only [mem_fmOCInt_iff, rsValidOnFrame_iff_iff] at hint ⊢
    exact hint

/-- Corollary 1(c) (`concept`): $(\phi_1, \psi_1), (\phi_2, \psi_2) \in Fm_{FC}$ implies
$(\phi_1 \wedge \phi_2, \boxminus(\phi_1 \wedge \phi_2)) \in Fm_{FC}$ and
$(\boxminus^{-1}(\psi_1 \wedge \psi_2), \psi_1 \wedge \psi_2) \in Fm_{FC}$. -/
theorem fmFC_and_ext_and_and_int_mem (I : SetRel G M)
    {φ₁ φ₂ : KFFormula P .s₁} {ψ₁ ψ₂ : KFFormula P .s₂}
    (h₁ : (φ₁, ψ₁) ∈ fmFC I) (h₂ : (φ₂, ψ₂) ∈ fmFC I) :
    (φ₁.and φ₂, KFFormula.win (φ₁.and φ₂)) ∈ fmFC I ∧
    (KFFormula.winInv (ψ₁.and ψ₂), ψ₁.and ψ₂) ∈ fmFC I := by
  have hext := fmFCExt_and_mem I h₁.1 h₂.1
  have hint := fmFCInt_and_mem I h₁.2.1 h₂.2.1
  refine ⟨⟨hext, (fmFC_modal_closure I).1 _ hext, ?_, ?_⟩,
    ⟨(fmFC_modal_closure I).2 _ hint, hint, ?_, ?_⟩⟩
  · simp only [mem_fmFCExt_iff, kfValidOnFrame_iff_iff] at hext ⊢
    exact fun v ↦ (hext v).symm
  · simp [kfValidOnFrame_iff_iff]
  · simp [kfValidOnFrame_iff_iff]
  · simp only [mem_fmFCInt_iff, kfValidOnFrame_iff_iff] at hint ⊢
    exact hint

end Proposition8Proposition9AndCorollary1

section CounterexamplesToProp9AndCorollary1

/-- Counterexample falsifying Proposition 9(a) for $Fm_{PC_{int}}$, Corollary 1(a) literally, and
absorption for the paper's $\wedge$-based join operation $\vee_1$: on $G = \text{Fin } 2$,
$M = \text{Fin } 3$, $I = \{(0,0), (0,2), (1,1), (1,2)\}$, the pairs $(p_0, \lozenge p_0)$ and
$(p_1, \lozenge p_1)$ belong to $Fm_{PC}(I)$, but $\lozenge p_0 \wedge \lozenge p_1 \notin
Fm_{PC_{int}}(I)$, $(\square^{-1}(\lozenge p_0 \wedge \lozenge p_1), \lozenge p_0 \wedge
\lozenge p_1) \notin Fm_{PC}(I)$, and $p_0 \wedge \square^{-1}(\lozenge p_0 \wedge \lozenge p_1)$
is not equivalent to $p_0$. -/
theorem not_prop9a_and_not_corollary1a_literal :
    let I : SetRel (Fin 2) (Fin 3) :=
      {p | (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 2)) ∨ (p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = 2))}
    let P : Sort₂ → Type := fun _ ↦ Fin 2
    let φ₁ : RSFormula P .s₁ := .var 0
    let φ₂ : RSFormula P .s₁ := .var 1
    let ψ₁ : RSFormula P .s₂ := rsDia φ₁
    let ψ₂ : RSFormula P .s₂ := rsDia φ₂
    (φ₁, ψ₁) ∈ fmPC I ∧ (φ₂, ψ₂) ∈ fmPC I ∧
    ψ₁.and ψ₂ ∉ fmPCInt I ∧
    (rsBoxInv (ψ₁.and ψ₂), ψ₁.and ψ₂) ∉ fmPC I ∧
    ¬ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame
      ((φ₁.and (rsBoxInv (ψ₁.and ψ₂))).iff φ₁) := by
  intro I P φ₁ φ₂ ψ₁ ψ₂
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro ⟨n, hn⟩
    rcases n with _ | _ | _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hclos : ∀ A : Set (Fin 2), approxBoxInv I (approxDia I A) = A := by
    intro A
    ext ⟨g, hg⟩
    rcases g with _ | _ | _
    · have hg0 : (⟨0, hg⟩ : Fin 2) = 0 := rfl
      rw [hg0]
      simp only [mem_approxBoxInv_iff, mem_approxDia_iff]
      constructor
      · intro h
        rcases h 0 (Or.inl ⟨rfl, Or.inl rfl⟩) with ⟨x, hxA, hxrel⟩
        rcases hfin2 x with rfl | rfl
        · exact hxA
        · simp [I] at hxrel
      · intro hA m hm
        rcases hm with ⟨_, hm2⟩ | ⟨h1, _⟩
        · exact ⟨0, hA, Or.inl ⟨rfl, hm2⟩⟩
        · simp at h1
    · have hg1 : (⟨1, hg⟩ : Fin 2) = 1 := rfl
      rw [hg1]
      simp only [mem_approxBoxInv_iff, mem_approxDia_iff]
      constructor
      · intro h
        rcases h 1 (Or.inr ⟨rfl, Or.inl rfl⟩) with ⟨x, hxA, hxrel⟩
        rcases hfin2 x with rfl | rfl
        · simp [I] at hxrel
        · exact hxA
      · intro hA m hm
        rcases hm with ⟨h0, _⟩ | ⟨_, hm2⟩
        · simp at h0
        · exact ⟨1, hA, Or.inr ⟨rfl, hm2⟩⟩
    · omega
  have hmem1 : (φ₁, ψ₁) ∈ fmPC I := by
    simp only [mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDia_eq, truthSet_rsBoxInv_eq, ψ₁]
    exact ⟨fun _ ↦ hclos _, fun _ ↦ by rw [hclos], fun _ ↦ (hclos _).symm, fun _ ↦ trivial⟩
  have hmem2 : (φ₂, ψ₂) ∈ fmPC I := by
    simp only [mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDia_eq, truthSet_rsBoxInv_eq, ψ₂]
    exact ⟨fun _ ↦ hclos _, fun _ ↦ by rw [hclos], fun _ ↦ (hclos _).symm, fun _ ↦ trivial⟩
  let v0 : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame := fun s idx ↦
    match s, idx with
    | .s₁, 0 => {0}
    | .s₁, 1 => {1}
    | .s₂, _ => ∅
  have h2_mem : (2 : Fin 3) ∈
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (ψ₁.and ψ₂) := by
    rw [rsTruthSet_and, truthSet_rsDia_eq, truthSet_rsDia_eq]
    refine ⟨⟨0, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩, ⟨1, ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
    · simp [φ₁, MSModel.truthSet_def, v0]
    · simp [φ₂, MSModel.truthSet_def, v0]
  have h2_not_mem : (2 : Fin 3) ∉ approxDia I
      (approxBoxInv I
        ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (ψ₁.and ψ₂))) := by
    rintro ⟨g, hg, hrel⟩
    have hg0 : g ∈ approxBoxInv I
        ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (ψ₁.and ψ₂)) := hg
    rcases hfin2 g with rfl | rfl
    · have h00 := hg0 (Or.inl ⟨rfl, Or.inl rfl⟩)
      rw [rsTruthSet_and, truthSet_rsDia_eq, truthSet_rsDia_eq] at h00
      rcases h00.2 with ⟨x, hx, hxrel⟩
      rcases hfin2 x with rfl | rfl
      · simp [φ₂, MSModel.truthSet_def, v0] at hx
      · simp [I] at hxrel
    · have h11 := hg0 (Or.inr ⟨rfl, Or.inl rfl⟩)
      rw [rsTruthSet_and, truthSet_rsDia_eq, truthSet_rsDia_eq] at h11
      rcases h11.1 with ⟨x, hx, hxrel⟩
      rcases hfin2 x with rfl | rfl
      · simp [I] at hxrel
      · simp [φ₁, MSModel.truthSet_def, v0] at hx
  have hnot_int : ψ₁.and ψ₂ ∉ fmPCInt I := by
    intro h
    rw [mem_fmPCInt_iff, rsValidOnFrame_iff_iff] at h
    have hv := h v0
    rw [truthSet_rsDia_eq, truthSet_rsBoxInv_eq] at hv
    rw [← hv] at h2_mem
    exact h2_not_mem h2_mem
  refine ⟨hmem1, hmem2, hnot_int, fun h ↦ hnot_int h.2.1, fun habs ↦ ?_⟩
  rw [rsValidOnFrame_iff_iff] at habs
  have hv := habs v0
  have h0_rhs : (0 : Fin 2) ∈
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet φ₁ := by
    simp [φ₁, MSModel.truthSet_def, v0]
  have h0_lhs : (0 : Fin 2) ∈
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet
        (φ₁.and (rsBoxInv (ψ₁.and ψ₂))) := hv.symm ▸ h0_rhs
  rw [rsTruthSet_and, truthSet_rsBoxInv_eq] at h0_lhs
  have h0_in_box : (0 : Fin 2) ∈ approxBoxInv I
      ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (ψ₁.and ψ₂)) :=
    h0_lhs.2
  exact h2_not_mem ⟨0, h0_in_box, Or.inl ⟨rfl, Or.inr rfl⟩⟩

/-- Counterexample falsifying Proposition 9(a) for $Fm_{OC_{ext}}$, literal Corollary 1(b), and
the upper-bound property of the literal $\vee_2$ definition in Theorem 7 (`main.tex` lines 498,
516, 534–535, `arXiv:2309.04115` v1): on $G = \mathrm{Fin}\,3$, $M = \mathrm{Fin}\,2$,
$I = \{(0,0), (2,0), (1,1), (2,1)\}$, the pairs $(\lozenge^{-1} q_0, q_0)$ and
$(\lozenge^{-1} q_1, q_1)$ lie in $Fm_{OC}(I)$, whereas $\lozenge^{-1} q_0 \wedge
\lozenge^{-1} q_1 \notin Fm_{OC_{ext}}(I)$,
$(\lozenge^{-1} q_0 \wedge \lozenge^{-1} q_1, \square(\lozenge^{-1} q_0 \wedge
\lozenge^{-1} q_1)) \notin Fm_{OC}(I)$, and
$\lozenge^{-1} q_0 \to \lozenge^{-1}(q_0 \wedge q_1)$ is not valid on $\mathfrak{C}_0$. -/
theorem not_prop9a_oc_and_not_corollary1b_literal :
    let I : SetRel (Fin 3) (Fin 2) :=
      {r | (r.2 = 0 ∧ (r.1 = 0 ∨ r.1 = 2)) ∨ (r.2 = 1 ∧ (r.1 = 1 ∨ r.1 = 2))}
    let P : Sort₂ → Type := fun _ ↦ Fin 2
    let ψ₁ : RSFormula P .s₂ := .var 0
    let ψ₂ : RSFormula P .s₂ := .var 1
    let φ₁ : RSFormula P .s₁ := rsDiaInv ψ₁
    let φ₂ : RSFormula P .s₁ := rsDiaInv ψ₂
    (φ₁, ψ₁) ∈ fmOC I ∧ (φ₂, ψ₂) ∈ fmOC I ∧
    φ₁.and φ₂ ∉ fmOCExt I ∧
    (φ₁.and φ₂, rsBox (φ₁.and φ₂)) ∉ fmOC I ∧
    ¬ ValidOnFrame (contextToBidirectionalFrame I).toMSFrame
      (φ₁.imp (rsDiaInv (ψ₁.and ψ₂))) := by
  intro I P ψ₁ ψ₂ φ₁ φ₂
  have hfin2 : ∀ m : Fin 2, m = 0 ∨ m = 1 := by
    intro ⟨n, hn⟩
    rcases n with _ | _ | _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hclos : ∀ B : Set (Fin 2), approxBox I (approxDiaInv I B) = B := by
    intro B
    ext ⟨m, hm⟩
    rcases m with _ | _ | _
    · have hm0 : (⟨0, hm⟩ : Fin 2) = 0 := rfl
      rw [hm0]
      simp only [mem_approxBox_iff, mem_approxDiaInv_iff]
      constructor
      · intro h
        rcases h 0 (Or.inl ⟨rfl, Or.inl rfl⟩) with ⟨y, hyB, hyrel⟩
        rcases hfin2 y with rfl | rfl
        · exact hyB
        · simp [I] at hyrel
      · intro hB g hg
        rcases hg with ⟨_, hg1⟩ | ⟨h0, _⟩
        · exact ⟨0, hB, Or.inl ⟨rfl, hg1⟩⟩
        · simp at h0
    · have hm1 : (⟨1, hm⟩ : Fin 2) = 1 := rfl
      rw [hm1]
      simp only [mem_approxBox_iff, mem_approxDiaInv_iff]
      constructor
      · intro h
        rcases h 1 (Or.inr ⟨rfl, Or.inl rfl⟩) with ⟨y, hyB, hyrel⟩
        rcases hfin2 y with rfl | rfl
        · simp [I] at hyrel
        · exact hyB
      · intro hB g hg
        rcases hg with ⟨h1, _⟩ | ⟨_, hg1⟩
        · simp at h1
        · exact ⟨1, hB, Or.inr ⟨rfl, hg1⟩⟩
    · omega
  have hmem1 : (φ₁, ψ₁) ∈ fmOC I := by
    simp only [mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDiaInv_eq, truthSet_rsBox_eq, φ₁]
    exact ⟨fun _ ↦ by rw [hclos], fun _ ↦ hclos _, fun _ ↦ trivial, fun _ ↦ hclos _⟩
  have hmem2 : (φ₂, ψ₂) ∈ fmOC I := by
    simp only [mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDiaInv_eq, truthSet_rsBox_eq, φ₂]
    exact ⟨fun _ ↦ by rw [hclos], fun _ ↦ hclos _, fun _ ↦ trivial, fun _ ↦ hclos _⟩
  let v0 : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame := fun s idx ↦
    match s, idx with
    | .s₁, _ => ∅
    | .s₂, 0 => {0}
    | .s₂, 1 => {1}
  have h2_mem : (2 : Fin 3) ∈
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (φ₁.and φ₂) := by
    rw [rsTruthSet_and, truthSet_rsDiaInv_eq, truthSet_rsDiaInv_eq]
    refine ⟨⟨0, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩, ⟨1, ?_, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
    · simp [ψ₁, MSModel.truthSet_def, v0]
    · simp [ψ₂, MSModel.truthSet_def, v0]
  have h2_not_mem : (2 : Fin 3) ∉ approxDiaInv I
      (approxBox I
        ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (φ₁.and φ₂))) := by
    rintro ⟨m, hm, _⟩
    have hm0 : m ∈ approxBox I
        ((MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet (φ₁.and φ₂)) := hm
    rcases hfin2 m with rfl | rfl
    · have h00 := hm0 (Or.inl ⟨rfl, Or.inl rfl⟩)
      rw [rsTruthSet_and, truthSet_rsDiaInv_eq, truthSet_rsDiaInv_eq] at h00
      rcases h00.2 with ⟨y, hy, hyrel⟩
      rcases hfin2 y with rfl | rfl
      · simp [ψ₂, MSModel.truthSet_def, v0] at hy
      · simp [I] at hyrel
    · have h11 := hm0 (Or.inr ⟨rfl, Or.inl rfl⟩)
      rw [rsTruthSet_and, truthSet_rsDiaInv_eq, truthSet_rsDiaInv_eq] at h11
      rcases h11.1 with ⟨y, hy, hyrel⟩
      rcases hfin2 y with rfl | rfl
      · simp [I] at hyrel
      · simp [ψ₁, MSModel.truthSet_def, v0] at hy
  have hnot_ext : φ₁.and φ₂ ∉ fmOCExt I := by
    intro h
    rw [mem_fmOCExt_iff, rsValidOnFrame_iff_iff] at h
    have hv := h v0
    rw [truthSet_rsDiaInv_eq, truthSet_rsBox_eq] at hv
    rw [← hv] at h2_mem
    exact h2_not_mem h2_mem
  refine ⟨hmem1, hmem2, hnot_ext, fun h ↦ hnot_ext h.1, fun himp ↦ ?_⟩
  rw [rsValidOnFrame_imp_iff] at himp
  have hv := himp v0
  have h2_phi1 : (2 : Fin 3) ∈
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v0).truthSet φ₁ := by
    rw [truthSet_rsDiaInv_eq]
    refine ⟨0, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    simp [ψ₁, MSModel.truthSet_def, v0]
  have h2_rhs := hv h2_phi1
  rw [truthSet_rsDiaInv_eq, rsTruthSet_and] at h2_rhs
  rcases h2_rhs with ⟨m, ⟨hm0, hm1⟩, _⟩
  have hm0' : m = 0 := by simpa [ψ₁, MSModel.truthSet_def, v0] using hm0
  have hm1' : m = 1 := by simpa [ψ₂, MSModel.truthSet_def, v0] using hm1
  rw [hm0'] at hm1'
  exact absurd hm1' (by decide)

end CounterexamplesToProp9AndCorollary1

section NonDegeneracyWitness

/-- Unconditional finite non-degeneracy witness for `fmPC`, `fmOC`, `fmFC`, and the semantic
equivalences `pcEquiv`, `ocEquiv`, `fcEquiv` on the proper nonempty context
$I = \{(g, m) \in \mathrm{Fin}\,2 \times \mathrm{Fin}\,2 \mid g = 0 \lor m = 0\}$ over any
variable family `P : Sort₂ → Type w` with `p : P .s₁` and `q : P .s₂`. -/
theorem conceptEquiv_nontrivial_witness {P : Sort₂ → Type w} (p : P .s₁) (q : P .s₂) :
    let I : SetRel (Fin 2) (Fin 2) := {r | r.1 = 0 ∨ r.2 = 0}
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
    (∃ x₁ x₂ : fmPC (P := P) I, pcEquiv I x₁ x₁ ∧ pcEquiv I x₂ x₂ ∧ ¬ pcEquiv I x₁ x₂ ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (x₁.1.1.imp x₂.1.1)) ∧
    (∃ y₁ y₂ : fmOC (P := P) I, ocEquiv I y₁ y₁ ∧ ocEquiv I y₂ y₂ ∧ ¬ ocEquiv I y₁ y₂ ∧
      ValidOnFrame (contextToBidirectionalFrame I).toMSFrame (y₁.1.1.imp y₂.1.1)) ∧
    (∃ z₁ z₂ : fmFC (P := P) I, fcEquiv I z₁ z₁ ∧ fcEquiv I z₂ z₂ ∧ ¬ fcEquiv I z₁ z₂ ∧
      KFValidOnFrame (contextToBidirectionalFrame I).toMSFrame (z₁.1.1.imp z₂.1.1)) := by
  intro I
  have hne_bot : I ≠ ⊥ := by
    intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ I := Or.inl rfl
    rw [h] at h00
    exact h00
  have hne_top : I ≠ ⊤ := by
    intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := by rw [h]; trivial
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)
  have hdia_empty : approxDia I ∅ = ∅ := by
    ext m; simp
  have hboxInv_empty : approxBoxInv I ∅ = ∅ := by
    ext g
    simp only [mem_approxBoxInv_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, Or.inr rfl, id⟩
  have hdia_univ : approxDia I Set.univ = Set.univ := by
    ext m
    simp only [mem_approxDia_iff, Set.mem_univ, true_and, iff_true]
    exact ⟨0, Or.inl rfl⟩
  have hboxInv_univ : approxBoxInv I Set.univ = Set.univ := by
    ext g; simp
  have hbox_empty : approxBox I ∅ = ∅ := by
    ext m
    simp only [mem_approxBox_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, Or.inl rfl, id⟩
  have hdiaInv_empty : approxDiaInv I ∅ = ∅ := by
    ext g; simp
  have hbox_univ : approxBox I Set.univ = Set.univ := by
    ext m; simp
  have hdiaInv_univ : approxDiaInv I Set.univ = Set.univ := by
    ext g
    simp only [mem_approxDiaInv_iff, Set.mem_univ, true_and, iff_true]
    exact ⟨0, Or.inr rfl⟩
  have hpolarNeg_univ : polarNeg I Set.univ = ({0} : Set (Fin 2)) := by
    ext g
    simp only [mem_polarNeg_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := h 1
      rcases h1 with h0 | h10
      · exact h0
      · dsimp only at h10
        exact absurd h10 (by decide)
    · rintro rfl m
      exact Or.inl rfl
  have hpolarPos_zero : polarPos I ({0} : Set (Fin 2)) = Set.univ := by
    ext m
    simp only [mem_polarPos_iff, Set.mem_singleton_iff, forall_eq, Set.mem_univ, iff_true]
    exact Or.inl rfl
  have hpolarPos_univ : polarPos I Set.univ = ({0} : Set (Fin 2)) := by
    ext m
    simp only [mem_polarPos_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := h 1
      rcases h1 with h10 | h0
      · dsimp only at h10
        exact absurd h10 (by decide)
      · exact h0
    · rintro rfl g
      exact Or.inr rfl
  have hpolarNeg_zero : polarNeg I ({0} : Set (Fin 2)) = Set.univ := by
    ext g
    simp only [mem_polarNeg_iff, Set.mem_singleton_iff, forall_eq, Set.mem_univ, iff_true]
    exact Or.inr rfl
  let bot₁ : RSFormula P .s₁ := .and (.var p) (.neg (.var p))
  let bot₂ : RSFormula P .s₂ := .and (.var q) (.neg (.var q))
  let top₁ : RSFormula P .s₁ := bot₁.neg
  let top₂ : RSFormula P .s₂ := bot₂.neg
  have hbot₁ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet bot₁ = ∅ := by
    intro v; ext x; simp [bot₁, MSModel.truthSet_def]
  have hbot₂ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet bot₂ = ∅ := by
    intro v; ext x; simp [bot₂, MSModel.truthSet_def]
  have htop₁ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet top₁ = Set.univ := by
    intro v; simp [top₁, rsTruthSet_neg, hbot₁ v]
  have htop₂ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v).truthSet top₂ = Set.univ := by
    intro v; simp [top₂, rsTruthSet_neg, hbot₂ v]
  let x₁ : fmPC (P := P) I := ⟨(bot₁, bot₂), by
    simp only [mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDia_eq, truthSet_rsBoxInv_eq]
    exact ⟨fun v ↦ by rw [hbot₁ v, hdia_empty, hboxInv_empty],
      fun v ↦ by rw [hbot₂ v, hboxInv_empty, hdia_empty],
      fun v ↦ by rw [hbot₁ v, hbot₂ v, hboxInv_empty],
      fun v ↦ by rw [hbot₁ v, hbot₂ v, hdia_empty]⟩⟩
  let x₂ : fmPC (P := P) I := ⟨(top₁, top₂), by
    simp only [mem_fmPC_iff, mem_fmPCExt_iff, mem_fmPCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDia_eq, truthSet_rsBoxInv_eq]
    exact ⟨fun v ↦ by rw [htop₁ v, hdia_univ, hboxInv_univ],
      fun v ↦ by rw [htop₂ v, hboxInv_univ, hdia_univ],
      fun v ↦ by rw [htop₁ v, htop₂ v, hboxInv_univ],
      fun v ↦ by rw [htop₁ v, htop₂ v, hdia_univ]⟩⟩
  let y₁ : fmOC (P := P) I := ⟨(bot₁, bot₂), by
    simp only [mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDiaInv_eq, truthSet_rsBox_eq]
    exact ⟨fun v ↦ by rw [hbot₁ v, hbox_empty, hdiaInv_empty],
      fun v ↦ by rw [hbot₂ v, hdiaInv_empty, hbox_empty],
      fun v ↦ by rw [hbot₁ v, hbot₂ v, hdiaInv_empty],
      fun v ↦ by rw [hbot₁ v, hbot₂ v, hbox_empty]⟩⟩
  let y₂ : fmOC (P := P) I := ⟨(top₁, top₂), by
    simp only [mem_fmOC_iff, mem_fmOCExt_iff, mem_fmOCInt_iff, rsValidOnFrame_iff_iff,
      truthSet_rsDiaInv_eq, truthSet_rsBox_eq]
    exact ⟨fun v ↦ by rw [htop₁ v, hbox_univ, hdiaInv_univ],
      fun v ↦ by rw [htop₂ v, hdiaInv_univ, hbox_univ],
      fun v ↦ by rw [htop₁ v, htop₂ v, hdiaInv_univ],
      fun v ↦ by rw [htop₁ v, htop₂ v, hbox_univ]⟩⟩
  let kfTop₁ : KFFormula P .s₁ := KFFormula.neg (KFFormula.and (.var p) (.neg (.var p)))
  let kfTop₂ : KFFormula P .s₂ := KFFormula.neg (KFFormula.and (.var q) (.neg (.var q)))
  have hkfTop₁ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) kfTop₁ = Set.univ := by
    intro v; ext x
    simp [kfTop₁]
  have hkfTop₂ : ∀ v : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame,
      kfTruthSet (MSModel.mk (contextToBidirectionalFrame I).toMSFrame v) kfTop₂ = Set.univ := by
    intro v; ext x
    simp [kfTop₂]
  let z₁ : fmFC (P := P) I := ⟨(.winInv kfTop₂, kfTop₂), by
    simp only [mem_fmFC_iff, mem_fmFCExt_iff, mem_fmFCInt_iff, kfValidOnFrame_iff_iff,
      kfTruthSet_win_eq, kfTruthSet_winInv_eq]
    exact ⟨fun v ↦ by rw [hkfTop₂ v, hpolarNeg_univ, hpolarPos_zero, hpolarNeg_univ],
      fun v ↦ by rw [hkfTop₂ v, hpolarNeg_univ, hpolarPos_zero],
      fun _ ↦ trivial,
      fun v ↦ by rw [hkfTop₂ v, hpolarNeg_univ, hpolarPos_zero]⟩⟩
  let z₂ : fmFC (P := P) I := ⟨(kfTop₁, .win kfTop₁), by
    simp only [mem_fmFC_iff, mem_fmFCExt_iff, mem_fmFCInt_iff, kfValidOnFrame_iff_iff,
      kfTruthSet_win_eq, kfTruthSet_winInv_eq]
    exact ⟨fun v ↦ by rw [hkfTop₁ v, hpolarPos_univ, hpolarNeg_zero],
      fun v ↦ by rw [hkfTop₁ v, hpolarPos_univ, hpolarNeg_zero, hpolarPos_univ],
      fun v ↦ by rw [hkfTop₁ v, hpolarPos_univ, hpolarNeg_zero],
      fun _ ↦ trivial⟩⟩
  let v0 : MSValuation rsSig P (contextToBidirectionalFrame I).toMSFrame := fun _ _ ↦ ∅
  refine ⟨hne_bot, hne_top, ⟨x₁, x₂, ?_, ?_, ?_, ?_⟩, ⟨y₁, y₂, ?_, ?_, ?_, ?_⟩,
    ⟨z₁, z₂, ?_, ?_, ?_, ?_⟩⟩
  · rw [pcEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
  · rw [pcEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
  · intro heq
    rw [pcEquiv_def, rsValidOnFrame_iff_iff] at heq
    have h0 := congrArg (fun S : Set (Fin 2) ↦ (0 : Fin 2) ∈ S) (heq v0)
    simp only [x₁, x₂, hbot₁ v0, htop₁ v0, Set.mem_empty_iff_false, Set.mem_univ] at h0
    exact h0.mpr trivial
  · rw [rsValidOnFrame_imp_iff]
    intro v
    simp only [x₁, x₂, hbot₁ v, htop₁ v]
    exact Set.empty_subset _
  · rw [ocEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
  · rw [ocEquiv_def, rsValidOnFrame_iff_iff]; intro _; rfl
  · intro heq
    rw [ocEquiv_def, rsValidOnFrame_iff_iff] at heq
    have h0 := congrArg (fun S : Set (Fin 2) ↦ (0 : Fin 2) ∈ S) (heq v0)
    simp only [y₁, y₂, hbot₁ v0, htop₁ v0, Set.mem_empty_iff_false, Set.mem_univ] at h0
    exact h0.mpr trivial
  · rw [rsValidOnFrame_imp_iff]
    intro v
    simp only [y₁, y₂, hbot₁ v, htop₁ v]
    exact Set.empty_subset _
  · rw [fcEquiv_def, kfValidOnFrame_iff_iff]; intro _; rfl
  · rw [fcEquiv_def, kfValidOnFrame_iff_iff]; intro _; rfl
  · intro heq
    rw [fcEquiv_def, kfValidOnFrame_iff_iff] at heq
    have h1 := congrArg (fun S : Set (Fin 2) ↦ (1 : Fin 2) ∈ S) (heq v0)
    simp only [z₁, z₂, kfTruthSet_winInv_eq, hkfTop₂ v0, hkfTop₁ v0, hpolarNeg_univ,
      Set.mem_singleton_iff, Set.mem_univ] at h1
    exact absurd (h1.mpr trivial) (by decide)
  · rw [kfValidOnFrame_imp_iff]
    intro v
    simp only [z₁, z₂, kfTruthSet_winInv_eq, hkfTop₂ v, hkfTop₁ v]
    exact Set.subset_univ _

end NonDegeneracyWitness

end Papers.arxiv_2309_04115
