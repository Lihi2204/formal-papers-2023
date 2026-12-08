module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kirill
Kopnev, "The Finite Model Property of Some Non-normal Modal Logics with the Transitivity Axiom",
arXiv:2305.08605 (arXiv:2305.08605v1), https://arxiv.org/abs/2305.08605. Original paper copyright
(c) 2023 Kirill Kopnev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.NeighborhoodModal.Canonical
public import PaperLib.Logic.NeighborhoodModal.Defs
public import Papers.arxiv_2305_08605.Prerequisites.Logic.NeighborhoodModal.Filtration

/-!
# Lewis–Pacuit Label-Filtration Analysis (`arXiv:2305.08605`, Appendix)

Formalization of Appendix A (`\label{appendix.A}`) of Kirill Kopnev, *The Finite Model Property
of Some Non-normal Modal Logics with the Transitivity Axiom*
(`main.tex`, `arXiv:2305.08605v1`):

- **Descriptions and Lewis's label model**: $\varphi$-descriptions
  `Papers.«arxiv-2305.08605».descriptionOf`, finite canonical-representative carrier
  `Papers.«arxiv-2305.08605».LabelWorld` (chosen $L$-MCS extensions $\Gamma_D \supseteq D$ for
  consistent $\varphi$-descriptions), restricted truth sets
  `Papers.«arxiv-2305.08605».restrictedProofSet` ($|\psi|_\varphi = |\psi|_L \cap W_\varphi$),
  unique-description property for every $\Delta \in W_\varphi$, conjunction labels
  `Papers.«arxiv-2305.08605».descConj` ($\lambda_D$), disjunction labels
  `Papers.«arxiv-2305.08605».labelOfSet` ($\lambda_A$), and Lewis's label frame
  `Papers.«arxiv-2305.08605».labelFrame` ($\bm{\Box}_\varphi A = |\Box \lambda_A|_\varphi$) and
  valuation `Papers.«arxiv-2305.08605».labelVal` ($V_\varphi(p) = |p|_\varphi$).
- **Lemma 4, Lemma 7, and the exact scope of the gap in Appendix A**:
  - `Papers.«arxiv-2305.08605».lewis_lemma4` and
    `Papers.«arxiv-2305.08605».lewis_lemma4_subformulas` (`\label{Lemma4}`): for any
    truth-functional combination $\gamma$ of formulas in $S$ (in particular $S =
    \mathrm{Sub}(\varphi)$),
    $\gamma \in \Delta$ for all $\Delta \in W_\varphi$ if and only if $\gamma \in L$.
  - `Papers.«arxiv-2305.08605».lewis_lemma7` and
    `Papers.«arxiv-2305.08605».lewis_lemma7_subformulas` (`\label{Lemma7}`): for any
    truth-functional combination $\psi$ of formulas in $S$ (in particular $S =
    \mathrm{Sub}(\varphi)$),
    $|\psi|_{M_\varphi} = |\psi|_\varphi$ implies $|\Box\psi|_{M_\varphi} = |\Box\psi|_\varphi$
    (holds via `lewis_lemma4`, congruence `(RE)`, and `IsMCS.mem_of_mem_logic` without applying
    the `→` direction of Lemma 4 outside $S$).
  - `Papers.«arxiv-2305.08605».not_lewis_lemma4_outside_subformula`: explicit witness proving that
    the `→` direction of Lemma 4 fails outside `IsBoolCombination S` (taking
    $\gamma = \Box\top \notin L$ over minimal logic $\mathrm{E}$ and $S = \{p_0\}$).

## Main declarations

- `Papers.«arxiv-2305.08605».descriptionOf`, `Papers.«arxiv-2305.08605».IsDescription`,
  `Papers.«arxiv-2305.08605».chosenMCS`, `Papers.«arxiv-2305.08605».LabelWorld`,
  `Papers.«arxiv-2305.08605».instFiniteLabelWorld`,
  `Papers.«arxiv-2305.08605».restrictedProofSet`,
  `Papers.«arxiv-2305.08605».unique_description_of_mem_labelWorld`.
- `Papers.«arxiv-2305.08605».IsBoolCombination`, `Papers.«arxiv-2305.08605».lewis_lemma4`,
  `Papers.«arxiv-2305.08605».lewis_lemma4_subformulas`.
- `Papers.«arxiv-2305.08605».descConj`, `Papers.«arxiv-2305.08605».labelOfSet`,
  `Papers.«arxiv-2305.08605».labelFrame`, `Papers.«arxiv-2305.08605».labelVal`.
- `Papers.«arxiv-2305.08605».restrictedProofSet_labelOfSet`,
  `Papers.«arxiv-2305.08605».lewis_lemma7`,
  `Papers.«arxiv-2305.08605».lewis_lemma7_subformulas`.
- `Papers.«arxiv-2305.08605».not_lewis_lemma4_outside_subformula`.

## Source correspondence

- `main.tex`:
  - Appendix A (`\label{appendix.A}`, `lines 727–765`):
    - Construction steps 1–4 (`lines 732–737`): `descriptionOf`, `IsDescription`, `chosenMCS`,
      `LabelWorld`, `instFiniteLabelWorld`, `restrictedProofSet`.
    - `\label{Lemma4}` (`lines 741–743`): `IsBoolCombination`, `lewis_lemma4`,
      `lewis_lemma4_subformulas`.
    - Label construction (`lines 745–748`): `unique_description_of_mem_labelWorld`, `descConj`,
      `labelOfSet`, `labelFrame`, `labelVal`, `restrictedProofSet_labelOfSet`.
    - `\label{Lemma7}` (`lines 752–764`): `lewis_lemma7`, `lewis_lemma7_subformulas`,
      `not_lewis_lemma4_outside_subformula`.
-/

public section

namespace Papers.arxiv_2305_08605

open ModalLogic NeighborhoodFrame

/-- The $\varphi$-description $D_\Sigma = \Sigma \cup \{\neg\psi \mid \psi \in S \setminus \Sigma\}$
associated with a subset $\Sigma \subseteq S$. -/
def descriptionOf {K : Type*} (S Sigma : Finset (ModalFormula K)) : Set (ModalFormula K) :=
  (Sigma : Set (ModalFormula K)) ∪ {χ | ∃ ψ ∈ S, ψ ∉ Sigma ∧ χ = ψ.neg}

/-- Definitional expansion of `Papers.«arxiv-2305.08605».descriptionOf`. -/
lemma descriptionOf_def {K : Type*} (S Sigma : Finset (ModalFormula K)) :
    descriptionOf S Sigma =
      (Sigma : Set (ModalFormula K)) ∪ {χ | ∃ ψ ∈ S, ψ ∉ Sigma ∧ χ = ψ.neg} := by rfl

/-- Membership characterization for `Papers.«arxiv-2305.08605».descriptionOf`. -/
@[simp, grind =] theorem mem_descriptionOf_iff {K : Type*} {S Sigma : Finset (ModalFormula K)}
    {χ : ModalFormula K} :
    χ ∈ descriptionOf S Sigma ↔ χ ∈ Sigma ∨ ∃ ψ ∈ S, ψ ∉ Sigma ∧ χ = ψ.neg := Iff.rfl

/-- Predicate stating that `D` is a description relative to `S`. -/
def IsDescription {K : Type*} (S : Finset (ModalFormula K)) (D : Set (ModalFormula K)) : Prop :=
  ∃ Sigma : Finset (ModalFormula K), Sigma ⊆ S ∧ D = descriptionOf S Sigma

/-- Definitional expansion of `Papers.«arxiv-2305.08605».IsDescription`. -/
lemma isDescription_def {K : Type*} (S : Finset (ModalFormula K)) (D : Set (ModalFormula K)) :
    IsDescription S D =
      (∃ Sigma : Finset (ModalFormula K), Sigma ⊆ S ∧ D = descriptionOf S Sigma) := by rfl

/-- Boolean combination generated by a set `B : Set (ModalFormula K)` of base formulas:
closed under base elements, $\top$, $\bot$, $\land$, $\lor$, and $\neg$. -/
inductive IsBoolCombination {K : Type*} (B : Set (ModalFormula K)) : ModalFormula K → Prop
  | base {φ : ModalFormula K} (h : φ ∈ B) : IsBoolCombination B φ
  | top : IsBoolCombination B .top
  | bot : IsBoolCombination B .bot
  | and {φ ψ : ModalFormula K} :
      IsBoolCombination B φ → IsBoolCombination B ψ → IsBoolCombination B (φ.and ψ)
  | or {φ ψ : ModalFormula K} :
      IsBoolCombination B φ → IsBoolCombination B ψ → IsBoolCombination B (φ.or ψ)
  | neg {φ : ModalFormula K} :
      IsBoolCombination B φ → IsBoolCombination B φ.neg

/-- Boolean combinations are closed under derived implication. -/
theorem IsBoolCombination.nbhdImp {K : Type*} {B : Set (ModalFormula K)} {φ ψ : ModalFormula K}
    (hφ : IsBoolCombination B φ) (hψ : IsBoolCombination B ψ) :
    IsBoolCombination B (φ.nbhdImp ψ) :=
  .or (.neg hφ) hψ

/-- Boolean combinations are closed under derived biconditional. -/
theorem IsBoolCombination.iff {K : Type*} {B : Set (ModalFormula K)} {φ ψ : ModalFormula K}
    (hφ : IsBoolCombination B φ) (hψ : IsBoolCombination B ψ) :
    IsBoolCombination B (φ.iff ψ) :=
  .and (hφ.nbhdImp hψ) (hψ.nbhdImp hφ)

/-- Finite list conjunction of Boolean combinations is a Boolean combination. -/
theorem isBoolCombination_conjList {K : Type*} {B : Set (ModalFormula K)}
    {l : List (ModalFormula K)} (hl : ∀ φ ∈ l, IsBoolCombination B φ) :
    IsBoolCombination B (ModalFormula.conjList l) := by
  induction l with
  | nil => exact .top
  | cons a tl ih =>
    exact .and (hl a List.mem_cons_self) (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem a hχ))

/-- Finite list disjunction of Boolean combinations is a Boolean combination. -/
theorem isBoolCombination_disjList {K : Type*} {B : Set (ModalFormula K)}
    {l : List (ModalFormula K)} (hl : ∀ φ ∈ l, IsBoolCombination B φ) :
    IsBoolCombination B (ModalFormula.disjList l) := by
  induction l with
  | nil => exact .bot
  | cons a tl ih =>
    exact .or (hl a List.mem_cons_self) (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem a hχ))

/-- Membership of a Boolean combination $\gamma$ of formulas in `S` in any `L`-MCS $\Gamma$
depends only on the truth-value signature $\{ψ \in S \mid ψ \in \Gamma\}$ of $\Gamma$ on `S`. -/
private theorem mem_mcs_iff_propEval_of_isBoolCombination {K : Type*}
    {L : Set (ModalFormula K)} (hL : IsClosed L) {S : Set (ModalFormula K)}
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ)
    {γ : ModalFormula K} (hγ : IsBoolCombination S γ) :
    ∀ {Δ : Set (ModalFormula K)}, IsMCS L Δ →
      (∀ ψ ∈ S, ψ ∈ Γ ↔ ψ ∈ Δ) → (γ ∈ Γ ↔ γ ∈ Δ) := by
  intro Δ hΔ heq
  induction hγ with
  | base h => exact heq _ h
  | top => simp [hΓ.top_mem hL, hΔ.top_mem hL]
  | bot => simp [hΓ.bot_notMem hL, hΔ.bot_notMem hL]
  | and _ _ ih₁ ih₂ => rw [hΓ.and_mem_iff hL, hΔ.and_mem_iff hL, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => rw [hΓ.or_mem_iff hL, hΔ.or_mem_iff hL, ih₁, ih₂]
  | neg _ ih => rw [hΓ.neg_mem_iff hL, hΔ.neg_mem_iff hL, ih]

/-- For a closed logic `L` and a finite formula set `S`, every `L`-consistent description
extends to a chosen `L`-MCS $\Gamma_D$. -/
noncomputable def chosenMCS {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K))
    (Sigma : {Sigma : Finset (ModalFormula K) //
      Sigma ⊆ S ∧ IsConsistent L (descriptionOf S Sigma)}) : MCS L :=
  let hex := exists_mcs_superset Sigma.2.2
  ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩

/-- Specification of `chosenMCS`: its formula set extends `descriptionOf S Sigma.1`. -/
theorem descriptionOf_subset_chosenMCS {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K))
    (Sigma : {Sigma : Finset (ModalFormula K) //
      Sigma ⊆ S ∧ IsConsistent L (descriptionOf S Sigma)}) :
    descriptionOf S Sigma.1 ⊆ (chosenMCS L S Sigma).1 :=
  (Classical.choose_spec (exists_mcs_superset Sigma.2.2)).1

/-- The finite carrier $W_\varphi$ of chosen $L$-MCS representatives $\Gamma_D$ indexed by
consistent subsets `Sigma ⊆ S`. -/
abbrev LabelWorld {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) : Type _ :=
  {Sigma : Finset (ModalFormula K) // Sigma ⊆ S ∧ IsConsistent L (descriptionOf S Sigma)}

/-- Finiteness of `LabelWorld L S`. -/
instance instFiniteLabelWorld {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) : Finite (LabelWorld L S) := by
  classical
  let f : LabelWorld L S → S.powerset := fun w ↦ ⟨w.1, Finset.mem_powerset.mpr w.2.1⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)
  exact Finite.of_injective f hinj

/-- Restricted proof set $|\psi|_S = |\psi|_L \cap W_\varphi$. -/
def restrictedProofSet {K : Type*} (L : Set (ModalFormula K)) (S : Finset (ModalFormula K))
    (ψ : ModalFormula K) : Set (LabelWorld L S) :=
  {w : LabelWorld L S | ψ ∈ (chosenMCS L S w).1}

/-- Definitional expansion of `Papers.«arxiv-2305.08605».restrictedProofSet`. -/
lemma restrictedProofSet_def {K : Type*} (L : Set (ModalFormula K)) (S : Finset (ModalFormula K))
    (ψ : ModalFormula K) :
    restrictedProofSet L S ψ = {w : LabelWorld L S | ψ ∈ (chosenMCS L S w).1} := by rfl

/-- Membership characterization for `restrictedProofSet`. -/
@[simp, grind =] theorem mem_restrictedProofSet_iff {K : Type*} {L : Set (ModalFormula K)}
    {S : Finset (ModalFormula K)} {ψ : ModalFormula K} {w : LabelWorld L S} :
    w ∈ restrictedProofSet L S ψ ↔ ψ ∈ (chosenMCS L S w).1 := Iff.rfl

/-- Every element $\Delta = \Gamma_{D_\Sigma}$ of `LabelWorld L S` contains a unique description
subset from `S`, namely $\Sigma' = \Sigma$. -/
theorem unique_description_of_mem_labelWorld {K : Type*} {L : Set (ModalFormula K)}
    (hL : IsClosed L) {S : Finset (ModalFormula K)} (w : LabelWorld L S)
    {Sigma' : Finset (ModalFormula K)} (hSigma' : Sigma' ⊆ S)
    (hsub : descriptionOf S Sigma' ⊆ (chosenMCS L S w).1) : Sigma' = w.1 := by
  have hw_sub := descriptionOf_subset_chosenMCS L S w
  have hw_mcs := (chosenMCS L S w).2
  ext ψ
  constructor
  · intro hψ
    by_contra hnot
    have hψS : ψ ∈ S := hSigma' hψ
    have hneg : ψ.neg ∈ descriptionOf S w.1 :=
      mem_descriptionOf_iff.mpr (Or.inr ⟨ψ, hψS, hnot, rfl⟩)
    have h1 : ψ ∈ (chosenMCS L S w).1 := hsub (mem_descriptionOf_iff.mpr (Or.inl hψ))
    have h2 : ψ.neg ∈ (chosenMCS L S w).1 := hw_sub hneg
    exact (hw_mcs.neg_mem_iff hL ψ).mp h2 h1
  · intro hψ
    by_contra hnot
    have hψS : ψ ∈ S := w.2.1 hψ
    have hneg : ψ.neg ∈ descriptionOf S Sigma' :=
      mem_descriptionOf_iff.mpr (Or.inr ⟨ψ, hψS, hnot, rfl⟩)
    have h1 : ψ ∈ (chosenMCS L S w).1 := hw_sub (mem_descriptionOf_iff.mpr (Or.inl hψ))
    have h2 : ψ.neg ∈ (chosenMCS L S w).1 := hsub hneg
    exact (hw_mcs.neg_mem_iff hL ψ).mp h2 h1

/-- For any closed logic `L`, finite `S`, and Boolean combination $\gamma$ of formulas in `S`,
$\gamma \in \Gamma_D$ for all $\Gamma_D \in W_S$ iff $\gamma \in L$. -/
theorem lewis_lemma4 {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (S : Finset (ModalFormula K)) {γ : ModalFormula K}
    (hγ : IsBoolCombination (S : Set (ModalFormula K)) γ) :
    (∀ w : LabelWorld L S, γ ∈ (chosenMCS L S w).1) ↔ γ ∈ L := by
  classical
  constructor
  · intro hall
    by_contra hnot
    have hnotd : ¬ Derives L ∅ γ := by rwa [derives_empty_iff hL]
    have hcons : IsConsistent L {γ.neg} := by
      simpa using (not_derives_iff_isConsistent_insert_neg hL ∅ γ).mp hnotd
    obtain ⟨Γ, hΓsub, hΓmcs⟩ := exists_mcs_superset hcons
    let Sigma : Finset (ModalFormula K) := S.filter (fun ψ ↦ ψ ∈ Γ)
    have hSigma_sub : Sigma ⊆ S := Finset.filter_subset _ _
    have hD_sub : descriptionOf S Sigma ⊆ Γ := by
      intro χ hχ
      rcases mem_descriptionOf_iff.mp hχ with hmem | ⟨ψ, hψS, hψn, rfl⟩
      · exact (Finset.mem_filter.mp hmem).2
      · have hψ_nmem : ψ ∉ Γ := fun hψΓ ↦ hψn (Finset.mem_filter.mpr ⟨hψS, hψΓ⟩)
        exact (hΓmcs.neg_mem_iff hL ψ).mpr hψ_nmem
    have hD_cons : IsConsistent L (descriptionOf S Sigma) := fun ⟨l, hl, hbot⟩ ↦
      hΓmcs.1 ⟨l, fun χ hχ ↦ hD_sub (hl χ hχ), hbot⟩
    let w : LabelWorld L S := ⟨Sigma, hSigma_sub, hD_cons⟩
    have heq_S : ∀ ψ ∈ (S : Set (ModalFormula K)), ψ ∈ Γ ↔ ψ ∈ (chosenMCS L S w).1 := by
      intro ψ hψS
      have hw_sub := descriptionOf_subset_chosenMCS L S w
      have hw_mcs := (chosenMCS L S w).2
      constructor
      · intro hψΓ
        exact hw_sub (mem_descriptionOf_iff.mpr (Or.inl (Finset.mem_filter.mpr ⟨hψS, hψΓ⟩)))
      · intro hψw
        by_contra hψnΓ
        have hψnSigma : ψ ∉ Sigma := fun hmem ↦ hψnΓ (Finset.mem_filter.mp hmem).2
        have hneg : ψ.neg ∈ (chosenMCS L S w).1 :=
          hw_sub (mem_descriptionOf_iff.mpr (Or.inr ⟨ψ, hψS, hψnSigma, rfl⟩))
        exact (hw_mcs.neg_mem_iff hL ψ).mp hneg hψw
    have hγ_iff := mem_mcs_iff_propEval_of_isBoolCombination hL hΓmcs hγ
      (chosenMCS L S w).2 heq_S
    have hγ_in_Γ : γ ∈ Γ := hγ_iff.mpr (hall w)
    exact (hΓmcs.neg_mem_iff hL γ).mp (hΓsub rfl) hγ_in_Γ
  · intro hγL w
    exact (chosenMCS L S w).2.mem_of_mem_logic hL hγL

/-- Specialization of `lewis_lemma4` to the finite subformula set `φ.subformulaList.toFinset`
($\mathrm{Sub}(\varphi)$). -/
theorem lewis_lemma4_subformulas {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (φ : ModalFormula K) {γ : ModalFormula K}
    (hγ : IsBoolCombination
      (by classical exact (φ.subformulaList.toFinset : Set (ModalFormula K))) γ) :
    (∀ w : LabelWorld L (by classical exact φ.subformulaList.toFinset),
      γ ∈ (chosenMCS L (by classical exact φ.subformulaList.toFinset) w).1) ↔ γ ∈ L := by
  classical
  exact lewis_lemma4 hL φ.subformulaList.toFinset hγ

/-- Canonical conjunction label $\lambda_D = \bigwedge_{\chi \in D} \chi$ of a description
`descriptionOf S Sigma`, using `S.toList` for the canonical enumeration of `S`. -/
noncomputable def descConj {K : Type*} (S Sigma : Finset (ModalFormula K)) : ModalFormula K :=
  let _ := Classical.propDecidable
  ModalFormula.conjList
    (S.toList.filter (fun ψ ↦ decide (ψ ∈ Sigma)) ++
      (S.toList.filter (fun ψ ↦ decide (ψ ∉ Sigma))).map ModalFormula.neg)

/-- Definitional expansion of `Papers.«arxiv-2305.08605».descConj`. -/
lemma descConj_def {K : Type*} (S Sigma : Finset (ModalFormula K)) :
    descConj S Sigma =
      let _ := Classical.propDecidable
      ModalFormula.conjList
        (S.toList.filter (fun ψ ↦ decide (ψ ∈ Sigma)) ++
          (S.toList.filter (fun ψ ↦ decide (ψ ∉ Sigma))).map ModalFormula.neg) := by rfl

/-- Each conjunction label `descConj S Sigma` is a Boolean combination of formulas in `S`. -/
theorem isBoolCombination_descConj {K : Type*} (S Sigma : Finset (ModalFormula K)) :
    IsBoolCombination (S : Set (ModalFormula K)) (descConj S Sigma) := by
  classical
  refine isBoolCombination_conjList fun χ hχ ↦ ?_
  rw [List.mem_append] at hχ
  rcases hχ with hpos | hneg
  · have hmem := (List.mem_filter.mp hpos).1
    exact .base (Finset.mem_toList.mp hmem)
  · rcases List.mem_map.mp hneg with ⟨ψ, hψ, rfl⟩
    have hmem := (List.mem_filter.mp hψ).1
    exact .neg (.base (Finset.mem_toList.mp hmem))

private lemma mem_mcs_conjList_iff {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ) (l : List (ModalFormula K)) :
    ModalFormula.conjList l ∈ Γ ↔ ∀ χ ∈ l, χ ∈ Γ := by
  induction l with
  | nil => simp [hΓ.top_mem hL]
  | cons a tl ih =>
    simp only [ModalFormula.conjList_cons, hΓ.and_mem_iff hL, ih, List.mem_cons]
    exact ⟨fun ⟨ha, htl⟩ χ hχ ↦ hχ.elim (fun e ↦ e ▸ ha) (htl χ),
      fun h ↦ ⟨h a (Or.inl rfl), fun χ hχ ↦ h χ (Or.inr hχ)⟩⟩

private lemma mem_mcs_disjList_iff {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    {Γ : Set (ModalFormula K)} (hΓ : IsMCS L Γ) (l : List (ModalFormula K)) :
    ModalFormula.disjList l ∈ Γ ↔ ∃ χ ∈ l, χ ∈ Γ := by
  induction l with
  | nil => simp [hΓ.bot_notMem hL]
  | cons a tl ih =>
    simp only [ModalFormula.disjList_cons, hΓ.or_mem_iff hL, ih, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Or.inl rfl, ha⟩) fun ⟨χ, hχ, hΓ⟩ ↦ ⟨χ, Or.inr hχ, hΓ⟩,
      fun ⟨χ, hχ, hΓ⟩ ↦ hχ.elim (fun e ↦ Or.inl (e ▸ hΓ)) fun htl ↦ Or.inr ⟨χ, htl, hΓ⟩⟩

/-- For any two worlds `w, u : LabelWorld L S`, `descConj S w.1 ∈ (chosenMCS L S u).1 ↔ u = w`.
-/
theorem descConj_mem_chosenMCS_iff {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (S : Finset (ModalFormula K)) (w u : LabelWorld L S) :
    descConj S w.1 ∈ (chosenMCS L S u).1 ↔ u = w := by
  classical
  have hu_sub := descriptionOf_subset_chosenMCS L S u
  have hu_mcs := (chosenMCS L S u).2
  change ModalFormula.conjList _ ∈ (chosenMCS L S u).1 ↔ u = w
  rw [mem_mcs_conjList_iff hL hu_mcs]
  constructor
  · intro hall
    apply Subtype.ext
    refine (unique_description_of_mem_labelWorld hL u w.2.1 ?_).symm
    intro χ hχ
    rcases mem_descriptionOf_iff.mp hχ with hmem | ⟨ψ, hψS, hψn, rfl⟩
    · have hwS : χ ∈ S := w.2.1 hmem
      exact hall χ (List.mem_append_left _ (List.mem_filter.mpr
        ⟨Finset.mem_toList.mpr hwS, by simp [hmem]⟩))
    · exact hall ψ.neg (List.mem_append_right _ (List.mem_map.mpr
        ⟨ψ, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hψS, by simp [hψn]⟩, rfl⟩))
  · rintro rfl χ hχ
    rw [List.mem_append] at hχ
    rcases hχ with hpos | hneg
    · obtain ⟨_, hmem⟩ := List.mem_filter.mp hpos
      have hχw : χ ∈ u.1 := by simpa using hmem
      exact hu_sub (mem_descriptionOf_iff.mpr (Or.inl hχw))
    · rcases List.mem_map.mp hneg with ⟨ψ, hψ, rfl⟩
      obtain ⟨hψS, hψn⟩ := List.mem_filter.mp hψ
      have hψn' : ψ ∉ u.1 := by simpa using hψn
      exact hu_sub (mem_descriptionOf_iff.mpr (Or.inr ⟨ψ, Finset.mem_toList.mp hψS, hψn', rfl⟩))

/-- Finite disjunction label $\lambda_A = \bigvee_{w \in A} \lambda_{D_w}$, defaulting to
$\bot$ when $A = \varnothing$. -/
noncomputable def labelOfSet {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) (A : Set (LabelWorld L S)) : ModalFormula K := by
  classical
  let _ : Fintype (LabelWorld L S) := Fintype.ofFinite _
  let ws : List (LabelWorld L S) := (Finset.univ.filter (fun w : LabelWorld L S ↦ w ∈ A)).toList
  exact ModalFormula.disjList (ws.map (fun w ↦ descConj S w.1))

/-- Definitional characterization of `labelOfSet ∅`: $\lambda_\varnothing = \bot$. -/
theorem labelOfSet_empty {K : Type*} (L : Set (ModalFormula K)) (S : Finset (ModalFormula K)) :
    labelOfSet L S ∅ = ModalFormula.bot := by
  classical
  simp [labelOfSet]

/-- Every disjunction label `labelOfSet L S A` is a Boolean combination of formulas in `S`. -/
theorem isBoolCombination_labelOfSet {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) (A : Set (LabelWorld L S)) :
    IsBoolCombination (S : Set (ModalFormula K)) (labelOfSet L S A) := by
  classical
  refine isBoolCombination_disjList fun χ hχ ↦ ?_
  rcases List.mem_map.mp hχ with ⟨w, _, rfl⟩
  exact isBoolCombination_descConj S w.1

/-- Restricted proof set of `labelOfSet L S A` equals `A`:
$|\lambda_A|_S = A$. -/
theorem restrictedProofSet_labelOfSet {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (S : Finset (ModalFormula K)) (A : Set (LabelWorld L S)) :
    restrictedProofSet L S (labelOfSet L S A) = A := by
  classical
  ext u
  let _ : Fintype (LabelWorld L S) := Fintype.ofFinite _
  rw [mem_restrictedProofSet_iff]
  change ModalFormula.disjList _ ∈ (chosenMCS L S u).1 ↔ u ∈ A
  rw [mem_mcs_disjList_iff hL (chosenMCS L S u).2]
  constructor
  · rintro ⟨χ, hχ, hχu⟩
    rcases List.mem_map.mp hχ with ⟨w, hw, rfl⟩
    have huw : u = w := (descConj_mem_chosenMCS_iff hL S w u).mp hχu
    subst huw
    have hw_mem := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
    simpa using hw_mem
  · intro huA
    refine ⟨descConj S u.1, List.mem_map.mpr ⟨u, Finset.mem_toList.mpr ?_, rfl⟩,
      (descConj_mem_chosenMCS_iff hL S u u).mpr rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simpa using huA⟩

/-- Lewis's finite label neighborhood frame $F_S = (W_S, \bm{\Box}_S)$ where
$\bm{\Box}_S A = |\Box \lambda_A|_S$. -/
noncomputable def labelFrame {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) : NeighborhoodFrame (LabelWorld L S) where
  box A := restrictedProofSet L S (labelOfSet L S A).box

/-- Definitional expansion of `Papers.«arxiv-2305.08605».labelFrame`. -/
lemma labelFrame_box_def {K : Type*} (L : Set (ModalFormula K)) (S : Finset (ModalFormula K))
    (A : Set (LabelWorld L S)) :
    (labelFrame L S).box A = restrictedProofSet L S (labelOfSet L S A).box := by rfl

/-- Lewis's restricted valuation $V_S(p) = |p|_S$. -/
noncomputable def labelVal {K : Type*} (L : Set (ModalFormula K))
    (S : Finset (ModalFormula K)) (k : K) : Set (LabelWorld L S) :=
  restrictedProofSet L S (.var k)

/-- Definitional expansion of `Papers.«arxiv-2305.08605».labelVal`. -/
lemma labelVal_def {K : Type*} (L : Set (ModalFormula K)) (S : Finset (ModalFormula K)) (k : K) :
    labelVal L S k = restrictedProofSet L S (.var k) := by rfl

/-- Lewis's label-step lemma: if $\psi$ is a Boolean combination of formulas in $S$ and
$|\psi|_{M_S} = |\psi|_S$, then $|\Box\psi|_{M_S} = |\Box\psi|_S$ on
`(labelFrame L S, labelVal L S)`. Passing from $\vdash_L \Box\psi \leftrightarrow
\Box\lambda_{|\psi|_S}$ to membership in every $\Gamma_D \in W_S$ holds directly by $L$-MCS
deductive closure (`IsMCS.mem_of_mem_logic`) without invoking the restricted direction of
`lewis_lemma4`. -/
theorem lewis_lemma7 {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (S : Finset (ModalFormula K)) {ψ : ModalFormula K}
    (hψ_bool : IsBoolCombination (S : Set (ModalFormula K)) ψ)
    (hψ_eq : ψ.nbhdTruthSet (labelFrame L S) (labelVal L S) = restrictedProofSet L S ψ) :
    ψ.box.nbhdTruthSet (labelFrame L S) (labelVal L S) = restrictedProofSet L S ψ.box := by
  rw [ModalFormula.nbhdTruthSet_box, hψ_eq, labelFrame_box_def]
  let A := restrictedProofSet L S ψ
  have hlam_eq : restrictedProofSet L S (labelOfSet L S A) = A :=
    restrictedProofSet_labelOfSet hL S A
  have hall_iff : ∀ w : LabelWorld L S,
      ψ.iff (labelOfSet L S A) ∈ (chosenMCS L S w).1 := by
    intro w
    have hw_mcs := (chosenMCS L S w).2
    rw [ModalFormula.iff_def, hw_mcs.and_mem_iff hL, hw_mcs.nbhdImp_mem_iff hL,
      hw_mcs.nbhdImp_mem_iff hL]
    have hmem_iff := Set.ext_iff.mp hlam_eq w
    simp only [mem_restrictedProofSet_iff, A] at hmem_iff
    exact ⟨fun h ↦ hmem_iff.mpr h, fun h ↦ hmem_iff.mp h⟩
  have hbool_iff : IsBoolCombination (S : Set (ModalFormula K)) (ψ.iff (labelOfSet L S A)) :=
    hψ_bool.iff (isBoolCombination_labelOfSet L S A)
  have hL_iff : ψ.iff (labelOfSet L S A) ∈ L := (lewis_lemma4 hL S hbool_iff).mp hall_iff
  have hL_box_iff : ψ.box.iff (labelOfSet L S A).box ∈ L := hL.re hL_iff
  ext w
  have hw_mcs := (chosenMCS L S w).2
  have hmem_mcs : ψ.box.iff (labelOfSet L S A).box ∈ (chosenMCS L S w).1 :=
    hw_mcs.mem_of_mem_logic hL hL_box_iff
  rw [ModalFormula.iff_def, hw_mcs.and_mem_iff hL, hw_mcs.nbhdImp_mem_iff hL,
    hw_mcs.nbhdImp_mem_iff hL] at hmem_mcs
  simp only [mem_restrictedProofSet_iff]
  exact ⟨fun h ↦ hmem_mcs.2 h, fun h ↦ hmem_mcs.1 h⟩

/-- Specialization of `lewis_lemma7` to the finite subformula set `φ.subformulaList.toFinset`
($\mathrm{Sub}(\varphi)$). -/
theorem lewis_lemma7_subformulas {K : Type*} {L : Set (ModalFormula K)} (hL : IsClosed L)
    (φ : ModalFormula K) {ψ : ModalFormula K}
    (hψ_bool : IsBoolCombination
      (by classical exact (φ.subformulaList.toFinset : Set (ModalFormula K))) ψ)
    (hψ_eq : ψ.nbhdTruthSet
      (labelFrame L (by classical exact φ.subformulaList.toFinset))
      (labelVal L (by classical exact φ.subformulaList.toFinset)) =
      restrictedProofSet L (by classical exact φ.subformulaList.toFinset) ψ) :
    ψ.box.nbhdTruthSet
      (labelFrame L (by classical exact φ.subformulaList.toFinset))
      (labelVal L (by classical exact φ.subformulaList.toFinset)) =
      restrictedProofSet L (by classical exact φ.subformulaList.toFinset) ψ.box := by
  classical
  exact lewis_lemma7 hL φ.subformulaList.toFinset hψ_bool hψ_eq

/-- Explicit witness showing the exact scope boundary of the `→` direction of `lewis_lemma4`: when
a modal formula $\gamma \notin \mathrm{IsBoolCombination}\; S$ (even $\gamma = \Box \top$ over
minimal logic $\mathrm{E}$ and $S = \{p_0\}$), there exist valid choices of $L$-MCS extensions
$\Gamma_D \supseteq D$ for all consistent descriptions $D$ such that $\gamma \in \Gamma_D$ for
every $\Gamma_D \in W_S$ while $\gamma \notin L$. -/
theorem not_lewis_lemma4_outside_subformula :
    let L : Set (ModalFormula ℕ) := logicE ℕ
    let S : Finset (ModalFormula ℕ) := {.var 0}
    let γ : ModalFormula ℕ := ModalFormula.top.box
    ∃ (chooseMCS : LabelWorld L S → MCS L),
      (∀ w, descriptionOf S w.1 ⊆ (chooseMCS w).1) ∧
      (∀ w, γ ∈ (chooseMCS w).1) ∧
      γ ∉ L := by
  classical
  let L : Set (ModalFormula ℕ) := logicE ℕ
  let S : Finset (ModalFormula ℕ) := {.var 0}
  let γ : ModalFormula ℕ := ModalFormula.top.box
  let F_top : NeighborhoodFrame Bool := ⟨fun _ ↦ Set.univ⟩
  let F_bot : NeighborhoodFrame Bool := ⟨fun _ ↦ ∅⟩
  have hγ_not_L : γ ∉ L := by
    intro hmem
    have hval := nbhdValidOnFrame_of_mem_ofAxioms (F := F_bot) (fun _ h ↦ False.elim h) hmem
    have htrue := hval (fun _ ↦ ∅) true
    simp only [γ, ModalFormula.nbhdSatisfies_box, F_bot] at htrue
    exact htrue
  have hcons_ext : ∀ (w : LabelWorld L S), IsConsistent L (insert γ (descriptionOf S w.1)) := by
    intro ⟨Sigma, hSigmaS, _⟩ ⟨l, hl, hbot⟩
    let V : ℕ → Set Bool := fun k ↦ if ModalFormula.var k ∈ Sigma then Set.univ else ∅
    have hval := nbhdValidOnFrame_of_mem_ofAxioms (F := F_top) (fun _ h ↦ False.elim h) hbot V true
    have hconj : (ModalFormula.conjList l).NbhdSatisfies F_top V true := by
      rw [ModalFormula.nbhdSatisfies_conjList]
      intro χ hχ
      rcases Set.mem_insert_iff.mp (hl χ hχ) with rfl | hdesc
      · simp [γ, F_top]
      · rcases mem_descriptionOf_iff.mp hdesc with hmem | ⟨ψ, hψS, hψn, rfl⟩
        · have hχ_eq : χ = .var 0 := by simpa [S] using hSigmaS hmem
          subst hχ_eq
          simp [V, hmem]
        · have hψ_eq : ψ = .var 0 := by simpa [S] using hψS
          subst hψ_eq
          simp [V, hψn]
    exact (ModalFormula.nbhdSatisfies_nbhdImp.mp hval) hconj
  refine ⟨fun w ↦
      let hex := exists_mcs_superset (hcons_ext w)
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩,
    fun w ↦
      (Set.subset_insert γ _).trans (Classical.choose_spec (exists_mcs_superset (hcons_ext w))).1,
    fun w ↦
      (Classical.choose_spec (exists_mcs_superset (hcons_ext w))).1 (Set.mem_insert _ _),
    hγ_not_L⟩

end Papers.arxiv_2305_08605
