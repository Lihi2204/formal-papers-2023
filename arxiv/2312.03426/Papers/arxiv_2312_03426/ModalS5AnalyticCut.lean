module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tim S. Lyon, Agata Ciabattoni, Didier Galmiche, Marianna Girlando, Dominique Larchey-Wendling,
Daniel Méry, Nicola Olivetti, and Revantha Ramanayake, "Internal and External Calculi: Ordering
the Jungle without Being Lost in Translations", arXiv:2312.03426 (published DOI
10.18778/0138-0680.2025.02), https://arxiv.org/abs/2312.03426. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2312_03426.ModalS5LabeledHyper

/-!
# Modal Logic S5: Cut-Free Hypersequents to Sequents with Analytic Cuts

This module formalizes Sections 2.2 and 3.2 of Lyon et al. (`arXiv:2312.03426v2`):

- Boxed multisets (`boxMultiset`), sequent and hypersequent subformula closures
  (`subformulasOfSeq`, `subformulasOfHyper`).
- The Gentzen sequent calculus $\mathsf{S(S5)}$ (`SS5Deriv`) with rule $(5)$ and cuts restricted to
  a cut-formula set $\Phi$, together with genuine analytic-cut derivations (`SS5AnalyticDeriv`) and
  soundness (`SS5Deriv.sound`).
- The cut-free hypersequent calculus $\mathsf{H(S5')}$ (`HS5Deriv`) with single-formula rule
  $(s5')$, derivation of the multiset $(s5')$ rule (`HS5Deriv.s5'Multiset`) and axiom $5$
  (`HS5Deriv.axiomFive`), and soundness (`HS5Deriv.sound`).
- The Section 3.2 syntactic translation (`HS5Deriv.toSS5AnalyticDeriv`) converting any cut-free
  $\mathsf{H(S5')}$ derivation of a single-component hypersequent $\Gamma \Rightarrow \Delta$ into
  an $\mathsf{S(S5)}$ derivation with analytic cuts only, yielding an analytic-cut sequent proof of
  axiom $5$ (`SS5AnalyticDeriv.axiomFive`).

## Main declarations

- `Papers.arxiv_2312_03426.boxMultiset`, `Papers.arxiv_2312_03426.subformulasOfSeq`,
  `Papers.arxiv_2312_03426.subformulasOfHyper`.
- `Papers.arxiv_2312_03426.SS5Deriv`, `Papers.arxiv_2312_03426.SS5AnalyticDeriv`,
  `Papers.arxiv_2312_03426.SS5Deriv.mono`, `Papers.arxiv_2312_03426.SS5Deriv.sound`.
- `Papers.arxiv_2312_03426.HS5Deriv`, `Papers.arxiv_2312_03426.HS5Deriv.idFormula`,
  `Papers.arxiv_2312_03426.HS5Deriv.s5'Multiset`, `Papers.arxiv_2312_03426.HS5Deriv.axiomFive`,
  `Papers.arxiv_2312_03426.HS5Deriv.sound`,
  `Papers.arxiv_2312_03426.HS5Deriv.toSS5AnalyticDeriv`,
  `Papers.arxiv_2312_03426.SS5AnalyticDeriv.axiomFive`.

## Source correspondence

- `main_BSL.tex` (§2.2, lines 680–845; commented-out §3.2, lines 2274–2361): `SS5Deriv`,
  `SS5AnalyticDeriv`, `HS5Deriv`, `HS5Deriv.s5'Multiset`, `HS5Deriv.toSS5AnalyticDeriv`.

## Formalization Notes

- Section 3.2 (`main_BSL.tex:2274-2361`, hypersequent-to-sequent translation with analytic cuts)
  is enclosed in a `\begin{comment}...\end{comment}` block in the compiled `arXiv:2312.03426v2`
  TeX source and is formalized here in full. Both `SS5Deriv` and `HS5Deriv` use the primitive
  propositional connectives `{bot, or, and, imp}` and rules `{id, botL, orL, orR, andL, andR, impL,
  impR}` from `S(CL)` (`main_BSL.tex:680-755`).
-/

public section

namespace Papers.arxiv_2312_03426

universe u w

/-- Prefix every formula in a multiset $\Gamma$ with $\Box$. -/
def boxMultiset {P : Type u} (Γ : Multiset (S5Formula P)) : Multiset (S5Formula P) :=
  Γ.map S5Formula.box

/-- Definitional expansion of `boxMultiset`. -/
lemma boxMultiset_def {P : Type u} (Γ : Multiset (S5Formula P)) :
    boxMultiset Γ = Γ.map S5Formula.box := by rfl

/-- Boxing the empty multiset yields the empty multiset. -/
@[simp, grind =]
theorem boxMultiset_zero {P : Type u} : boxMultiset (0 : Multiset (S5Formula P)) = 0 := by rfl

/-- Boxing a cons multiset prepends $\Box A$. -/
@[simp, grind =]
theorem boxMultiset_cons {P : Type u} (A : S5Formula P) (Γ : Multiset (S5Formula P)) :
    boxMultiset (A ::ₘ Γ) = A.box ::ₘ boxMultiset Γ := Multiset.map_cons _ _ _

/-- Boxing distributes over multiset addition. -/
@[simp, grind =]
theorem boxMultiset_add {P : Type u} (Γ₁ Γ₂ : Multiset (S5Formula P)) :
    boxMultiset (Γ₁ + Γ₂) = boxMultiset Γ₁ + boxMultiset Γ₂ := Multiset.map_add _ _ _

/-- Boxing a singleton multiset yields `{A.box}`. -/
@[simp, grind =]
theorem boxMultiset_singleton {P : Type u} (A : S5Formula P) :
    boxMultiset ({A} : Multiset (S5Formula P)) = {A.box} := Multiset.map_singleton _ _

/-- Subformulas of all formulas occurring in a Gentzen sequent $\Gamma \Rightarrow \Delta$. -/
def subformulasOfSeq {P : Type u} (s : S5Seq P) : Set (S5Formula P) :=
  {B | (∃ A ∈ s.1, B ∈ A.subformulas) ∨ (∃ A ∈ s.2, B ∈ A.subformulas)}

/-- Definitional expansion of `subformulasOfSeq`. -/
lemma subformulasOfSeq_def {P : Type u} (s : S5Seq P) :
    subformulasOfSeq s =
      {B | (∃ A ∈ s.1, B ∈ A.subformulas) ∨ (∃ A ∈ s.2, B ∈ A.subformulas)} := by rfl

/-- Membership characterization for `subformulasOfSeq`. -/
@[simp, grind =]
theorem mem_subformulasOfSeq_iff {P : Type u} {s : S5Seq P} {B : S5Formula P} :
    B ∈ subformulasOfSeq s ↔
      (∃ A ∈ s.1, B ∈ A.subformulas) ∨ (∃ A ∈ s.2, B ∈ A.subformulas) := Iff.rfl

/-- Subformulas of all formulas occurring in a hypersequent $H$. -/
def subformulasOfHyper {P : Type u} (H : S5HyperSeq P) : Set (S5Formula P) :=
  {B | ∃ s ∈ H, B ∈ subformulasOfSeq s}

/-- Definitional expansion of `subformulasOfHyper`. -/
lemma subformulasOfHyper_def {P : Type u} (H : S5HyperSeq P) :
    subformulasOfHyper H = {B | ∃ s ∈ H, B ∈ subformulasOfSeq s} := by rfl

/-- Membership characterization for `subformulasOfHyper`. -/
@[simp, grind =]
theorem mem_subformulasOfHyper_iff {P : Type u} {H : S5HyperSeq P} {B : S5Formula P} :
    B ∈ subformulasOfHyper H ↔ ∃ s ∈ H, B ∈ subformulasOfSeq s := Iff.rfl

/-- Gentzen sequent calculus $\mathsf{S(S5)}$ with rule $(5)$ and cuts restricted to `Φ`. -/
inductive SS5Deriv {P : Type u} (Φ : Set (S5Formula P)) : S5Seq P → Type u where
  /-- Identity leaf `(id)` on atom `p`. -/
  | id (p : P) (Γ Δ : Multiset (S5Formula P)) : SS5Deriv Φ (.atom p ::ₘ Γ, .atom p ::ₘ Δ)
  /-- Falsum left leaf `(\bot_l)`. -/
  | botL (Γ Δ : Multiset (S5Formula P)) : SS5Deriv Φ (.bot ::ₘ Γ, Δ)
  /-- Left disjunction rule `(\lor_l)`. -/
  | orL (A B) (Γ Δ) : SS5Deriv Φ (A ::ₘ Γ, Δ) → SS5Deriv Φ (B ::ₘ Γ, Δ) →
      SS5Deriv Φ (A.or B ::ₘ Γ, Δ)
  /-- Right disjunction rule `(\lor_r)`. -/
  | orR (A B) (Γ Δ) : SS5Deriv Φ (Γ, A ::ₘ B ::ₘ Δ) → SS5Deriv Φ (Γ, A.or B ::ₘ Δ)
  /-- Left conjunction rule `(\land_l)`. -/
  | andL (A B) (Γ Δ) : SS5Deriv Φ (A ::ₘ B ::ₘ Γ, Δ) → SS5Deriv Φ (A.and B ::ₘ Γ, Δ)
  /-- Right conjunction rule `(\land_r)`. -/
  | andR (A B) (Γ Δ) : SS5Deriv Φ (Γ, A ::ₘ Δ) → SS5Deriv Φ (Γ, B ::ₘ Δ) →
      SS5Deriv Φ (Γ, A.and B ::ₘ Δ)
  /-- Left implication rule `(→L)`. -/
  | impL (A B) (Γ Δ) : SS5Deriv Φ (Γ, A ::ₘ Δ) → SS5Deriv Φ (B ::ₘ Γ, Δ) →
      SS5Deriv Φ (A.imp B ::ₘ Γ, Δ)
  /-- Right implication rule `(→R)`. -/
  | impR (A B) (Γ Δ) : SS5Deriv Φ (A ::ₘ Γ, B ::ₘ Δ) → SS5Deriv Φ (Γ, A.imp B ::ₘ Δ)
  /-- Left weakening rule `(wkL)`. -/
  | wkL (A) (Γ Δ) : SS5Deriv Φ (Γ, Δ) → SS5Deriv Φ (A ::ₘ Γ, Δ)
  /-- Right weakening rule `(wkR)`. -/
  | wkR (A) (Γ Δ) : SS5Deriv Φ (Γ, Δ) → SS5Deriv Φ (Γ, A ::ₘ Δ)
  /-- Left contraction rule `(ctrL)`. -/
  | ctrL (A) (Γ Δ) : SS5Deriv Φ (A ::ₘ A ::ₘ Γ, Δ) → SS5Deriv Φ (A ::ₘ Γ, Δ)
  /-- Right contraction rule `(ctrR)`. -/
  | ctrR (A) (Γ Δ) : SS5Deriv Φ (Γ, A ::ₘ A ::ₘ Δ) → SS5Deriv Φ (Γ, A ::ₘ Δ)
  /-- Modal reflexivity rule `(T)`. -/
  | ruleT (A) (Γ Δ) : SS5Deriv Φ (A ::ₘ Γ, Δ) → SS5Deriv Φ (A.box ::ₘ Γ, Δ)
  /-- Modal $\mathsf{S4}$ rule `(4)`. -/
  | rule4 (A) (Γ) : SS5Deriv Φ (boxMultiset Γ, {A}) → SS5Deriv Φ (boxMultiset Γ, {A.box})
  /-- Modal $\mathsf{S5}$ rule `(5)`. -/
  | rule5 (A) (Γ Δ) : SS5Deriv Φ (boxMultiset Γ, A ::ₘ boxMultiset Δ) →
      SS5Deriv Φ (boxMultiset Γ, A.box ::ₘ boxMultiset Δ)
  /-- Cut rule `(cut)` restricted to cut formulas `C ∈ Φ`. -/
  | cut (C) (hC : C ∈ Φ) (Γ Δ) : SS5Deriv Φ (Γ, C ::ₘ Δ) → SS5Deriv Φ (C ::ₘ Γ, Δ) →
      SS5Deriv Φ (Γ, Δ)

/-- Sequent derivations in $\mathsf{S(S5)}$ with genuine analytic cuts. -/
abbrev SS5AnalyticDeriv {P : Type u} (s : S5Seq P) : Type u := SS5Deriv (subformulasOfSeq s) s

namespace SS5Deriv

variable {P : Type u}

/-- Monotonicity of cut-formula bounds in `SS5Deriv`. -/
def mono {Φ Ψ : Set (S5Formula P)} (h : Φ ⊆ Ψ) : ∀ {s : S5Seq P}, SS5Deriv Φ s → SS5Deriv Ψ s
  | _, .id p Γ Δ => .id p Γ Δ | _, .botL Γ Δ => .botL Γ Δ
  | _, .orL A B Γ Δ d₁ d₂ => .orL A B Γ Δ (d₁.mono h) (d₂.mono h)
  | _, .orR A B Γ Δ d => .orR A B Γ Δ (d.mono h)
  | _, .andL A B Γ Δ d => .andL A B Γ Δ (d.mono h)
  | _, .andR A B Γ Δ d₁ d₂ => .andR A B Γ Δ (d₁.mono h) (d₂.mono h)
  | _, .impL A B Γ Δ d₁ d₂ => .impL A B Γ Δ (d₁.mono h) (d₂.mono h)
  | _, .impR A B Γ Δ d => .impR A B Γ Δ (d.mono h) | _, .wkL A Γ Δ d => .wkL A Γ Δ (d.mono h)
  | _, .wkR A Γ Δ d => .wkR A Γ Δ (d.mono h) | _, .ctrL A Γ Δ d => .ctrL A Γ Δ (d.mono h)
  | _, .ctrR A Γ Δ d => .ctrR A Γ Δ (d.mono h) | _, .ruleT A Γ Δ d => .ruleT A Γ Δ (d.mono h)
  | _, .rule4 A Γ d => .rule4 A Γ (d.mono h) | _, .rule5 A Γ Δ d => .rule5 A Γ Δ (d.mono h)
  | _, .cut C hC Γ Δ d₁ d₂ => .cut C (h hC) Γ Δ (d₁.mono h) (d₂.mono h)

/-- Soundness of $\mathsf{S(S5)}$ with respect to simplified $\mathsf{S5}$ semantics. -/
theorem sound {Φ : Set (S5Formula P)} {s : S5Seq P} (d : SS5Deriv Φ s) :
    ∀ (W : Type w) (V : P → Set W) (w : W), H5Deriv.seqHoldsAt V w s := by
  intro W V
  classical
  induction d with
  | id p _ _ =>
    intro _
    rw [H5Deriv.seqHoldsAt_iff]
    exact fun hΓ ↦ ⟨.atom p, Multiset.mem_cons_self _ _, hΓ _ (Multiset.mem_cons_self _ _)⟩
  | botL _ _ =>
    intro _
    rw [H5Deriv.seqHoldsAt_iff]
    exact fun hΓ ↦ False.elim (hΓ _ (Multiset.mem_cons_self _ _))
  | orL _ _ _ _ _ _ ih₁ ih₂ => exact fun w ↦ H5Deriv.seqHoldsAt_orL (ih₁ w) (ih₂ w)
  | orR _ _ _ _ _ ih => exact fun w ↦ H5Deriv.seqHoldsAt_orR (ih w)
  | andL _ _ _ _ _ ih => exact fun w ↦ H5Deriv.seqHoldsAt_andL (ih w)
  | andR _ _ _ _ _ _ ih₁ ih₂ => exact fun w ↦ H5Deriv.seqHoldsAt_andR (ih₁ w) (ih₂ w)
  | impL _ _ _ _ _ _ ih₁ ih₂ => exact fun w ↦ H5Deriv.seqHoldsAt_impL (ih₁ w) (ih₂ w)
  | impR _ _ _ _ _ ih => exact fun w ↦ H5Deriv.seqHoldsAt_impR (ih w)
  | wkL _ _ _ _ ih =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    have hih := H5Deriv.seqHoldsAt_iff.mp (ih w)
    exact fun hΓ ↦ hih fun C hC ↦ hΓ C (Multiset.mem_cons_of_mem hC)
  | wkR _ _ _ _ ih =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    intro hΓ
    obtain ⟨C, hC, hCw⟩ := H5Deriv.seqHoldsAt_iff.mp (ih w) hΓ
    exact ⟨C, Multiset.mem_cons_of_mem hC, hCw⟩
  | ctrL A _ _ _ ih =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    have hih := H5Deriv.seqHoldsAt_iff.mp (ih w)
    refine fun hΓ ↦ hih fun C hC ↦ ?_
    rcases Multiset.mem_cons.mp hC with hCA | hC'
    · exact hCA ▸ hΓ A (Multiset.mem_cons_self _ _)
    · exact hΓ C hC'
  | ctrR A _ _ _ ih =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    intro hΓ
    obtain ⟨C, hC, hCw⟩ := H5Deriv.seqHoldsAt_iff.mp (ih w) hΓ
    rcases Multiset.mem_cons.mp hC with hCA | hC'
    · exact ⟨A, Multiset.mem_cons_self _ _, hCA ▸ hCw⟩
    · exact ⟨C, hC', hCw⟩
  | ruleT A _ _ _ ih =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    have hih := H5Deriv.seqHoldsAt_iff.mp (ih w)
    refine fun hΓ ↦ hih fun C hC ↦ ?_
    rcases Multiset.mem_cons.mp hC with hCA | hC'
    · exact hCA ▸ hΓ A.box (Multiset.mem_cons_self _ _) w
    · exact hΓ C (Multiset.mem_cons_of_mem hC')
  | rule4 A _ _ ih =>
    intro _
    rw [H5Deriv.seqHoldsAt_iff]
    intro hΓ
    refine ⟨A.box, Multiset.mem_singleton_self _, fun u ↦ ?_⟩
    obtain ⟨B, hB, hBu⟩ := H5Deriv.seqHoldsAt_iff.mp (ih u) fun C hC ↦ by
      obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hC
      exact hΓ D.box (Multiset.mem_map_of_mem _ hD)
    rw [Multiset.mem_singleton] at hB
    exact hB ▸ hBu
  | rule5 A _ _ _ ih =>
    intro _
    rw [H5Deriv.seqHoldsAt_iff]
    intro hΓ
    by_cases hboxA : ∀ u : W, A.SimplifiedSatisfies V u
    · exact ⟨A.box, Multiset.mem_cons_self _ _, hboxA⟩
    · push Not at hboxA
      obtain ⟨u, hnotAu⟩ := hboxA
      obtain ⟨B, hB, hBu⟩ := H5Deriv.seqHoldsAt_iff.mp (ih u) fun C hC ↦ by
        obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hC
        exact hΓ D.box (Multiset.mem_map_of_mem _ hD)
      rcases Multiset.mem_cons.mp hB with hBA | hBΔ
      · exact False.elim (hnotAu (hBA ▸ hBu))
      · obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hBΔ
        exact ⟨D.box, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hD), hBu⟩
  | cut _ _ _ _ _ _ ih₁ ih₂ =>
    intro w
    rw [H5Deriv.seqHoldsAt_iff]
    intro hΓ
    obtain ⟨B, hB, hBw⟩ := H5Deriv.seqHoldsAt_iff.mp (ih₁ w) hΓ
    rcases Multiset.mem_cons.mp hB with hBC | hBΔ
    · have hih₂ := H5Deriv.seqHoldsAt_iff.mp (ih₂ w)
      exact hih₂ fun D hD ↦ by
        rcases Multiset.mem_cons.mp hD with hDC | hDΓ
        exacts [hDC ▸ hBC ▸ hBw, hΓ D hDΓ]
    · exact ⟨B, hBΔ, hBw⟩

end SS5Deriv

/-- Cut-free hypersequent calculus $\mathsf{H(S5')}$ from commented-out Section 3.2
(`main_BSL.tex:2274-2361`). -/
inductive HS5Deriv {P : Type u} : S5HyperSeq P → Type u where
  /-- Identity leaf `(id)` on atom `p`. -/
  | id (p : P) (Γ Δ : Multiset (S5Formula P)) (G : S5HyperSeq P) :
      HS5Deriv ((.atom p ::ₘ Γ, .atom p ::ₘ Δ) ::ₘ G)
  /-- Falsum left leaf `(\bot_l)`. -/
  | botL (Γ Δ : Multiset (S5Formula P)) (G : S5HyperSeq P) :
      HS5Deriv ((.bot ::ₘ Γ, Δ) ::ₘ G)
  /-- Left disjunction rule `(\lor_l)`. -/
  | orL (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((A ::ₘ Γ, Δ) ::ₘ G) → HS5Deriv ((B ::ₘ Γ, Δ) ::ₘ G) →
        HS5Deriv ((A.or B ::ₘ Γ, Δ) ::ₘ G)
  /-- Right disjunction rule `(\lor_r)`. -/
  | orR (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((Γ, A ::ₘ B ::ₘ Δ) ::ₘ G) → HS5Deriv ((Γ, A.or B ::ₘ Δ) ::ₘ G)
  /-- Left conjunction rule `(\land_l)`. -/
  | andL (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((A ::ₘ B ::ₘ Γ, Δ) ::ₘ G) → HS5Deriv ((A.and B ::ₘ Γ, Δ) ::ₘ G)
  /-- Right conjunction rule `(\land_r)`. -/
  | andR (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((Γ, A ::ₘ Δ) ::ₘ G) → HS5Deriv ((Γ, B ::ₘ Δ) ::ₘ G) →
        HS5Deriv ((Γ, A.and B ::ₘ Δ) ::ₘ G)
  /-- Left implication rule `(→L)`. -/
  | impL (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((Γ, A ::ₘ Δ) ::ₘ G) → HS5Deriv ((B ::ₘ Γ, Δ) ::ₘ G) →
        HS5Deriv ((A.imp B ::ₘ Γ, Δ) ::ₘ G)
  /-- Right implication rule `(→R)`. -/
  | impR (A B : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((A ::ₘ Γ, B ::ₘ Δ) ::ₘ G) → HS5Deriv ((Γ, A.imp B ::ₘ Δ) ::ₘ G)
  /-- Internal left weakening `(wkL)`. -/
  | wkL (A) (Γ Δ) (G) : HS5Deriv ((Γ, Δ) ::ₘ G) → HS5Deriv ((A ::ₘ Γ, Δ) ::ₘ G)
  /-- Internal right weakening `(wkR)`. -/
  | wkR (A) (Γ Δ) (G) : HS5Deriv ((Γ, Δ) ::ₘ G) → HS5Deriv ((Γ, A ::ₘ Δ) ::ₘ G)
  /-- Internal left contraction `(ctrL)`. -/
  | ctrL (A) (Γ Δ) (G) : HS5Deriv ((A ::ₘ A ::ₘ Γ, Δ) ::ₘ G) → HS5Deriv ((A ::ₘ Γ, Δ) ::ₘ G)
  /-- Internal right contraction `(ctrR)`. -/
  | ctrR (A) (Γ Δ) (G) : HS5Deriv ((Γ, A ::ₘ A ::ₘ Δ) ::ₘ G) → HS5Deriv ((Γ, A ::ₘ Δ) ::ₘ G)
  /-- Modal reflexivity rule `(T)`. -/
  | ruleT (A : S5Formula P) (Γ Δ) (G) :
      HS5Deriv ((A ::ₘ Γ, Δ) ::ₘ G) → HS5Deriv ((A.box ::ₘ Γ, Δ) ::ₘ G)
  /-- Modal $\mathsf{S4}$ rule `(4)`. -/
  | rule4 (A : S5Formula P) (Γ) (G) :
      HS5Deriv ((boxMultiset Γ, {A}) ::ₘ G) → HS5Deriv ((boxMultiset Γ, {A.box}) ::ₘ G)
  /-- External weakening `(EW)`. -/
  | ew (s) (G) : HS5Deriv G → HS5Deriv (s ::ₘ G)
  /-- External contraction `(EC)`. -/
  | ec (s) (G) : HS5Deriv (s ::ₘ s ::ₘ G) → HS5Deriv (s ::ₘ G)
  /-- Single-formula $\mathsf{S5}$ splitting rule `(s5')`. -/
  | s5' (A : S5Formula P) (Γ' Δ') (G) :
      HS5Deriv ((A.box ::ₘ Γ', Δ') ::ₘ G) → HS5Deriv (({A.box}, 0) ::ₘ (Γ', Δ') ::ₘ G)

namespace HS5Deriv

variable {P : Type u}

/-- Transport an `HS5Deriv` across an equality of hypersequents. -/
def cast {H₁ H₂ : S5HyperSeq P} (h : H₁ = H₂) (d : HS5Deriv H₁) : HS5Deriv H₂ := h ▸ d

/-- Transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {H : S5HyperSeq P} (d : HS5Deriv H) : d.cast rfl = d := by rfl

/-- Consecutive transports compose along equality transitivity. -/
@[simp]
theorem cast_cast {H₁ H₂ H₃ : S5HyperSeq P} (h₁ : H₁ = H₂) (h₂ : H₂ = H₃) (d : HS5Deriv H₁) :
    (d.cast h₁).cast h₂ = d.cast (h₁.trans h₂) := by subst h₁; subst h₂; rfl

/-- Internal left weakening by a list of formulas. -/
def wkLList : ∀ (L : List (S5Formula P)) (Γ₀ Δ₀ : Multiset (S5Formula P)) (G : S5HyperSeq P),
    HS5Deriv ((Γ₀, Δ₀) ::ₘ G) → HS5Deriv ((Multiset.ofList L + Γ₀, Δ₀) ::ₘ G)
  | [], _, _, _, d => d.cast (by simp)
  | C :: L, Γ₀, Δ₀, G, d => (HS5Deriv.wkL C (Multiset.ofList L + Γ₀) Δ₀ G
      (wkLList L Γ₀ Δ₀ G d)).cast (by simp [← Multiset.cons_coe, Multiset.cons_add])

/-- Internal right weakening by a list of formulas. -/
def wkRList : ∀ (L : List (S5Formula P)) (Γ₀ Δ₀ : Multiset (S5Formula P)) (G : S5HyperSeq P),
    HS5Deriv ((Γ₀, Δ₀) ::ₘ G) → HS5Deriv ((Γ₀, Multiset.ofList L + Δ₀) ::ₘ G)
  | [], _, _, _, d => d.cast (by simp)
  | C :: L, Γ₀, Δ₀, G, d => (HS5Deriv.wkR C Γ₀ (Multiset.ofList L + Δ₀) G
      (wkRList L Γ₀ Δ₀ G d)).cast (by simp [← Multiset.cons_coe, Multiset.cons_add])

/-- Generalized identity $A, \Gamma \Rightarrow A, \Delta \mid G$ in `HS5Deriv`. -/
noncomputable def idFormula : ∀ (A : S5Formula P) (Γ Δ : Multiset (S5Formula P))
    (G : S5HyperSeq P), HS5Deriv ((A ::ₘ Γ, A ::ₘ Δ) ::ₘ G)
  | .atom p, Γ, Δ, G => .id p Γ Δ G
  | .bot, Γ, Δ, G => .botL Γ (.bot ::ₘ Δ) G
  | .or A B, Γ, Δ, G => .orR A B (A.or B ::ₘ Γ) Δ G <|
      .orL A B Γ (A ::ₘ B ::ₘ Δ) G (idFormula A Γ (B ::ₘ Δ) G)
        ((idFormula B Γ (A ::ₘ Δ) G).cast (by rw [Multiset.cons_swap A B Δ]))
  | .and A B, Γ, Δ, G => .andL A B Γ (A.and B ::ₘ Δ) G <|
      .andR A B (A ::ₘ B ::ₘ Γ) Δ G (idFormula A (B ::ₘ Γ) Δ G)
        ((idFormula B (A ::ₘ Γ) Δ G).cast (by rw [Multiset.cons_swap A B Γ]))
  | .imp A B, Γ, Δ, G => .impR A B (A.imp B ::ₘ Γ) Δ G <|
      (HS5Deriv.impL A B (A ::ₘ Γ) (B ::ₘ Δ) G (idFormula A Γ (B ::ₘ Δ) G)
        (idFormula B (A ::ₘ Γ) Δ G)).cast (by rw [Multiset.cons_swap (A.imp B) A Γ])
  | .box A, Γ, Δ, G => by
    have h1 : HS5Deriv ((boxMultiset {A}, {A}) ::ₘ G) :=
      (HS5Deriv.ruleT A 0 {A} G (idFormula A 0 0 G)).cast (by simp)
    have hb : HS5Deriv (({A.box}, {A.box}) ::ₘ G) :=
      (HS5Deriv.rule4 A {A} G h1).cast (by simp)
    have h2 := wkRList Δ.toList (Multiset.ofList Γ.toList + {A.box}) {A.box} G
      (wkLList Γ.toList {A.box} {A.box} G hb)
    exact h2.cast (by
      simp only [Multiset.coe_toList]
      rw [add_comm Γ {A.box}, add_comm Δ {A.box}, Multiset.singleton_add, Multiset.singleton_add])

/-- List-indexed helper for `s5'Multiset`. -/
noncomputable def s5'List :
    ∀ (L : List (S5Formula P)) (Γ' Δ : Multiset (S5Formula P)) (G : S5HyperSeq P),
      HS5Deriv ((boxMultiset (Multiset.ofList L) + Γ', Δ) ::ₘ G) →
        HS5Deriv ((boxMultiset (Multiset.ofList L), 0) ::ₘ (Γ', Δ) ::ₘ G)
  | [], Γ', Δ, G, d => .ew (0, 0) ((Γ', Δ) ::ₘ G) (d.cast (by simp))
  | A :: L, Γ', Δ, G, d =>
    let M := boxMultiset (Multiset.ofList L)
    let d1 : HS5Deriv ((A.box ::ₘ (M + Γ'), Δ) ::ₘ G) :=
      d.cast (by simp only [M]; rw [← Multiset.cons_coe, boxMultiset_cons, Multiset.cons_add])
    let d2 := (HS5Deriv.s5' A (M + Γ') Δ G d1).cast (Multiset.cons_swap _ _ _)
    let d5 := HS5Deriv.wkL A.box M 0 _ (s5'List L Γ' Δ (({A.box}, 0) ::ₘ G) d2)
    let d6 : HS5Deriv (({A.box}, 0) ::ₘ (A.box ::ₘ M, 0) ::ₘ (Γ', Δ) ::ₘ G) :=
      d5.cast (by rw [Multiset.cons_swap (Γ', Δ) ({A.box}, 0) G,
                      Multiset.cons_swap (A.box ::ₘ M, 0) ({A.box}, 0)])
    let d7 := wkLList M.toList {A.box} 0 _ d6
    (HS5Deriv.ec (A.box ::ₘ M, 0) ((Γ', Δ) ::ₘ G)
      (d7.cast (by rw [Multiset.coe_toList, add_comm, Multiset.singleton_add]))).cast
      (by simp only [M]; rw [← Multiset.cons_coe, boxMultiset_cons])

/-- Derivation of the multiset $(s5')$ rule (`main_BSL.tex:2329-2333`). -/
noncomputable def s5'Multiset (Γ Γ' Δ : Multiset (S5Formula P)) (G : S5HyperSeq P)
    (d : HS5Deriv ((boxMultiset Γ + Γ', Δ) ::ₘ G)) :
    HS5Deriv ((boxMultiset Γ, 0) ::ₘ (Γ', Δ) ::ₘ G) :=
  (s5'List Γ.toList Γ' Δ G (d.cast (by simp))).cast (by simp)

/-- Derivation of axiom $5$ ($\Rightarrow \neg\Box A \to \Box\neg\Box A$) in $\mathsf{H(S5')}$. -/
noncomputable def axiomFive (A : S5Formula P) :
    HS5Deriv {(0, {A.box.neg.imp A.box.neg.box})} := by
  refine .impR A.box.neg A.box.neg.box 0 0 0 ?_
  rw [S5Formula.neg_def]
  refine .impL A.box .bot 0 _ 0 ?_ (.botL 0 _ 0)
  let N : S5Formula P := A.box.imp .bot
  refine .ec (0, A.box ::ₘ {N.box}) 0 ?_
  have h0 : HS5Deriv ((boxMultiset 0, {N}) ::ₘ {(0, A.box ::ₘ {N.box})}) :=
    .impR A.box .bot 0 0 _ (.wkR .bot {A.box} 0 _
      (.s5' A 0 (A.box ::ₘ {N.box}) 0 (idFormula A.box 0 {N.box} 0)))
  exact .wkR A.box 0 _ _ ((HS5Deriv.rule4 N 0 _ h0).cast (by simp))

end HS5Deriv

private inductive HS5ExtBounded {P : Type u} (Φ : Set (S5Formula P)) :
    ℕ → S5HyperSeq P → Prop where
  | id {n} (p : P) (Γ Δ : Multiset (S5Formula P)) (G : S5HyperSeq P) :
      HS5ExtBounded Φ n ((.atom p ::ₘ Γ, .atom p ::ₘ Δ) ::ₘ G)
  | botL {n} (Γ Δ : Multiset (S5Formula P)) (G : S5HyperSeq P) :
      HS5ExtBounded Φ n ((.bot ::ₘ Γ, Δ) ::ₘ G)
  | orL {n₁ n₂} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n₁ ((A ::ₘ Γ, Δ) ::ₘ G) → HS5ExtBounded Φ n₂ ((B ::ₘ Γ, Δ) ::ₘ G) →
        HS5ExtBounded Φ (n₁ + n₂) ((A.or B ::ₘ Γ, Δ) ::ₘ G)
  | orR {n} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n ((Γ, A ::ₘ B ::ₘ Δ) ::ₘ G) →
        HS5ExtBounded Φ n ((Γ, A.or B ::ₘ Δ) ::ₘ G)
  | andL {n} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n ((A ::ₘ B ::ₘ Γ, Δ) ::ₘ G) →
        HS5ExtBounded Φ n ((A.and B ::ₘ Γ, Δ) ::ₘ G)
  | andR {n₁ n₂} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n₁ ((Γ, A ::ₘ Δ) ::ₘ G) → HS5ExtBounded Φ n₂ ((Γ, B ::ₘ Δ) ::ₘ G) →
        HS5ExtBounded Φ (n₁ + n₂) ((Γ, A.and B ::ₘ Δ) ::ₘ G)
  | impL {n₁ n₂} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n₁ ((Γ, A ::ₘ Δ) ::ₘ G) → HS5ExtBounded Φ n₂ ((B ::ₘ Γ, Δ) ::ₘ G) →
        HS5ExtBounded Φ (n₁ + n₂) ((A.imp B ::ₘ Γ, Δ) ::ₘ G)
  | impR {n} (A B : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n ((A ::ₘ Γ, B ::ₘ Δ) ::ₘ G) → HS5ExtBounded Φ n ((Γ, A.imp B ::ₘ Δ) ::ₘ G)
  | wkL {n} (A) (Γ Δ) (G) : HS5ExtBounded Φ n ((Γ, Δ) ::ₘ G) →
      HS5ExtBounded Φ n ((A ::ₘ Γ, Δ) ::ₘ G)
  | wkR {n} (A) (Γ Δ) (G) : HS5ExtBounded Φ n ((Γ, Δ) ::ₘ G) →
      HS5ExtBounded Φ n ((Γ, A ::ₘ Δ) ::ₘ G)
  | ctrL {n} (A) (Γ Δ) (G) : HS5ExtBounded Φ n ((A ::ₘ A ::ₘ Γ, Δ) ::ₘ G) →
      HS5ExtBounded Φ n ((A ::ₘ Γ, Δ) ::ₘ G)
  | ctrR {n} (A) (Γ Δ) (G) : HS5ExtBounded Φ n ((Γ, A ::ₘ A ::ₘ Δ) ::ₘ G) →
      HS5ExtBounded Φ n ((Γ, A ::ₘ Δ) ::ₘ G)
  | ruleT {n} (A : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n ((A ::ₘ Γ, Δ) ::ₘ G) → HS5ExtBounded Φ n ((A.box ::ₘ Γ, Δ) ::ₘ G)
  | rule4 {n} (A : S5Formula P) (Γ) (G) :
      HS5ExtBounded Φ n ((boxMultiset Γ, {A}) ::ₘ G) →
        HS5ExtBounded Φ n ((boxMultiset Γ, {A.box}) ::ₘ G)
  | rule5 {n} (A : S5Formula P) (Γ Δ) (G) :
      HS5ExtBounded Φ n ((boxMultiset Γ, A ::ₘ boxMultiset Δ) ::ₘ G) →
        HS5ExtBounded Φ n ((boxMultiset Γ, A.box ::ₘ boxMultiset Δ) ::ₘ G)
  | ew {n} (s) (G) : HS5ExtBounded Φ n G → HS5ExtBounded Φ n (s ::ₘ G)
  | ec {n} (s) (G) : HS5ExtBounded Φ n (s ::ₘ s ::ₘ G) → HS5ExtBounded Φ n (s ::ₘ G)
  | s5' {n} (A : S5Formula P) (hA : A.box ∈ Φ) (Γ' Δ') (G) :
      HS5ExtBounded Φ n ((A.box ::ₘ Γ', Δ') ::ₘ G) →
        HS5ExtBounded Φ (n + 1) (({A.box}, 0) ::ₘ (Γ', Δ') ::ₘ G)

private theorem HS5ExtBounded.mono {P : Type u} {Φ Ψ : Set (S5Formula P)} (hΦ : Φ ⊆ Ψ) :
    ∀ {n : ℕ} {H : S5HyperSeq P}, HS5ExtBounded Φ n H → ∀ {m : ℕ}, n ≤ m → HS5ExtBounded Ψ m H := by
  intro n H d
  induction d with
  | id p Γ Δ G => intro _ _; exact .id p Γ Δ G
  | botL Γ Δ G => intro _ _; exact .botL Γ Δ G
  | @orL n₁ n₂ A B Γ Δ G _ _ ih₁ ih₂ =>
    intro m hm
    rw [show m = n₁ + (m - n₁) by omega]
    exact .orL A B Γ Δ G (ih₁ le_rfl) (ih₂ (by omega))
  | orR A B Γ Δ G _ ih => exact fun hm ↦ .orR A B Γ Δ G (ih hm)
  | andL A B Γ Δ G _ ih => exact fun hm ↦ .andL A B Γ Δ G (ih hm)
  | @andR n₁ n₂ A B Γ Δ G _ _ ih₁ ih₂ =>
    intro m hm
    rw [show m = n₁ + (m - n₁) by omega]
    exact .andR A B Γ Δ G (ih₁ le_rfl) (ih₂ (by omega))
  | @impL n₁ n₂ A B Γ Δ G _ _ ih₁ ih₂ =>
    intro m hm
    rw [show m = n₁ + (m - n₁) by omega]
    exact .impL A B Γ Δ G (ih₁ le_rfl) (ih₂ (by omega))
  | impR A B Γ Δ G _ ih => exact fun hm ↦ .impR A B Γ Δ G (ih hm)
  | wkL A Γ Δ G _ ih => exact fun hm ↦ .wkL A Γ Δ G (ih hm)
  | wkR A Γ Δ G _ ih => exact fun hm ↦ .wkR A Γ Δ G (ih hm)
  | ctrL A Γ Δ G _ ih => exact fun hm ↦ .ctrL A Γ Δ G (ih hm)
  | ctrR A Γ Δ G _ ih => exact fun hm ↦ .ctrR A Γ Δ G (ih hm)
  | ruleT A Γ Δ G _ ih => exact fun hm ↦ .ruleT A Γ Δ G (ih hm)
  | rule4 A Γ G _ ih => exact fun hm ↦ .rule4 A Γ G (ih hm)
  | rule5 A Γ Δ G _ ih => exact fun hm ↦ .rule5 A Γ Δ G (ih hm)
  | ew s G _ ih => exact fun hm ↦ .ew s G (ih hm)
  | ec s G _ ih => exact fun hm ↦ .ec s G (ih hm)
  | s5' A hA Γ' Δ' G _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .s5' A (hΦ hA) Γ' Δ' G (ih (by omega))

private theorem HS5Deriv.toExtBounded {P : Type u} :
    ∀ {H : S5HyperSeq P}, HS5Deriv H → ∃ n : ℕ, HS5ExtBounded (subformulasOfHyper H) n H := by
  have subCons : ∀ {s₁ s₂ : S5Seq P} {G : S5HyperSeq P},
      subformulasOfSeq s₁ ⊆ subformulasOfSeq s₂ →
      subformulasOfHyper (s₁ ::ₘ G) ⊆ subformulasOfHyper (s₂ ::ₘ G) := by
    intro s₁ s₂ G hsub B hB
    obtain ⟨s, hs, hBs⟩ := hB
    rcases Multiset.mem_cons.mp hs with rfl | hsG
    · exact ⟨s₂, Multiset.mem_cons_self _ _, hsub hBs⟩
    · exact ⟨s, Multiset.mem_cons_of_mem hsG, hBs⟩
  have up : ∀ {s₁ s₂ : S5Seq P} {G : S5HyperSeq P},
      (∀ {n}, HS5ExtBounded (subformulasOfHyper (s₁ ::ₘ G)) n (s₁ ::ₘ G) →
        HS5ExtBounded (subformulasOfHyper (s₁ ::ₘ G)) n (s₂ ::ₘ G)) →
      subformulasOfSeq s₁ ⊆ subformulasOfSeq s₂ →
      (∃ n, HS5ExtBounded (subformulasOfHyper (s₁ ::ₘ G)) n (s₁ ::ₘ G)) →
      ∃ n, HS5ExtBounded (subformulasOfHyper (s₂ ::ₘ G)) n (s₂ ::ₘ G) :=
    fun f hsub ⟨n, hn⟩ ↦ ⟨n, (f hn).mono (subCons hsub) le_rfl⟩
  intro H d
  induction d with
  | id p Γ Δ G => exact ⟨0, .id p Γ Δ G⟩
  | botL Γ Δ G => exact ⟨0, .botL Γ Δ G⟩
  | orL A B Γ Δ G _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    refine ⟨n₁ + n₂, .orL A B Γ Δ G (hn₁.mono (subCons ?_) le_rfl) (hn₂.mono (subCons ?_) le_rfl)⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · rcases Multiset.mem_cons.mp hC with hCA | hCΓ
        · exact Or.inl ⟨A.or B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_or_left (hCA ▸ hXC)⟩
        · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hCΓ, hXC⟩
      · exact Or.inr ⟨C, hC, hXC⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · rcases Multiset.mem_cons.mp hC with hCB | hCΓ
        · exact Or.inl ⟨A.or B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_or_right (hCB ▸ hXC)⟩
        · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hCΓ, hXC⟩
      · exact Or.inr ⟨C, hC, hXC⟩
  | orR A B Γ Δ _ _ ih =>
    refine up (.orR A B Γ Δ _) (fun X hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩
    · exact Or.inl ⟨C, hC, hXC⟩
    · rcases Multiset.mem_cons.mp hC with hCA | hC'
      · exact Or.inr ⟨A.or B, Multiset.mem_cons_self _ _,
          S5Formula.mem_subformulas_or_left (hCA ▸ hXC)⟩
      · rcases Multiset.mem_cons.mp hC' with hCB | hCΔ
        · exact Or.inr ⟨A.or B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_or_right (hCB ▸ hXC)⟩
        · exact Or.inr ⟨C, Multiset.mem_cons_of_mem hCΔ, hXC⟩
  | andL A B Γ Δ _ _ ih =>
    refine up (.andL A B Γ Δ _) (fun X hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩
    · rcases Multiset.mem_cons.mp hC with hCA | hC'
      · exact Or.inl ⟨A.and B, Multiset.mem_cons_self _ _,
          S5Formula.mem_subformulas_and_left (hCA ▸ hXC)⟩
      · rcases Multiset.mem_cons.mp hC' with hCB | hCΓ
        · exact Or.inl ⟨A.and B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_and_right (hCB ▸ hXC)⟩
        · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hCΓ, hXC⟩
    · exact Or.inr ⟨C, hC, hXC⟩
  | andR A B Γ Δ G _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    refine ⟨n₁ + n₂, .andR A B Γ Δ G (hn₁.mono (subCons ?_) le_rfl) (hn₂.mono (subCons ?_) le_rfl)⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · exact Or.inl ⟨C, hC, hXC⟩
      · rcases Multiset.mem_cons.mp hC with hCA | hCΔ
        · exact Or.inr ⟨A.and B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_and_left (hCA ▸ hXC)⟩
        · exact Or.inr ⟨C, Multiset.mem_cons_of_mem hCΔ, hXC⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · exact Or.inl ⟨C, hC, hXC⟩
      · rcases Multiset.mem_cons.mp hC with hCB | hCΔ
        · exact Or.inr ⟨A.and B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_and_right (hCB ▸ hXC)⟩
        · exact Or.inr ⟨C, Multiset.mem_cons_of_mem hCΔ, hXC⟩
  | impL A B Γ Δ G _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    refine ⟨n₁ + n₂, .impL A B Γ Δ G (hn₁.mono (subCons ?_) le_rfl) (hn₂.mono (subCons ?_) le_rfl)⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hC, hXC⟩
      · rcases Multiset.mem_cons.mp hC with hCA | hCΔ
        · exact Or.inl ⟨A.imp B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_imp_left (hCA ▸ hXC)⟩
        · exact Or.inr ⟨C, hCΔ, hXC⟩
    · rintro X (⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩)
      · rcases Multiset.mem_cons.mp hC with hCB | hCΓ
        · exact Or.inl ⟨A.imp B, Multiset.mem_cons_self _ _,
            S5Formula.mem_subformulas_imp_right (hCB ▸ hXC)⟩
        · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hCΓ, hXC⟩
      · exact Or.inr ⟨C, hC, hXC⟩
  | impR A B Γ Δ _ _ ih =>
    refine up (.impR A B Γ Δ _) (fun X hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩
    · rcases Multiset.mem_cons.mp hC with hCA | hCΓ
      · exact Or.inr ⟨A.imp B, Multiset.mem_cons_self _ _,
          S5Formula.mem_subformulas_imp_left (hCA ▸ hXC)⟩
      · exact Or.inl ⟨C, hCΓ, hXC⟩
    · rcases Multiset.mem_cons.mp hC with hCB | hCΔ
      · exact Or.inr ⟨A.imp B, Multiset.mem_cons_self _ _,
          S5Formula.mem_subformulas_imp_right (hCB ▸ hXC)⟩
      · exact Or.inr ⟨C, Multiset.mem_cons_of_mem hCΔ, hXC⟩
  | wkL A Γ Δ _ _ ih =>
    refine up (.wkL A Γ Δ _) (fun _ hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | h
    exacts [Or.inl ⟨C, Multiset.mem_cons_of_mem hC, hXC⟩, Or.inr h]
  | wkR A Γ Δ _ _ ih =>
    refine up (.wkR A Γ Δ _) (fun _ hX ↦ ?_) ih
    rcases hX with h | ⟨C, hC, hXC⟩
    exacts [Or.inl h, Or.inr ⟨C, Multiset.mem_cons_of_mem hC, hXC⟩]
  | ctrL A Γ Δ _ _ ih =>
    refine up (.ctrL A Γ Δ _) (fun _ hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | h
    · rcases Multiset.mem_cons.mp hC with hCA | hC'
      · exact Or.inl ⟨A, Multiset.mem_cons_self _ _, hCA ▸ hXC⟩
      · exact Or.inl ⟨C, hC', hXC⟩
    · exact Or.inr h
  | ctrR A Γ Δ _ _ ih =>
    refine up (.ctrR A Γ Δ _) (fun _ hX ↦ ?_) ih
    rcases hX with h | ⟨C, hC, hXC⟩
    · exact Or.inl h
    · rcases Multiset.mem_cons.mp hC with hCA | hC'
      · exact Or.inr ⟨A, Multiset.mem_cons_self _ _, hCA ▸ hXC⟩
      · exact Or.inr ⟨C, hC', hXC⟩
  | ruleT A Γ Δ _ _ ih =>
    refine up (.ruleT A Γ Δ _) (fun _ hX ↦ ?_) ih
    rcases hX with ⟨C, hC, hXC⟩ | h
    · rcases Multiset.mem_cons.mp hC with hCA | hCΓ
      · exact Or.inl ⟨A.box, Multiset.mem_cons_self _ _,
          S5Formula.mem_subformulas_box_of_mem (hCA ▸ hXC)⟩
      · exact Or.inl ⟨C, Multiset.mem_cons_of_mem hCΓ, hXC⟩
    · exact Or.inr h
  | rule4 A Γ _ _ ih =>
    refine up (.rule4 A Γ _) (fun _ hX ↦ ?_) ih
    rcases hX with h | ⟨C, hC, hXC⟩
    · exact Or.inl h
    · rw [Multiset.mem_singleton] at hC
      exact Or.inr ⟨A.box, Multiset.mem_singleton_self _,
        S5Formula.mem_subformulas_box_of_mem (hC ▸ hXC)⟩
  | ew s₀ G _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n, .ew s₀ G (hn.mono ?_ le_rfl)⟩
    intro _ hX
    obtain ⟨s, hs, hXs⟩ := hX
    exact ⟨s, Multiset.mem_cons_of_mem hs, hXs⟩
  | ec s₀ G _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n, .ec s₀ G (hn.mono ?_ le_rfl)⟩
    intro _ hX
    obtain ⟨s, hs, hXs⟩ := hX
    rcases Multiset.mem_cons.mp hs with hs0 | hs'
    · exact ⟨s₀, Multiset.mem_cons_self _ _, hs0 ▸ hXs⟩
    · exact ⟨s, hs', hXs⟩
  | s5' A Γ' Δ' G _ ih =>
    obtain ⟨n, hn⟩ := ih
    have hA : A.box ∈ subformulasOfHyper (({A.box}, 0) ::ₘ (Γ', Δ') ::ₘ G) :=
      ⟨({A.box}, 0), Multiset.mem_cons_self _ _,
        Or.inl ⟨A.box, Multiset.mem_singleton_self _, S5Formula.self_mem_subformulas _⟩⟩
    refine ⟨n + 1, .s5' A hA Γ' Δ' G (hn.mono ?_ le_rfl)⟩
    intro _ hX
    obtain ⟨s, hs, hXs⟩ := hX
    rcases Multiset.mem_cons.mp hs with rfl | hsG
    · rcases hXs with ⟨C, hC, hXC⟩ | ⟨C, hC, hXC⟩
      · rcases Multiset.mem_cons.mp hC with hCA | hCΓ'
        · exact ⟨({A.box}, 0), Multiset.mem_cons_self _ _,
            Or.inl ⟨A.box, Multiset.mem_singleton_self _, hCA ▸ hXC⟩⟩
        · exact ⟨(Γ', Δ'), Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
            Or.inl ⟨C, hCΓ', hXC⟩⟩
      · exact ⟨(Γ', Δ'), Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          Or.inr ⟨C, hC, hXC⟩⟩
    · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hsG), hXs⟩

private def addBoxToR {P : Type u} (E : S5Formula P) (H : S5HyperSeq P) : S5HyperSeq P :=
  H.map fun s ↦ (s.1, E.box ::ₘ s.2)

private def addBoxToL {P : Type u} (E : S5Formula P) (H : S5HyperSeq P) : S5HyperSeq P :=
  H.map fun s ↦ (E.box ::ₘ s.1, s.2)

@[simp]
private theorem addBoxToR_cons {P : Type u} (E : S5Formula P) (s : S5Seq P) (G : S5HyperSeq P) :
    addBoxToR E (s ::ₘ G) = (s.1, E.box ::ₘ s.2) ::ₘ addBoxToR E G := Multiset.map_cons _ _ _

@[simp]
private theorem addBoxToL_cons {P : Type u} (E : S5Formula P) (s : S5Seq P) (G : S5HyperSeq P) :
    addBoxToL E (s ::ₘ G) = (E.box ::ₘ s.1, s.2) ::ₘ addBoxToL E G := Multiset.map_cons _ _ _

private theorem HS5ExtBounded.idFormula {P : Type u} (Φ : Set (S5Formula P)) (A : S5Formula P) :
    ∀ (Γ Δ : Multiset (S5Formula P)) (G : S5HyperSeq P),
      HS5ExtBounded Φ 0 ((A ::ₘ Γ, A ::ₘ Δ) ::ₘ G) := by
  induction A with
  | atom p => exact fun Γ Δ G ↦ .id p Γ Δ G
  | bot => exact fun Γ Δ G ↦ .botL Γ (.bot ::ₘ Δ) G
  | or A B ihA ihB =>
    intro Γ Δ G
    refine .orR A B (A.or B ::ₘ Γ) Δ G
      (.orL (n₁ := 0) (n₂ := 0) A B Γ (A ::ₘ B ::ₘ Δ) G (ihA Γ (B ::ₘ Δ) G) ?_)
    rw [Multiset.cons_swap A B Δ]
    exact ihB Γ (A ::ₘ Δ) G
  | and A B ihA ihB =>
    intro Γ Δ G
    refine .andL A B Γ (A.and B ::ₘ Δ) G
      (.andR (n₁ := 0) (n₂ := 0) A B (A ::ₘ B ::ₘ Γ) Δ G (ihA (B ::ₘ Γ) Δ G) ?_)
    rw [Multiset.cons_swap A B Γ]
    exact ihB (A ::ₘ Γ) Δ G
  | imp A B ihA ihB =>
    intro Γ Δ G
    refine .impR A B (A.imp B ::ₘ Γ) Δ G ?_
    rw [Multiset.cons_swap A (A.imp B) Γ]
    exact .impL A B (A ::ₘ Γ) (B ::ₘ Δ) G (ihA Γ (B ::ₘ Δ) G) (ihB (A ::ₘ Γ) Δ G)
  | box A ih =>
    intro Γ Δ G
    have h1 : HS5ExtBounded Φ 0 ((boxMultiset {A}, {A}) ::ₘ G) := by
      simpa using HS5ExtBounded.ruleT A 0 {A} G (ih 0 0 G)
    have h2 : HS5ExtBounded Φ 0 (({A.box}, {A.box}) ::ₘ G) := by
      simpa using HS5ExtBounded.rule4 A {A} G h1
    have hwkL : ∀ (M Γ₀ Δ₀ : Multiset (S5Formula P)),
        HS5ExtBounded Φ 0 ((Γ₀, Δ₀) ::ₘ G) → HS5ExtBounded Φ 0 ((M + Γ₀, Δ₀) ::ₘ G) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _ _ d; simpa using d
      | cons C M ihM =>
        intro Γ₀ Δ₀ d
        simpa [Multiset.cons_add] using .wkL C (M + Γ₀) Δ₀ G (ihM Γ₀ Δ₀ d)
    have hwkR : ∀ (M Γ₀ Δ₀ : Multiset (S5Formula P)),
        HS5ExtBounded Φ 0 ((Γ₀, Δ₀) ::ₘ G) → HS5ExtBounded Φ 0 ((Γ₀, M + Δ₀) ::ₘ G) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _ _ d; simpa using d
      | cons C M ihM =>
        intro Γ₀ Δ₀ d
        simpa [Multiset.cons_add] using .wkR C Γ₀ (M + Δ₀) G (ihM Γ₀ Δ₀ d)
    have h3 := hwkR Δ (Γ + {A.box}) {A.box} (hwkL Γ {A.box} {A.box} h2)
    rwa [add_comm Γ {A.box}, add_comm Δ {A.box},
      Multiset.singleton_add, Multiset.singleton_add] at h3

private def BoxPair {P : Type u} (Φ : Set (S5Formula P)) (n : ℕ) (H : S5HyperSeq P) : Prop :=
  (∀ E : S5Formula P, HS5ExtBounded Φ n (addBoxToR E H)) ∧
  (∀ E : S5Formula P, HS5ExtBounded Φ n (addBoxToL E H)) ∧
  (∀ {k}, n = k + 1 → HS5ExtBounded Φ k H ∨ ∃ E : S5Formula P, E.box ∈ Φ ∧
    HS5ExtBounded Φ k (addBoxToR E H) ∧ HS5ExtBounded Φ k (addBoxToL E H))

private theorem HS5ExtBounded.step_box {P : Type u} {Φ : Set (S5Formula P)} :
    ∀ {n : ℕ} {H : S5HyperSeq P}, HS5ExtBounded Φ n H → BoxPair Φ n H := by
  have unary : ∀ {n : ℕ} {s₁ s₂ : S5Seq P} {G : S5HyperSeq P},
      (∀ {m} {H}, HS5ExtBounded Φ m (s₁ ::ₘ H) → HS5ExtBounded Φ m (s₂ ::ₘ H)) →
      (∀ {m} (E : S5Formula P),
        HS5ExtBounded Φ m (addBoxToR E (s₁ ::ₘ G)) →
        HS5ExtBounded Φ m (addBoxToR E (s₂ ::ₘ G))) →
      (∀ {m} (E : S5Formula P),
        HS5ExtBounded Φ m (addBoxToL E (s₁ ::ₘ G)) →
        HS5ExtBounded Φ m (addBoxToL E (s₂ ::ₘ G))) →
      BoxPair Φ n (s₁ ::ₘ G) → BoxPair Φ n (s₂ ::ₘ G) :=
    fun f fR fL ⟨ihR, ihL, ihE⟩ ↦ ⟨fun E ↦ fR E (ihR E), fun E ↦ fL E (ihL E), fun hk ↦
      (ihE hk).elim (Or.inl ∘ f) fun ⟨E, hE, dR, dL⟩ ↦ Or.inr ⟨E, hE, fR E dR, fL E dL⟩⟩
  have binary : ∀ {n₁ n₂ : ℕ} {s₁ s₂ s₃ : S5Seq P} {G : S5HyperSeq P},
      HS5ExtBounded Φ n₁ (s₁ ::ₘ G) → HS5ExtBounded Φ n₂ (s₂ ::ₘ G) →
      (∀ {m₁ m₂}, HS5ExtBounded Φ m₁ (s₁ ::ₘ G) → HS5ExtBounded Φ m₂ (s₂ ::ₘ G) →
        HS5ExtBounded Φ (m₁ + m₂) (s₃ ::ₘ G)) →
      (∀ {m₁ m₂} (E : S5Formula P),
        HS5ExtBounded Φ m₁ (addBoxToR E (s₁ ::ₘ G)) →
        HS5ExtBounded Φ m₂ (addBoxToR E (s₂ ::ₘ G)) →
        HS5ExtBounded Φ (m₁ + m₂) (addBoxToR E (s₃ ::ₘ G))) →
      (∀ {m₁ m₂} (E : S5Formula P),
        HS5ExtBounded Φ m₁ (addBoxToL E (s₁ ::ₘ G)) →
        HS5ExtBounded Φ m₂ (addBoxToL E (s₂ ::ₘ G)) →
        HS5ExtBounded Φ (m₁ + m₂) (addBoxToL E (s₃ ::ₘ G))) →
      BoxPair Φ n₁ (s₁ ::ₘ G) → BoxPair Φ n₂ (s₂ ::ₘ G) → BoxPair Φ (n₁ + n₂) (s₃ ::ₘ G) := by
    intro n₁ n₂ s₁ s₂ s₃ G d₁ d₂ mkH mkR mkL ih₁ ih₂
    refine ⟨fun E ↦ mkR E (ih₁.1 E) (ih₂.1 E), fun E ↦ mkL E (ih₁.2.1 E) (ih₂.2.1 E),
      fun {k} hk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · simp only [zero_add] at hk
      rcases ih₂.2.2 hk with hd₂ | ⟨E, hE, d₂R, d₂L⟩
      · exact Or.inl (by simpa only [zero_add] using mkH d₁ hd₂)
      · exact Or.inr ⟨E, hE, by simpa only [zero_add] using mkR E (ih₁.1 E) d₂R,
          by simpa only [zero_add] using mkL E (ih₁.2.1 E) d₂L⟩
    · obtain ⟨k₁, rfl⟩ : ∃ k₁, n₁ = k₁ + 1 := ⟨n₁ - 1, by omega⟩
      obtain rfl : k = k₁ + n₂ := by omega
      rcases ih₁.2.2 rfl with hd₁ | ⟨E, hE, d₁R, d₁L⟩
      · exact Or.inl (mkH hd₁ d₂)
      · exact Or.inr ⟨E, hE, mkR E d₁R (ih₂.1 E), mkL E d₁L (ih₂.2.1 E)⟩
  intro n H d
  induction d with
  | id p Γ Δ G =>
    refine ⟨fun E ↦ ?_, fun E ↦ ?_, fun _ ↦ Or.inl (.id p Γ Δ G)⟩
    · simp only [addBoxToR_cons]; rw [Multiset.cons_swap E.box (.atom p) Δ]; exact .id p _ _ _
    · simp only [addBoxToL_cons]; rw [Multiset.cons_swap E.box (.atom p) Γ]; exact .id p _ _ _
  | botL Γ Δ G =>
    refine ⟨fun E ↦ ?_, fun E ↦ ?_, fun _ ↦ Or.inl (.botL Γ Δ G)⟩
    · simp only [addBoxToR_cons]; exact .botL _ _ _
    · simp only [addBoxToL_cons]; rw [Multiset.cons_swap E.box .bot Γ]; exact .botL _ _ _
  | orL A B Γ Δ G d₁ d₂ ih₁ ih₂ =>
    refine binary d₁ d₂ (.orL A B Γ Δ G)
      (fun E d₁R d₂R ↦ by simp only [addBoxToR_cons] at d₁R d₂R ⊢; exact .orL A B _ _ _ d₁R d₂R)
      (fun E d₁L d₂L ↦ by
        simp only [addBoxToL_cons] at d₁L d₂L ⊢
        rw [Multiset.cons_swap E.box A Γ] at d₁L
        rw [Multiset.cons_swap E.box B Γ] at d₂L
        rw [Multiset.cons_swap E.box (A.or B) Γ]
        exact .orL A B _ _ _ d₁L d₂L) ih₁ ih₂
  | orR A B Γ Δ _ _ ih =>
    refine unary (.orR A B Γ Δ _) (fun E d ↦ ?_) (fun E d ↦ ?_) ih
    · simp only [addBoxToR_cons] at d ⊢
      rw [Multiset.cons_swap E.box A (B ::ₘ Δ), Multiset.cons_swap E.box B Δ] at d
      rw [Multiset.cons_swap E.box (A.or B) Δ]; exact .orR A B _ _ _ d
    · simp only [addBoxToL_cons] at d ⊢; exact .orR A B _ _ _ d
  | andL A B Γ Δ _ _ ih =>
    refine unary (.andL A B Γ Δ _) (fun E d ↦ ?_) (fun E d ↦ ?_) ih
    · simp only [addBoxToR_cons] at d ⊢; exact .andL A B _ _ _ d
    · simp only [addBoxToL_cons] at d ⊢
      rw [Multiset.cons_swap E.box A (B ::ₘ Γ), Multiset.cons_swap E.box B Γ] at d
      rw [Multiset.cons_swap E.box (A.and B) Γ]; exact .andL A B _ _ _ d
  | andR A B Γ Δ G d₁ d₂ ih₁ ih₂ =>
    refine binary d₁ d₂ (.andR A B Γ Δ G)
      (fun E d₁R d₂R ↦ by
        simp only [addBoxToR_cons] at d₁R d₂R ⊢
        rw [Multiset.cons_swap E.box A Δ] at d₁R
        rw [Multiset.cons_swap E.box B Δ] at d₂R
        rw [Multiset.cons_swap E.box (A.and B) Δ]
        exact .andR A B _ _ _ d₁R d₂R)
      (fun E d₁L d₂L ↦ by simp only [addBoxToL_cons] at d₁L d₂L ⊢; exact .andR A B _ _ _ d₁L d₂L)
      ih₁ ih₂
  | impL A B Γ Δ G d₁ d₂ ih₁ ih₂ =>
    refine binary d₁ d₂ (.impL A B Γ Δ G)
      (fun E d₁R d₂R ↦ by
        simp only [addBoxToR_cons] at d₁R d₂R ⊢
        rw [Multiset.cons_swap E.box A Δ] at d₁R; exact .impL A B _ _ _ d₁R d₂R)
      (fun E d₁L d₂L ↦ by
        simp only [addBoxToL_cons] at d₁L d₂L ⊢
        rw [Multiset.cons_swap E.box B Γ] at d₂L; rw [Multiset.cons_swap E.box (A.imp B) Γ]
        exact .impL A B _ _ _ d₁L d₂L) ih₁ ih₂
  | impR A B Γ Δ _ _ ih =>
    refine unary (.impR A B Γ Δ _) (fun E d ↦ ?_) (fun E d ↦ ?_) ih
    · simp only [addBoxToR_cons] at d ⊢
      rw [Multiset.cons_swap E.box B Δ] at d; rw [Multiset.cons_swap E.box (A.imp B) Δ]
      exact .impR A B _ _ _ d
    · simp only [addBoxToL_cons] at d ⊢
      rw [Multiset.cons_swap E.box A Γ] at d; exact .impR A B _ _ _ d
  | wkL A Γ Δ _ _ ih =>
    refine unary (.wkL A Γ Δ _)
      (fun _ d ↦ by simp only [addBoxToR_cons] at d ⊢; exact .wkL A _ _ _ d) (fun E d ↦ ?_) ih
    simp only [addBoxToL_cons] at d ⊢; rw [Multiset.cons_swap E.box A Γ]; exact .wkL A _ _ _ d
  | wkR A Γ Δ _ _ ih =>
    refine unary (.wkR A Γ Δ _) (fun E d ↦ ?_)
      (fun _ d ↦ by simp only [addBoxToL_cons] at d ⊢; exact .wkR A _ _ _ d) ih
    simp only [addBoxToR_cons] at d ⊢; rw [Multiset.cons_swap E.box A Δ]; exact .wkR A _ _ _ d
  | ctrL A Γ Δ _ _ ih =>
    refine unary (.ctrL A Γ Δ _)
      (fun _ d ↦ by simp only [addBoxToR_cons] at d ⊢; exact .ctrL A _ _ _ d) (fun E d ↦ ?_) ih
    simp only [addBoxToL_cons] at d ⊢
    rw [Multiset.cons_swap E.box A (A ::ₘ Γ), Multiset.cons_swap E.box A Γ] at d
    rw [Multiset.cons_swap E.box A Γ]; exact .ctrL A _ _ _ d
  | ctrR A Γ Δ _ _ ih =>
    refine unary (.ctrR A Γ Δ _) (fun E d ↦ ?_)
      (fun _ d ↦ by simp only [addBoxToL_cons] at d ⊢; exact .ctrR A _ _ _ d) ih
    simp only [addBoxToR_cons] at d ⊢
    rw [Multiset.cons_swap E.box A (A ::ₘ Δ), Multiset.cons_swap E.box A Δ] at d
    rw [Multiset.cons_swap E.box A Δ]; exact .ctrR A _ _ _ d
  | ruleT A Γ Δ _ _ ih =>
    refine unary (.ruleT A Γ Δ _)
      (fun _ d ↦ by simp only [addBoxToR_cons] at d ⊢; exact .ruleT A _ _ _ d) (fun E d ↦ ?_) ih
    simp only [addBoxToL_cons] at d ⊢
    rw [Multiset.cons_swap E.box A Γ] at d; rw [Multiset.cons_swap E.box A.box Γ]
    exact .ruleT A _ _ _ d
  | rule4 A Γ _ _ ih =>
    refine unary (.rule4 A Γ _) (fun E d ↦ ?_) (fun E d ↦ ?_) ih
    · simp only [addBoxToR_cons] at d ⊢
      have h1 : E.box ::ₘ ({A} : Multiset (S5Formula P)) = A ::ₘ boxMultiset {E} :=
        Multiset.cons_swap E.box A 0
      have h2 : A.box ::ₘ boxMultiset {E} = E.box ::ₘ ({A.box} : Multiset (S5Formula P)) :=
        Multiset.cons_swap A.box E.box 0
      rw [h1] at d; rw [← h2]; exact .rule5 A Γ {E} _ d
    · simp only [addBoxToL_cons] at d ⊢; rw [← boxMultiset_cons E Γ] at d ⊢; exact .rule4 A _ _ d
  | rule5 A Γ Δ _ _ ih =>
    refine unary (.rule5 A Γ Δ _) (fun E d ↦ ?_) (fun E d ↦ ?_) ih
    · simp only [addBoxToR_cons] at d ⊢
      rw [Multiset.cons_swap E.box A (boxMultiset Δ), ← boxMultiset_cons] at d
      rw [Multiset.cons_swap E.box A.box (boxMultiset Δ), ← boxMultiset_cons]
      exact .rule5 A Γ (E ::ₘ Δ) _ d
    · simp only [addBoxToL_cons] at d ⊢; rw [← boxMultiset_cons E Γ] at d ⊢; exact .rule5 A _ _ _ d
  | ew s G _ ih =>
    refine ⟨fun E ↦ by simp only [addBoxToR_cons]; exact .ew _ _ (ih.1 E),
            fun E ↦ by simp only [addBoxToL_cons]; exact .ew _ _ (ih.2.1 E), fun hk ↦ ?_⟩
    rcases ih.2.2 hk with hd | ⟨E, hE, dR, dL⟩
    · exact Or.inl (.ew s G hd)
    · exact Or.inr ⟨E, hE, by simp only [addBoxToR_cons]; exact .ew _ _ dR,
        by simp only [addBoxToL_cons]; exact .ew _ _ dL⟩
  | ec s G _ ih =>
    refine ⟨fun E ↦ by have h := ih.1 E; simp only [addBoxToR_cons] at h ⊢; exact .ec _ _ h,
            fun E ↦ by have h := ih.2.1 E; simp only [addBoxToL_cons] at h ⊢; exact .ec _ _ h,
            fun hk ↦ ?_⟩
    rcases ih.2.2 hk with hd | ⟨E, hE, dR, dL⟩
    · exact Or.inl (.ec s G hd)
    · exact Or.inr ⟨E, hE, by simp only [addBoxToR_cons] at dR ⊢; exact .ec _ _ dR,
        by simp only [addBoxToL_cons] at dL ⊢; exact .ec _ _ dL⟩
  | @s5' n₀ A hA Γ' Δ' G _ ih =>
    refine ⟨fun E ↦ ?_, fun E ↦ ?_, fun hk ↦ ?_⟩
    · have h := ih.1 E; simp only [addBoxToR_cons] at h ⊢
      exact .wkR E.box {A.box} 0 _ (.s5' A hA Γ' (E.box ::ₘ Δ') _ h)
    · have h := ih.2.1 E; simp only [addBoxToL_cons] at h ⊢
      rw [Multiset.cons_swap E.box A.box Γ'] at h
      exact .wkL E.box {A.box} 0 _ (.s5' A hA (E.box ::ₘ Γ') Δ' _ h)
    · cases hk; refine Or.inr ⟨A, hA, ?_, ?_⟩
      · simp only [addBoxToR_cons]
        exact (HS5ExtBounded.idFormula Φ A.box 0 0 _).mono Set.Subset.rfl (Nat.zero_le n₀)
      · have dL₀ := ih.2.1 A; simp only [addBoxToL_cons] at dL₀ ⊢
        exact .ew _ _ (.ctrL A.box Γ' Δ' _ dL₀)

private theorem HS5ExtBounded.extract_seq_zero {P : Type u} {Φ : Set (S5Formula P)} :
    ∀ {n : ℕ} {H : S5HyperSeq P}, HS5ExtBounded Φ n H → n = 0 →
      ∃ s ∈ H, Nonempty (SS5Deriv ∅ s) := by
  have step1 : ∀ {s₁ s₂ : S5Seq P} {G : S5HyperSeq P}, (SS5Deriv ∅ s₁ → SS5Deriv ∅ s₂) →
      (∃ s ∈ s₁ ::ₘ G, Nonempty (SS5Deriv ∅ s)) → ∃ s ∈ s₂ ::ₘ G, Nonempty (SS5Deriv ∅ s) := by
    intro s₁ s₂ G f ⟨s, hs, ⟨ds⟩⟩
    rcases Multiset.mem_cons.mp hs with rfl | hsG
    · exact ⟨s₂, Multiset.mem_cons_self _ _, ⟨f ds⟩⟩
    · exact ⟨s, Multiset.mem_cons_of_mem hsG, ⟨ds⟩⟩
  have step2 : ∀ {n₁ n₂} {s₁ s₂ s₃ : S5Seq P} {G : S5HyperSeq P},
      (SS5Deriv ∅ s₁ → SS5Deriv ∅ s₂ → SS5Deriv ∅ s₃) → n₁ + n₂ = 0 →
      (n₁ = 0 → ∃ s ∈ s₁ ::ₘ G, Nonempty (SS5Deriv ∅ s)) →
      (n₂ = 0 → ∃ s ∈ s₂ ::ₘ G, Nonempty (SS5Deriv ∅ s)) →
      ∃ s ∈ s₃ ::ₘ G, Nonempty (SS5Deriv ∅ s) := by
    intro n₁ n₂ s₁ s₂ s₃ G f h0 ih₁ ih₂
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp h0
    obtain ⟨t₁, ht₁, ⟨dt₁⟩⟩ := ih₁ h₁
    rcases Multiset.mem_cons.mp ht₁ with rfl | ht₁G
    · obtain ⟨t₂, ht₂, ⟨dt₂⟩⟩ := ih₂ h₂
      rcases Multiset.mem_cons.mp ht₂ with rfl | ht₂G
      · exact ⟨s₃, Multiset.mem_cons_self _ _, ⟨f dt₁ dt₂⟩⟩
      · exact ⟨t₂, Multiset.mem_cons_of_mem ht₂G, ⟨dt₂⟩⟩
    · exact ⟨t₁, Multiset.mem_cons_of_mem ht₁G, ⟨dt₁⟩⟩
  intro n H d
  induction d with
  | id p Γ Δ _ => intro _; exact ⟨_, Multiset.mem_cons_self _ _, ⟨.id p Γ Δ⟩⟩
  | botL Γ Δ _ => intro _; exact ⟨_, Multiset.mem_cons_self _ _, ⟨.botL Γ Δ⟩⟩
  | orL A B Γ Δ _ _ _ ih₁ ih₂ => exact fun h0 ↦ step2 (.orL A B Γ Δ) h0 ih₁ ih₂
  | orR A B Γ Δ _ _ ih => exact fun h0 ↦ step1 (.orR A B Γ Δ) (ih h0)
  | andL A B Γ Δ _ _ ih => exact fun h0 ↦ step1 (.andL A B Γ Δ) (ih h0)
  | andR A B Γ Δ _ _ _ ih₁ ih₂ => exact fun h0 ↦ step2 (.andR A B Γ Δ) h0 ih₁ ih₂
  | impL A B Γ Δ _ _ _ ih₁ ih₂ => exact fun h0 ↦ step2 (.impL A B Γ Δ) h0 ih₁ ih₂
  | impR A B Γ Δ _ _ ih => exact fun h0 ↦ step1 (.impR A B Γ Δ) (ih h0)
  | wkL A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.wkL A Γ Δ) (ih h0)
  | wkR A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.wkR A Γ Δ) (ih h0)
  | ctrL A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.ctrL A Γ Δ) (ih h0)
  | ctrR A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.ctrR A Γ Δ) (ih h0)
  | ruleT A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.ruleT A Γ Δ) (ih h0)
  | rule4 A Γ _ _ ih => exact fun h0 ↦ step1 (.rule4 A Γ) (ih h0)
  | rule5 A Γ Δ _ _ ih => exact fun h0 ↦ step1 (.rule5 A Γ Δ) (ih h0)
  | ew _ _ _ ih =>
    intro h0; obtain ⟨s, hs, hds⟩ := ih h0; exact ⟨s, Multiset.mem_cons_of_mem hs, hds⟩
  | ec s₀ _ _ ih =>
    intro h0; obtain ⟨s, hs, hds⟩ := ih h0
    rcases Multiset.mem_cons.mp hs with hs0 | hs'
    · exact ⟨s₀, Multiset.mem_cons_self _ _, hs0 ▸ hds⟩
    · exact ⟨s, hs', hds⟩
  | s5' _ _ _ _ _ _ _ => intro h0; cases h0

private theorem HS5ExtBounded.toSS5Deriv {P : Type u} {Φ : Set (S5Formula P)} :
    ∀ (n : ℕ) {H : S5HyperSeq P}, HS5ExtBounded Φ n H →
      (∀ (W : Type w) (V : P → Set W), ∃ s ∈ H, ∀ w : W, H5Deriv.seqHoldsAt V w s) ∧
      (∀ Γ Δ, H = {(Γ, Δ)} → Nonempty (SS5Deriv Φ (Γ, Δ))) := by
  intro n
  induction n with
  | zero =>
    intro H d; obtain ⟨s, hs, ⟨ds⟩⟩ := d.extract_seq_zero rfl
    refine ⟨fun W V ↦ ⟨s, hs, ds.sound W V⟩, fun Γ Δ hH ↦ ?_⟩
    rw [hH, Multiset.mem_singleton] at hs; subst hs; exact ⟨ds.mono (Set.empty_subset Φ)⟩
  | succ _ ih =>
    intro H d; rcases d.step_box.2.2 rfl with hd | ⟨E, hE, dR, dL⟩
    · exact ih hd
    · refine ⟨fun W V ↦ ?_, fun Γ Δ hH ↦ ?_⟩
      · classical
        by_cases hbox : ∀ u : W, E.SimplifiedSatisfies V u
        · obtain ⟨s', hs', hv⟩ := (ih dL).1 W V
          obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hs'
          refine ⟨s, hs, fun w ↦ H5Deriv.seqHoldsAt_iff.mpr fun hΓ ↦ ?_⟩
          have hvw := H5Deriv.seqHoldsAt_iff.mp (hv w)
          refine hvw fun C hC ↦ ?_
          rcases Multiset.mem_cons.mp hC with hCE | hCs
          exacts [hCE ▸ hbox, hΓ C hCs]
        · obtain ⟨s', hs', hv⟩ := (ih dR).1 W V
          obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hs'
          refine ⟨s, hs, fun w ↦ H5Deriv.seqHoldsAt_iff.mpr fun hΓ ↦ ?_⟩
          obtain ⟨B, hB, hBw⟩ := H5Deriv.seqHoldsAt_iff.mp (hv w) hΓ
          rcases Multiset.mem_cons.mp hB with hBE | hBs
          · subst hBE; exact False.elim (hbox hBw)
          · exact ⟨B, hBs, hBw⟩
      · subst hH
        exact ⟨.cut E.box hE Γ Δ (Classical.choice ((ih dR).2 Γ (E.box ::ₘ Δ) rfl))
          (Classical.choice ((ih dL).2 (E.box ::ₘ Γ) Δ rfl))⟩

/-- Soundness of $\mathsf{H(S5')}$ with respect to simplified $\mathsf{S5}$ semantics. -/
theorem HS5Deriv.sound {P : Type u} {H : S5HyperSeq P} (d : HS5Deriv H) :
    ∀ (W : Type w) (V : P → Set W), ∃ s ∈ H, ∀ w : W, H5Deriv.seqHoldsAt V w s := by
  obtain ⟨n, hd⟩ := d.toExtBounded
  exact (hd.toSS5Deriv.{u, w} n).1

/-- Every hypersequent derivable in $\mathsf{H(S5')}$ has an $\mathsf{S5}$-valid formula
translation under `hyperSeqFormula`. -/
theorem HS5Deriv.sound_hyperSeqFormula {P : Type u} {H : S5HyperSeq P} (d : HS5Deriv H) :
    S5Formula.IsS5Valid.{u, w} (hyperSeqFormula H) :=
  (isS5Valid_hyperSeqFormula_iff H).mpr fun W _ V ↦ d.sound W V

/-- **Hypersequents to Sequents with Analytic Cuts**: every cut-free hypersequent derivation in
$\mathsf{H(S5')}$ of a single-component hypersequent $\Gamma \Rightarrow \Delta$ translates to a
Gentzen sequent derivation of $\Gamma \Rightarrow \Delta$ in $\mathsf{S(S5)}$ (using rule $(5)$)
whose cut formulas are all subformulas of $\Gamma \Rightarrow \Delta$ (genuine analytic cuts). -/
theorem HS5Deriv.toSS5AnalyticDeriv {P : Type u} {Γ Δ : Multiset (S5Formula P)}
    (d : HS5Deriv {(Γ, Δ)}) : Nonempty (SS5AnalyticDeriv (Γ, Δ)) := by
  obtain ⟨n, hd⟩ := d.toExtBounded
  refine ((hd.mono (fun B hB ↦ ?_) le_rfl).toSS5Deriv.{u, u} n).2 Γ Δ rfl
  obtain ⟨s, hs, hBs⟩ := hB
  rw [Multiset.mem_singleton] at hs
  exact hs ▸ hBs

/-- Gentzen sequent derivation of axiom $5$ in $\mathsf{S(S5)}$ using analytic cuts only. -/
theorem SS5AnalyticDeriv.axiomFive {P : Type u} (A : S5Formula P) :
    Nonempty (SS5AnalyticDeriv (0, {A.box.neg.imp A.box.neg.box})) :=
  (HS5Deriv.axiomFive A).toSS5AnalyticDeriv

end Papers.arxiv_2312_03426
