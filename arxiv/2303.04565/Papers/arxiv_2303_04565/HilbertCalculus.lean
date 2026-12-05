module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04565.ParaconsistentProbabilities
public import Papers.arxiv_2303_04565.Classicalization
public import Papers.arxiv_2303_04565.LukasiewiczTriangle
public import Papers.arxiv_2303_04565.TwoLayeredLogics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hilbert-Style Axiomatisation and Weak Completeness for `4Pr^{Ł_△}`

This module formalizes the Hilbert-style proof system
$\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$ for the two-layered paraconsistent
probability logic $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$, proves soundness for arbitrary
premise sets and weak completeness for finite premise sets via reduction to $\mathrm{\L}_\triangle$
validity and finite upset/Möbius classicalization, and separates premise-sensitive
$\triangle$-necessitation from the zero-premise rule under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.04565».IsHFourAxiom`, `Papers.«arxiv-2303.04565».HFourProvable`: axiom
  schemata and provability relation
  $\Xi \vdash_{\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}} \alpha$.
- `Papers.«arxiv-2303.04565».HFourProvableZeroPremise`,
  `Papers.«arxiv-2303.04565».fourLukProbEntails_singleton_tri_self`,
  `Papers.«arxiv-2303.04565».not_hFourProvableZeroPremise_singleton_tri`: formal separation showing
  that restricting $\triangle\mathsf{nec}$ to empty premise sets makes
  $\{\mathsf{Bl}\,p\} \models \triangle\mathsf{Bl}\,p$ unprovable.
- `Papers.«arxiv-2303.04565».isHFourAxiom_valid`,
  `Papers.«arxiv-2303.04565».fourLukProbEntails_of_hFourProvable`: soundness of all axioms and
  inference rules for arbitrary premise sets.
- `Papers.«arxiv-2303.04565».hFourProvable_of_fourLukProbEntails_finset`,
  `Papers.«arxiv-2303.04565».fourLukProbEntails_finset_iff_hFourProvable`,
  `Papers.«arxiv-2303.04565».fourLukProbValid_iff_hFourProvable`: weak completeness and equivalence
  between semantic entailment and Hilbert provability for finite theories.

## Source correspondence

Formalizes Section 4 (`\label{sec:axioms}`, `main.tex` lines 381–417)
of `arXiv:2303.04565`:

- `\label{def:HfourLukProb}` (lines 385–400): `IsHFourAxiom`, `HFourProvable`,
  `HFourProvableZeroPremise`.
- `\label{theorem:completeness}` (lines 403–414) and Remark (lines 415–417):
  `isHFourAxiom_valid`, `fourLukProbEntails_of_hFourProvable`,
  `hFourProvable_of_fourLukProbEntails_finset`, `fourLukProbEntails_finset_iff_hFourProvable`,
  `fourLukProbValid_iff_hFourProvable` (constructing the countermodel via classical probability
  measures over `FinBDState F`).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

universe u

/-! ### Section 1: Hilbert-Style Calculus `H_{4Pr^{Ł_△}}` -/

/-- Axiom schemata of the Hilbert-style calculus
$\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$. -/
inductive IsHFourAxiom {V : Type u} : FourLukProbForm V → Prop where
  /-- Instantiation of any $\mathrm{\L}_\triangle$-valid formula into
  $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
  | lukTri {n : ℕ} (φ : LukTriForm (Fin n)) (hvalid : LukTriValid φ)
      (f : Fin n → FourLukProbForm V) : IsHFourAxiom (φ.instFour f)
  /-- Modal congruence for $\mathsf{BD}$-equivalent formulas:
  $\mathsf{X}\varphi \leftrightarrow \mathsf{X}\chi$. -/
  | equiv (X : FourModality) {φ χ : BDForm V} (heq : BDValidEquiv φ χ) :
      IsHFourAxiom ((X.modal φ).iff (X.modal χ))
  /-- Contradiction pure-belief elimination: ${\sim}\mathsf{Bl}(\varphi \wedge \neg\varphi)$. -/
  | contrPureBel (φ : BDForm V) : IsHFourAxiom (.sim (.bl (φ.conj φ.neg)))
  /-- Contradiction conflict invariance:
  $\mathsf{Cf}\varphi \leftrightarrow \mathsf{Cf}(\varphi \wedge \neg\varphi)$. -/
  | contrConfl (φ : BDForm V) :
      IsHFourAxiom ((FourLukProbForm.cf φ).iff (FourLukProbForm.cf (φ.conj φ.neg)))
  /-- Negation pure-belief duality: $\mathsf{Bl}\neg\varphi \leftrightarrow \mathsf{Db}\varphi$. -/
  | negPureBel (φ : BDForm V) :
      IsHFourAxiom ((FourLukProbForm.bl φ.neg).iff (FourLukProbForm.db φ))
  /-- Negation conflict invariance: $\mathsf{Cf}\neg\varphi \leftrightarrow \mathsf{Cf}\varphi$. -/
  | negConfl (φ : BDForm V) :
      IsHFourAxiom ((FourLukProbForm.cf φ.neg).iff (FourLukProbForm.cf φ))
  /-- Monotonicity of belief-plus-conflict under $\mathsf{BD}$-valid sequents
  $\varphi \vdash \chi$. -/
  | mon {φ χ : BDForm V} (hseq : BDValidSequent φ χ) :
      IsHFourAxiom (((FourLukProbForm.bl φ).add (.cf φ)).imp ((FourLukProbForm.bl χ).add (.cf χ)))
  /-- Partition exhaustion:
  $(\mathsf{Bl}\varphi \oplus \mathsf{Db}\varphi \oplus \mathsf{Cf}\varphi) \oplus
  \mathsf{Uc}\varphi$. -/
  | part1 (φ : BDForm V) :
      IsHFourAxiom ((((FourLukProbForm.bl φ).add (.db φ)).add (.cf φ)).add (.uc φ))
  /-- Partition non-overflow across every permutation of the four modalities. -/
  | part2 (X₁ X₂ X₃ X₄ : FourModality)
      (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h14 : X₁ ≠ X₄)
      (h23 : X₂ ≠ X₃) (h24 : X₂ ≠ X₄) (h34 : X₃ ≠ X₄) (φ : BDForm V) :
      IsHFourAxiom ((((((X₁.modal φ).add (X₂.modal φ)).add (X₃.modal φ)).add
        (X₄.modal φ)).sub (X₄.modal φ)).iff
        (((X₁.modal φ).add (X₂.modal φ)).add (X₃.modal φ)))
  /-- Inclusion-exclusion for belief-plus-conflict over $\varphi \vee \chi$ and
  $\varphi \wedge \chi$. -/
  | ex (φ χ : BDForm V) :
      IsHFourAxiom (((FourLukProbForm.bl (φ.disj χ)).add (.cf (φ.disj χ))).iff
        ((((FourLukProbForm.bl φ).add (.cf φ)).sub
          ((FourLukProbForm.bl (φ.conj χ)).add (.cf (φ.conj χ)))).add
          ((FourLukProbForm.bl χ).add (.cf χ))))
  /-- Non-overflow condition preventing truncated addition saturation in inclusion-exclusion. -/
  | exNoOverflow (φ χ : BDForm V) :
      IsHFourAxiom ((((FourLukProbForm.bl φ).add (.cf φ)).sub
        ((FourLukProbForm.bl (φ.conj χ)).add (.cf (φ.conj χ)))).imp
        (.sim ((FourLukProbForm.bl χ).add (.cf χ))))

/-- Derivability $\Xi \vdash_{\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}} \alpha$
from premise set $\Xi$. -/
inductive HFourProvable {V : Type u} (Ξ : Set (FourLukProbForm V)) :
    FourLukProbForm V → Prop where
  /-- Premise introduction from $\Xi$. -/
  | hyp {α : FourLukProbForm V} : α ∈ Ξ → HFourProvable Ξ α
  /-- Axiom schema introduction. -/
  | ax {α : FourLukProbForm V} : IsHFourAxiom α → HFourProvable Ξ α
  /-- Modus ponens for Łukasiewicz implication. -/
  | mp {α β : FourLukProbForm V} :
      HFourProvable Ξ (α.imp β) → HFourProvable Ξ α → HFourProvable Ξ β
  /-- Baaz $\triangle$-necessitation rule preserving premises $\Xi$. -/
  | triNec {α : FourLukProbForm V} : HFourProvable Ξ α → HFourProvable Ξ (.tri α)

/-- Monotonicity of `HFourProvable` under inclusion of premise sets. -/
theorem HFourProvable.mono {V : Type u} {Ξ₁ Ξ₂ : Set (FourLukProbForm V)}
    (hsub : Ξ₁ ⊆ Ξ₂) {α : FourLukProbForm V} (h : HFourProvable Ξ₁ α) : HFourProvable Ξ₂ α := by
  induction h with
  | hyp hm => exact .hyp (hsub hm)
  | ax hax => exact .ax hax
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | triNec _ ih => exact .triNec ih

/-- Cut admissibility for `HFourProvable`: if every premise in $\Xi_1$ is provable from $\Xi_2$,
then any consequence of $\Xi_1$ is provable from $\Xi_2$. -/
theorem HFourProvable.cut {V : Type u} {Ξ₁ Ξ₂ : Set (FourLukProbForm V)}
    (hcut : ∀ γ ∈ Ξ₁, HFourProvable Ξ₂ γ) {α : FourLukProbForm V}
    (h : HFourProvable Ξ₁ α) : HFourProvable Ξ₂ α := by
  induction h with
  | hyp hm => exact hcut _ hm
  | ax hax => exact .ax hax
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | triNec _ ih => exact .triNec ih

/-- Literal variant of `HFourProvable` restricting $\triangle\mathsf{nec}$ to derivations from
the empty premise set $\emptyset$. -/
inductive HFourProvableZeroPremise {V : Type u} :
    Set (FourLukProbForm V) → FourLukProbForm V → Prop where
  /-- Premise introduction from $\Xi$. -/
  | hyp {Ξ : Set (FourLukProbForm V)} {α : FourLukProbForm V} :
      α ∈ Ξ → HFourProvableZeroPremise Ξ α
  /-- Axiom schema introduction. -/
  | ax {Ξ : Set (FourLukProbForm V)} {α : FourLukProbForm V} :
      IsHFourAxiom α → HFourProvableZeroPremise Ξ α
  /-- Modus ponens for Łukasiewicz implication. -/
  | mp {Ξ : Set (FourLukProbForm V)} {α β : FourLukProbForm V} :
      HFourProvableZeroPremise Ξ (α.imp β) → HFourProvableZeroPremise Ξ α →
      HFourProvableZeroPremise Ξ β
  /-- Zero-premise-only Baaz $\triangle$-necessitation rule. -/
  | triNec {Ξ : Set (FourLukProbForm V)} {α : FourLukProbForm V} :
      HFourProvableZeroPremise ∅ α → HFourProvableZeroPremise Ξ (.tri α)

/-! ### Section 2: Soundness and Zero-Premise `△nec` Counterexample -/

private lemma modal_eval_eq_of_bdValidEquiv {V : Type u} {W : Type u} [Nonempty W]
    (M : FourLukProbModel V W) (X : FourModality) {φ χ : BDForm V} (heq : BDValidEquiv φ χ) :
    M.e (X.modal φ) = M.e (X.modal χ) := by
  obtain ⟨hpos, hneg⟩ := heq.ext_eq M.toBDModel
  rw [M.e_eq_eval, M.e_eq_eval, BDFourProbModel.eval_modal, BDFourProbModel.eval_modal]
  cases X <;> simp [BDModel.extPureBel_def, BDModel.extPureDisbel_def,
    BDModel.extConfl_def, BDModel.extUncert_def, hpos, hneg]

/-- Every axiom schema of $\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$ is valid in
all $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ models. -/
theorem isHFourAxiom_valid {V : Type u} {α : FourLukProbForm V} (h : IsHFourAxiom α) :
    FourLukProbValid α := by
  intro W _ M
  cases h with
  | lukTri φ hvalid f =>
    rw [M.e_eq_eval, BDFourProbModel.eval_instFour]
    exact hvalid _ fun i ↦ M.toBDFourProbModel.eval_mem_Icc (f i)
  | equiv X heq =>
    rw [M.e_iff, lukIff_eq_one_iff]
    exact modal_eval_eq_of_bdValidEquiv M X heq
  | contrPureBel φ =>
    rw [M.e_sim, M.e_bl, M.contr_pureBel φ, lukSim_def]; norm_num
  | contrConfl φ =>
    rw [M.e_iff, lukIff_eq_one_iff, M.e_cf, M.e_cf, M.contr_confl φ]
  | negPureBel φ =>
    rw [M.e_iff, lukIff_eq_one_iff, M.e_bl, M.e_db, M.neg_pureBel φ]
  | negConfl φ =>
    rw [M.e_iff, lukIff_eq_one_iff, M.e_cf, M.e_cf, M.neg_confl φ]
  | mon hseq =>
    rw [M.e_imp, M.e_add, M.e_add, M.e_bl, M.e_cf, M.e_bl, M.e_cf,
      lukImp_eq_one_iff, lukAdd_def, lukAdd_def]
    exact min_le_min_left 1 (M.bcMon (hseq.validSequent M.toBDModel))
  | part1 φ =>
    rw [M.e_add, M.e_add, M.e_add]
    have hp := M.part φ
    have hsum : M.e (.bl φ) + M.e (.db φ) + M.e (.cf φ) + M.e (.uc φ) = 1 := by
      simp only [M.e_bl, M.e_db, M.e_cf, M.e_uc]; linarith
    exact ((lukAdd_four_partition_iff (M.e_mem_Icc _) (M.e_mem_Icc _)
      (M.e_mem_Icc _) (M.e_mem_Icc _)).mpr hsum).1
  | part2 X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34 φ =>
    rw [M.e_iff, lukIff_eq_one_iff, M.e_sub, M.e_add, M.e_add, M.e_add]
    have hsum : M.e (X₁.modal φ) + M.e (X₂.modal φ) + M.e (X₃.modal φ) + M.e (X₄.modal φ) = 1 := by
      have hp := M.part φ
      rw [M.e_eq_eval, M.e_eq_eval, M.e_eq_eval, M.e_eq_eval]
      cases X₁ <;> cases X₂ <;> cases X₃ <;> cases X₄ <;>
        first
        | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14
        | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h34
        | (simp only [BDFourProbModel.eval_modal]; linarith)
    exact ((lukAdd_four_partition_iff (M.e_mem_Icc _) (M.e_mem_Icc _)
      (M.e_mem_Icc _) (M.e_mem_Icc _)).mpr hsum).2.2.2.2
  | ex φ χ =>
    rw [M.e_iff, lukIff_eq_one_iff, M.e_add, M.e_add, M.e_sub, M.e_add, M.e_add, M.e_add]
    simp only [M.e_bl, M.e_cf]
    have hφ := M.posMass_mem_Icc φ; have hχ := M.posMass_mem_Icc χ
    have hand := M.posMass_mem_Icc (φ.conj χ); have hor := M.posMass_mem_Icc (φ.disj χ)
    have hle : M.posMass (φ.conj χ) ≤ M.posMass φ :=
      M.bcMon ((bdValidSequent_conj_left φ χ).validSequent M.toBDModel)
    have hex := M.bcEx φ χ
    simp only [BDFourProbModel.posMass_def] at hφ hχ hand hor hle
    simp only [lukAdd_def, lukSub_def]
    rw [min_eq_right hor.2, min_eq_right hφ.2, min_eq_right hand.2, min_eq_right hχ.2,
      max_eq_right (by linarith), min_eq_right (by linarith [hor.2])]
    linarith
  | exNoOverflow φ χ =>
    rw [M.e_imp, lukImp_eq_one_iff, M.e_sub, M.e_add, M.e_add, M.e_sim, M.e_add]
    simp only [M.e_bl, M.e_cf]
    have hφ := M.posMass_mem_Icc φ; have hχ := M.posMass_mem_Icc χ
    have hand := M.posMass_mem_Icc (φ.conj χ); have hor := M.posMass_mem_Icc (φ.disj χ)
    have hle : M.posMass (φ.conj χ) ≤ M.posMass φ :=
      M.bcMon ((bdValidSequent_conj_left φ χ).validSequent M.toBDModel)
    have hex := M.bcEx φ χ
    simp only [BDFourProbModel.posMass_def] at hφ hχ hand hor hle
    simp only [lukAdd_def, lukSub_def, lukSim_def]
    rw [min_eq_right hφ.2, min_eq_right hand.2, min_eq_right hχ.2, max_eq_right (by linarith)]
    linarith [hor.2]

/-- Soundness of $\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$ for arbitrary
premise sets $\Xi$:
$\Xi \vdash_{\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}} \alpha$
implies $\Xi \models_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}} \alpha$. -/
theorem fourLukProbEntails_of_hFourProvable {V : Type u} {Ξ : Set (FourLukProbForm V)}
    {α : FourLukProbForm V} (h : HFourProvable Ξ α) : FourLukProbEntails Ξ α := by
  rw [fourLukProbEntails_iff]
  intro W _ M hΞ
  induction h with
  | hyp hm => exact hΞ _ hm
  | ax hax => exact isHFourAxiom_valid hax W M
  | mp _ _ ih1 ih2 =>
    have himp := ih1; rw [M.e_imp, lukImp_eq_one_iff, ih2] at himp
    exact le_antisymm (M.e_mem_Icc _).2 himp
  | triNec _ ih =>
    rw [M.e_tri, ih, lukTri_one]

/-- Semantically, $\{\mathsf{Bl}\,p\} \models_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}
\triangle\mathsf{Bl}\,p$. -/
theorem fourLukProbEntails_singleton_tri_self {V : Type u} (p : V) :
    FourLukProbEntails {FourLukProbForm.bl (.var p)} (.tri (.bl (.var p))) := by
  rw [fourLukProbEntails_iff]
  intro W _ M hΞ
  have hp : M.e (.bl (.var p)) = 1 := hΞ _ rfl
  rw [M.e_tri, hp, lukTri_one]

private def iterImp {V : Type*} : ℕ → FourLukProbForm V → FourLukProbForm V → FourLukProbForm V
  | 0, _, β => β
  | k + 1, γ, β => γ.imp (iterImp k γ β)

private lemma eval_iterImp {V : Type u} {W : Type u} [Nonempty W] (M : FourLukProbModel V W)
    (γ β : FourLukProbForm V) :
    ∀ k : ℕ, M.e (iterImp k γ β) = min 1 ((k : ℝ) * (1 - M.e γ) + M.e β)
  | 0 => by simp [iterImp, (M.e_mem_Icc β).2]
  | k + 1 => by
    rw [iterImp, M.e_imp, eval_iterImp M γ β k, lukImp_def]
    have hc : 0 ≤ 1 - M.e γ := sub_nonneg.mpr (M.e_mem_Icc γ).2
    rcases le_total 1 ((k : ℝ) * (1 - M.e γ) + M.e β) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by push_cast; linarith)]
    · rw [min_eq_right h]; congr 1; push_cast; ring

private lemma hFourProvable_of_zeroPremise_empty {V : Type u} {Ξ : Set (FourLukProbForm V)}
    {α : FourLukProbForm V} (h : HFourProvableZeroPremise Ξ α) (hΞ : Ξ = ∅) :
    HFourProvable ∅ α := by
  induction h with
  | hyp hm => subst hΞ; exact False.elim hm
  | ax hax => exact .ax hax
  | mp _ _ ih1 ih2 => exact .mp (ih1 hΞ) (ih2 hΞ)
  | triNec _ ih => exact .triNec (ih rfl)

/-- Under zero-premise-only $\triangle\mathsf{nec}$, $\triangle\mathsf{Bl}\,p$ is not derivable
from $\{\mathsf{Bl}\,p\}$, separating literal `\label{def:HfourLukProb}` from semantic
entailment. -/
theorem not_hFourProvableZeroPremise_singleton_tri {V : Type u} (p : V) :
    ¬ HFourProvableZeroPremise {FourLukProbForm.bl (.var p)} (.tri (.bl (.var p))) := by
  classical
  let γ₀ : FourLukProbForm V := .bl (.var p)
  have hkey : ∀ {Ξ : Set (FourLukProbForm V)} {β : FourLukProbForm V},
      HFourProvableZeroPremise Ξ β → Ξ = {γ₀} →
      ∃ k : ℕ, FourLukProbValid (iterImp k γ₀ β) := by
    intro Ξ β h
    induction h with
    | hyp hm =>
      intro hΞ; subst hΞ
      rw [Set.mem_singleton_iff] at hm; subst hm
      refine ⟨1, fun W _ M ↦ ?_⟩
      rw [iterImp, iterImp, M.e_imp, lukImp_eq_one_iff]
    | ax hax => intro _; exact ⟨0, isHFourAxiom_valid hax⟩
    | @mp _ α₁ β₁ _ _ ih1 ih2 =>
      intro hΞ
      rcases ih1 hΞ with ⟨k₁, hk₁⟩; rcases ih2 hΞ with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, fun W _ M ↦ ?_⟩
      have h1 := hk₁ W M; have h2 := hk₂ W M
      rw [eval_iterImp, min_eq_left_iff, M.e_imp, lukImp_def] at h1
      rw [eval_iterImp, min_eq_left_iff] at h2
      rw [eval_iterImp, min_eq_left_iff]; push_cast
      have hmle : min 1 (1 - M.e α₁ + M.e β₁) ≤ 1 - M.e α₁ + M.e β₁ := min_le_right _ _
      linarith
    | triNec h0 =>
      intro _
      refine ⟨0, fun W _ M ↦ ?_⟩
      have hv : FourLukProbValid _ :=
        (fourLukProbEntails_empty_iff _).mp
          (fourLukProbEntails_of_hFourProvable (hFourProvable_of_zeroPremise_empty h0 rfl))
      rw [iterImp, M.e_tri, hv W M, lukTri_one]
  intro hderiv
  obtain ⟨k, hk⟩ := hkey hderiv rfl
  let ε : ℝ := 1 / ((k : ℝ) + 2)
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hε_pos : 0 < ε := div_pos zero_lt_one hk2
  have hε_lt : ε < 1 := by
    rw [div_lt_one hk2]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  let w : ULift.{u} Bool → ℝ := fun b ↦ if b.down then 1 - ε else ε
  have hw_nonneg : ∀ b, 0 ≤ w b := fun ⟨b⟩ ↦ by cases b <;> dsimp [w] <;> linarith
  have hw_sum : ∑ b : ULift.{u} Bool, w b = 1 := by
    have hu : (Finset.univ : Finset (ULift.{u} Bool)) = {ULift.up true, ULift.up false} := by
      ext ⟨b⟩; cases b <;> simp
    rw [hu, Finset.sum_pair (by intro h; cases h)]; simp [w]
  let bdM : BDModel V (ULift.{u} Bool) :=
    { valPos := fun q ↦ if q = p then {ULift.up true} else ∅,
      valNeg := fun q ↦ if q = p then {ULift.up false} else ∅ }
  let C : ClassicalBDProbModel V (ULift.{u} Bool) :=
    ClassicalBDProbModel.ofFinWeight bdM w hw_nonneg hw_sum
  let M : FourLukProbModel V (ULift.{u} Bool) := C.toBDFourProbModel.toFourLukProbModel
  have hγ₀ : M.e γ₀ = 1 - ε := by
    have hu : (Finset.univ : Finset (ULift.{u} Bool)) = {ULift.up true, ULift.up false} := by
      ext ⟨b⟩; cases b <;> simp
    have hvalPos : C.valPos p = {ULift.up true} := by
      rw [show C = ClassicalBDProbModel.ofFinWeight bdM w hw_nonneg hw_sum from rfl,
        ClassicalBDProbModel.ofFinWeight_valPos]; simp [bdM]
    have hvalNeg : C.valNeg p = {ULift.up false} := by
      rw [show C = ClassicalBDProbModel.ofFinWeight bdM w hw_nonneg hw_sum from rfl,
        ClassicalBDProbModel.ofFinWeight_valNeg]; simp [bdM]
    have hprob : C.prob {ULift.up true} = 1 - ε := by
      rw [show C = ClassicalBDProbModel.ofFinWeight bdM w hw_nonneg hw_sum from rfl,
        ClassicalBDProbModel.ofFinWeight_prob_def, hu,
        Finset.sum_pair (by intro h; cases h)]
      simp [w]
    have hext : C.extPureBel (.var p) = {ULift.up true} := by
      ext ⟨b⟩
      simp only [BDModel.extPureBel_def, BDModel.extPos_var, BDModel.extNeg_var, hvalPos,
        hvalNeg, Set.mem_sdiff, Set.mem_singleton_iff, ULift.up.injEq]
      cases b <;> decide
    rw [show M = C.toBDFourProbModel.toFourLukProbModel from rfl,
      BDFourProbModel.toFourLukProbModel_e, show γ₀ = .bl (.var p) from rfl,
      BDFourProbModel.eval_bl, ClassicalBDProbModel.toBDFourProbModel_mu4]
    change C.prob (C.extPureBel (.var p)) = 1 - ε
    rw [hext, hprob]
  have htri : M.e (.tri (.bl (.var p))) = 0 := by
    change M.e (.tri γ₀) = 0
    rw [M.e_tri, hγ₀]; exact lukTri_of_ne_one (by linarith)
  have hval := hk (ULift.{u} Bool) M
  rw [eval_iterImp, hγ₀, htri, min_eq_left_iff] at hval
  have hlt : (k : ℝ) * (1 - (1 - ε)) + 0 < 1 := by
    have hmul : (k : ℝ) * ε = (k : ℝ) / ((k : ℝ) + 2) := by simp [ε, div_eq_mul_inv]
    have hsub : 1 - (1 - ε) = ε := by ring
    rw [hsub, hmul, add_zero, div_lt_one hk2]
    linarith
  linarith

/-- The ten printed axiom schemata of $\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$
(`Definition 12`, excluding the non-overflow guard `exNoOverflow`). -/
inductive IsPrintedHFourAxiom {V : Type u} : FourLukProbForm V → Prop where
  | lukTri {n : ℕ} (φ : LukTriForm (Fin n)) (hvalid : LukTriValid φ)
      (f : Fin n → FourLukProbForm V) : IsPrintedHFourAxiom (φ.instFour f)
  | equiv (X : FourModality) {φ χ : BDForm V} (heq : BDValidEquiv φ χ) :
      IsPrintedHFourAxiom ((X.modal φ).iff (X.modal χ))
  | contrPureBel (φ : BDForm V) : IsPrintedHFourAxiom (.sim (.bl (φ.conj φ.neg)))
  | contrConfl (φ : BDForm V) :
      IsPrintedHFourAxiom ((FourLukProbForm.cf φ).iff (FourLukProbForm.cf (φ.conj φ.neg)))
  | negPureBel (φ : BDForm V) :
      IsPrintedHFourAxiom ((FourLukProbForm.bl φ.neg).iff (FourLukProbForm.db φ))
  | negConfl (φ : BDForm V) :
      IsPrintedHFourAxiom ((FourLukProbForm.cf φ.neg).iff (FourLukProbForm.cf φ))
  | mon {φ χ : BDForm V} (hseq : BDValidSequent φ χ) :
      IsPrintedHFourAxiom
        (((FourLukProbForm.bl φ).add (.cf φ)).imp ((FourLukProbForm.bl χ).add (.cf χ)))
  | part1 (φ : BDForm V) :
      IsPrintedHFourAxiom ((((FourLukProbForm.bl φ).add (.db φ)).add (.cf φ)).add (.uc φ))
  | part2 (X₁ X₂ X₃ X₄ : FourModality)
      (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h14 : X₁ ≠ X₄)
      (h23 : X₂ ≠ X₃) (h24 : X₂ ≠ X₄) (h34 : X₃ ≠ X₄) (φ : BDForm V) :
      IsPrintedHFourAxiom
        ((((((X₁.modal φ).add (X₂.modal φ)).add (X₃.modal φ)).add (X₄.modal φ)).sub
          (X₄.modal φ)).iff (((X₁.modal φ).add (X₂.modal φ)).add (X₃.modal φ)))
  | ex (φ χ : BDForm V) :
      IsPrintedHFourAxiom
        (((FourLukProbForm.bl (φ.disj χ)).add (.cf (φ.disj χ))).iff
          ((((FourLukProbForm.bl φ).add (.cf φ)).sub
            ((FourLukProbForm.bl (φ.conj χ)).add (.cf (φ.conj χ)))).add
            ((FourLukProbForm.bl χ).add (.cf χ))))

private noncomputable def submodVal : Bool → Bool → ℝ
  | false, false => 0
  | true, true => 1
  | _, _ => 3 / 4

private lemma submodVal_mem_Icc (a b : Bool) : submodVal a b ∈ Set.Icc (0 : ℝ) 1 := by
  cases a <;> cases b <;> constructor <;> norm_num [submodVal]

private lemma submodVal_compl_sum_le_one {a c b d : Bool} (hac : (a && c) = false)
    (hbd : (b && d) = false) (had : a = true → d = false) (hbc : b = true → c = false) :
    submodVal a b + submodVal c d ≤ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> norm_num [submodVal]

private lemma submodVal_mono {a a' b b' : Bool} (ha : a = true → a' = true)
    (hb : b = true → b' = true) : submodVal a b ≤ submodVal a' b' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all <;> norm_num [submodVal]

private lemma submodVal_trunc_ex (a b c d : Bool) : min 1
    (submodVal a b - submodVal (a && c) (b && d) + submodVal c d) =
      submodVal (a || c) (b || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [submodVal] <;> norm_num

private noncomputable def exNoOverflowCounterVal {V : Type*} (m : BDForm V → ℝ) :
    FourLukProbForm V → ℝ
  | .bl φ => m φ
  | .db φ => m φ.neg
  | .cf _ => 0
  | .uc φ => 1 - m φ - m φ.neg
  | .sim β => lukSim (exNoOverflowCounterVal m β)
  | .tri β => lukTri (exNoOverflowCounterVal m β)
  | .imp β β' => lukImp (exNoOverflowCounterVal m β) (exNoOverflowCounterVal m β')

/-- Counterexample valuation showing why `IsHFourAxiom.exNoOverflow` is required alongside the
printed axiom `ex` (`\label{def:HfourLukProb}`, line 396): there exists an outer valuation `e`
satisfying all ten printed axioms (and closed under modus ponens and $\triangle$-necessitation) on
which both `IsHFourAxiom.exNoOverflow` and real inclusion-exclusion additivity fail. -/
theorem exists_val_refuting_exNoOverflow :
    ∃ (e : FourLukProbForm (ULift.{u} Bool) → ℝ),
      (∀ β, e β ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ β, IsPrintedHFourAxiom β → e β = 1) ∧
      (∀ β β', e (β.imp β') = 1 → e β = 1 → e β' = 1) ∧
      (∀ β, e β = 1 → e (.tri β) = 1) ∧
      (∃ φ χ : BDForm (ULift.{u} Bool),
        e ((((FourLukProbForm.bl φ).add (.cf φ)).sub
          ((FourLukProbForm.bl (φ.conj χ)).add (.cf (φ.conj χ)))).imp
          (.sim ((FourLukProbForm.bl χ).add (.cf χ)))) ≠ 1 ∧
        e (.bl (φ.disj χ)) + e (.cf (φ.disj χ)) ≠
          e (.bl φ) + e (.cf φ) - (e (.bl (φ.conj χ)) + e (.cf (φ.conj χ))) +
            (e (.bl χ) + e (.cf χ))) := by
  classical
  let V := ULift.{u} Bool; let W := PUnit.{u + 1}; let w0 : W := PUnit.unit
  let p : V := ULift.up false; let q : V := ULift.up true
  let bd0 : BDModel V W := { valPos := fun v ↦ if v = p then {w0} else ∅, valNeg := fun _ ↦ ∅ }
  let bd1 : BDModel V W := { valPos := fun v ↦ if v = q then {w0} else ∅, valNeg := fun _ ↦ ∅ }
  let mkBool (bd : BDModel V W) φ := @decide (bd.SatPos w0 φ) (Classical.propDecidable _)
  have hmk_conj : ∀ (bd : BDModel V W) (φ χ : BDForm V),
      mkBool bd (φ.conj χ) = (mkBool bd φ && mkBool bd χ) := fun bd φ χ ↦ by
    by_cases h1 : bd.SatPos w0 φ <;> by_cases h2 : bd.SatPos w0 χ <;> simp [mkBool, h1, h2]
  have hmk_disj : ∀ (bd : BDModel V W) (φ χ : BDForm V),
      mkBool bd (φ.disj χ) = (mkBool bd φ || mkBool bd χ) := fun bd φ χ ↦ by
    by_cases h1 : bd.SatPos w0 φ <;> by_cases h2 : bd.SatPos w0 χ <;> simp [mkBool, h1, h2]
  have hmk_neg_conj : ∀ (bd : BDModel V W) (φ χ : BDForm V),
      mkBool bd (φ.conj χ).neg = (mkBool bd φ.neg || mkBool bd χ.neg) := fun bd φ χ ↦ by
    by_cases h1 : bd.SatNeg w0 φ <;> by_cases h2 : bd.SatNeg w0 χ <;>
      simp [mkBool, BDModel.satPos_neg, h1, h2]
  have hmk_neg_disj : ∀ (bd : BDModel V W) (φ χ : BDForm V),
      mkBool bd (φ.disj χ).neg = (mkBool bd φ.neg && mkBool bd χ.neg) := fun bd φ χ ↦ by
    by_cases h1 : bd.SatNeg w0 φ <;> by_cases h2 : bd.SatNeg w0 χ <;>
      simp [mkBool, BDModel.satPos_neg, h1, h2]
  let t0 := mkBool bd0; let t1 := mkBool bd1
  have ht0_conj : ∀ φ χ, t0 (φ.conj χ) = (t0 φ && t0 χ) := hmk_conj bd0
  have ht1_conj : ∀ φ χ, t1 (φ.conj χ) = (t1 φ && t1 χ) := hmk_conj bd1
  have ht0_disj : ∀ φ χ, t0 (φ.disj χ) = (t0 φ || t0 χ) := hmk_disj bd0
  have ht1_disj : ∀ φ χ, t1 (φ.disj χ) = (t1 φ || t1 χ) := hmk_disj bd1
  have ht0_neg_conj : ∀ φ χ : BDForm V, t0 (φ.conj χ).neg = (t0 φ.neg || t0 χ.neg) :=
    hmk_neg_conj bd0
  have ht1_neg_conj : ∀ φ χ : BDForm V, t1 (φ.conj χ).neg = (t1 φ.neg || t1 χ.neg) :=
    hmk_neg_conj bd1
  have ht0_neg_disj : ∀ φ χ : BDForm V, t0 (φ.disj χ).neg = (t0 φ.neg && t0 χ.neg) :=
    hmk_neg_disj bd0
  have ht1_neg_disj : ∀ φ χ : BDForm V, t1 (φ.disj χ).neg = (t1 φ.neg && t1 χ.neg) :=
    hmk_neg_disj bd1
  have hinv : ∀ φ : BDForm V,
      ((t0 φ && t0 φ.neg) = false ∧ (t1 φ && t1 φ.neg) = false) ∧
      ((t0 φ = true → t1 φ.neg = false) ∧ (t1 φ = true → t0 φ.neg = false)) := by
    intro φ; induction φ with
    | var v =>
      by_cases hvp : v = p <;> by_cases hvq : v = q <;>
        simp [t0, t1, mkBool, bd0, bd1, hvp, hvq]
    | neg ψ ih =>
      rcases ih with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨⟨by rwa [Bool.and_comm], by rwa [Bool.and_comm]⟩, ⟨?_, ?_⟩⟩
      · intro h; by_contra h'
        exact Bool.noConfusion ((h4 (Bool.eq_true_of_not_eq_false h')).symm.trans h)
      · intro h; by_contra h'
        exact Bool.noConfusion ((h3 (Bool.eq_true_of_not_eq_false h')).symm.trans h)
    | conj ψ₁ ψ₂ ih1 ih2 =>
      rcases ih1 with ⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩; rcases ih2 with ⟨⟨ha2, hb2⟩, ⟨hc2, hd2⟩⟩
      simp only [ht0_conj, ht1_conj, ht0_neg_conj, ht1_neg_conj]
      refine ⟨⟨by cases h1 : t0 ψ₁ <;> cases h2 : t0 ψ₂ <;> simp_all,
               by cases h1 : t1 ψ₁ <;> cases h2 : t1 ψ₂ <;> simp_all⟩, ⟨?_, ?_⟩⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_false_iff]
        exact fun ⟨u1, u2⟩ ↦ ⟨hc1 u1, hc2 u2⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_false_iff]
        exact fun ⟨u1, u2⟩ ↦ ⟨hd1 u1, hd2 u2⟩
    | disj ψ₁ ψ₂ ih1 ih2 =>
      rcases ih1 with ⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩; rcases ih2 with ⟨⟨ha2, hb2⟩, ⟨hc2, hd2⟩⟩
      simp only [ht0_disj, ht1_disj, ht0_neg_disj, ht1_neg_disj]
      refine ⟨⟨by cases h1 : t0 ψ₁ <;> cases h2 : t0 ψ₂ <;> simp_all,
               by cases h1 : t1 ψ₁ <;> cases h2 : t1 ψ₂ <;> simp_all⟩, ⟨?_, ?_⟩⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_false_iff]
        rintro (u1 | u2); · exact Or.inl (hc1 u1)
        exact Or.inr (hc2 u2)
      · simp only [Bool.or_eq_true, Bool.and_eq_false_iff]
        rintro (u1 | u2); · exact Or.inl (hd1 u1)
        exact Or.inr (hd2 u2)
  let m : BDForm V → ℝ := fun φ ↦ submodVal (t0 φ) (t1 φ)
  have hm_mem : ∀ φ : BDForm V, m φ ∈ Set.Icc (0 : ℝ) 1 := fun φ ↦ submodVal_mem_Icc _ _
  have hm_sum : ∀ φ : BDForm V, m φ + m φ.neg ≤ 1 := fun φ ↦
    submodVal_compl_sum_le_one (hinv φ).1.1 (hinv φ).1.2 (hinv φ).2.1 (hinv φ).2.2
  have hm_contr : ∀ φ : BDForm V, m (φ.conj φ.neg) = 0 := fun φ ↦ by
    simp only [m, ht0_conj, ht1_conj, (hinv φ).1.1, (hinv φ).1.2, submodVal]
  have hm_mono : ∀ {φ χ : BDForm V}, BDValidSequent φ χ → m φ ≤ m χ := fun hseq ↦
    submodVal_mono
      (fun h ↦ decide_eq_true ((hseq W bd0).1 (of_decide_eq_true h)))
      (fun h ↦ decide_eq_true ((hseq W bd1).1 (of_decide_eq_true h)))
  let e := exNoOverflowCounterVal m
  have he_mem : ∀ β : FourLukProbForm V, e β ∈ Set.Icc (0 : ℝ) 1 := by
    intro β; induction β with
    | bl φ => exact hm_mem φ
    | db φ => exact hm_mem φ.neg
    | cf _ => exact ⟨le_rfl, zero_le_one⟩
    | uc φ => simp only [e, exNoOverflowCounterVal]; exact ⟨by linarith [hm_sum φ],
        by linarith [(hm_mem φ).1, (hm_mem φ.neg).1]⟩
    | sim _ ih => exact lukSim_mem_Icc ih
    | tri _ => exact lukTri_mem_Icc _
    | imp _ _ ih1 ih2 => exact lukImp_mem_Icc ih1 ih2
  have he_instFour : ∀ {n : ℕ} (φ : LukTriForm (Fin n)) (f : Fin n → FourLukProbForm V),
      e (φ.instFour f) = φ.eval (fun i ↦ e (f i)) := fun φ f ↦ by
    induction φ with
    | var _ => rfl
    | sim _ ih => exact congrArg lukSim ih
    | tri _ ih => exact congrArg lukTri ih
    | imp _ _ ih1 ih2 => exact congrArg₂ lukImp ih1 ih2
  have he_add : ∀ β β' : FourLukProbForm V, e (β.add β') = lukAdd (e β) (e β') := fun β β' ↦
    lukImp_lukSim_eq_lukAdd (e β) (e β')
  have he_sub : ∀ β β' : FourLukProbForm V, e (β.sub β') = lukSub (e β) (e β') := fun β β' ↦
    (lukSim_lukImp_lukSim_eq_lukMul (e β) (lukSim (e β'))).trans
      (lukMul_lukSim_eq_lukSub (e β) (e β'))
  have he_iff_one : ∀ {β β' : FourLukProbForm V}, e β = e β' → e (β.iff β') = 1 := by
    intro β β' h; have hmem := he_mem β
    have hself : min 1 (1 - e β' + e β') = 1 := min_eq_left (by linarith [hmem.1, hmem.2])
    change lukSim (lukImp (lukImp (e β) (e β')) (lukSim (lukImp (e β') (e β)))) = 1
    simp only [h, lukSim_def, lukImp_def, hself]; norm_num
  refine ⟨e, he_mem, ?_, ?_, ?_, ?_⟩
  · intro β hax; cases hax with
    | lukTri φ hvalid f =>
      rw [he_instFour]; exact hvalid (fun i ↦ e (f i)) (fun i ↦ he_mem (f i))
    | @equiv X φ χ heq =>
      have hpos : m φ = m χ := le_antisymm (hm_mono heq.1) (hm_mono heq.2)
      have hneg : m φ.neg = m χ.neg := le_antisymm
        (hm_mono fun U _ M ↦ ⟨by rw [BDModel.extPos_neg, BDModel.extPos_neg]; exact (heq.2 U M).2,
          by rw [BDModel.extNeg_neg, BDModel.extNeg_neg]; exact (heq.2 U M).1⟩)
        (hm_mono fun U _ M ↦ ⟨by rw [BDModel.extPos_neg, BDModel.extPos_neg]; exact (heq.1 U M).2,
          by rw [BDModel.extNeg_neg, BDModel.extNeg_neg]; exact (heq.1 U M).1⟩)
      refine he_iff_one ?_
      cases X <;> simp only [FourModality.modal_bl, FourModality.modal_db, FourModality.modal_cf,
        FourModality.modal_uc, e, exNoOverflowCounterVal]
      · exact hpos
      · exact hneg
      · exact le_antisymm (by linarith) (by linarith)
    | contrPureBel φ => simp [e, exNoOverflowCounterVal, lukSim_def, hm_contr]
    | contrConfl φ | negPureBel φ | negConfl φ => exact he_iff_one rfl
    | @mon φ χ hseq =>
      have hle := hm_mono hseq
      have hadd0_real : ∀ x : ℝ, x ≤ 1 → min 1 (x + 0) = x :=
        fun x hx ↦ by rw [add_zero]; exact min_eq_right hx
      simp only [e, he_add, exNoOverflowCounterVal, lukAdd_def, lukImp_def,
        hadd0_real (m φ) (hm_mem φ).2, hadd0_real (m χ) (hm_mem χ).2]
      exact min_eq_left (by linarith)
    | part1 φ =>
      have h1 := hm_mem φ; have h2 := hm_mem φ.neg; have hs := hm_sum φ
      have ha1 : lukAdd (m φ) (m φ.neg) = m φ + m φ.neg := min_eq_right hs
      have ha2 : lukAdd (m φ + m φ.neg) 0 = m φ + m φ.neg := by simp [lukAdd_def, hs]
      rw [he_add, he_add, he_add]; simp only [e, exNoOverflowCounterVal]
      rw [ha1, ha2, lukAdd_def]; exact min_eq_left (by linarith)
    | part2 X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34 φ =>
      refine he_iff_one ?_
      have hx : ∀ X : FourModality, e (X.modal φ) ∈ Set.Icc (0 : ℝ) 1 := fun X ↦ he_mem _
      have hsum4 : e (X₁.modal φ) + e (X₂.modal φ) + e (X₃.modal φ) + e (X₄.modal φ) = 1 := by
        cases X₁ <;> cases X₂ <;> cases X₃ <;> cases X₄ <;>
          simp only [ne_eq, not_true_eq_false] at h12 h13 h14 h23 h24 h34 <;>
          simp only [FourModality.modal_bl, FourModality.modal_db, FourModality.modal_cf,
            FourModality.modal_uc, e, exNoOverflowCounterVal] <;> ring
      have h1 := (hx X₁).1; have h2 := (hx X₂).1; have h3 := (hx X₃).1; have h4 := (hx X₄).1
      have ha12 : lukAdd (e (X₁.modal φ)) (e (X₂.modal φ)) = e (X₁.modal φ) + e (X₂.modal φ) :=
        min_eq_right (by linarith)
      have ha123 : lukAdd (e (X₁.modal φ) + e (X₂.modal φ)) (e (X₃.modal φ)) =
          e (X₁.modal φ) + e (X₂.modal φ) + e (X₃.modal φ) := min_eq_right (by linarith)
      have ha1234 : lukAdd (e (X₁.modal φ) + e (X₂.modal φ) + e (X₃.modal φ)) (e (X₄.modal φ)) =
          e (X₁.modal φ) + e (X₂.modal φ) + e (X₃.modal φ) + e (X₄.modal φ) :=
        min_eq_right (by linarith)
      rw [he_sub, he_add, he_add, he_add, ha12, ha123, ha1234, lukSub_def,
        max_eq_right (by linarith)]; linarith
    | ex φ χ =>
      refine he_iff_one ?_
      have hle : m (φ.conj χ) ≤ m φ := hm_mono (bdValidSequent_conj_left φ χ)
      have hadd0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, lukAdd x 0 = x := fun x hx ↦ by simp [lukAdd_def, hx.2]
      have hex : min 1 (m φ - m (φ.conj χ) + m χ) = m (φ.disj χ) := by
        simpa [m, ht0_conj, ht1_conj, ht0_disj, ht1_disj] using
          submodVal_trunc_ex (t0 φ) (t1 φ) (t0 χ) (t1 χ)
      rw [he_add, he_add, he_sub, he_add, he_add, he_add]; simp only [e, exNoOverflowCounterVal]
      rw [hadd0 _ (hm_mem _), hadd0 _ (hm_mem _), hadd0 _ (hm_mem _), hadd0 _ (hm_mem _),
        lukSub_def, max_eq_right (by linarith), lukAdd_def, hex]
  · intro β β' himp hβ
    have hmem := he_mem β'
    simp only [e, exNoOverflowCounterVal, hβ, lukImp_def] at himp
    have hle : 1 ≤ 1 - 1 + e β' := (le_min_iff.mp himp.ge).2
    linarith [hmem.2]
  · intro β hβ; simp only [e, exNoOverflowCounterVal, hβ, lukTri_one]
  · have hpq : p ≠ q := fun h ↦ Bool.noConfusion (ULift.up.inj h)
    have hp0 : t0 (.var p) = true := decide_eq_true (by simp [bd0])
    have hq1 : t1 (.var q) = true := decide_eq_true (by simp [bd1])
    have hp1 : t1 (.var p) = false := decide_eq_false (by simp [bd1, hpq])
    have hq0 : t0 (.var q) = false := decide_eq_false (by simp [bd0, hpq.symm])
    have himp_step : ∀ a b : FourLukProbForm V, e (a.imp b) = lukImp (e a) (e b) := fun _ _ ↦ rfl
    have hsim_step : ∀ a : FourLukProbForm V, e (.sim a) = lukSim (e a) := fun _ ↦ rfl
    refine ⟨.var p, .var q, ?_, ?_⟩
    · rw [himp_step, hsim_step, he_sub, he_add, he_add, he_add]
      simp only [e, exNoOverflowCounterVal, m, ht0_conj, ht1_conj,
        hp0, hp1, hq0, hq1, submodVal, lukAdd_def, lukSub_def, lukSim_def, lukImp_def]
      norm_num
    · simp only [e, exNoOverflowCounterVal, m, ht0_conj, ht1_conj, ht0_disj, ht1_disj,
        hp0, hp1, hq0, hq1, submodVal]
      norm_num

/-! ### Section 3: Reduction of Finitary Provability to `Ł_△`-Validity -/

private def FourLukProbForm.atoms {V : Type*} [DecidableEq V] :
    FourLukProbForm V → Finset (FourModality × BDForm V)
  | .bl φ => {(.bl, φ)}
  | .db φ => {(.db, φ)}
  | .cf φ => {(.cf, φ)}
  | .uc φ => {(.uc, φ)}
  | .sim β | .tri β => β.atoms
  | .imp β β' => β.atoms ∪ β'.atoms

private lemma FourLukProbForm.atoms_nonempty {V : Type*} [DecidableEq V] :
    ∀ β : FourLukProbForm V, β.atoms.Nonempty
  | .bl _ | .db _ | .cf _ | .uc _ => ⟨_, Finset.mem_singleton_self _⟩
  | .sim β | .tri β => β.atoms_nonempty
  | .imp β _ => β.atoms_nonempty.mono Finset.subset_union_left

private lemma FourLukProbForm.varSet_nonempty {V : Type*} :
    ∀ β : FourLukProbForm V, β.varSet.Nonempty
  | .bl φ | .db φ | .cf φ | .uc φ => φ.varSet_nonempty
  | .sim β | .tri β => β.varSet_nonempty
  | .imp β _ => β.varSet_nonempty.mono Set.subset_union_left

private lemma FourLukProbForm.varSet_subset_of_mem_atoms {V : Type*} [DecidableEq V] :
    ∀ (β : FourLukProbForm V) {p : FourModality × BDForm V},
      p ∈ β.atoms → p.2.varSet ⊆ β.varSet
  | .bl _, _, hp | .db _, _, hp | .cf _, _, hp | .uc _, _, hp => by
    rcases Finset.mem_singleton.mp hp with rfl; rfl
  | .sim β, _, hp | .tri β, _, hp => FourLukProbForm.varSet_subset_of_mem_atoms β hp
  | .imp β β', _, hp => by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (FourLukProbForm.varSet_subset_of_mem_atoms β hp).trans Set.subset_union_left
    · exact (FourLukProbForm.varSet_subset_of_mem_atoms β' hp).trans Set.subset_union_right

private lemma FourLukProbForm.eval_toLukTri_congr {V : Type*} [DecidableEq V]
    {v₁ v₂ : FourModality × BDForm V → ℝ} :
    ∀ β : FourLukProbForm V, (∀ p ∈ β.atoms, v₁ p = v₂ p) →
      β.toLukTri.eval v₁ = β.toLukTri.eval v₂
  | .bl _, h | .db _, h | .cf _, h | .uc _, h => h _ (Finset.mem_singleton_self _)
  | .sim β, h => congrArg lukSim (β.eval_toLukTri_congr h)
  | .tri β, h => congrArg lukTri (β.eval_toLukTri_congr h)
  | .imp β β', h => congrArg₂ lukImp
      (β.eval_toLukTri_congr fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (β'.eval_toLukTri_congr fun p hp ↦ h p (Finset.mem_union_right _ hp))

private def triImpList {V : Type*} :
    List (FourLukProbForm V) → FourLukProbForm V → FourLukProbForm V
  | [], α => α
  | γ :: rest, α => (FourLukProbForm.tri γ).imp (triImpList rest α)

private def lukTriImpList {W : Type*} : List (LukTriForm W) → LukTriForm W → LukTriForm W
  | [], φ => φ
  | ψ :: rest, φ => (LukTriForm.tri ψ).imp (lukTriImpList rest φ)

private lemma toLukTri_triImpList {V : Type*} :
    ∀ (L : List (FourLukProbForm V)) (α : FourLukProbForm V),
      (triImpList L α).toLukTri = lukTriImpList (L.map FourLukProbForm.toLukTri) α.toLukTri
  | [], _ => rfl
  | _ :: rest, α => by simp only [triImpList, lukTriImpList, List.map_cons,
      FourLukProbForm.toLukTri, toLukTri_triImpList rest α]

private lemma hFourProvable_of_triImpList {V : Type u} {Ξ : Set (FourLukProbForm V)}
    {α : FourLukProbForm V} : ∀ L : List (FourLukProbForm V),
      (∀ γ ∈ L, γ ∈ Ξ) → HFourProvable Ξ (triImpList L α) → HFourProvable Ξ α
  | [], _, h => h
  | γ :: rest, hL, h =>
    hFourProvable_of_triImpList rest (fun δ hδ ↦ hL δ (List.mem_cons_of_mem γ hδ))
      (.mp h (.triNec (.hyp (hL γ (List.mem_cons_self ..)))))

private def relabelLukTri {W U : Type*} (r : W → U) : LukTriForm W → LukTriForm U
  | .var w => .var (r w)
  | .sim φ => .sim (relabelLukTri r φ)
  | .tri φ => .tri (relabelLukTri r φ)
  | .imp φ ψ => .imp (relabelLukTri r φ) (relabelLukTri r ψ)

private lemma instFour_relabel_toLukTri {V : Type*} [DecidableEq V] {n : ℕ}
    (r : FourModality × BDForm V → Fin n) (f : Fin n → FourLukProbForm V) :
    ∀ β : FourLukProbForm V, (∀ w ∈ β.atoms, f (r w) = w.1.modal w.2) →
      (relabelLukTri r β.toLukTri).instFour f = β
  | .bl _, h | .db _, h | .cf _, h | .uc _, h => h _ (Finset.mem_singleton_self _)
  | .sim β, h => congrArg FourLukProbForm.sim (instFour_relabel_toLukTri r f β h)
  | .tri β, h => congrArg FourLukProbForm.tri (instFour_relabel_toLukTri r f β h)
  | .imp β β', h => congrArg₂ FourLukProbForm.imp
      (instFour_relabel_toLukTri r f β fun w hw ↦ h w (Finset.mem_union_left _ hw))
      (instFour_relabel_toLukTri r f β' fun w hw ↦ h w (Finset.mem_union_right _ hw))

private lemma eval_relabelLukTri {W U : Type*} (r : W → U) (u : U → ℝ) :
    ∀ φ : LukTriForm W, (relabelLukTri r φ).eval u = φ.eval (fun w ↦ u (r w))
  | .var _ => rfl
  | .sim φ => congrArg lukSim (eval_relabelLukTri r u φ)
  | .tri φ => congrArg lukTri (eval_relabelLukTri r u φ)
  | .imp φ ψ => congrArg₂ lukImp (eval_relabelLukTri r u φ) (eval_relabelLukTri r u ψ)

private lemma lukTriImpList_eval_ne_one {W : Type*} {v : W → ℝ} :
    ∀ (L : List (LukTriForm W)) (β : LukTriForm W),
      (∀ m ∈ L, m.eval v ∈ Set.Icc (0 : ℝ) 1) → β.eval v ∈ Set.Icc (0 : ℝ) 1 →
      (lukTriImpList L β).eval v ≠ 1 →
      (∀ m ∈ L, m.eval v = 1) ∧ β.eval v ≠ 1
  | [], β, _, _, hne => ⟨fun _ hm ↦ absurd hm (List.not_mem_nil), hne⟩
  | m :: rest, β, hL, hβ, hne => by
    simp only [lukTriImpList, LukTriForm.eval_imp, LukTriForm.eval_tri] at hne
    by_cases hm1 : m.eval v = 1
    · rw [hm1, lukTri_one, lukImp_def, sub_self, zero_add] at hne
      have ih := lukTriImpList_eval_ne_one rest β
        (fun x hx ↦ hL x (List.mem_cons_of_mem m hx)) hβ (fun heq ↦ hne (by rw [heq]; norm_num))
      exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm1) (ih.1 x), ih.2⟩
    · exfalso; apply hne
      rw [lukTri_of_ne_one hm1, lukImp_def]
      have hnonneg : ∀ M : List (LukTriForm W), 0 ≤ (lukTriImpList M β).eval v := by
        intro M; induction M with
        | nil => exact hβ.1
        | cons x xs ih =>
          simp only [lukTriImpList, LukTriForm.eval_imp, LukTriForm.eval_tri, lukImp_def]
          exact le_min zero_le_one (by linarith [(lukTri_mem_Icc (x.eval v)).2])
      exact min_eq_left (by linarith [hnonneg rest])

/-- If $\alpha$ is not provable from a finite set $\Gamma$ in
$\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$, then some $[0, 1]$-valuation of
$\mathrm{\L}_\triangle$ validates every $\gamma \in \Gamma$ while falsifying $\alpha$. -/
theorem exists_lukTri_val_of_not_hFourProvable_finset {V : Type u}
    (Γ : Finset (FourLukProbForm V)) (α : FourLukProbForm V)
    (hnot : ¬ HFourProvable (Γ : Set (FourLukProbForm V)) α) :
    ∃ v : FourModality × BDForm V → ℝ, (∀ p, v p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ γ ∈ Γ, γ.toLukTri.eval v = 1) ∧ α.toLukTri.eval v ≠ 1 := by
  classical
  let big := triImpList Γ.toList α
  have hnotBig : ¬ HFourProvable (Γ : Set (FourLukProbForm V)) big := fun hb ↦
    hnot (hFourProvable_of_triImpList Γ.toList (fun γ hγ ↦ Finset.mem_toList.mp hγ) hb)
  let A := big.atoms; have hAne := big.atoms_nonempty
  let e := A.equivFin.symm; let i₀ : Fin A.card := ⟨0, Finset.card_pos.mpr hAne⟩
  let r : FourModality × BDForm V → Fin A.card := fun p ↦
    if hp : p ∈ A then e.symm ⟨p, hp⟩ else i₀
  let f : Fin A.card → FourLukProbForm V := fun i ↦ (e i).1.1.modal (e i).1.2
  let ψ : LukTriForm (Fin A.card) := relabelLukTri r big.toLukTri
  have hinst : ψ.instFour f = big := instFour_relabel_toLukTri r f big fun w hw ↦ by
    have hwA : w ∈ A := hw
    dsimp [r, f]
    split_ifs
    rw [Equiv.apply_symm_apply]
  have hnotValid : ¬ LukTriValid ψ := fun hv ↦
    hnotBig (hinst ▸ .ax (.lukTri ψ hv f))
  rw [lukTriValid_def, not_forall] at hnotValid
  obtain ⟨u, hu⟩ := hnotValid
  rw [not_imp] at hu
  obtain ⟨hu_mem, hu_ne⟩ := hu
  let v : FourModality × BDForm V → ℝ := fun p ↦
    if hp : p ∈ A then u (e.symm ⟨p, hp⟩) else u i₀
  have hv_mem : ∀ p, v p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    dsimp [v]; split_ifs <;> exact hu_mem _
  have hbig_eq : big.toLukTri.eval v = ψ.eval u := by
    rw [eval_relabelLukTri]
    congr 1; funext w; dsimp [v, r]; split_ifs <;> rfl
  rw [← hbig_eq, show big = triImpList Γ.toList α from rfl, toLukTri_triImpList] at hu_ne
  obtain ⟨hlist, hα⟩ := lukTriImpList_eval_ne_one _ _
    (fun m hm ↦ by
      rcases List.mem_map.mp hm with ⟨γ, _, rfl⟩
      exact LukTriForm.eval_mem_Icc hv_mem _)
    (LukTriForm.eval_mem_Icc hv_mem _) hu_ne
  exact ⟨v, hv_mem, fun γ hγ ↦ hlist _ (List.mem_map.mpr ⟨γ, Finset.mem_toList.mpr hγ, rfl⟩), hα⟩

/-! ### Section 4: Finite `BD`-Equivalence Representatives and `Ξ*` -/

private def bdSig {V : Type u} [DecidableEq V] (F : Finset V) :
    BDForm V → FinBDState F → Bool × Bool
  | .var p => fun x ↦ if hp : p ∈ F then x ⟨p, hp⟩ else (false, false)
  | .neg φ => fun x ↦ ((bdSig F φ x).2, (bdSig F φ x).1)
  | .conj φ ψ => fun x ↦
      ((bdSig F φ x).1 && (bdSig F ψ x).1, (bdSig F φ x).2 || (bdSig F ψ x).2)
  | .disj φ ψ => fun x ↦
      ((bdSig F φ x).1 || (bdSig F ψ x).1, (bdSig F φ x).2 && (bdSig F ψ x).2)

private lemma bdSig_eq_canonical {V : Type u} [DecidableEq V] {F : Finset V} {φ : BDForm V}
    (hφ : φ.varSet ⊆ (F : Set V)) (v : V → Bool × Bool) :
    ((bdSig F φ (fun p ↦ v p.1)).1 = true ↔ (canonicalBDModel V).SatPos v φ) ∧
      ((bdSig F φ (fun p ↦ v p.1)).2 = true ↔ (canonicalBDModel V).SatNeg v φ) := by
  induction φ with
  | var p =>
    have hp : p ∈ F := hφ rfl
    simp [bdSig, hp]
  | neg _ ih => exact (ih hφ).symm
  | conj _ _ ih1 ih2 =>
    have h1 := ih1 (Set.Subset.trans Set.subset_union_left hφ)
    have h2 := ih2 (Set.Subset.trans Set.subset_union_right hφ)
    simp [bdSig, h1, h2]
  | disj _ _ ih1 ih2 =>
    have h1 := ih1 (Set.Subset.trans Set.subset_union_left hφ)
    have h2 := ih2 (Set.Subset.trans Set.subset_union_right hφ)
    simp [bdSig, h1, h2]

private lemma bdSig_eq_iff_bdValidEquiv {V : Type u} [DecidableEq V] {F : Finset V}
    {φ χ : BDForm V} (hφ : φ.varSet ⊆ (F : Set V)) (hχ : χ.varSet ⊆ (F : Set V)) :
    bdSig F φ = bdSig F χ ↔ BDValidEquiv φ χ := by
  constructor
  · intro heq
    have hseq : ∀ {ψ₁ ψ₂ : BDForm V}, ψ₁.varSet ⊆ (F : Set V) → ψ₂.varSet ⊆ (F : Set V) →
        bdSig F ψ₁ = bdSig F ψ₂ → BDValidSequent ψ₁ ψ₂ := by
      intro ψ₁ ψ₂ h1 h2 hs
      rw [bdValidSequent_iff_canonical]
      intro v hv
      have hsat1 := (bdSig_eq_canonical h1 v).1.mpr hv
      rw [hs] at hsat1
      exact (bdSig_eq_canonical h2 v).1.mp hsat1
    exact ⟨hseq hφ hχ heq, hseq hχ hφ heq.symm⟩
  · intro heq
    funext x
    let v : V → Bool × Bool := fun p ↦ if hp : p ∈ F then x ⟨p, hp⟩ else (false, false)
    have hvx : (fun p : F ↦ v p.1) = x := funext fun p ↦ by
      dsimp [v]
      split_ifs
      · rfl
      · exact absurd p.2 ‹_›
    obtain ⟨hpos, hneg⟩ := heq.ext_eq (canonicalBDModel V)
    have hφx : bdSig F φ x = bdSig F φ (fun p : F ↦ v p.1) := congrArg (bdSig F φ) hvx.symm
    have hχx : bdSig F χ x = bdSig F χ (fun p : F ↦ v p.1) := congrArg (bdSig F χ) hvx.symm
    have hp1 : (bdSig F φ x).1 = (bdSig F χ x).1 := by
      rw [hφx, hχx, Bool.eq_iff_iff, (bdSig_eq_canonical hφ v).1, (bdSig_eq_canonical hχ v).1]
      exact Set.ext_iff.mp hpos v
    have hp2 : (bdSig F φ x).2 = (bdSig F χ x).2 := by
      rw [hφx, hχx, Bool.eq_iff_iff, (bdSig_eq_canonical hφ v).2, (bdSig_eq_canonical hχ v).2]
      exact Set.ext_iff.mp hneg v
    exact Prod.ext hp1 hp2

private noncomputable def sigRep {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V)
    (s : FinBDState F → Bool × Bool) : BDForm V :=
  @dite _ (∃ ψ : BDForm V, ψ.varSet ⊆ (F : Set V) ∧ bdSig F ψ = s)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ .var p₀)

private lemma sigRep_eq_choose {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V)
    {s : FinBDState F → Bool × Bool}
    (hex : ∃ ψ : BDForm V, ψ.varSet ⊆ (F : Set V) ∧ bdSig F ψ = s) :
    sigRep F p₀ s = hex.choose := by
  dsimp [sigRep]
  split_ifs
  cases Subsingleton.elim ‹_› hex; rfl

private noncomputable def bdRep {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V)
    (φ : BDForm V) : BDForm V :=
  sigRep F p₀ (bdSig F φ)

private noncomputable def bdRepSet {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V) :
    Finset (BDForm V) :=
  (@Finset.filter (FinBDState F → Bool × Bool)
    (fun s ↦ ∃ ψ : BDForm V, ψ.varSet ⊆ (F : Set V) ∧ bdSig F ψ = s)
    (Classical.decPred _) Finset.univ).image (sigRep F p₀)

private lemma mem_bdRepSet_iff {V : Type u} [DecidableEq V] (F : Finset V) (p₀ : V)
    (ψ : BDForm V) :
    ψ ∈ bdRepSet F p₀ ↔
      ∃ s : FinBDState F → Bool × Bool,
        (∃ θ : BDForm V, θ.varSet ⊆ (F : Set V) ∧ bdSig F θ = s) ∧ sigRep F p₀ s = ψ := by
  dsimp [bdRepSet]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma bdRep_spec {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V) {φ : BDForm V}
    (hφ : φ.varSet ⊆ (F : Set V)) :
    (bdRep F p₀ φ).varSet ⊆ (F : Set V) ∧ bdSig F (bdRep F p₀ φ) = bdSig F φ := by
  have hex : ∃ ψ : BDForm V, ψ.varSet ⊆ (F : Set V) ∧ bdSig F ψ = bdSig F φ := ⟨φ, hφ, rfl⟩
  rw [bdRep, sigRep_eq_choose F p₀ hex]
  exact hex.choose_spec

private lemma bdValidEquiv_bdRep {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V)
    {φ : BDForm V} (hφ : φ.varSet ⊆ (F : Set V)) : BDValidEquiv φ (bdRep F p₀ φ) :=
  (bdSig_eq_iff_bdValidEquiv hφ (bdRep_spec p₀ hφ).1).mp (bdRep_spec p₀ hφ).2.symm

private lemma bdRep_mem_bdRepSet {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V)
    {φ : BDForm V} (hφ : φ.varSet ⊆ (F : Set V)) : bdRep F p₀ φ ∈ bdRepSet F p₀ :=
  (mem_bdRepSet_iff F p₀ _).mpr ⟨bdSig F φ, ⟨φ, hφ, rfl⟩, rfl⟩

private lemma mem_bdRepSet_varSet_subset {V : Type u} [DecidableEq V] {F : Finset V} {p₀ : V}
    {ψ : BDForm V} (hψ : ψ ∈ bdRepSet F p₀) : ψ.varSet ⊆ (F : Set V) := by
  rcases (mem_bdRepSet_iff F p₀ ψ).mp hψ with ⟨s, hex, rfl⟩
  rw [sigRep_eq_choose F p₀ hex]
  exact hex.choose_spec.1

private lemma bdRep_of_mem_bdRepSet {V : Type u} [DecidableEq V] {F : Finset V} {p₀ : V}
    {ψ : BDForm V} (hψ : ψ ∈ bdRepSet F p₀) : bdRep F p₀ ψ = ψ := by
  rcases (mem_bdRepSet_iff F p₀ ψ).mp hψ with ⟨s, hex, rfl⟩
  rw [bdRep]
  congr 1
  rw [sigRep_eq_choose F p₀ hex]
  exact hex.choose_spec.2

private lemma bdRep_congr {V : Type u} [DecidableEq V] {F : Finset V} (p₀ : V) {φ χ : BDForm V}
    (hφ : φ.varSet ⊆ (F : Set V)) (hχ : χ.varSet ⊆ (F : Set V)) (heq : BDValidEquiv φ χ) :
    bdRep F p₀ φ = bdRep F p₀ χ := by
  simp only [bdRep, (bdSig_eq_iff_bdValidEquiv hφ hχ).mpr heq]

private noncomputable def extAxioms {V : Type u} [DecidableEq V]
    (Ξ : Finset (FourLukProbForm V)) (α : FourLukProbForm V) (p₀ : V) :
    Finset (FourLukProbForm V) :=
  let F := (insert α Ξ).biUnion FourLukProbForm.vars
  let Φ := bdRepSet F p₀
  let mods : Finset FourModality := {.bl, .db, .cf, .uc}
  let atomEqs := ((insert α Ξ).biUnion FourLukProbForm.atoms).image fun p ↦
    (p.1.modal p.2).iff (p.1.modal (bdRep F p₀ p.2))
  let contrPB := Φ.image fun ψ ↦ FourLukProbForm.sim (.bl (ψ.conj ψ.neg))
  let contrCf := Φ.image fun ψ ↦ (FourLukProbForm.cf ψ).iff (.cf (ψ.conj ψ.neg))
  let negPB := Φ.image fun ψ ↦ (FourLukProbForm.bl ψ.neg).iff (.db ψ)
  let negCf := Φ.image fun ψ ↦ (FourLukProbForm.cf ψ.neg).iff (.cf ψ)
  let part1Set := Φ.image fun ψ ↦ (((FourLukProbForm.bl ψ).add (.db ψ)).add (.cf ψ)).add (.uc ψ)
  let part2Set := (Φ ×ˢ ((mods ×ˢ mods) ×ˢ (mods ×ˢ mods))).biUnion fun q ↦
    if q.2.1.1 ≠ q.2.1.2 ∧ q.2.1.1 ≠ q.2.2.1 ∧ q.2.1.1 ≠ q.2.2.2 ∧
        q.2.1.2 ≠ q.2.2.1 ∧ q.2.1.2 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 then
      {(((((q.2.1.1.modal q.1).add (q.2.1.2.modal q.1)).add (q.2.2.1.modal q.1)).add
          (q.2.2.2.modal q.1)).sub (q.2.2.2.modal q.1)).iff
        (((q.2.1.1.modal q.1).add (q.2.1.2.modal q.1)).add (q.2.2.1.modal q.1))}
    else ∅
  let unaryEqs := (Φ ×ˢ mods).biUnion fun q ↦
    {(q.2.modal q.1.neg).iff (q.2.modal (bdRep F p₀ q.1.neg)),
     (q.2.modal (q.1.conj q.1.neg)).iff (q.2.modal (bdRep F p₀ (q.1.conj q.1.neg)))}
  let binaryEqs := ((Φ ×ˢ Φ) ×ˢ mods).biUnion fun q ↦
    {(q.2.modal (q.1.1.disj q.1.2)).iff (q.2.modal (bdRep F p₀ (q.1.1.disj q.1.2))),
     (q.2.modal (q.1.1.conj q.1.2)).iff (q.2.modal (bdRep F p₀ (q.1.1.conj q.1.2)))}
  let monSet := (Φ ×ˢ Φ).biUnion fun q ↦
    @ite _ (BDValidSequent q.1 q.2) (Classical.propDecidable _)
      {((FourLukProbForm.bl q.1).add (.cf q.1)).imp ((FourLukProbForm.bl q.2).add (.cf q.2))}
      ∅
  let exSet := (Φ ×ˢ Φ).biUnion fun q ↦
    {((FourLukProbForm.bl (q.1.disj q.2)).add (.cf (q.1.disj q.2))).iff
        ((((FourLukProbForm.bl q.1).add (.cf q.1)).sub
          ((FourLukProbForm.bl (q.1.conj q.2)).add (.cf (q.1.conj q.2)))).add
          ((FourLukProbForm.bl q.2).add (.cf q.2))),
     ((((FourLukProbForm.bl q.1).add (.cf q.1)).sub
        ((FourLukProbForm.bl (q.1.conj q.2)).add (.cf (q.1.conj q.2)))).imp
        (.sim ((FourLukProbForm.bl q.2).add (.cf q.2))))}
  Ξ ∪ atomEqs ∪ contrPB ∪ contrCf ∪ negPB ∪ negCf ∪ part1Set ∪ part2Set ∪
    unaryEqs ∪ binaryEqs ∪ monSet ∪ exSet

private lemma mem_extAxioms_of_mem {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {γ : FourLukProbForm V}
    (hγ : γ ∈ Ξ) : γ ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union]
  left; left; left; left; left; left; left; left; left; left; left; exact hγ

private lemma mem_extAxioms_atomEq {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α β : FourLukProbForm V} {p₀ : V}
    {p : FourModality × BDForm V} (hβ : β ∈ insert α Ξ) (hp : p ∈ β.atoms) :
    ((p.1.modal p.2).iff
      (p.1.modal (bdRep ((insert α Ξ).biUnion FourLukProbForm.vars) p₀ p.2))) ∈
    extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  left; left; left; left; left; left; left; left; left; left; right
  exact ⟨p, ⟨β, hβ, hp⟩, rfl⟩

private lemma mem_extAxioms_contrPB {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    FourLukProbForm.sim (.bl (ψ.conj ψ.neg)) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image]
  left; left; left; left; left; left; left; left; left; right; exact ⟨ψ, hψ, rfl⟩

private lemma mem_extAxioms_contrCf {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    ((FourLukProbForm.cf ψ).iff (.cf (ψ.conj ψ.neg))) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image]
  left; left; left; left; left; left; left; left; right; exact ⟨ψ, hψ, rfl⟩

private lemma mem_extAxioms_negPB {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    ((FourLukProbForm.bl ψ.neg).iff (.db ψ)) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image]
  left; left; left; left; left; left; left; right; exact ⟨ψ, hψ, rfl⟩

private lemma mem_extAxioms_negCf {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    ((FourLukProbForm.cf ψ.neg).iff (.cf ψ)) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image]
  left; left; left; left; left; left; right; exact ⟨ψ, hψ, rfl⟩

private lemma mem_extAxioms_part1 {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    (((FourLukProbForm.bl ψ).add (.db ψ)).add (.cf ψ)).add (.uc ψ) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_image]
  left; left; left; left; left; right; exact ⟨ψ, hψ, rfl⟩

private lemma mem_extAxioms_part2 {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀)
    {X₁ X₂ X₃ X₄ : FourModality}
    (h12 : X₁ ≠ X₂) (h13 : X₁ ≠ X₃) (h14 : X₁ ≠ X₄)
    (h23 : X₂ ≠ X₃) (h24 : X₂ ≠ X₄) (h34 : X₃ ≠ X₄) :
    (((((X₁.modal ψ).add (X₂.modal ψ)).add (X₃.modal ψ)).add
        (X₄.modal ψ)).sub (X₄.modal ψ)).iff
      (((X₁.modal ψ).add (X₂.modal ψ)).add (X₃.modal ψ)) ∈ extAxioms Ξ α p₀ := by
  have hm : ∀ X : FourModality, X ∈ ({.bl, .db, .cf, .uc} : Finset FourModality) := by
    intro X; cases X <;> simp
  simp only [extAxioms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  left; left; left; left; right
  refine ⟨(ψ, ((X₁, X₂), (X₃, X₄))), ⟨hψ, ⟨⟨hm _, hm _⟩, ⟨hm _, hm _⟩⟩⟩, ?_⟩
  split_ifs with h
  · exact Finset.mem_singleton_self _
  · exact absurd ⟨h12, h13, h14, h23, h24, h34⟩ h

private lemma mem_extAxioms_unaryEq {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ : BDForm V}
    (hψ : ψ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) (X : FourModality) :
    ((X.modal ψ.neg).iff
      (X.modal (bdRep ((insert α Ξ).biUnion FourLukProbForm.vars) p₀ ψ.neg))) ∈
        extAxioms Ξ α p₀ ∧
    ((X.modal (ψ.conj ψ.neg)).iff
      (X.modal (bdRep ((insert α Ξ).biUnion FourLukProbForm.vars) p₀ (ψ.conj ψ.neg)))) ∈
        extAxioms Ξ α p₀ := by
  have hm : X ∈ ({.bl, .db, .cf, .uc} : Finset FourModality) := by cases X <;> simp
  simp only [extAxioms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨(ψ, X), ⟨hψ, hm⟩, Finset.mem_insert_self _ _⟩))),
    Or.inl (Or.inl (Or.inl (Or.inr ⟨(ψ, X), ⟨hψ, hm⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)))⟩

private lemma mem_extAxioms_binaryEq {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ₁ ψ₂ : BDForm V}
    (hψ₁ : ψ₁ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀)
    (hψ₂ : ψ₂ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) (X : FourModality) :
    ((X.modal (ψ₁.disj ψ₂)).iff
      (X.modal (bdRep ((insert α Ξ).biUnion FourLukProbForm.vars) p₀ (ψ₁.disj ψ₂)))) ∈
        extAxioms Ξ α p₀ ∧
    ((X.modal (ψ₁.conj ψ₂)).iff
      (X.modal (bdRep ((insert α Ξ).biUnion FourLukProbForm.vars) p₀ (ψ₁.conj ψ₂)))) ∈
        extAxioms Ξ α p₀ := by
  have hm : X ∈ ({.bl, .db, .cf, .uc} : Finset FourModality) := by cases X <;> simp
  simp only [extAxioms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨Or.inl (Or.inl (Or.inr ⟨((ψ₁, ψ₂), X), ⟨⟨hψ₁, hψ₂⟩, hm⟩, Finset.mem_insert_self _ _⟩)),
    Or.inl (Or.inl (Or.inr ⟨((ψ₁, ψ₂), X), ⟨⟨hψ₁, hψ₂⟩, hm⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩

private lemma mem_extAxioms_mon {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ₁ ψ₂ : BDForm V}
    (hψ₁ : ψ₁ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀)
    (hψ₂ : ψ₂ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀)
    (hseq : BDValidSequent ψ₁ ψ₂) :
    (((FourLukProbForm.bl ψ₁).add (.cf ψ₁)).imp
      ((FourLukProbForm.bl ψ₂).add (.cf ψ₂))) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  left; right
  refine ⟨(ψ₁, ψ₂), ⟨hψ₁, hψ₂⟩, ?_⟩
  split_ifs with h
  · exact Finset.mem_singleton_self _
  · exact absurd hseq h

private lemma mem_extAxioms_ex {V : Type u} [DecidableEq V]
    {Ξ : Finset (FourLukProbForm V)} {α : FourLukProbForm V} {p₀ : V} {ψ₁ ψ₂ : BDForm V}
    (hψ₁ : ψ₁ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀)
    (hψ₂ : ψ₂ ∈ bdRepSet ((insert α Ξ).biUnion FourLukProbForm.vars) p₀) :
    ((FourLukProbForm.bl (ψ₁.disj ψ₂)).add (.cf (ψ₁.disj ψ₂))).iff
      ((((FourLukProbForm.bl ψ₁).add (.cf ψ₁)).sub
        ((FourLukProbForm.bl (ψ₁.conj ψ₂)).add (.cf (ψ₁.conj ψ₂)))).add
        ((FourLukProbForm.bl ψ₂).add (.cf ψ₂))) ∈ extAxioms Ξ α p₀ ∧
    ((((FourLukProbForm.bl ψ₁).add (.cf ψ₁)).sub
      ((FourLukProbForm.bl (ψ₁.conj ψ₂)).add (.cf (ψ₁.conj ψ₂)))).imp
      (.sim ((FourLukProbForm.bl ψ₂).add (.cf ψ₂)))) ∈ extAxioms Ξ α p₀ := by
  simp only [extAxioms, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product]
  exact ⟨Or.inr ⟨(ψ₁, ψ₂), ⟨hψ₁, hψ₂⟩, Finset.mem_insert_self _ _⟩,
    Or.inr ⟨(ψ₁, ψ₂), ⟨hψ₁, hψ₂⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

private lemma mem_extAxioms_provable {V : Type u} [DecidableEq V]
    (Ξ : Finset (FourLukProbForm V)) (α : FourLukProbForm V) (p₀ : V) :
    ∀ γ ∈ extAxioms Ξ α p₀, HFourProvable (Ξ : Set (FourLukProbForm V)) γ := by
  intro γ hγ
  simp only [extAxioms, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product] at hγ
  rcases hγ with ((((((((((hΞ | ⟨p, hp, rfl⟩) | ⟨ψ, _, rfl⟩) | ⟨ψ, _, rfl⟩) |
      ⟨ψ, _, rfl⟩) | ⟨ψ, _, rfl⟩) | ⟨ψ, _, rfl⟩) | ⟨q, _, hq⟩) | ⟨q, ⟨hψ, _⟩, hq⟩) |
      ⟨q, ⟨⟨hψ₁, hψ₂⟩, _⟩, hq⟩) | ⟨q, _, hq⟩) | ⟨q, _, hq⟩
  · exact .hyp hΞ
  · rcases hp with ⟨β, hβ, hpβ⟩
    have hvar : p.2.varSet ⊆ ((insert α Ξ).biUnion FourLukProbForm.vars : Finset V) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨β, hβ, ?_⟩
      rw [← Finset.mem_coe, FourLukProbForm.coe_vars]
      exact FourLukProbForm.varSet_subset_of_mem_atoms β hpβ hx
    exact .ax (.equiv p.1 (bdValidEquiv_bdRep p₀ hvar))
  · exact .ax (.contrPureBel ψ)
  · exact .ax (.contrConfl ψ)
  · exact .ax (.negPureBel ψ)
  · exact .ax (.negConfl ψ)
  · exact .ax (.part1 ψ)
  · split_ifs at hq with hd
    · rw [Finset.mem_singleton] at hq; subst hq
      exact .ax (.part2 _ _ _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 _)
    · simp at hq
  · have hψF := mem_bdRepSet_varSet_subset hψ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact .ax (.equiv q.2 (bdValidEquiv_bdRep p₀ (by simpa using hψF)))
    · have hconj : (q.1.conj q.1.neg).varSet ⊆
          ((insert α Ξ).biUnion FourLukProbForm.vars : Finset V) := by
        simp only [BDForm.varSet_conj, BDForm.varSet_neg]
        exact Set.union_subset hψF hψF
      exact .ax (.equiv q.2 (bdValidEquiv_bdRep p₀ hconj))
  · have hψ₁F := mem_bdRepSet_varSet_subset hψ₁
    have hψ₂F := mem_bdRepSet_varSet_subset hψ₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · have hdisj : (q.1.1.disj q.1.2).varSet ⊆
          ((insert α Ξ).biUnion FourLukProbForm.vars : Finset V) := by
        simp only [BDForm.varSet_disj]
        exact Set.union_subset hψ₁F hψ₂F
      exact .ax (.equiv q.2 (bdValidEquiv_bdRep p₀ hdisj))
    · have hconj : (q.1.1.conj q.1.2).varSet ⊆
          ((insert α Ξ).biUnion FourLukProbForm.vars : Finset V) := by
        simp only [BDForm.varSet_conj]
        exact Set.union_subset hψ₁F hψ₂F
      exact .ax (.equiv q.2 (bdValidEquiv_bdRep p₀ hconj))
  · split_ifs at hq with hseq
    · rw [Finset.mem_singleton] at hq; subst hq
      exact .ax (.mon hseq)
    · simp at hq
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact .ax (.ex q.1 q.2)
    · exact .ax (.exNoOverflow q.1 q.2)

/-! ### Section 5: Model Construction and Weak Completeness (`Theorem 3`) -/

/-- Weak completeness of $\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$ for finite
premise sets $\Xi$: if $\Xi \models_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}} \alpha$, then
$\Xi \vdash_{\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}} \alpha$. -/
theorem hFourProvable_of_fourLukProbEntails_finset {V : Type u}
    (Ξ : Finset (FourLukProbForm V)) (α : FourLukProbForm V)
    (h : FourLukProbEntails (Ξ : Set (FourLukProbForm V)) α) :
    HFourProvable (Ξ : Set (FourLukProbForm V)) α := by
  classical
  by_contra hnot
  let F : Finset V := (insert α Ξ).biUnion FourLukProbForm.vars
  have hF : F.Nonempty := by
    rcases α.varSet_nonempty with ⟨p, hp⟩
    refine ⟨p, Finset.mem_biUnion.mpr ⟨α, Finset.mem_insert_self α Ξ, ?_⟩⟩
    rw [← Finset.mem_coe, FourLukProbForm.coe_vars]; exact hp
  let p₀ : V := hF.choose
  let Ξstar := extAxioms Ξ α p₀
  have hnotStar : ¬ HFourProvable (Ξstar : Set (FourLukProbForm V)) α := fun hstar ↦
    hnot (hstar.cut fun γ hγ ↦ mem_extAxioms_provable Ξ α p₀ γ (Finset.mem_coe.mp hγ))
  obtain ⟨v, hv_mem, hv_ext, hv_alpha⟩ :=
    exists_lukTri_val_of_not_hFourProvable_finset Ξstar α hnotStar
  let Φ := bdRepSet F p₀
  let mods : Finset FourModality := {.bl, .db, .cf, .uc}
  have hmods : ∀ X : FourModality, X ∈ mods := fun X ↦ by cases X <;> simp [mods]
  have h_bl : ∀ θ : BDForm V, (FourLukProbForm.bl θ).toLukTri.eval v = v (.bl, θ) := fun _ ↦ rfl
  have h_db : ∀ θ : BDForm V, (FourLukProbForm.db θ).toLukTri.eval v = v (.db, θ) := fun _ ↦ rfl
  have h_cf : ∀ θ : BDForm V, (FourLukProbForm.cf θ).toLukTri.eval v = v (.cf, θ) := fun _ ↦ rfl
  have h_uc : ∀ θ : BDForm V, (FourLukProbForm.uc θ).toLukTri.eval v = v (.uc, θ) := fun _ ↦ rfl
  have h_mod : ∀ (X : FourModality) (θ : BDForm V),
      (X.modal θ).toLukTri.eval v = v (X, θ) := fun X _ ↦ by cases X <;> rfl
  have h_sim : ∀ β : FourLukProbForm V,
      β.sim.toLukTri.eval v = lukSim (β.toLukTri.eval v) := fun _ ↦ rfl
  have h_imp : ∀ β β' : FourLukProbForm V,
      (β.imp β').toLukTri.eval v = lukImp (β.toLukTri.eval v) (β'.toLukTri.eval v) := fun _ _ ↦ rfl
  have h_add : ∀ β β' : FourLukProbForm V,
      (β.add β').toLukTri.eval v = lukAdd (β.toLukTri.eval v) (β'.toLukTri.eval v) :=
    fun _ _ ↦ lukImp_lukSim_eq_lukAdd _ _
  have h_sub : ∀ β β' : FourLukProbForm V,
      (β.sub β').toLukTri.eval v = lukSub (β.toLukTri.eval v) (β'.toLukTri.eval v) := by
    intro β β'
    have h1 : (β.sub β').toLukTri = β.toLukTri.sub β'.toLukTri := rfl
    rw [h1, LukTriForm.eval_sub]
  have h_iff : ∀ β β' : FourLukProbForm V,
      (β.iff β').toLukTri.eval v = lukIff (β.toLukTri.eval v) (β'.toLukTri.eval v) := by
    intro β β'
    have h1 : (β.iff β').toLukTri = β.toLukTri.iff β'.toLukTri := rfl
    rw [h1, LukTriForm.eval_iff]
  have h_atomEq : ∀ {β : FourLukProbForm V} {p : FourModality × BDForm V},
      β ∈ insert α Ξ → p ∈ β.atoms → v p = v (p.1, bdRep F p₀ p.2) := by
    intro β p hβ hp
    have hv1 := hv_ext _ (mem_extAxioms_atomEq hβ hp)
    rw [h_iff, h_mod, h_mod] at hv1
    exact lukIff_eq_one_iff.mp hv1
  have h_contrPB : ∀ ψ ∈ Φ, v (.bl, ψ.conj ψ.neg) = 0 := by
    intro ψ hψ
    have hv1 := hv_ext _ (mem_extAxioms_contrPB hψ)
    rw [h_sim, h_bl, lukSim_def] at hv1
    linarith
  have h_contrCf : ∀ ψ ∈ Φ, v (.cf, ψ) = v (.cf, ψ.conj ψ.neg) := by
    intro ψ hψ
    have hv1 := hv_ext _ (mem_extAxioms_contrCf hψ)
    rw [h_iff, h_cf, h_cf] at hv1
    exact lukIff_eq_one_iff.mp hv1
  have h_negPB : ∀ ψ ∈ Φ, v (.bl, ψ.neg) = v (.db, ψ) := by
    intro ψ hψ
    have hv1 := hv_ext _ (mem_extAxioms_negPB hψ)
    rw [h_iff, h_bl, h_db] at hv1
    exact lukIff_eq_one_iff.mp hv1
  have h_negCf : ∀ ψ ∈ Φ, v (.cf, ψ.neg) = v (.cf, ψ) := by
    intro ψ hψ
    have hv1 := hv_ext _ (mem_extAxioms_negCf hψ)
    rw [h_iff, h_cf, h_cf] at hv1
    exact lukIff_eq_one_iff.mp hv1
  have h_part : ∀ ψ ∈ Φ, v (.bl, ψ) + v (.db, ψ) + v (.cf, ψ) + v (.uc, ψ) = 1 := by
    intro ψ hψ
    have htop := hv_ext _ (mem_extAxioms_part1 hψ)
    rw [h_add, h_add, h_add, h_bl, h_db, h_cf, h_uc] at htop
    have lukAdd4_eq : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        lukAdd (lukAdd (lukAdd a b) c) d = min 1 (a + b + c + d) := by
      intro a b c d ha hb hc hd
      simp only [lukAdd_def]
      rcases le_total 1 (a + b) with h12 | h12
      · have h1 : min 1 (a + b) = 1 := min_eq_left h12
        have h2 : min 1 (1 + c) = 1 := min_eq_left (by linarith [hc])
        have h3 : min 1 (1 + d) = 1 := min_eq_left (by linarith [hd])
        have h4 : min 1 (a + b + c + d) = 1 := min_eq_left (by linarith [hc, hd])
        rw [h1, h2, h3, h4]
      · rw [min_eq_right h12]
        rcases le_total 1 (a + b + c) with h123 | h123
        · have h2 : min 1 (a + b + c) = 1 := min_eq_left h123
          have h3 : min 1 (1 + d) = 1 := min_eq_left (by linarith [hd])
          have h4 : min 1 (a + b + c + d) = 1 := min_eq_left (by linarith [hd])
          rw [h2, h3, h4]
        · rw [min_eq_right h123]
    have hdrop : ∀ (X₁ X₂ X₃ X₄ : FourModality),
        X₁ ≠ X₂ → X₁ ≠ X₃ → X₁ ≠ X₄ → X₂ ≠ X₃ → X₂ ≠ X₄ → X₃ ≠ X₄ →
        lukSub (lukAdd (lukAdd (lukAdd (v (.bl, ψ)) (v (.db, ψ))) (v (.cf, ψ))) (v (.uc, ψ)))
          (v (X₄, ψ)) = lukAdd (lukAdd (v (X₁, ψ)) (v (X₂, ψ))) (v (X₃, ψ)) := by
      intro X₁ X₂ X₃ X₄ h12 h13 h14 h23 h24 h34
      have hv2 := hv_ext _ (mem_extAxioms_part2 hψ h12 h13 h14 h23 h24 h34)
      rw [h_iff, h_sub, h_add, h_add, h_add, h_mod, h_mod, h_mod, h_mod] at hv2
      have heq2 := lukIff_eq_one_iff.mp hv2
      have hperm : lukAdd (lukAdd (lukAdd (v (X₁, ψ)) (v (X₂, ψ))) (v (X₃, ψ))) (v (X₄, ψ)) =
          lukAdd (lukAdd (lukAdd (v (.bl, ψ)) (v (.db, ψ))) (v (.cf, ψ))) (v (.uc, ψ)) := by
        rw [lukAdd4_eq _ _ _ _ (hv_mem _).1 (hv_mem _).1 (hv_mem _).1 (hv_mem _).1,
          lukAdd4_eq _ _ _ _ (hv_mem _).1 (hv_mem _).1 (hv_mem _).1 (hv_mem _).1]
        congr 1
        cases X₁ <;> cases X₂ <;> cases X₃ <;> cases X₄ <;>
          first
          | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14
          | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h34
          | ring
      rwa [hperm] at heq2
    exact (lukAdd_four_partition_iff (hv_mem _) (hv_mem _) (hv_mem _) (hv_mem _)).mp
      ⟨htop,
       hdrop .db .cf .uc .bl
         (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hdrop .bl .cf .uc .db
         (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hdrop .bl .db .uc .cf
         (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
       hdrop .bl .db .cf .uc
         (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have h_unaryEq : ∀ ψ ∈ Φ, ∀ X : FourModality,
      v (X, ψ.neg) = v (X, bdRep F p₀ ψ.neg) ∧
      v (X, ψ.conj ψ.neg) = v (X, bdRep F p₀ (ψ.conj ψ.neg)) := by
    intro ψ hψ X
    have hv1 := hv_ext _ (mem_extAxioms_unaryEq hψ X).1
    have hv2 := hv_ext _ (mem_extAxioms_unaryEq hψ X).2
    rw [h_iff, h_mod, h_mod] at hv1 hv2
    exact ⟨lukIff_eq_one_iff.mp hv1, lukIff_eq_one_iff.mp hv2⟩
  have h_binaryEq : ∀ ψ₁ ∈ Φ, ∀ ψ₂ ∈ Φ, ∀ X : FourModality,
      v (X, ψ₁.disj ψ₂) = v (X, bdRep F p₀ (ψ₁.disj ψ₂)) ∧
      v (X, ψ₁.conj ψ₂) = v (X, bdRep F p₀ (ψ₁.conj ψ₂)) := by
    intro ψ₁ hψ₁ ψ₂ hψ₂ X
    have hv1 := hv_ext _ (mem_extAxioms_binaryEq hψ₁ hψ₂ X).1
    have hv2 := hv_ext _ (mem_extAxioms_binaryEq hψ₁ hψ₂ X).2
    rw [h_iff, h_mod, h_mod] at hv1 hv2
    exact ⟨lukIff_eq_one_iff.mp hv1, lukIff_eq_one_iff.mp hv2⟩
  let f : BDForm V → ℝ := fun φ ↦ v (.bl, bdRep F p₀ φ) + v (.cf, bdRep F p₀ φ)
  have hf_mem : ∀ φ, φ.varSet ⊆ (F : Set V) → f φ ∈ Set.Icc (0 : ℝ) 1 := by
    intro φ hφ
    have hrep : bdRep F p₀ φ ∈ Φ := bdRep_mem_bdRepSet p₀ hφ
    have hp := h_part _ hrep
    exact ⟨by linarith [(hv_mem (.bl, bdRep F p₀ φ)).1, (hv_mem (.cf, bdRep F p₀ φ)).1],
      by linarith [(hv_mem (.db, bdRep F p₀ φ)).1, (hv_mem (.uc, bdRep F p₀ φ)).1]⟩
  have hf_mono : ∀ {φ χ}, φ.varSet ⊆ (F : Set V) → χ.varSet ⊆ (F : Set V) →
      BDValidSequent φ χ → f φ ≤ f χ := by
    intro φ χ hφ hχ hseq
    have hrepφ : bdRep F p₀ φ ∈ Φ := bdRep_mem_bdRepSet p₀ hφ
    have hrepχ : bdRep F p₀ χ ∈ Φ := bdRep_mem_bdRepSet p₀ hχ
    have hseq' : BDValidSequent (bdRep F p₀ φ) (bdRep F p₀ χ) :=
      ((bdValidEquiv_bdRep p₀ hφ).2.trans hseq).trans (bdValidEquiv_bdRep p₀ hχ).1
    have hv1 := hv_ext _ (mem_extAxioms_mon hrepφ hrepχ hseq')
    rw [h_imp, h_add, h_add, h_bl, h_cf, h_bl, h_cf] at hv1
    have hle := lukImp_eq_one_iff.mp hv1
    simp only [lukAdd_def] at hle
    change min 1 (f φ) ≤ min 1 (f χ) at hle
    rw [min_eq_right (hf_mem φ hφ).2, min_eq_right (hf_mem χ hχ).2] at hle
    exact hle
  have hf_ex : ∀ φ χ, φ.varSet ⊆ (F : Set V) → χ.varSet ⊆ (F : Set V) →
      f (φ.disj χ) + f (φ.conj χ) = f φ + f χ := by
    intro φ χ hφ hχ
    let ψ₁ := bdRep F p₀ φ
    let ψ₂ := bdRep F p₀ χ
    have hψ₁ : ψ₁ ∈ Φ := bdRep_mem_bdRepSet p₀ hφ
    have hψ₂ : ψ₂ ∈ Φ := bdRep_mem_bdRepSet p₀ hχ
    have hψ₁F : ψ₁.varSet ⊆ (F : Set V) := (bdRep_spec p₀ hφ).1
    have hψ₂F : ψ₂.varSet ⊆ (F : Set V) := (bdRep_spec p₀ hχ).1
    have heq_disj : BDValidEquiv (φ.disj χ) (ψ₁.disj ψ₂) := by
      have e1 := bdValidEquiv_bdRep p₀ hφ; have e2 := bdValidEquiv_bdRep p₀ hχ
      exact ⟨fun W _ M ↦ ⟨Set.union_subset_union (e1.1.validSequent M).1 (e2.1.validSequent M).1,
          Set.inter_subset_inter (e1.1.validSequent M).2 (e2.1.validSequent M).2⟩,
        fun W _ M ↦ ⟨Set.union_subset_union (e1.2.validSequent M).1 (e2.2.validSequent M).1,
          Set.inter_subset_inter (e1.2.validSequent M).2 (e2.2.validSequent M).2⟩⟩
    have heq_conj : BDValidEquiv (φ.conj χ) (ψ₁.conj ψ₂) := by
      have e1 := bdValidEquiv_bdRep p₀ hφ; have e2 := bdValidEquiv_bdRep p₀ hχ
      exact ⟨fun W _ M ↦ ⟨Set.inter_subset_inter (e1.1.validSequent M).1 (e2.1.validSequent M).1,
          Set.union_subset_union (e1.1.validSequent M).2 (e2.1.validSequent M).2⟩,
        fun W _ M ↦ ⟨Set.inter_subset_inter (e1.2.validSequent M).1 (e2.2.validSequent M).1,
          Set.union_subset_union (e1.2.validSequent M).2 (e2.2.validSequent M).2⟩⟩
    have hrep_disj : bdRep F p₀ (φ.disj χ) = bdRep F p₀ (ψ₁.disj ψ₂) :=
      bdRep_congr p₀ (by simp [hφ, hχ]) (by simp [hψ₁F, hψ₂F]) heq_disj
    have hrep_conj : bdRep F p₀ (φ.conj χ) = bdRep F p₀ (ψ₁.conj ψ₂) :=
      bdRep_congr p₀ (by simp [hφ, hχ]) (by simp [hψ₁F, hψ₂F]) heq_conj
    have hv_ex := hv_ext _ (mem_extAxioms_ex hψ₁ hψ₂).1
    have hv_ov := hv_ext _ (mem_extAxioms_ex hψ₁ hψ₂).2
    rw [h_iff, h_add, h_add, h_sub, h_add, h_add, h_add,
      h_bl, h_cf, h_bl, h_cf, h_bl, h_cf, h_bl, h_cf] at hv_ex
    rw [h_imp, h_sub, h_add, h_add, h_sim, h_add,
      h_bl, h_cf, h_bl, h_cf, h_bl, h_cf] at hv_ov
    have hex1 := lukIff_eq_one_iff.mp hv_ex
    have hov1 := lukImp_eq_one_iff.mp hv_ov
    have hb_disj := (h_binaryEq ψ₁ hψ₁ ψ₂ hψ₂ .bl).1
    have hc_disj := (h_binaryEq ψ₁ hψ₁ ψ₂ hψ₂ .cf).1
    have hb_conj := (h_binaryEq ψ₁ hψ₁ ψ₂ hψ₂ .bl).2
    have hc_conj := (h_binaryEq ψ₁ hψ₁ ψ₂ hψ₂ .cf).2
    have hsub_le : f (ψ₁.conj ψ₂) ≤ f ψ₁ :=
      hf_mono (by simp [hψ₁F, hψ₂F]) hψ₁F (bdValidSequent_conj_left ψ₁ ψ₂)
    have hf_disj_eq : f (φ.disj χ) = v (.bl, ψ₁.disj ψ₂) + v (.cf, ψ₁.disj ψ₂) := by
      simp [f, hrep_disj, hb_disj, hc_disj]
    have hf_conj_eq : f (φ.conj χ) = v (.bl, ψ₁.conj ψ₂) + v (.cf, ψ₁.conj ψ₂) := by
      simp [f, hrep_conj, hb_conj, hc_conj]
    have hfg1 : v (.bl, ψ₁) + v (.cf, ψ₁) = f φ := by simp [f, ψ₁]
    have hfg2 : v (.bl, ψ₂) + v (.cf, ψ₂) = f χ := by simp [f, ψ₂]
    have hsub_le' : f (φ.conj χ) ≤ f φ := by
      have hf1 : f (φ.conj χ) = f (ψ₁.conj ψ₂) := by
        simp [f, hrep_conj]
      have hf2 : f ψ₁ = f φ := by
        have hr : bdRep F p₀ ψ₁ = bdRep F p₀ φ :=
          bdRep_congr p₀ hψ₁F hφ (bdValidEquiv_bdRep p₀ hφ).symm
        simp [f, hr]
      linarith
    have hm1 := (hf_mem (φ.disj χ) (by simp [hφ, hχ])).2
    have hm2 := (hf_mem (φ.conj χ) (by simp [hφ, hχ])).2
    have hm3 := (hf_mem φ hφ).2
    have hm4 := (hf_mem χ hχ).2
    simp only [lukAdd_def, lukSub_def, lukSim_def] at hex1 hov1
    rw [← hf_disj_eq, min_eq_right hm1] at hex1
    rw [← hf_conj_eq, hfg1, hfg2] at hex1 hov1
    rw [min_eq_right hm3, min_eq_right hm2, min_eq_right hm4,
      max_eq_right (by linarith)] at hex1 hov1
    rw [min_eq_right (by linarith)] at hex1
    linarith
  obtain ⟨C, _, hC⟩ := exists_fin_classicalBDProbModel_of_modular_fn F p₀ f hf_mem hf_mono hf_ex
  let M : FourLukProbModel V (FinBDState F) := C.toBDFourProbModel.toFourLukProbModel
  have hM_atom : ∀ {β : FourLukProbForm V} {p : FourModality × BDForm V},
      β ∈ insert α Ξ → p ∈ β.atoms → M.e (p.1.modal p.2) = v p := by
    intro β p hβ hp
    have hvar : p.2.varSet ⊆ (F : Set V) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨β, hβ, ?_⟩
      rw [← Finset.mem_coe, FourLukProbForm.coe_vars]
      exact FourLukProbForm.varSet_subset_of_mem_atoms β hp hx
    let ψ := bdRep F p₀ p.2
    have hψ : ψ ∈ Φ := bdRep_mem_bdRepSet p₀ hvar
    have hψF : ψ.varSet ⊆ (F : Set V) := (bdRep_spec p₀ hvar).1
    have heqM : M.e (p.1.modal p.2) = M.e (p.1.modal ψ) :=
      modal_eval_eq_of_bdValidEquiv M p.1 (bdValidEquiv_bdRep p₀ hvar)
    rw [heqM, h_atomEq hβ hp]
    have hcf : M.e (.cf ψ) = v (.cf, ψ) := by
      simp only [M, BDFourProbModel.toFourLukProbModel_e, BDFourProbModel.eval_cf,
        ClassicalBDProbModel.toBDFourProbModel_mu4]
      change C.prob (C.extConfl ψ) = v (.cf, ψ)
      rw [← C.extPos_conj_neg, (hC (ψ.conj ψ.neg) (by simp [hψF])).1]
      dsimp [f]
      rw [← (h_unaryEq ψ hψ .bl).2, ← (h_unaryEq ψ hψ .cf).2, h_contrPB ψ hψ,
        ← h_contrCf ψ hψ, zero_add]
    have hbl : M.e (.bl ψ) = v (.bl, ψ) := by
      have hpos := (hC ψ hψF).1
      rw [C.prob_extPos_eq ψ] at hpos
      have hcf' : C.prob (C.extConfl ψ) = v (.cf, ψ) := hcf
      have hbl' : C.prob (C.extPureBel ψ) = M.e (.bl ψ) := rfl
      have hrepψ : bdRep F p₀ ψ = ψ := bdRep_of_mem_bdRepSet hψ
      dsimp [f] at hpos; rw [hrepψ] at hpos
      linarith
    have hdb : M.e (.db ψ) = v (.db, ψ) := by
      have hneg := (hC ψ hψF).2
      rw [C.prob_extNeg_eq ψ] at hneg
      have hcf' : C.prob (C.extConfl ψ) = v (.cf, ψ) := hcf
      have hdb' : C.prob (C.extPureDisbel ψ) = M.e (.db ψ) := rfl
      dsimp [f] at hneg
      rw [← (h_unaryEq ψ hψ .bl).1, ← (h_unaryEq ψ hψ .cf).1, h_negPB ψ hψ,
        h_negCf ψ hψ] at hneg
      linarith
    have huc : M.e (.uc ψ) = v (.uc, ψ) := by
      have hpC := C.toBDFourProbModel.part ψ
      change C.prob (C.extPureBel ψ) + C.prob (C.extPureDisbel ψ) +
        C.prob (C.extUncert ψ) + C.prob (C.extConfl ψ) = 1 at hpC
      have hpv := h_part ψ hψ
      have hbl' : C.prob (C.extPureBel ψ) = v (.bl, ψ) := hbl
      have hdb' : C.prob (C.extPureDisbel ψ) = v (.db, ψ) := hdb
      have hcf' : C.prob (C.extConfl ψ) = v (.cf, ψ) := hcf
      have huc' : C.prob (C.extUncert ψ) = M.e (.uc ψ) := rfl
      linarith
    cases p.1 <;> assumption
  have hM_eq : ∀ {β : FourLukProbForm V}, β ∈ insert α Ξ → M.e β = β.toLukTri.eval v :=
    @fun β hβ ↦ by
      rw [M.e_eq_eval, BDFourProbModel.eval_eq_toLukTri]
      exact β.eval_toLukTri_congr fun p hp ↦ hM_atom hβ hp
  apply h; refine ⟨FinBDState F, inferInstance, M, fun γ hγ ↦ ?_, ?_⟩
  · rw [hM_eq (Finset.mem_insert_of_mem (Finset.mem_coe.mp hγ))]
    exact hv_ext _ (mem_extAxioms_of_mem (Finset.mem_coe.mp hγ))
  · rw [hM_eq (Finset.mem_insert_self α Ξ)]; exact hv_alpha

/-- Soundness and weak completeness equivalence for finite premise sets $\Xi$:
$\Xi \models_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}} \alpha$ iff
$\Xi \vdash_{\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}} \alpha$. -/
theorem fourLukProbEntails_finset_iff_hFourProvable {V : Type u}
    (Ξ : Finset (FourLukProbForm V)) (α : FourLukProbForm V) :
    FourLukProbEntails (Ξ : Set (FourLukProbForm V)) α ↔
      HFourProvable (Ξ : Set (FourLukProbForm V)) α :=
  ⟨hFourProvable_of_fourLukProbEntails_finset Ξ α, fourLukProbEntails_of_hFourProvable⟩

/-- Validity in $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ is equivalent to derivability from
the empty premise set in $\mathcal{H}_{\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}}$. -/
theorem fourLukProbValid_iff_hFourProvable {V : Type u} (α : FourLukProbForm V) :
    FourLukProbValid α ↔ HFourProvable ∅ α := by
  rw [← fourLukProbEntails_empty_iff, ← Finset.coe_empty]
  exact fourLukProbEntails_finset_iff_hFourProvable ∅ α

end Papers.arxiv_2303_04565
