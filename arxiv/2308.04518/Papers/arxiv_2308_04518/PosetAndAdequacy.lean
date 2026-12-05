module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Smith, "A Kripke Semantics for
   Hajek's BL", arXiv:2308.04518, https://arxiv.org/abs/2308.04518, DOI:
   https://doi.org/10.4204/EPTCS.381.4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04518.KripkeLBM
public import PaperLib.Logic.Propositional.BasicLogic.ChainCompleteness

/-!
# Soundness, Poset Products, and Completeness of LBM Kripke Semantics

This module formalizes Sections 7, 8, and 9 of Andrew Lewis-Smith's *"A Kripke Semantics for
Hajek's BL"* (`arXiv:2308.04518`).

We first prove soundness (`NDDerivable.modelsSequent`, `NDDerivable.lbmValid`,
`HDerivable.lbmValid`) of the 16-rule natural deduction calculus `NDDerivable` and the Hilbert
calculus `HDerivable` directly by structural induction over Linear Bova–Montagna structures
(`LBMStructure`), establishing divisibility of LBM formula evaluations
(`LBMStructure.eval_div_eq`) via `PosetProduct.inf_eq_mul_resid`.

We then reconcile the operations on `PosetProduct W (fun _ ↦ StdMVChain)` with the explicit
real-valued and Baaz-floor Kripke formulas (`cinf`), formalize poset-product validity
(`PosetProductValidUnder`, `PosetProductValidOn`), confirm the BL-chain property for poset
products of BL-chains (`posetProduct_isBLChain`, `posetProduct_linearOrder`) and MV-chains
(`posetProduct_mvChain_isBLChain`, `posetProduct_stdMVChain_isBLChain`), and establish the semantic
correspondence (`LBMStructure.ofPosetSection_eval`) between poset-product valuations and their
induced LBM-structures (`LBMStructure.ofPosetSection`).

Finally, combining the syntactic equivalence between `NDDerivable`, `HDerivable`, and `BLProvable`
with the Busaniche–Montagna finite linear poset-product countermodel theorem, we prove the finite
LBM countermodel lemma (`exists_finite_lbm_countermodel_of_not_ndDerivable`) and completeness and
adequacy theorems (`ndDerivable_of_lbmValid`, `ndDerivable_iff_lbmValid`,
`hDerivable_iff_lbmValid`, `ndDerivable_iff_forall_finite_posetProduct`) under standard Lean
axioms, together with concrete separation and non-vacuity checks.

## Main declarations

- `BMStructure.eval_div_eq`, `LBMStructure.eval_div_eq`, `LBMStructure.eval_listConj_perm`:
  divisibility identity and permutation invariance for Kripke evaluations of
  $\mathcal{L}_\otimes$-formulas.
- `NDDerivable.modelsSequent`, `NDDerivable.lbmValid`, `HDerivable.lbmValid`,
  `HDerivable.modelsSequent_nil`: direct structural soundness of `NDDerivable` and `HDerivable`
  for LBM semantics.
- `posetProduct_bot_apply`, `posetProduct_inf_apply_coe`, `posetProduct_sup_apply_coe`,
  `posetProduct_mul_apply_eq_bar`, `posetProduct_resid_apply_eq_ite`,
  `posetProduct_resid_apply_eq_cinf`: explicit formulas for operations in
  `PosetProduct W (fun _ ↦ StdMVChain)`.
- `PosetProductValidUnder`, `PosetProductValidOn`, `posetProductValidUnder_iff_evalBL_eq_one`,
  `posetProductValidOn_iff_validIn`: poset-product semantics for $\mathcal{L}_\otimes$.
- `posetProduct_isBLChain`, `posetProduct_linearOrder`, `posetProduct_mvChain_isBLChain`,
  `posetProduct_stdMVChain_isBLChain`: BL-chain structure on poset products of BL-chains and
  MV-chains over linear orders.
- `LBMStructure.ofPosetSection`, `LBMStructure.ofPosetSection_eval`,
  `LBMStructure.modelsSequent_ofPosetSection_iff`, `posetProductValidUnder_iff_ofPosetSection`,
  `LBMStructure.toPosetSection`: semantic correspondence between poset products and LBM-structures.
- `exists_finite_lbm_countermodel_of_not_ndDerivable`, `exists_lbm_countermodel_of_not_ndDerivable`,
  `ndDerivable_of_lbmValid`, `ndDerivable_iff_lbmValid`, `hDerivable_iff_lbmValid`,
  `ndDerivable_iff_forall_finite_posetProduct`, `hDerivable_iff_forall_finite_posetProduct`:
  finite countermodel lemma, LBM completeness, and poset-product adequacy.
- `not_ndDerivable_excluded_middle`, `gdDerivable_contraction_and_not_lbmValid`,
  `ndDerivable_prelin_and_lbmValid`, `nonBooleanTwoWorldSection`: concrete separation and
  non-vacuity witnesses.

## Source correspondence

- `example.tex`:
  - Section 7: `BMStructure.eval_div_eq`, `LBMStructure.eval_div_eq`,
    `NDDerivable.modelsSequent`, `NDDerivable.lbmValid`, `HDerivable.lbmValid`,
    `HDerivable.modelsSequent_nil`.
  - Section 8:
    - Operations on $\mathbf{A}_{\mathcal{W}}$: `posetProduct_bot_apply`,
      `posetProduct_bot_apply_coe`, `posetProduct_inf_apply_coe`, `posetProduct_sup_apply_coe`,
      `posetProduct_mul_apply_eq_bar`, `posetProduct_forall_le_iff_resid_eq_top`,
      `posetProduct_preorder_resid_apply_eq_ite`, `posetProduct_preorder_resid_apply_eq_cinf`,
      `posetProduct_resid_apply_eq_ite`, `posetProduct_resid_apply_eq_cinf`.
    - Definition (Poset Product semantics for $\mathcal{L}_\otimes$): `PosetProductValidUnder`,
      `posetProductValidUnder_def`, `posetProductValidUnder_iff`,
      `posetProductValidUnder_iff_evalBL_eq_one`, `PosetProductValidOn`, `posetProductValidOn_def`,
      `posetProductValidOn_iff`, `posetProductValidOn_iff_validIn`.
    - Proposition: `posetProduct_isBLChain`, `posetProduct_linearOrder`.
    - Corollary: `posetProduct_mvChain_isBLChain`,
      `posetProduct_stdMVChain_isBLChain`.
    - Note and Proposition: `LBMStructure.ofPosetSection`,
      `LBMStructure.ofPosetSection_val`, `LBMStructure.ofPosetSection_eval`,
      `LBMStructure.modelsSequent_ofPosetSection_iff`, `posetProductValidUnder_iff_ofPosetSection`,
      `LBMStructure.toPosetSection`, `LBMStructure.ofPosetSection_toPosetSection`,
      `LBMStructure.eval_eq_evalBL_toPosetSection`.
  - Section 9 (Completeness of LBM-semantics):
    `exists_finite_lbm_countermodel_of_not_ndDerivable`,
    `exists_lbm_countermodel_of_not_ndDerivable`, `ndDerivable_of_lbmValid`,
    `ndDerivable_iff_lbmValid`, `hDerivable_iff_lbmValid`,
    `ndDerivable_iff_forall_finite_posetProduct`,
    `ndDerivable_iff_forall_finite_posetProductValidOn`,
    `hDerivable_iff_forall_finite_posetProduct`, `ndDerivable_iff_forall_posetProduct`,
    `hDerivable_iff_forall_posetProduct`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04518

open PaperLib

universe u v

section Soundness

namespace BMStructure

/-- Divisibility identity for evaluations in any Bova–Montagna structure `M`:
`M.eval w ψ * M.eval w (Formula.impl ψ φ) = M.eval w φ * M.eval w (Formula.impl φ ψ)`. -/
theorem eval_div_eq {P : Type u} {W : Type v} [PartialOrder W]
    (M : BMStructure P W) (w : W) (φ ψ : Formula P) :
    M.eval w ψ * M.eval w (Formula.impl ψ φ) =
      M.eval w φ * M.eval w (Formula.impl φ ψ) := by
  let fψ : PosetProduct W (fun _ ↦ StdMVChain) := ⟨fun v ↦ M.eval v ψ, M.isSloping_eval ψ⟩
  let fφ : PosetProduct W (fun _ ↦ StdMVChain) := ⟨fun v ↦ M.eval v φ, M.isSloping_eval φ⟩
  have hdivψ : (fψ ⊓ fφ) w = (fψ * PosetProduct.resid fψ fφ) w :=
    congrArg (fun g : PosetProduct W (fun _ ↦ StdMVChain) ↦ g w)
      (PosetProduct.inf_eq_mul_resid fψ fφ)
  have hdivφ : (fφ ⊓ fψ) w = (fφ * PosetProduct.resid fφ fψ) w :=
    congrArg (fun g : PosetProduct W (fun _ ↦ StdMVChain) ↦ g w)
      (PosetProduct.inf_eq_mul_resid fφ fψ)
  have hinf : (fψ ⊓ fφ) w = (fφ ⊓ fψ) w := by rw [inf_comm]
  have hresψ : PosetProduct.resid fψ fφ w = M.eval w (Formula.impl ψ φ) := by
    rw [eval_impl, cinf_eq_slopingInf]
    rfl
  have hresφ : PosetProduct.resid fφ fψ w = M.eval w (Formula.impl φ ψ) := by
    rw [eval_impl, cinf_eq_slopingInf]
    rfl
  rw [PosetProduct.apply_mul, hresψ] at hdivψ
  rw [PosetProduct.apply_mul, hresφ] at hdivφ
  exact hdivψ.symm.trans (hinf.trans hdivφ)

end BMStructure

namespace LBMStructure

/-- Divisibility identity for evaluations in any LBM-structure `M`:
`M.eval w ψ * M.eval w (Formula.impl ψ φ) = M.eval w φ * M.eval w (Formula.impl φ ψ)`. -/
theorem eval_div_eq {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (w : W) (φ ψ : Formula P) :
    M.eval w ψ * M.eval w (Formula.impl ψ φ) =
      M.eval w φ * M.eval w (Formula.impl φ ψ) :=
  M.toBMStructure.eval_div_eq w φ ψ

/-- Evaluation of `Formula.listConj` in an LBM-structure is invariant under list permutations. -/
theorem eval_listConj_perm {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (w : W) {Γ Δ : List (Formula P)} (h : Γ.Perm Δ) :
    M.eval w (Formula.listConj Γ) = M.eval w (Formula.listConj Δ) := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rw [M.eval_listConj_cons, M.eval_listConj_cons, ih]
  | swap x y l =>
    rw [M.eval_listConj_cons, M.eval_listConj_cons, M.eval_listConj_cons,
      M.eval_listConj_cons, mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end LBMStructure

/-- Direct soundness of the 16-rule Basic Logic natural deduction calculus `NDDerivable` with
respect to LBM-structures, proved by structural induction on derivations. -/
theorem NDDerivable.modelsSequent {P : Type u} {Γ : List (Formula P)} {φ : Formula P}
    (h : NDDerivable Γ φ) :
    ∀ {W : Type v} [LinearOrder W] (M : LBMStructure P W), ModelsSequent M Γ φ := by
  induction h with
  | ax φ =>
    intro W _ M w
    rw [M.eval_listConj_cons, M.eval_listConj_nil, ← BLAlgebra.one_eq_top, mul_one]
  | @weaken Γ ψ φ _ ih =>
    intro W _ M w
    rw [M.eval_listConj_append]
    exact (BLAlgebra.mul_le_left _ _).trans (ih M w)
  | @exch Γ Δ χ φ ψ _ ih =>
    intro W _ M w
    have hperm : (Γ ++ [ψ, φ] ++ Δ).Perm (Γ ++ [φ, ψ] ++ Δ) := by
      simpa only [List.append_assoc] using
        List.Perm.append_left Γ (List.Perm.append_right Δ (List.Perm.swap φ ψ []))
    rw [M.eval_listConj_perm w hperm]
    exact ih M w
  | @implIntro Γ φ ψ _ ih =>
    intro W _ M w
    rw [M.eval_impl]
    classical
    rw [cinf_eq_ite]
    split_ifs with hall
    · rw [BLAlgebra.le_resid_iff]
      simpa only [M.eval_listConj_append, M.eval_listConj_cons, M.eval_listConj_nil,
        ← BLAlgebra.one_eq_top, mul_one] using ih M w
    · push Not at hall
      rcases hall with ⟨v, hwv, hv⟩
      have hne1 : M.eval v (Formula.listConj Γ) ≠ 1 := by
        intro h1
        apply hv
        have hle : M.eval v (Formula.listConj Γ) * M.eval v φ ≤ M.eval v ψ := by
          simpa only [M.eval_listConj_append, M.eval_listConj_cons, M.eval_listConj_nil,
            ← BLAlgebra.one_eq_top, mul_one] using ih M v
        rw [h1, one_mul] at hle
        rw [← BLAlgebra.one_eq_top, BLAlgebra.resid_eq_one_iff]
        exact hle
      have hw0 : M.eval w (Formula.listConj Γ) = 0 :=
        (M.isSloping_eval (Formula.listConj Γ)).eq_zero_of_lt_of_ne_one hwv hne1
      rw [hw0, BLAlgebra.zero_eq_bot]
  | @implElim Γ Δ φ ψ _ _ ih₁ ih₂ =>
    intro W _ M w
    rw [M.eval_listConj_append]
    have h₁ : M.eval w (Formula.listConj Γ) ≤ BLAlgebra.resid (M.eval w φ) (M.eval w ψ) := by
      have hw := ih₁ M w
      rw [M.eval_impl] at hw
      exact hw.trans (cinf_le _ w)
    have h₂ : M.eval w (Formula.listConj Δ) ≤ M.eval w φ := ih₂ M w
    exact (BLAlgebra.mul_le_mul h₁ h₂).trans (BLAlgebra.resid_mul_le (M.eval w φ) (M.eval w ψ))
  | @conjIntro Γ Δ φ ψ _ _ ih₁ ih₂ =>
    intro W _ M w
    rw [M.eval_listConj_append, M.eval_conj]
    exact BLAlgebra.mul_le_mul (ih₁ M w) (ih₂ M w)
  | @conjElim Γ Δ φ ψ χ _ _ ih₁ ih₂ =>
    intro W _ M w
    rw [M.eval_listConj_append]
    have h₁ := ih₁ M w
    simp only [M.eval_listConj_append, M.eval_listConj_cons,
      M.eval_listConj_nil, ← BLAlgebra.one_eq_top, mul_one] at h₁
    have h₂ : M.eval w (Formula.listConj Δ) ≤ M.eval w φ * M.eval w ψ := by
      simpa only [M.eval_conj] using ih₂ M w
    exact (BLAlgebra.mul_le_mul_left h₂ _).trans h₁
  | andIntro _ _ ih₁ ih₂ =>
    intro W _ M w
    rw [M.eval_and]
    exact le_inf (ih₁ M w) (ih₂ M w)
  | andElimLeft _ ih =>
    intro W _ M w
    have hw := ih M w
    rw [M.eval_and] at hw
    exact hw.trans inf_le_left
  | andElimRight _ ih =>
    intro W _ M w
    have hw := ih M w
    rw [M.eval_and] at hw
    exact hw.trans inf_le_right
  | orIntroLeft _ ih =>
    intro W _ M w
    rw [M.eval_or]
    exact (ih M w).trans le_sup_left
  | orIntroRight _ ih =>
    intro W _ M w
    rw [M.eval_or]
    exact (ih M w).trans le_sup_right
  | @orElim Γ Δ φ ψ χ _ _ _ ihOr ihφ ihψ =>
    intro W _ M w
    rw [M.eval_listConj_append]
    have hOr : M.eval w (Formula.listConj Γ) ≤ M.eval w φ ⊔ M.eval w ψ := by
      simpa only [M.eval_or] using ihOr M w
    have hφ : M.eval w φ * M.eval w (Formula.listConj Δ) ≤ M.eval w χ := by
      have h' := ihφ M w
      rw [M.eval_listConj_append, M.eval_listConj_cons, M.eval_listConj_nil,
        ← BLAlgebra.one_eq_top, mul_one, mul_comm] at h'
      exact h'
    have hψ : M.eval w ψ * M.eval w (Formula.listConj Δ) ≤ M.eval w χ := by
      have h' := ihψ M w
      rw [M.eval_listConj_append, M.eval_listConj_cons, M.eval_listConj_nil,
        ← BLAlgebra.one_eq_top, mul_one, mul_comm] at h'
      exact h'
    calc
      M.eval w (Formula.listConj Γ) * M.eval w (Formula.listConj Δ)
        ≤ (M.eval w φ ⊔ M.eval w ψ) * M.eval w (Formula.listConj Δ) :=
            BLAlgebra.mul_le_mul_right hOr _
      _ = M.eval w φ * M.eval w (Formula.listConj Δ) ⊔
            M.eval w ψ * M.eval w (Formula.listConj Δ) := BLAlgebra.sup_mul _ _ _
      _ ≤ M.eval w χ := sup_le hφ hψ
  | @div Γ φ ψ χ _ ih =>
    intro W _ M w
    have hdiv :
        M.eval w (Formula.listConj (Γ ++ [ψ, Formula.impl ψ φ])) =
          M.eval w (Formula.listConj (Γ ++ [φ, Formula.impl φ ψ])) := by
      simp only [M.eval_listConj_append, M.eval_listConj_cons, M.eval_listConj_nil,
        ← BLAlgebra.one_eq_top, mul_one]
      rw [M.eval_div_eq w φ ψ]
    rw [hdiv]
    exact ih M w
  | botElim _ ih =>
    intro W _ M w
    have hw := ih M w
    rw [M.eval_bot] at hw
    exact hw.trans bot_le
  | prelin Γ φ ψ =>
    intro W _ M
    exact M.modelsSequent_prelin Γ φ ψ

/-- Soundness of `NDDerivable` with respect to universal LBM validity `LBMValid`. -/
theorem NDDerivable.lbmValid.{u₁, v₁} {P : Type u₁} {Γ : List (Formula P)} {φ : Formula P}
    (h : NDDerivable Γ φ) : LBMValid.{u₁, v₁} Γ φ :=
  fun _ _ M ↦ h.modelsSequent M

/-- Soundness of the Hilbert calculus `HDerivable` with respect to universal LBM validity
`LBMValid`. -/
theorem HDerivable.lbmValid.{u₁, v₁} {P : Type u₁} {φ : Formula P} (h : HDerivable φ) :
    LBMValid.{u₁, v₁} [] φ :=
  ((ndDerivable_empty_iff_hDerivable φ).mpr h).lbmValid

/-- Every formula provable in `HDerivable` evaluates to `⊤` at every world of every
LBM-structure. -/
theorem HDerivable.modelsSequent_nil {P : Type u} {φ : Formula P} (h : HDerivable φ)
    {W : Type v} [LinearOrder W] (M : LBMStructure P W) (w : W) : M.eval w φ = ⊤ :=
  (modelsSequent_nil_iff M φ).mp (((ndDerivable_empty_iff_hDerivable φ).mpr h).modelsSequent M) w

end Soundness

section PosetProductsAndSemantics

section PosetProductOperations

/-- Pointwise evaluation of `⊥` in `PosetProduct W (fun _ ↦ StdMVChain)` equals `⊥`. -/
lemma posetProduct_bot_apply {W : Type*} [Preorder W] (w : W) :
    (⊥ : PosetProduct W (fun _ ↦ StdMVChain)) w = ⊥ :=
  PosetProduct.apply_bot w

/-- Real-valued evaluation of `⊥` in `PosetProduct W (fun _ ↦ StdMVChain)` equals `0`. -/
lemma posetProduct_bot_apply_coe {W : Type*} [Preorder W] (w : W) :
    (((⊥ : PosetProduct W (fun _ ↦ StdMVChain)) w).val : ℝ) = 0 := by
  rw [posetProduct_bot_apply, StdMVChain.coe_bot]

/-- Real-valued evaluation of `f₁ ⊓ f₂` in `PosetProduct W (fun _ ↦ StdMVChain)` equals
`min (f₁ w) (f₂ w)`. -/
lemma posetProduct_inf_apply_coe {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    (((f₁ ⊓ f₂) w).val : ℝ) = min ((f₁ w).val : ℝ) ((f₂ w).val : ℝ) := by
  rw [PosetProduct.apply_inf, StdMVChain.coe_inf]

/-- Real-valued evaluation of `f₁ ⊔ f₂` in `PosetProduct W (fun _ ↦ StdMVChain)` equals
`max (f₁ w) (f₂ w)`. -/
lemma posetProduct_sup_apply_coe {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    (((f₁ ⊔ f₂) w).val : ℝ) = max ((f₁ w).val : ℝ) ((f₂ w).val : ℝ) := by
  rw [PosetProduct.apply_sup, StdMVChain.coe_sup]

/-- Real-valued bar-complement formula for multiplication `f₁ * f₂` in
`PosetProduct W (fun _ ↦ StdMVChain)`: `max 0 (1 - ((1 - f₁ w) + (1 - f₂ w)))`. -/
lemma posetProduct_mul_apply_eq_bar {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    (((f₁ * f₂) w).val : ℝ) =
      max 0 (1 - ((1 - ((f₁ w).val : ℝ)) + (1 - ((f₂ w).val : ℝ)))) := by
  rw [PosetProduct.apply_mul, StdMVChain.coe_mul_eq_bar]

/-- Equivalence between strict-successor order comparison `∀ v > w, f₁ v ≤ f₂ v` and unit
residuation `∀ v > w, BLAlgebra.resid (f₁ v) (f₂ v) = ⊤` in `StdMVChain`. -/
lemma posetProduct_forall_le_iff_resid_eq_top {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    (∀ v : W, w < v → f₁ v ≤ f₂ v) ↔
      ∀ v : W, w < v → BLAlgebra.resid (f₁ v) (f₂ v) = ⊤ :=
  forall₂_congr fun _ _ ↦ StdMVChain.resid_eq_top_iff.symm

/-- Case-split formula for `PosetProduct.resid` over a preorder `W` with fiber `StdMVChain`:
`BLAlgebra.resid (f₁ w) (f₂ w)` if `∀ v > w, f₁ v ≤ f₂ v`, and `⊥` otherwise. -/
theorem posetProduct_preorder_resid_apply_eq_ite {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    PosetProduct.resid f₁ f₂ w = by
      classical
      exact if ∀ v : W, w < v → f₁ v ≤ f₂ v then BLAlgebra.resid (f₁ w) (f₂ w) else ⊥ := by
  classical
  rw [PosetProduct.resid_apply, ← cinf_eq_slopingInf, cinf_eq_ite]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 ((posetProduct_forall_le_iff_resid_eq_top f₁ f₂ w).mpr h1)).elim
  · exact (h1 ((posetProduct_forall_le_iff_resid_eq_top f₁ f₂ w).mp h3)).elim
  · rfl

/-- Over any preorder `W`, `PosetProduct.resid` with fiber `StdMVChain` agrees pointwise with
the Baaz-floor Kripke infimum `cinf (fun v ↦ BLAlgebra.resid (f₁ v) (f₂ v)) w`. -/
theorem posetProduct_preorder_resid_apply_eq_cinf {W : Type*} [Preorder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    PosetProduct.resid f₁ f₂ w = cinf (fun v ↦ BLAlgebra.resid (f₁ v) (f₂ v)) w :=
  (cinf_eq_slopingInf _ w).symm

/-- Case-split formula for `BLAlgebra.resid` in `PosetProduct W (fun _ ↦ StdMVChain)` over a
linear order `W`: `BLAlgebra.resid (f₁ w) (f₂ w)` if `∀ v > w, f₁ v ≤ f₂ v`, and `⊥`
otherwise. -/
theorem posetProduct_resid_apply_eq_ite {W : Type*} [LinearOrder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    BLAlgebra.resid f₁ f₂ w = by
      classical
      exact if ∀ v : W, w < v → f₁ v ≤ f₂ v then BLAlgebra.resid (f₁ w) (f₂ w) else ⊥ :=
  posetProduct_preorder_resid_apply_eq_ite f₁ f₂ w

/-- Over a linear order `W`, `BLAlgebra.resid` in `PosetProduct W (fun _ ↦ StdMVChain)` agrees
pointwise with the Baaz-floor Kripke infimum `cinf (fun v ↦ BLAlgebra.resid (f₁ v) (f₂ v)) w`. -/
theorem posetProduct_resid_apply_eq_cinf {W : Type*} [LinearOrder W]
    (f₁ f₂ : PosetProduct W (fun _ ↦ StdMVChain)) (w : W) :
    BLAlgebra.resid f₁ f₂ w = cinf (fun v ↦ BLAlgebra.resid (f₁ v) (f₂ v)) w :=
  posetProduct_preorder_resid_apply_eq_cinf f₁ f₂ w

end PosetProductOperations

section PosetProductSemantics

/-- A formula `φ : Formula P` is valid in the poset product `PosetProduct W (fun _ ↦ StdMVChain)`
under an assignment `h : P → PosetProduct W (fun _ ↦ StdMVChain)` if `Formula.evalBL h φ w = ⊤`
for every `w : W`. -/
def PosetProductValidUnder {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (φ : Formula P) : Prop :=
  ∀ w : W, Formula.evalBL h φ w = ⊤

/-- Definitional unfolding of `PosetProductValidUnder`. -/
lemma posetProductValidUnder_def {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (φ : Formula P) :
    PosetProductValidUnder h φ = ∀ w : W, Formula.evalBL h φ w = ⊤ := rfl

/-- Characterization of `PosetProductValidUnder`. -/
@[grind =]
lemma posetProductValidUnder_iff {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (φ : Formula P) :
    PosetProductValidUnder h φ ↔ ∀ w : W, Formula.evalBL h φ w = ⊤ := Iff.rfl

/-- `PosetProductValidUnder h φ` holds if and only if `Formula.evalBL h φ = 1` in the BL-chain
`PosetProduct W (fun _ ↦ StdMVChain)`. -/
theorem posetProductValidUnder_iff_evalBL_eq_one {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (φ : Formula P) :
    PosetProductValidUnder h φ ↔ Formula.evalBL h φ = 1 := by
  refine ⟨fun hw ↦ PosetProduct.ext fun w ↦ (hw w).trans BLAlgebra.one_eq_top.symm, fun h1 w ↦ ?_⟩
  exact (congrArg (fun f : PosetProduct W (fun _ ↦ StdMVChain) ↦ f w) h1).trans
    BLAlgebra.one_eq_top

/-- A formula `φ : Formula P` is valid in `PosetProduct W (fun _ ↦ StdMVChain)` if it is valid
under every atomic assignment `h : P → PosetProduct W (fun _ ↦ StdMVChain)`. -/
def PosetProductValidOn {P : Type u} (W : Type v) [LinearOrder W] (φ : Formula P) : Prop :=
  ∀ h : P → PosetProduct W (fun _ ↦ StdMVChain), PosetProductValidUnder h φ

/-- Definitional unfolding of `PosetProductValidOn`. -/
lemma posetProductValidOn_def {P : Type u} (W : Type v) [LinearOrder W] (φ : Formula P) :
    PosetProductValidOn W φ =
      ∀ h : P → PosetProduct W (fun _ ↦ StdMVChain), PosetProductValidUnder h φ := rfl

/-- Characterization of `PosetProductValidOn`. -/
@[grind =]
lemma posetProductValidOn_iff {P : Type u} (W : Type v) [LinearOrder W] (φ : Formula P) :
    PosetProductValidOn W φ ↔
      ∀ h : P → PosetProduct W (fun _ ↦ StdMVChain), PosetProductValidUnder h φ := Iff.rfl

/-- Validity of `φ` in `PosetProduct W (fun _ ↦ StdMVChain)` coincides with algebraic validity
`ValidIn (PosetProduct W (fun _ ↦ StdMVChain)) φ`. -/
theorem posetProductValidOn_iff_validIn {P : Type u} (W : Type v) [LinearOrder W]
    (φ : Formula P) :
    PosetProductValidOn W φ ↔ ValidIn (PosetProduct W (fun _ ↦ StdMVChain)) φ :=
  forall_congr' fun h ↦ posetProductValidUnder_iff_evalBL_eq_one h φ

end PosetProductSemantics

section PosetProductBLChain

/-- Poset products of BL-chains indexed by a linear order `W` carry a `BLAlgebra` structure and
are totally ordered, hence form a BL-chain. -/
theorem posetProduct_isBLChain {W : Type*} [LinearOrder W] (A : W → Type*)
    [∀ w, BLAlgebra (A w)] [∀ w, Std.Total (α := A w) (· ≤ ·)] :
    Nonempty (BLAlgebra (PosetProduct W A)) ∧ Std.Total (α := PosetProduct W A) (· ≤ ·) :=
  ⟨⟨PosetProduct.instBLAlgebra⟩, PosetProduct.instIsTotal⟩

/-- Canonical `LinearOrder` structure on the poset product `PosetProduct W A` of BL-chains over a
linear order `W`, induced from its lattice structure and total order. -/
@[instance_reducible]
noncomputable def posetProduct_linearOrder {W : Type*} [LinearOrder W] (A : W → Type*)
    [∀ w, BLAlgebra (A w)] [∀ w, Std.Total (α := A w) (· ≤ ·)] :
    LinearOrder (PosetProduct W A) := by
  classical
  exact Lattice.toLinearOrder (PosetProduct W A)

/-- Poset products of MV-chains indexed by a linear order `W` carry fiberwise involutive
`BLAlgebra` structures (`MVAlgebra.toBLAlgebra`) whose poset product is a BL-chain. -/
theorem posetProduct_mvChain_isBLChain {W : Type*} [LinearOrder W] (A : W → Type*)
    [∀ w, MVAlgebra (A w)]
    (htot : ∀ w (x y : A w), MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x) :
    let _ : ∀ w, BLAlgebra (A w) := fun w ↦ MVAlgebra.toBLAlgebra (A w)
    (∀ w, BLAlgebra.IsMVAlgebra (A w)) ∧
      Nonempty (BLAlgebra (PosetProduct W A)) ∧
      Std.Total (α := PosetProduct W A) (· ≤ ·) := by
  let _ : ∀ w, BLAlgebra (A w) := fun w ↦ MVAlgebra.toBLAlgebra (A w)
  let _ : ∀ w, Std.Total (α := A w) (· ≤ ·) := fun w ↦ ⟨htot w⟩
  exact ⟨fun w ↦ BLAlgebra.isMVAlgebra_toBLAlgebra (A w),
    ⟨PosetProduct.instBLAlgebra⟩, PosetProduct.instIsTotal⟩

/-- Concrete specialization of the MV-chain poset-product corollary to the standard MV-chain
`StdMVChain`. -/
theorem posetProduct_stdMVChain_isBLChain (W : Type*) [LinearOrder W] :
    BLAlgebra.IsMVAlgebra StdMVChain ∧
      Nonempty (BLAlgebra (PosetProduct W (fun _ ↦ StdMVChain))) ∧
      Std.Total (α := PosetProduct W (fun _ ↦ StdMVChain)) (· ≤ ·) :=
  ⟨StdMVChain.isMVAlgebra, ⟨PosetProduct.instBLAlgebra⟩, PosetProduct.instIsTotal⟩

end PosetProductBLChain

section PosetToLBMCorrespondence

namespace LBMStructure

/-- LBM-structure induced by an atomic assignment `h : P → PosetProduct W (fun _ ↦ StdMVChain)`
into the poset product over a linear order `W`, defined by `(ofPosetSection h).val w p := h p w`.
-/
noncomputable def ofPosetSection {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) : LBMStructure P W where
  val w p := h p w
  isSloping p := (h p).isSloping

/-- Atomic evaluation of `LBMStructure.ofPosetSection h` at world `w` and atom `p`. -/
@[simp, grind =]
lemma ofPosetSection_val {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (w : W) (p : P) :
    (ofPosetSection h).val w p = h p w := rfl

/-- Evaluation of any $\mathcal{L}_\otimes$-formula in `LBMStructure.ofPosetSection h` at world `w`
agrees pointwise with its algebraic evaluation in `PosetProduct W (fun _ ↦ StdMVChain)`. -/
@[simp, grind =]
theorem ofPosetSection_eval {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (w : W) (φ : Formula P) :
    (ofPosetSection h).eval w φ = Formula.evalBL h φ w := by
  induction φ generalizing w with
  | atom p => rfl
  | bot =>
    rw [eval_bot, Formula.evalBL_bot, PosetProduct.apply_zero, BLAlgebra.zero_eq_bot]
  | and φ ψ ihφ ihψ =>
    rw [eval_and, Formula.evalBL_and, PosetProduct.apply_inf, ihφ w, ihψ w]
  | or φ ψ ihφ ihψ =>
    rw [eval_or, Formula.evalBL_or, PosetProduct.apply_sup, ihφ w, ihψ w]
  | conj φ ψ ihφ ihψ =>
    rw [eval_conj, Formula.evalBL_conj, PosetProduct.apply_mul, ihφ w, ihψ w]
  | impl φ ψ ihφ ihψ =>
    rw [eval_impl, Formula.evalBL_impl, posetProduct_resid_apply_eq_cinf]
    simp only [ihφ, ihψ]

/-- Sequent satisfaction in `LBMStructure.ofPosetSection h` coincides with the algebraic sequent
inequality in `PosetProduct W (fun _ ↦ StdMVChain)`. -/
theorem modelsSequent_ofPosetSection_iff {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (Γ : List (Formula P)) (φ : Formula P) :
    ModelsSequent (ofPosetSection h) Γ φ ↔
      Formula.evalBL h (Formula.listConj Γ) ≤ Formula.evalBL h φ := by
  rw [modelsSequent_iff, PosetProduct.le_iff]
  simp only [ofPosetSection_eval]

/-- Every LBM-structure `M : LBMStructure P W` induces a poset-product assignment
`P → PosetProduct W (fun _ ↦ StdMVChain)`. -/
def toPosetSection {P : Type u} {W : Type v} [LinearOrder W] (M : LBMStructure P W) :
    P → PosetProduct W (fun _ ↦ StdMVChain) :=
  fun p ↦ ⟨fun w ↦ M.val w p, M.isSloping p⟩

/-- Converting `M : LBMStructure P W` to a poset section and back via `ofPosetSection` recovers `M`
identically. -/
@[simp, grind =]
lemma ofPosetSection_toPosetSection {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) : ofPosetSection M.toPosetSection = M := rfl

/-- Evaluation in any LBM-structure `M` coincides pointwise with algebraic evaluation in
`PosetProduct W (fun _ ↦ StdMVChain)` along `M.toPosetSection`. -/
theorem eval_eq_evalBL_toPosetSection {P : Type u} {W : Type v} [LinearOrder W]
    (M : LBMStructure P W) (w : W) (φ : Formula P) :
    M.eval w φ = Formula.evalBL M.toPosetSection φ w := by
  simpa only [ofPosetSection_toPosetSection] using ofPosetSection_eval M.toPosetSection w φ

end LBMStructure

/-- Poset-product validity of `φ` under `h` coincides with empty-context sequent satisfaction in
`LBMStructure.ofPosetSection h`. -/
theorem posetProductValidUnder_iff_ofPosetSection {P : Type u} {W : Type v} [LinearOrder W]
    (h : P → PosetProduct W (fun _ ↦ StdMVChain)) (φ : Formula P) :
    PosetProductValidUnder h φ ↔ ModelsSequent (LBMStructure.ofPosetSection h) [] φ := by
  rw [modelsSequent_nil_iff, posetProductValidUnder_iff]
  simp only [LBMStructure.ofPosetSection_eval]

end PosetToLBMCorrespondence

end PosetProductsAndSemantics

section CompletenessAndAdequacy

/-- **Finite LBM Countermodel Lemma**: every sequent `Γ ⊢ φ` not derivable in `NDDerivable` fails
in a finite LBM-structure over `Fin n` with `0 < n`. -/
theorem exists_finite_lbm_countermodel_of_not_ndDerivable {P : Type u}
    {Γ : List (Formula P)} {φ : Formula P} (hnot : ¬ NDDerivable Γ φ) :
    ∃ n : ℕ, 0 < n ∧ ∃ M : LBMStructure P (Fin n), FailsSequent M Γ φ := by
  have hH : ¬ HDerivable (Formula.listImpl Γ φ) :=
    fun h ↦ hnot ((ndDerivable_iff_hDerivable_listImpl Γ φ).mpr h)
  have hBL : ¬ BLProvable ((∅ : Finset (BLFormula P)) : Set (BLFormula P))
      (Formula.toBLFormula (Formula.listImpl Γ φ)) := by
    rw [Finset.coe_empty]
    exact fun h ↦ hH ((hDerivable_iff_blProvable.{u} (Formula.listImpl Γ φ)).mpr h)
  obtain ⟨n, hn, h, -, hneq⟩ :=
    BLProvable.exists_finite_posetProduct_lukasiewicz_countermodel
      (∅ : Finset (BLFormula P)) (Formula.toBLFormula (Formula.listImpl Γ φ)) hBL
  change BLFormula.evalBL h (Formula.toBLFormula (Formula.listImpl Γ φ)) ≠ 1 at hneq
  rw [Formula.evalBL_toBLFormula, Formula.evalBL_listImpl, ne_eq,
    BLAlgebra.resid_eq_one_iff] at hneq
  let M : LBMStructure P (Fin n) := LBMStructure.ofPosetSection h
  have hfail : FailsSequent M Γ φ := by
    rw [← not_modelsSequent_iff_failsSequent, LBMStructure.modelsSequent_ofPosetSection_iff]
    exact hneq
  exact ⟨n, hn, M, hfail⟩

/-- Every sequent `Γ ⊢ φ` not derivable in `NDDerivable` fails in a finite linear BM structure. -/
theorem exists_lbm_countermodel_of_not_ndDerivable {P : Type u}
    {Γ : List (Formula P)} {φ : Formula P} (hnot : ¬ NDDerivable Γ φ) :
    ∃ (W : Type) (_ : LinearOrder W) (_ : Finite W) (M : LBMStructure P W),
      FailsSequent M Γ φ := by
  obtain ⟨n, _, M, hfail⟩ := exists_finite_lbm_countermodel_of_not_ndDerivable hnot
  exact ⟨Fin n, inferInstance, inferInstance, M, hfail⟩

/-- **Completeness of LBM Semantics**: every LBM-valid sequent is derivable in `NDDerivable`. -/
theorem ndDerivable_of_lbmValid.{u₁, v₁} {P : Type u₁} {Γ : List (Formula P)} {φ : Formula P}
    (hvalid : LBMValid.{u₁, v₁} Γ φ) : NDDerivable Γ φ := by
  by_contra hnot
  obtain ⟨n, _, M, hfail⟩ := exists_finite_lbm_countermodel_of_not_ndDerivable hnot
  exact (not_modelsSequent_iff_failsSequent M Γ φ).mpr hfail (hvalid.to_typeZero (Fin n) M)

/-- **Soundness and Completeness of Basic Logic Natural Deduction**: `Γ ⊢ φ` in `NDDerivable`
if and only if `Γ` LBM-models `φ` (`LBMValid`). -/
theorem ndDerivable_iff_lbmValid.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P)) (φ : Formula P) :
    NDDerivable Γ φ ↔ LBMValid.{u₁, v₁} Γ φ :=
  ⟨fun h ↦ h.lbmValid, ndDerivable_of_lbmValid⟩

/-- **Soundness and Completeness of Basic Logic Hilbert Calculus**: `⊢ φ` in `HDerivable` if and
only if `[]` LBM-models `φ` (`LBMValid`). -/
theorem hDerivable_iff_lbmValid.{u₁, v₁} {P : Type u₁} (φ : Formula P) :
    HDerivable φ ↔ LBMValid.{u₁, v₁} [] φ := by
  rw [← ndDerivable_empty_iff_hDerivable, ndDerivable_iff_lbmValid]

/-- **Finite Poset-Product Completeness for Natural Deduction**: `Γ ⊢ φ` in `NDDerivable` if and
only if `Γ ⊢ φ` is valid in every nonempty finite linear poset product
`PosetProduct (Fin n) (fun _ ↦ StdMVChain)`. -/
theorem ndDerivable_iff_forall_finite_posetProduct {P : Type u} (Γ : List (Formula P))
    (φ : Formula P) :
    NDDerivable Γ φ ↔
      ∀ n : ℕ, 0 < n → SequentValidIn (PosetProduct (Fin n) (fun _ ↦ StdMVChain)) Γ φ := by
  refine ⟨fun h n _ ↦ h.sequentValidIn (PosetProduct (Fin n) (fun _ ↦ StdMVChain)), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨n, hn, M, hfail⟩ := exists_finite_lbm_countermodel_of_not_ndDerivable hnot
  have hmod : ModelsSequent M Γ φ := by
    rw [← M.ofPosetSection_toPosetSection, LBMStructure.modelsSequent_ofPosetSection_iff]
    exact h n hn M.toPosetSection
  exact (not_modelsSequent_iff_failsSequent M Γ φ).mpr hfail hmod

/-- **Finite Poset-Product Validity Equivalence for Sequents**: `Γ ⊢ φ` in `NDDerivable` if
and only if `Formula.listImpl Γ φ` is valid on every nonempty
`PosetProduct (Fin n) (fun _ ↦ StdMVChain)`. -/
theorem ndDerivable_iff_forall_finite_posetProductValidOn {P : Type u}
    (Γ : List (Formula P)) (φ : Formula P) :
    NDDerivable Γ φ ↔
      ∀ n : ℕ, 0 < n → PosetProductValidOn (Fin n) (Formula.listImpl Γ φ) := by
  rw [ndDerivable_iff_forall_finite_posetProduct]
  refine forall₂_congr fun n _ ↦ ?_
  refine forall_congr' fun h ↦ ?_
  rw [posetProductValidUnder_iff_evalBL_eq_one, Formula.evalBL_listImpl,
    BLAlgebra.resid_eq_one_iff]

/-- **Finite Poset-Product Completeness for the Hilbert Calculus**: `⊢ φ` in `HDerivable` if and
only if `φ` is valid in every nonempty finite linear poset product
`PosetProduct (Fin n) (fun _ ↦ StdMVChain)`. -/
theorem hDerivable_iff_forall_finite_posetProduct {P : Type u} (φ : Formula P) :
    HDerivable φ ↔ ∀ n : ℕ, 0 < n → PosetProductValidOn (Fin n) φ := by
  rw [← ndDerivable_empty_iff_hDerivable, ndDerivable_iff_forall_finite_posetProductValidOn]
  rfl

/-- **Linear Poset-Product Completeness for Natural Deduction**: `Γ ⊢ φ` in `NDDerivable` if and
only if `Γ ⊢ φ` is valid in `PosetProduct W (fun _ ↦ StdMVChain)` for every linear order
`W : Type v`. -/
theorem ndDerivable_iff_forall_posetProduct {P : Type u} (Γ : List (Formula P)) (φ : Formula P) :
    NDDerivable Γ φ ↔
      ∀ (W : Type v) [LinearOrder W],
        SequentValidIn (PosetProduct W (fun _ ↦ StdMVChain)) Γ φ := by
  refine ⟨fun h W _ ↦ h.sequentValidIn (PosetProduct W (fun _ ↦ StdMVChain)), fun h ↦ ?_⟩
  rw [ndDerivable_iff_forall_finite_posetProduct]
  intro n _ v
  let _ : LinearOrder (ULift.{v, 0} (Fin n)) := LinearOrder.lift' Equiv.ulift Equiv.ulift.injective
  let e : Fin n ≃o ULift.{v, 0} (Fin n) := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let iso := PosetProduct.orderCongrConst StdMVChain e
  have hle := h (ULift.{v, 0} (Fin n)) (fun p ↦ iso (v p))
  rw [← Formula.evalBL_toBLFormula, ← Formula.evalBL_toBLFormula,
    ← iso.map_evalBL, ← iso.map_evalBL, iso.map_le_map_iff] at hle
  simpa only [Formula.evalBL_toBLFormula] using hle

/-- **Linear Poset-Product Completeness for the Hilbert Calculus**: `⊢ φ` in `HDerivable` if and
only if `φ` is valid in `PosetProduct W (fun _ ↦ StdMVChain)` for every linear order `W : Type v`.
-/
theorem hDerivable_iff_forall_posetProduct {P : Type u} (φ : Formula P) :
    HDerivable φ ↔
      ∀ (W : Type v) [LinearOrder W], PosetProductValidOn W φ := by
  rw [← ndDerivable_empty_iff_hDerivable, ndDerivable_iff_forall_posetProduct.{u, v}]
  refine forall₂_congr fun W _ ↦ ?_
  rw [posetProductValidOn_iff_validIn, validIn_iff_sequentValidIn]

end CompletenessAndAdequacy

section NonVacuityAndSeparationChecks

/-- Excluded middle `false ∨ ¬ false` is not derivable in Basic Logic `NDDerivable`, proved via
LBM soundness and the two-world countermodel `nonBooleanTwoWorldLBM`. -/
theorem not_ndDerivable_excluded_middle :
    ¬ NDDerivable ([] : List (Formula Bool))
      (Formula.or (Formula.atom false) (Formula.neg (Formula.atom false))) :=
  fun h ↦ not_lbmValid_excluded_middle h.lbmValid

/-- Separation of Basic Logic from Gödel–Dummett logic: the contraction axiom
`false → (false ⊗ false)` is derivable in `GDDerivable`, whereas it fails LBM validity and hence
is not derivable in `NDDerivable`. -/
theorem gdDerivable_contraction_and_not_lbmValid :
    GDDerivable ([] : List (Formula Bool))
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) ∧
    ¬ LBMValid.{0, 0} ([] : List (Formula Bool))
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) ∧
    ¬ NDDerivable ([] : List (Formula Bool))
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) :=
  ⟨gdDerivable_contraction_axiom [] (Formula.atom false),
    not_lbmValid_contraction, fun h ↦ not_lbmValid_contraction h.lbmValid⟩

/-- Positive adequacy check: prelinearity `(φ → ψ) ∨ (ψ → φ)` is both derivable in `NDDerivable`
and universes-polymorphically `LBMValid`. -/
theorem ndDerivable_prelin_and_lbmValid.{u₁, v₁} {P : Type u₁} (Γ : List (Formula P))
    (φ ψ : Formula P) :
    NDDerivable Γ (Formula.or (Formula.impl φ ψ) (Formula.impl ψ φ)) ∧
      LBMValid.{u₁, v₁} Γ (Formula.or (Formula.impl φ ψ) (Formula.impl ψ φ)) :=
  ⟨NDDerivable.prelin Γ φ ψ, (NDDerivable.prelin Γ φ ψ).lbmValid⟩

/-- Non-Boolean 2-world poset-product assignment `Bool → PosetProduct (Fin 2) (fun _ ↦ StdMVChain)`
realizing `nonBooleanTwoWorldLBM` via `LBMStructure.ofPosetSection`. -/
noncomputable def nonBooleanTwoWorldSection :
    Bool → PosetProduct (Fin 2) (fun _ ↦ StdMVChain) :=
  nonBooleanTwoWorldLBM.toPosetSection

/-- Passing `nonBooleanTwoWorldSection` through `LBMStructure.ofPosetSection` recovers
`nonBooleanTwoWorldLBM` definitionally. -/
@[simp, grind =]
lemma ofPosetSection_nonBooleanTwoWorldSection :
    LBMStructure.ofPosetSection nonBooleanTwoWorldSection = nonBooleanTwoWorldLBM :=
  rfl

/-- Concrete 2-world poset-product counterexample check for contraction:
`nonBooleanTwoWorldSection` fails `PosetProductValidUnder` on `false → (false ⊗ false)` and
induces a concrete `FailsSequent` witness via `LBMStructure.ofPosetSection`. -/
theorem nonBooleanTwoWorldSection_fails_contraction :
    ¬ PosetProductValidUnder nonBooleanTwoWorldSection
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) ∧
    FailsSequent (LBMStructure.ofPosetSection nonBooleanTwoWorldSection) []
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) := by
  refine ⟨fun hvalid ↦ ?_, nonBooleanTwoWorldLBM_fails_contraction⟩
  have hmod : ModelsSequent nonBooleanTwoWorldLBM []
      (Formula.impl (Formula.atom false)
        (Formula.conj (Formula.atom false) (Formula.atom false))) :=
    (posetProductValidUnder_iff_ofPosetSection nonBooleanTwoWorldSection _).mp hvalid
  exact (not_modelsSequent_iff_failsSequent nonBooleanTwoWorldLBM [] _).mpr
    nonBooleanTwoWorldLBM_fails_contraction hmod

/-- Concrete 2-world poset-product counterexample check for excluded middle:
`nonBooleanTwoWorldSection` fails `PosetProductValidUnder` on `false ∨ ¬ false`, giving a second
concrete `FailsSequent` check via `LBMStructure.ofPosetSection`. -/
theorem nonBooleanTwoWorldSection_fails_excluded_middle :
    ¬ PosetProductValidUnder nonBooleanTwoWorldSection
      (Formula.or (Formula.atom false) (Formula.neg (Formula.atom false))) ∧
    FailsSequent (LBMStructure.ofPosetSection nonBooleanTwoWorldSection) []
      (Formula.or (Formula.atom false) (Formula.neg (Formula.atom false))) := by
  have hfail : FailsSequent (LBMStructure.ofPosetSection nonBooleanTwoWorldSection) []
      (Formula.or (Formula.atom false) (Formula.neg (Formula.atom false))) := by
    rw [ofPosetSection_nonBooleanTwoWorldSection]
    refine ⟨0, ?_⟩
    rw [nonBooleanTwoWorldLBM.eval_listConj_nil, nonBooleanTwoWorldLBM.eval_or,
      nonBooleanTwoWorldLBM.eval_atom]
    have hv0 : nonBooleanTwoWorldLBM.val 0 false = StdMVChain.half := rfl
    have hv1 : nonBooleanTwoWorldLBM.val 1 false = ⊤ := rfl
    have hneg : nonBooleanTwoWorldLBM.eval 0 (Formula.neg (Formula.atom false)) = ⊥ := by
      rw [LBMStructure.eval_neg]
      refine cinf_of_exists ⟨1, (by decide : (0 : Fin 2) < 1), ?_⟩
      simp only [LBMStructure.eval_atom, hv1, ← BLAlgebra.one_eq_top, BLAlgebra.neg_one,
        BLAlgebra.zero_eq_bot]
      exact StdMVChain.bot_lt_top
    rw [hv0, hneg, sup_bot_eq]
    exact StdMVChain.half_lt_top
  refine ⟨fun hvalid ↦ ?_, hfail⟩
  have hmod := (posetProductValidUnder_iff_ofPosetSection nonBooleanTwoWorldSection _).mp hvalid
  exact (not_modelsSequent_iff_failsSequent _ [] _).mpr hfail hmod

/-- Positive check on the concrete 2-world poset-product assignment `nonBooleanTwoWorldSection`:
prelinearity `(false → true) ∨ (true → false)` is valid under `nonBooleanTwoWorldSection`. -/
theorem nonBooleanTwoWorldSection_models_prelin :
    PosetProductValidUnder nonBooleanTwoWorldSection
      (Formula.or (Formula.impl (Formula.atom false) (Formula.atom true))
        (Formula.impl (Formula.atom true) (Formula.atom false))) := by
  rw [posetProductValidUnder_iff_ofPosetSection, modelsSequent_nil_iff]
  intro w
  exact (LBMStructure.ofPosetSection nonBooleanTwoWorldSection).eval_prelin w
    (Formula.atom false) (Formula.atom true)

end NonVacuityAndSeparationChecks

end Papers.arxiv_2308_04518
