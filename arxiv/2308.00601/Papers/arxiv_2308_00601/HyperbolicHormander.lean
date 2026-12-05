module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudra Kamat, "On Simultaneous Symplectic
   Diagonalization in the sense of Williamson's Theorem", arXiv:2308.00601,
   https://arxiv.org/abs/2308.00601v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2308_00601.PosSemidefHormander

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Hyperbolic Hörmander Theorem (`arXiv:2308.00601` §2)

Formalization of signature preliminaries, the hyperbolic plane example, isotropic/definite
subspace claims (`claim1`–`claim3`), and the hyperbolic normal-form theorem of Hörmander (`horm2`)
together with its block matrix representation (`arXiv:2308.00601`, §2 L331–495).

## Main declarations

* `Papers.arxiv_2308_00601.formSignature`,
  `Papers.arxiv_2308_00601.formSignature_eq_of_equivalent`: signature `(p, q)` of a real
  quadratic form and Sylvester's law of inertia (`def1`).
* `Papers.arxiv_2308_00601.hypMatrix`, `Papers.arxiv_2308_00601.hypForm`,
  `Papers.arxiv_2308_00601.hypForm_signature`: two-dimensional hyperbolic plane example (`ex1`).
* `Papers.arxiv_2308_00601.claim1_bot_counterexample`,
  `Papers.arxiv_2308_00601.claim1_radical_counterexample`,
  `Papers.arxiv_2308_00601.claim1`: counterexamples to literal `claim1` and repaired statement
  for nontrivial `f`-isotropic subspaces disjoint from `f.radical`.
* `Papers.arxiv_2308_00601.claim2`: no 2-dimensional subspace disjoint from `f.radical` is
  negative-semidefinite when `sigNeg f = 1`.
* `Papers.arxiv_2308_00601.claim3`: `realPart V (maxGenEigenspace (T.baseChange ℂ) μ)` has
  real dimension `2 * finrank ℂ (maxGenEigenspace (T.baseChange ℂ) μ)` when `μ ≠ star μ`.
* `Papers.arxiv_2308_00601.hormander_hyperbolic`,
  `Papers.arxiv_2308_00601.hormander_hyperbolic_matrix`: hyperbolic Hörmander normal-form
  theorem (`horm2`) and its symplectic block matrix congruences.

## Source correspondence

* Section 2 (`def1`–`claim3`, `horm2`, L331–495).

## Formalization notes

* `claim1`: Claim `claim1` states that all `A`-isotropic subspaces of a form of signature `(p, 1)`
  are 1-dimensional; literally `{0}` has dimension `0` (`claim1_bot_counterexample`) and
  `f.radical` can have dimension `≥ 2` (`claim1_radical_counterexample`), so the sharp hypothesis
  is `W ≠ ⊥` and `Disjoint W f.radical`.
* `horm2`: In the `λ ∈ ℝ \ {0}` case (L404), choosing `x ∈ V_{-λ}` and `y ∈ V_λ` with `λ > 0`
  and `ω(x, y) = 1` yields `A(z, z) = 2 λ s t` under `A(v, w) = ω(v, F w)`. In Case 3 (`N = 4`,
  L460), `(e₁, e₂, f₁, f₂) = (F^3 y, F y, y, F^2 y)` gives `ω(e_j, f_j) = +1` and
  `A(z, z) = s₂^2 - 2 t₁ t₂`.
-/

public section

noncomputable section

open Module TauCeti TauCeti.SymplecticForm
open scoped BigOperators InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2308_00601

/-! ### 1. Signature, Sylvester's Law, and Example `ex1` (`def1`, `ex1`) -/

section SignatureAndExample

/-- The signature `(p, q)` of a real quadratic form `f`: maximal dimensions of positive- and
negative-definite subspaces. -/
def formSignature {V : Type*} [AddCommGroup V] [Module ℝ V] (f : QuadraticForm ℝ V) : ℕ × ℕ :=
  (_root_.sigPos f, _root_.sigNeg f)

theorem formSignature_def {V : Type*} [AddCommGroup V] [Module ℝ V] (f : QuadraticForm ℝ V) :
    formSignature f = (_root_.sigPos f, _root_.sigNeg f) := by rw [formSignature]

@[simp]
theorem formSignature_fst {V : Type*} [AddCommGroup V] [Module ℝ V] (f : QuadraticForm ℝ V) :
    (formSignature f).1 = _root_.sigPos f := by rw [formSignature]

@[simp]
theorem formSignature_snd {V : Type*} [AddCommGroup V] [Module ℝ V] (f : QuadraticForm ℝ V) :
    (formSignature f).2 = _root_.sigNeg f := by rw [formSignature]

theorem formSignature_pos_isGreatest {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : QuadraticForm ℝ V) :
    IsGreatest {r | ∃ W : Submodule ℝ V, Module.finrank ℝ W = r ∧ (f.restrict W).PosDef}
      (formSignature f).1 :=
  formSignature_fst f ▸ sigPos_isGreatest f

theorem formSignature_neg_isGreatest {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f : QuadraticForm ℝ V) :
    IsGreatest {r | ∃ W : Submodule ℝ V, Module.finrank ℝ W = r ∧ ((-f).restrict W).PosDef}
      (formSignature f).2 :=
  formSignature_snd f ▸ sigNeg_isGreatest f

/-- Sylvester's law of inertia: equivalent quadratic forms have the same signature. -/
theorem formSignature_eq_of_equivalent {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {f : QuadraticForm ℝ V₁} {g : QuadraticForm ℝ V₂}
    (h : f.Equivalent g) : formSignature f = formSignature g :=
  Prod.ext h.sigPos_eq h.sigNeg_eq

/-- Symmetric `2 × 2` hyperbolic plane matrix `![![0, 1], ![1, 0]]` from Example `ex1`. -/
def hypMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

theorem hypMatrix_isSymm : hypMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hypMatrix]

/-- Quadratic form `x ↦ 2 * x 0 * x 1` on `ℝ^2` induced by `hypMatrix`. -/
def hypForm : QuadraticForm ℝ (Fin 2 → ℝ) := hypMatrix.toBilin'.toQuadraticMap

@[simp]
theorem hypForm_apply (x : Fin 2 → ℝ) : hypForm x = 2 * x 0 * x 1 := by
  rw [hypForm]; change hypMatrix.toBilin' x x = _
  rw [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two]
  simp only [hypMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma span_singleton_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : QuadraticForm ℝ V} {v : V} (hv : 0 < f v) :
    (f.restrict (Submodule.span ℝ ({v} : Set V))).PosDef := by
  rintro ⟨x, hx⟩ hx0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [QuadraticMap.restrict_apply, QuadraticMap.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.2 fun h0 ↦ hx0 (Subtype.ext (by simp [h0]))) hv

private lemma hypForm_unit_eval (s : ℝ) (hs : s = 1 ∨ s = -1) :
    hypForm ((Real.sqrt 2)⁻¹ • (Pi.single 0 1 + s • Pi.single 1 1)) = s := by
  rw [hypForm_apply]; simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul,
    Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp; rcases hs with rfl | rfl <;> nlinarith [h2]

private lemma hypForm_one_le_sigNeg : 1 ≤ _root_.sigNeg hypForm := by
  let v : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • (Pi.single 0 1 + (-1 : ℝ) • Pi.single 1 1)
  have hv : hypForm v = -1 := hypForm_unit_eval (-1) (Or.inr rfl)
  exact (finrank_span_singleton (K := ℝ) fun h ↦ by
    have := congrArg hypForm h; rw [hv, map_zero] at this; norm_num at this) ▸
    le_sigNeg_of_negDef hypForm (span_singleton_posDef (f := -hypForm) (v := v) (by simp [hv]))

theorem hypForm_sigPos : _root_.sigPos hypForm = 1 := by
  let v : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • (Pi.single 0 1 + (1 : ℝ) • Pi.single 1 1)
  have hv : hypForm v = 1 := hypForm_unit_eval 1 (Or.inl rfl)
  have h1pos : 1 ≤ _root_.sigPos hypForm := (finrank_span_singleton (K := ℝ) fun h ↦ by
    have := congrArg hypForm h; rw [hv, map_zero] at this; norm_num at this) ▸
    le_sigPos_of_posDef hypForm (span_singleton_posDef (f := hypForm) (v := v) (by linarith))
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hypForm)
  rw [Module.finrank_pi, Fintype.card_fin] at hsum; have := hypForm_one_le_sigNeg; omega

theorem hypForm_sigNeg : _root_.sigNeg hypForm = 1 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hypForm)
  rw [hypForm_sigPos, Module.finrank_pi, Fintype.card_fin] at hsum
  have := hypForm_one_le_sigNeg; omega

theorem hypForm_signature : formSignature hypForm = (1, 1) := by
  rw [formSignature_def, hypForm_sigPos, hypForm_sigNeg]

theorem hypForm_radical : hypForm.radical = ⊥ := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hypForm)
  rw [hypForm_sigPos, hypForm_sigNeg, Module.finrank_pi, Fintype.card_fin] at hsum
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- Example `ex1`: `hypForm` vanishes on the 1-dimensional subspaces `span {e₀}` and `span {e₁}`
disjoint from `hypForm.radical`, and is positive-definite on `span {v₁}` and negative-definite
on `span {v₂}`. -/
theorem hypForm_example_subspaces :
    let e₀ : Fin 2 → ℝ := Pi.single 0 1
    let e₁ : Fin 2 → ℝ := Pi.single 1 1
    let v₁ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • (e₀ + e₁)
    let v₂ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • (e₀ - e₁)
    (∀ w ∈ Submodule.span ℝ ({e₀} : Set (Fin 2 → ℝ)), hypForm w = 0) ∧
      (∀ w ∈ Submodule.span ℝ ({e₁} : Set (Fin 2 → ℝ)), hypForm w = 0) ∧
      Module.finrank ℝ (Submodule.span ℝ ({e₀} : Set (Fin 2 → ℝ))) = 1 ∧
      Module.finrank ℝ (Submodule.span ℝ ({e₁} : Set (Fin 2 → ℝ))) = 1 ∧
      hypForm v₁ = 1 ∧ hypForm v₂ = -1 ∧
      (hypForm.restrict (Submodule.span ℝ ({v₁} : Set (Fin 2 → ℝ)))).PosDef ∧
      ((-hypForm).restrict (Submodule.span ℝ ({v₂} : Set (Fin 2 → ℝ)))).PosDef := by
  intro e₀ e₁ v₁ v₂
  have hv₁ : hypForm v₁ = 1 := by simpa [v₁, e₀, e₁] using hypForm_unit_eval 1 (Or.inl rfl)
  have hv₂ : hypForm v₂ = -1 := by
    simpa [v₂, e₀, e₁, neg_one_smul, sub_eq_add_neg] using hypForm_unit_eval (-1) (Or.inr rfl)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_,
    finrank_span_singleton (fun h ↦ by simpa [e₀] using congrFun h 0),
    finrank_span_singleton (fun h ↦ by simpa [e₁] using congrFun h 1),
    hv₁, hv₂, span_singleton_posDef (f := hypForm) (by linarith),
    span_singleton_posDef (f := -hypForm) (by simp [hv₂])⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw; simp [hypForm_apply, e₀]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw; simp [hypForm_apply, e₁]

end SignatureAndExample

/-! ### 2. Isotropic, Definite, and Complexified Eigenspace Claims (`claim1`–`claim3`) -/

section Claims

/-- Counterexample showing literal `claim1` fails on `{0}` (`dim = 0 ≠ 1`). -/
theorem claim1_bot_counterexample :
    _root_.sigNeg hypForm = 1 ∧ Disjoint (⊥ : Submodule ℝ (Fin 2 → ℝ)) hypForm.radical ∧
      (∀ w ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)), hypForm w = 0) ∧
      Module.finrank ℝ (⊥ : Submodule ℝ (Fin 2 → ℝ)) ≠ 1 :=
  ⟨hypForm_sigNeg, disjoint_bot_left,
    fun w hw ↦ by rw [(Submodule.mem_bot ℝ).1 hw, map_zero], by simp⟩

/-- Counterexample showing literal `claim1` fails on `f.radical` when `dim (f.radical) ≥ 2`. -/
theorem claim1_radical_counterexample :
    let f : QuadraticForm ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := hypForm.prod 0
    _root_.sigNeg f = 1 ∧ f.radical ≠ ⊥ ∧
      (∀ w ∈ f.radical, f w = 0) ∧ Module.finrank ℝ f.radical ≠ 1 := by
  intro f
  have hsig : _root_.sigNeg f = 1 := by
    change _root_.sigNeg (hypForm.prod (0 : QuadraticForm ℝ (Fin 2 → ℝ))) = 1
    rw [QuadraticForm.sigNeg_prod, hypForm_sigNeg,
      (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 (fun _ ↦ by simp), add_zero]
  have hrad : f.radical = (⊥ : Submodule ℝ (Fin 2 → ℝ)).prod ⊤ := by
    have h0 : (0 : QuadraticForm ℝ (Fin 2 → ℝ)).radical = ⊤ :=
      eq_top_iff.2 fun _ _ ↦ QuadraticMap.mem_radical_iff'.2 ⟨rfl, fun _ ↦ rfl⟩
    change (hypForm.prod (0 : QuadraticForm ℝ (Fin 2 → ℝ))).radical = _
    rw [QuadraticMap.radical_prod, hypForm_radical, h0]
  let eRad : f.radical ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ x.1.2
      invFun := fun y ↦ ⟨(0, y), hrad ▸ Submodule.mem_prod.2 ⟨Submodule.zero_mem _, trivial⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, hab⟩ ↦ Subtype.ext (Prod.ext
        ((Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 (hrad ▸ hab)).1).symm rfl)
      right_inv := fun _ ↦ rfl }
  have hfin : Module.finrank ℝ f.radical = 2 := by
    rw [eRad.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  refine ⟨hsig, fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega, fun w hw ↦ ?_, by omega⟩
  rw [hrad, Submodule.mem_prod] at hw
  change hypForm w.1 + (0 : QuadraticForm ℝ (Fin 2 → ℝ)) w.2 = 0
  rw [(Submodule.mem_bot ℝ).1 hw.1, map_zero, zero_apply, add_zero]

private lemma finrank_le_one_of_sigNeg_eq_one_of_nonpos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : QuadraticForm ℝ V} (hf : _root_.sigNeg f = 1)
    {W : Submodule ℝ V} (hdisj : Disjoint W f.radical) (hW : ∀ w ∈ W, f w ≤ 0) :
    Module.finrank ℝ W ≤ 1 := by
  let g : W →ₗ[ℝ] V ⧸ f.radical := f.radical.mkQ.comp W.subtype
  have hg_inj : Function.Injective g := LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2
    fun ⟨w, hw⟩ hk ↦ Subtype.ext ((Submodule.disjoint_def.1 hdisj) w hw
      ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hk))))
  have hfinW : Module.finrank ℝ (W.map f.radical.mkQ) = Module.finrank ℝ W := by
    rw [← show LinearMap.range g = W.map f.radical.mkQ by ext y; simp [g, Submodule.mem_map],
      LinearMap.finrank_range_of_inj hg_inj]
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := f.lift f.radical le_rfl)
    (V := W.map f.radical.mkQ) (by rintro _ ⟨w, hw, rfl⟩; exact hW w hw)
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := f.lift f.radical le_rfl)
  rw [QuadraticMap.radical_lift_radical f, finrank_bot, add_zero,
    QuadraticForm.sigNeg_lift_radical f, hf] at hsum; omega

/-- Repaired Claim `claim1`: if `sigNeg f = 1`, then any nontrivial `f`-isotropic subspace `W`
disjoint from `f.radical` has dimension `1`. -/
theorem claim1 {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : QuadraticForm ℝ V} (hf : _root_.sigNeg f = 1) {W : Submodule ℝ V} (hne : W ≠ ⊥)
    (hdisj : Disjoint W f.radical) (hW : ∀ w ∈ W, f w = 0) : Module.finrank ℝ W = 1 := by
  have hle := finrank_le_one_of_sigNeg_eq_one_of_nonpos hf hdisj (fun w hw ↦ le_of_eq (hW w hw))
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hne
  have hpos : 0 < Module.finrank ℝ W :=
    Module.finrank_pos_iff.2 ⟨⟨⟨w, hw⟩, 0, fun h ↦ hw0 (congrArg Subtype.val h)⟩⟩
  omega

/-- Claim `claim2`: if `sigNeg f = 1`, no 2-dimensional subspace disjoint from `f.radical` is
negative-semidefinite. -/
theorem claim2 {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : QuadraticForm ℝ V} (hf : _root_.sigNeg f = 1) {W : Submodule ℝ V}
    (hdisj : Disjoint W f.radical) (hdim : Module.finrank ℝ W = 2) :
    (¬ ∀ w ∈ W, f w ≤ 0) ∧ ∃ w ∈ W, 0 < f w := by
  have hnot : ¬ ∀ w ∈ W, f w ≤ 0 := fun hW ↦ by
    have := finrank_le_one_of_sigNeg_eq_one_of_nonpos hf hdisj hW; omega
  exact ⟨hnot, by by_contra hnone; push Not at hnone; exact hnot hnone⟩

private lemma two_smul_tmul_realPart {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ℂ ⊗[ℝ] V) :
    (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u) = u + TauCeti.tmulConj V u := by
  apply TauCeti.complexification_ext <;>
    simp [TauCeti.realPart_tmulConj, TauCeti.imaginaryPart_tmulConj, two_smul]

/-- Claim `claim3`: for any `T : Module.End ℝ V` and `μ : ℂ` with `μ ≠ star μ`, the real part
map `TauCeti.realPart V` is `ℝ`-injective on `maxGenEigenspace (T.baseChange ℂ) μ`, so its image
has real dimension `2 * finrank ℂ (maxGenEigenspace (T.baseChange ℂ) μ)` (which is even). -/
theorem claim3 {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V) {μ : ℂ} (hμ : μ ≠ star μ) :
    let Vμ := Module.End.maxGenEigenspace (T.baseChange ℂ) μ
    Module.finrank ℝ (Submodule.map (TauCeti.realPart V) (Vμ.restrictScalars ℝ)) =
      2 * Module.finrank ℂ Vμ ∧
    Even (Module.finrank ℝ (Submodule.map (TauCeti.realPart V) (Vμ.restrictScalars ℝ))) := by
  intro Vμ
  let g : Vμ.restrictScalars ℝ →ₗ[ℝ] V := (TauCeti.realPart V).comp (Vμ.restrictScalars ℝ).subtype
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨v, hv⟩ hker
    have h2 := two_smul_tmul_realPart v
    have hk : TauCeti.realPart V v = 0 := LinearMap.mem_ker.1 hker
    rw [hk, TensorProduct.tmul_zero, smul_zero] at h2
    have hdisj := (Module.End.independent_maxGenEigenspace (T.baseChange ℂ) μ).mono_right
      (le_iSup_of_le (star μ) (le_iSup (fun (_ : star μ ≠ μ) ↦
        Module.End.maxGenEigenspace (T.baseChange ℂ) (star μ)) hμ.symm))
    exact Subtype.ext (neg_eq_zero.1 ((Submodule.disjoint_def.1 hdisj) (-v) (Vμ.neg_mem hv)
      ((eq_neg_of_add_eq_zero_right h2.symm) ▸ tmulConj_mem_maxGenEigenspace T hv)))
  have hfin : Module.finrank ℝ (Submodule.map (TauCeti.realPart V) (Vμ.restrictScalars ℝ)) =
      2 * Module.finrank ℂ Vμ := by
    rw [← show LinearMap.range g = Submodule.map (TauCeti.realPart V) (Vμ.restrictScalars ℝ) by
        ext y; simp [g, Submodule.mem_map], LinearMap.finrank_range_of_inj hg_inj]
    change Module.finrank ℝ Vμ = 2 * Module.finrank ℂ Vμ
    rw [← Module.finrank_mul_finrank ℝ ℂ Vμ, Complex.finrank_real_complex]
  exact ⟨hfin, hfin ▸ ⟨Module.finrank ℂ Vμ, by ring⟩⟩

end Claims

/-! ### 3. Hyperbolic Hörmander Theorem (`horm2`) and Block Matrix Forms -/

section HyperbolicHormander
private lemma omega_zero_right' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (v : V) : ω v 0 = 0 := by change ω.toBilinForm v 0 = 0; simp
private lemma omega_smul_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (c : ℝ) (x y : V) : ω x (c • y) = c * ω x y := by
  change ω.toBilinForm x (c • y) = _; simp
private lemma omega_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (c : ℝ) (x y : V) : ω (c • x) y = c * ω x y := by
  change ω.toBilinForm (c • x) y = _; simp
private lemma omega_add_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (x y z : V) : ω (x + y) z = ω x z + ω y z := by
  change ω.toBilinForm (x + y) z = _; simp
private lemma omega_add_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (x y z : V) : ω x (y + z) = ω x y + ω x z := by
  change ω.toBilinForm x (y + z) = _; simp
private lemma pow_add_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (F : Module.End R M) (a b : ℕ) (x : M) : (F ^ (a + b)) x = (F ^ a) ((F ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]
private lemma apply_pow_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (F : Module.End R M) (n : ℕ) (x : M) : F ((F ^ n) x) = (F ^ (n + 1)) x := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma quad_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (f : QuadraticForm ℝ V)
    (a b : ℝ) (u v : V) :
    f (a • u + b • v) = a ^ 2 * f u + 2 * a * b * assocForm f u v + b ^ 2 * f v := by
  have hp := assocForm_eq_half_polar f (a • u) (b • v); rw [QuadraticMap.polar] at hp
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.map_smul] at hp ⊢; linarith

private lemma sqrt_inv_mul_self {r : ℝ} (hr : 0 < r) : Real.sqrt r⁻¹ * Real.sqrt r⁻¹ * r = 1 := by
  rw [Real.mul_self_sqrt (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']

private lemma hasEigenvalue_of_maxGenEigenspace_ne_bot {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (F : Module.End ℂ (ℂ ⊗[ℝ] V)) {μ : ℂ}
    (hne : Module.End.maxGenEigenspace F μ ≠ ⊥) : Module.End.HasEigenvalue F μ := by
  obtain ⟨v₀, hv₀, hv₀0⟩ := (Submodule.ne_bot_iff _).1 hne
  have : Nontrivial (Module.End.maxGenEigenspace F μ) :=
    ⟨⟨⟨v₀, hv₀⟩, 0, fun h ↦ hv₀0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue
    (F.restrict (Module.End.genEigenspace_mem_invtSubmodule F μ ⊤))
  obtain ⟨⟨v, hv⟩, hv_eig, hv0⟩ := hν.exists_hasEigenvector
  have hv_eig' : v ∈ Module.End.eigenspace F ν := (Module.End.mem_eigenspace_iff).2
    (congrArg Subtype.val ((Module.End.mem_eigenspace_iff).1 hv_eig))
  have hν_eq : ν = μ := by
    by_contra hne'
    have hdisj := (Module.End.independent_maxGenEigenspace F ν).mono_right (le_iSup_of_le μ
      (le_iSup (fun (_ : μ ≠ ν) ↦ Module.End.maxGenEigenspace F μ) (Ne.symm hne')))
    exact hv0 (Subtype.ext ((Submodule.disjoint_def.1 hdisj) v
      (Module.End.eigenspace_le_maxGenEigenspace hv_eig') hv))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hν_eq ▸ hv_eig', fun h ↦ hv0 (Subtype.ext h)⟩

private lemma sigNeg_eq_sigNeg_restrict_add_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) {W : Submodule ℝ V}
    (hW : ω.IsSymplectic W) (hW_inv : ∀ x ∈ W, skewEnd ω f x ∈ W) :
    _root_.sigNeg f =
      _root_.sigNeg (f.restrict W) + _root_.sigNeg (f.restrict (ω.orthogonal W)) := by
  let ie : ((f.restrict W).prod (f.restrict (ω.orthogonal W))).IsometryEquiv f :=
    { toLinearEquiv := Submodule.prodEquivOfIsCompl W (ω.orthogonal W) hW.isCompl
      map_app' := fun ⟨w, z⟩ ↦ apply_add_of_mem_orthogonal ω f hW_inv w.2 z.2 }
  rw [← QuadraticMap.Equivalent.sigNeg_eq ⟨ie⟩, QuadraticForm.sigNeg_prod]

private lemma span_pair_inv_of_gens {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) {x₁ y₁ : V} (hx : T x₁ ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    (hy : T y₁ ∈ Submodule.span ℝ ({x₁, y₁} : Set V)) :
    ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V), T z ∈ Submodule.span ℝ ({x₁, y₁} : Set V) := by
  intro z hz; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
  rw [map_add, LinearMap.map_smul _ a x₁, LinearMap.map_smul _ b y₁]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)

private lemma sigNeg_orthogonal_eq_zero_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : _root_.sigNeg f = 1) {W : Submodule ℝ V} (hW : ω.IsSymplectic W)
    (hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W) {u : V} (hu : u ∈ W) (hfu : f u < 0) :
    _root_.sigNeg (f.restrict (ω.orthogonal W)) = 0 := by
  have hu0 : (⟨u, hu⟩ : W) ≠ 0 :=
    fun h ↦ hfu.ne (by have := congrArg (fun z : W ↦ f z) h; simpa using this)
  have h1 : 1 ≤ _root_.sigNeg (f.restrict W) := (finrank_span_singleton (K := ℝ) hu0) ▸
    le_sigNeg_of_negDef (f.restrict W) (span_singleton_posDef (f := -f.restrict W) (by
      change 0 < -f u; linarith))
  have hsplit := sigNeg_eq_sigNeg_restrict_add_orthogonal ω f hW hW_inv; omega

private def splitOrth {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Submodule ℝ V} {n' : ℕ}
    (b₀ : Basis (Fin (1 + n') × Fin 2) ℝ V) (bO : Basis (Fin n' × Fin 2) ℝ U) (v₀ : V) : U :=
  ∑ j : Fin n',
    (b₀.repr v₀ (Fin.natAdd 1 j, 0) • bO (j, 0) + b₀.repr v₀ (Fin.natAdd 1 j, 1) • bO (j, 1))

private def insertAtEquiv (n' m : ℕ) (hm : m ≤ n') : Fin (n' + 1) ≃ Fin (1 + n') where
  toFun i := if h : (i : ℕ) < m then ⟨(i : ℕ) + 1, by omega⟩
    else if (i : ℕ) = m then ⟨0, by omega⟩ else ⟨(i : ℕ), by omega⟩
  invFun j := if (j : ℕ) = 0 then ⟨m, by omega⟩
    else if (j : ℕ) ≤ m then ⟨(j : ℕ) - 1, by omega⟩ else ⟨(j : ℕ), by omega⟩
  left_inv i := Fin.ext (by
    rcases lt_trichotomy (i : ℕ) m with h | h | h
    · simp [h, show (i : ℕ) + 1 ≤ m by omega]
    · simp [h]
    · simp [show ¬ (i : ℕ) < m by omega, show (i : ℕ) ≠ m by omega,
        show (i : ℕ) ≠ 0 by omega, show ¬ (i : ℕ) ≤ m by omega])
  right_inv j := Fin.ext (by
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0]
    · by_cases hjm : (j : ℕ) ≤ m
      · simp [hj0, hjm, show (j : ℕ) - 1 < m by omega]; omega
      · simp [hj0, hjm, show ¬ (j : ℕ) < m by omega, show (j : ℕ) ≠ m by omega])

private lemma insertAtEquiv_lt {n' m : ℕ} (hm : m ≤ n') {j : ℕ} (hj : j < m) :
    insertAtEquiv n' m hm ⟨j, by omega⟩ = Fin.natAdd 1 ⟨j, by omega⟩ := by
  ext; simp [insertAtEquiv, hj, Nat.add_comm]

private lemma insertAtEquiv_eq {n' m : ℕ} (hm : m ≤ n') :
    insertAtEquiv n' m hm ⟨m, by omega⟩ = Fin.castAdd n' 0 := by ext; simp [insertAtEquiv]

private lemma insertAtEquiv_gt {n' m : ℕ} (hm : m ≤ n') {j : ℕ} (h1 : m ≤ j) (h2 : j < n') :
    insertAtEquiv n' m hm ⟨j + 1, by omega⟩ = Fin.natAdd 1 ⟨j, h2⟩ := by
  ext; simp [insertAtEquiv, show ¬ j + 1 < m by omega, show j + 1 ≠ m by omega, Nat.add_comm]

private lemma split_darboux_insert {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) {x₁ y₁ : V}
    (hx₁y₁ : ω x₁ y₁ = 1)
    (hW_inv : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V),
      skewEnd ω f z ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    {n' m : ℕ} (hm : m ≤ n')
    (bO : Basis (Fin n' × Fin 2) ℝ (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V))))
    (v₀ : V) :
    let W := Submodule.span ℝ ({x₁, y₁} : Set V)
    let b₀ := joinDarbouxBasis ω (isSymplectic_span_pair ω (by simp [hx₁y₁]))
      (darbouxBasisSpanPair ω hx₁y₁) bO
    let b := b₀.reindex ((insertAtEquiv n' m hm).symm.prodCongr (Equiv.refl (Fin 2)))
    let w' : V := b.repr v₀ (⟨m, by omega⟩, 0) • x₁ + b.repr v₀ (⟨m, by omega⟩, 1) • y₁
    let zO : ω.orthogonal W := splitOrth b₀ bO v₀
    f v₀ = f w' + f (zO : V) ∧
      (∀ (j : ℕ) (hj : j < m) (a : Fin 2),
        bO.repr zO (⟨j, by omega⟩, a) = b.repr v₀ (⟨j, by omega⟩, a)) ∧
      (∀ (j : ℕ) (_h1 : m ≤ j) (h2 : j < n') (a : Fin 2),
        bO.repr zO (⟨j, h2⟩, a) = b.repr v₀ (⟨j + 1, by omega⟩, a)) := by
  intro W b₀ b w' zO
  have hw_repr : ∀ a : Fin 2, b.repr v₀ (⟨m, by omega⟩, a) = b₀.repr v₀ (Fin.castAdd n' 0, a) :=
    fun a ↦ by dsimp only [b]; rw [Basis.repr_reindex_apply]; simp [insertAtEquiv_eq hm]
  have hw_mem : w' ∈ W := Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hv_eq : v₀ = w' + (zO : V) := by
    dsimp only [w']; rw [hw_repr 0, hw_repr 1]; conv_lhs => rw [(b₀.sum_repr v₀).symm]
    rw [Fintype.sum_prod_type, Fin.sum_univ_add, Fin.sum_univ_one]
    simp only [Fin.sum_univ_two, Fin.isValue, b₀, joinDarbouxBasis_castAdd,
      joinDarbouxBasis_natAdd, zO, splitOrth, Submodule.coe_sum, Submodule.coe_add,
      SetLike.val_smul, darbouxBasisSpanPair_zero, darbouxBasisSpanPair_one]
  have hrepr_z : ∀ (j : Fin n') (a : Fin 2),
      bO.repr zO (j, a) = b₀.repr v₀ (Fin.natAdd 1 j, a) := fun j a ↦ by
    rw [← Basis.equivFun_apply, show zO = ∑ j, _ from rfl, map_sum, Finset.sum_apply]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single j (fun k' _ hk' ↦ by fin_cases a <;> simp [hk'])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; fin_cases a <;> simp
  refine ⟨hv_eq ▸ apply_add_of_mem_orthogonal ω f hW_inv hw_mem zO.2, fun j hj a ↦ by
      rw [hrepr_z ⟨j, by omega⟩ a]; dsimp only [b]
      rw [Basis.repr_reindex_apply]; simp [insertAtEquiv_lt hm hj],
    fun j h1 h2 a ↦ by
      rw [hrepr_z ⟨j, h2⟩ a]; dsimp only [b]
      rw [Basis.repr_reindex_apply]; simp [insertAtEquiv_gt hm h1 h2]⟩

private def HypTail {V : Type*} [AddCommGroup V] [Module ℝ V] (k l n : ℕ)
    (b : Basis (Fin n × Fin 2) ℝ V) (f : QuadraticForm ℝ V) (μ : Fin k → ℝ) : Prop :=
  (∃ (_ : k + l + 2 ≤ n), ∀ v, f v =
    (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 + b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
    (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) +
    (b.repr v (⟨n - 1, by omega⟩, 0) ^ 2 -
      2 * b.repr v (⟨n - 2, by omega⟩, 1) * b.repr v (⟨n - 1, by omega⟩, 1))) ∨
  (∃ (_ : k + l + 1 ≤ n), ∀ v, f v =
    (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 + b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
    (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) - b.repr v (⟨n - 1, by omega⟩, 0) ^ 2) ∨
  (∃ (_ : k + l + 1 ≤ n) (lam : ℝ), 0 < lam ∧ ∀ v, f v =
    (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 + b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
    (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) +
    2 * lam * b.repr v (⟨n - 1, by omega⟩, 0) * b.repr v (⟨n - 1, by omega⟩, 1))

private def HasHypNormalForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) : Prop :=
  ∃ (n k l : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin k → ℝ),
    ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧ HypTail k l n b f μ

private lemma hypNormalForm_of_posSemidef_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    {x₁ y₁ : V} (hx₁y₁ : ω x₁ y₁ = 1)
    (hW_inv : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V),
      skewEnd ω f z ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    (hsigO : _root_.sigNeg (f.restrict (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V)))) = 0)
    (q : ℝ → ℝ → ℝ) (hf_w : ∀ s t : ℝ, f (s • x₁ + t • y₁) = q s t)
    (hq : (∀ s t, q s t = -(s ^ 2)) ∨ ∃ lam : ℝ, 0 < lam ∧ ∀ s t, q s t = 2 * lam * s * t) :
    HasHypNormalForm ω f := by
  let W := Submodule.span ℝ ({x₁, y₁} : Set V)
  have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
  obtain ⟨n', k', l', _, bO, μO, hbO, hμO, hfO_eq⟩ := hormander_posSemidef
    (ω.restrict (ω.orthogonal W) (ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl))
    ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).2 hsigO)
  let b₀ := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
  let b := b₀.reindex ((insertAtEquiv n' n' le_rfl).symm.prodCongr (Equiv.refl (Fin 2)))
  refine ⟨n' + 1, k', l', b, μO, isDarbouxBasis_reindex_perm
    (isDarbouxBasis_joinDarbouxBasis ω hW (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO)
    _, hμO, ?_⟩
  have hmain : ∀ v₀ : V, f v₀ =
      (∑ j : Fin k', μO j * (b.repr v₀ (⟨j, by omega⟩, 0) ^ 2 +
        b.repr v₀ (⟨j, by omega⟩, 1) ^ 2)) +
      (∑ j : Fin l', b.repr v₀ (⟨k' + j, by omega⟩, 0) ^ 2) +
      q (b.repr v₀ (⟨(n' + 1) - 1, by omega⟩, 0))
        (b.repr v₀ (⟨(n' + 1) - 1, by omega⟩, 1)) := fun v₀ ↦ by
    obtain ⟨hsplit, hlt, _⟩ := split_darboux_insert ω f hx₁y₁ hW_inv le_rfl bO v₀
    let zO := splitOrth b₀ bO v₀; have h1 := hfO_eq zO; rw [QuadraticMap.restrict_apply] at h1
    have hs1 : ∑ j : Fin k', μO j * (bO.repr zO (⟨j, by omega⟩, 0) ^ 2 +
        bO.repr zO (⟨j, by omega⟩, 1) ^ 2) = ∑ j : Fin k', μO j *
        (b.repr v₀ (⟨j, by omega⟩, 0) ^ 2 + b.repr v₀ (⟨j, by omega⟩, 1) ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hlt j (by omega) 0, hlt j (by omega) 1]
    have hs2 : ∑ j : Fin l', bO.repr zO (⟨k' + j, by omega⟩, 0) ^ 2 =
        ∑ j : Fin l', b.repr v₀ (⟨k' + j, by omega⟩, 0) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hlt (k' + j) (by omega) 0]
    rw [hsplit, h1, hs1, hs2, hf_w]; simp only [Nat.add_sub_cancel]; ring
  rcases hq with hneg | ⟨lam, hlam, hpos⟩
  · exact Or.inr (Or.inl ⟨by omega, fun v₀ ↦ by rw [hmain v₀, hneg]; ring⟩)
  · exact Or.inr (Or.inr ⟨by omega, lam, hlam, fun v₀ ↦ by rw [hmain v₀, hpos]⟩)

private lemma hasHypNormalForm_of_insert {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) {x₁ y₁ : V}
    (hx₁y₁ : ω x₁ y₁ = 1)
    (hW_inv : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V),
      skewEnd ω f z ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    {n' m k' l' k l : ℕ} (hm : m ≤ n') (hmkl : m ≤ k' + l') (hkl_le : k + l ≤ k' + l' + 1)
    {bO : Basis (Fin n' × Fin 2) ℝ (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V)))}
    {μO : Fin k' → ℝ} {μ : Fin k → ℝ}
    {hndO : (ω.toBilinForm.restrict
      (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V)))).Nondegenerate}
    (hbO : (ω.restrict _ hndO).IsDarbouxBasis bO) (hμ : ∀ j, 0 < μ j)
    (htail : HypTail k' l' n' bO
      (f.restrict (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V)))) μO)
    (hpref : ∀ (_ : k' + l' + 1 ≤ n') (_ : k + l + 1 ≤ n' + 1) (v₀ : V),
      let b₀ := joinDarbouxBasis ω (isSymplectic_span_pair ω (by simp [hx₁y₁]))
        (darbouxBasisSpanPair ω hx₁y₁) bO
      let b := b₀.reindex ((insertAtEquiv n' m hm).symm.prodCongr (Equiv.refl (Fin 2)))
      let zO := splitOrth b₀ bO v₀
      (∑ j : Fin k, μ j * (b.repr v₀ (⟨j, by omega⟩, 0) ^ 2 +
        b.repr v₀ (⟨j, by omega⟩, 1) ^ 2)) +
      (∑ j : Fin l, b.repr v₀ (⟨k + j, by omega⟩, 0) ^ 2) =
      f (b.repr v₀ (⟨m, by omega⟩, 0) • x₁ + b.repr v₀ (⟨m, by omega⟩, 1) • y₁) +
      (∑ j : Fin k', μO j * (bO.repr zO (⟨j, by omega⟩, 0) ^ 2 +
        bO.repr zO (⟨j, by omega⟩, 1) ^ 2)) +
      (∑ j : Fin l', bO.repr zO (⟨k' + j, by omega⟩, 0) ^ 2)) : HasHypNormalForm ω f := by
  let W := Submodule.span ℝ ({x₁, y₁} : Set V)
  have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
  let b₀ := joinDarbouxBasis ω hW (darbouxBasisSpanPair ω hx₁y₁) bO
  let b := b₀.reindex ((insertAtEquiv n' m hm).symm.prodCongr (Equiv.refl (Fin 2)))
  refine ⟨n' + 1, k, l, b, μ, isDarbouxBasis_reindex_perm (isDarbouxBasis_joinDarbouxBasis ω hW
    (isDarbouxBasis_darbouxBasisSpanPair ω hx₁y₁) hbO) _, hμ, ?_⟩
  have hpt : ∀ v₀, f v₀ = f (b.repr v₀ (⟨m, by omega⟩, 0) • x₁ +
      b.repr v₀ (⟨m, by omega⟩, 1) • y₁) + f (splitOrth b₀ bO v₀ : V) :=
    fun v₀ ↦ (split_darboux_insert ω f hx₁y₁ hW_inv hm bO v₀).1
  have hcoord : ∀ (v₀ : V) (d : ℕ) (_ : d ≤ n') (_ : m + d ≤ n') (_ : 1 ≤ d) (a : Fin 2),
      bO.repr (splitOrth b₀ bO v₀) (⟨n' - d, by omega⟩, a) =
        b.repr v₀ (⟨(n' + 1) - d, by omega⟩, a) := fun v₀ d _ _ _ a ↦ by
    have h := (split_darboux_insert ω f hx₁y₁ hW_inv hm bO v₀).2.2 (n' - d) (by omega) (by omega) a
    rwa [show (⟨n' - d + 1, by omega⟩ : Fin (n' + 1)) = ⟨(n' + 1) - d, by omega⟩ from
      Fin.ext (by dsimp; omega)] at h
  rcases htail with ⟨hk'2, hfO⟩ | ⟨hk'1, hfO⟩ | ⟨hk'1, lam, hlam, hfO⟩
  · refine Or.inl ⟨by omega, fun v₀ ↦ ?_⟩
    have h1 := hfO (splitOrth b₀ bO v₀); rw [QuadraticMap.restrict_apply] at h1
    have hp := hpref (by omega) (by omega) v₀
    rw [hpt v₀, h1, hcoord v₀ 1 (by omega) (by omega) le_rfl 0,
      hcoord v₀ 1 (by omega) (by omega) le_rfl 1,
      hcoord v₀ 2 (by omega) (by omega) (by omega) 1]; linarith
  · refine Or.inr (Or.inl ⟨by omega, fun v₀ ↦ ?_⟩)
    have h1 := hfO (splitOrth b₀ bO v₀); rw [QuadraticMap.restrict_apply] at h1
    have hp := hpref hk'1 (by omega) v₀
    rw [hpt v₀, h1, hcoord v₀ 1 (by omega) (by omega) le_rfl 0]; linarith
  · refine Or.inr (Or.inr ⟨by omega, lam, hlam, fun v₀ ↦ ?_⟩)
    have h1 := hfO (splitOrth b₀ bO v₀); rw [QuadraticMap.restrict_apply] at h1
    have hp := hpref hk'1 (by omega) v₀
    rw [hpt v₀, h1, hcoord v₀ 1 (by omega) (by omega) le_rfl 0,
      hcoord v₀ 1 (by omega) (by omega) le_rfl 1]; linarith

private def realMaxGenEigenspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (μ : ℂ) :
    Submodule ℝ V :=
  Submodule.map (TauCeti.realPart V)
    ((Module.End.maxGenEigenspace (complexSkewEnd ω f) μ).restrictScalars ℝ)

private lemma realMaxGenEigenspace_props {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : _root_.sigNeg f = 1) {μ : ℂ} (hre : μ.re ≠ 0)
    (heig : Module.End.HasEigenvalue (complexSkewEnd ω f) μ) :
    μ.im = 0 ∧ ∃ x₀ : V, x₀ ≠ 0 ∧ skewEnd ω f x₀ = μ.re • x₀ ∧
      x₀ ∈ realMaxGenEigenspace ω f μ ∧ Module.finrank ℝ (realMaxGenEigenspace ω f μ) = 1 := by
  let F := complexSkewEnd ω f; let W := realMaxGenEigenspace ω f μ
  have hconj_mem : ∀ {σ} {w : ℂ ⊗[ℝ] V}, w ∈ Module.End.maxGenEigenspace F σ →
      TauCeti.tmulConj V w ∈ Module.End.maxGenEigenspace F (star σ) := fun hw ↦ by
    rw [show F = (skewEnd ω f).baseChange ℂ from complexSkewEnd_eq_baseChange ω f] at hw ⊢
    exact tmulConj_mem_maxGenEigenspace (skewEnd ω f) hw
  have hne : W ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := heig.exists_hasEigenvector
    have hvm := Module.End.eigenspace_le_maxGenEigenspace hv
    by_cases hre0 : TauCeti.realPart V v = 0
    · refine (Submodule.ne_bot_iff W).2 ⟨TauCeti.imaginaryPart V v,
        ⟨-Complex.I • v, Submodule.smul_mem _ _ hvm, by simp [TauCeti.realPart_smul]⟩,
        fun him ↦ hv0 (TauCeti.complexification_ext (hre0.trans (map_zero _).symm)
          (him.trans (map_zero _).symm))⟩
    · exact (Submodule.ne_bot_iff W).2 ⟨TauCeti.realPart V v, ⟨v, hvm, rfl⟩, hre0⟩
  have hsum_ne : ∀ {σ : ℂ}, σ.re = μ.re → μ + σ ≠ 0 := fun hσ h0 ↦
    hre (by have := congrArg Complex.re h0; simp [hσ] at this; linarith)
  have hW_iso : ∀ x ∈ W, f x = 0 := by
    rintro _ ⟨u, hu, rfl⟩; have hFu := Module.End.genEigenspace_mem_invtSubmodule F μ ⊤ hu
    have hL : complexSymplectic ω ((2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u))
        ((2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] skewEnd ω f (TauCeti.realPart V u))) =
        (4 : ℂ) * ((f (TauCeti.realPart V u) : ℝ) : ℂ) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, complexSymplectic_tmul,
        apply_skewEnd, assocForm_self]; ring
    have hR : complexSymplectic ω (u + TauCeti.tmulConj V u)
        (F u + TauCeti.tmulConj V (F u)) = 0 := by
      simp only [map_add, LinearMap.add_apply]
      rw [complexSymplectic_eq_zero_of_mem_maxGenEigenspace hu hFu (hsum_ne rfl),
        complexSymplectic_eq_zero_of_mem_maxGenEigenspace hu (hconj_mem hFu) (hsum_ne (by simp)),
        complexSymplectic_eq_zero_of_mem_maxGenEigenspace (hconj_mem hu) hFu
          (add_comm μ _ ▸ hsum_ne (by simp)),
        complexSymplectic_eq_zero_of_mem_maxGenEigenspace (hconj_mem hu) (hconj_mem hFu)
          (fun h ↦ hsum_ne rfl (by have h' := congrArg star h; simpa [star_add] using h'))]; ring
    rw [two_smul_tmul_realPart u, ← TauCeti.realPart_baseChange (skewEnd ω f) u,
      ← complexSkewEnd_eq_baseChange ω f, two_smul_tmul_realPart (complexSkewEnd ω f u), hR] at hL
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hL.symm).resolve_left (by norm_num))
  have hμ0 : μ ≠ 0 := fun h0 ↦ hre (by simp [h0])
  have hdisj : Disjoint W f.radical := by
    rw [Submodule.disjoint_def]; rintro _ ⟨u, hu, rfl⟩ hrad
    have h2u_0 : (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u) ∈
        Module.End.maxGenEigenspace F 0 := by
      rw [Module.End.maxGenEigenspace, Module.End.mem_genEigenspace_top]; refine ⟨1, ?_⟩
      rw [pow_one, zero_smul, sub_zero, LinearMap.mem_ker, map_smul]
      change (2 : ℂ) • F ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart V u) = 0
      rw [complexSkewEnd_tmul, LinearMap.mem_ker.1 ((ker_skewEnd ω f).symm ▸ hrad),
        TensorProduct.tmul_zero, smul_zero]
    have hsum_mem : u + TauCeti.tmulConj V u ∈ ⨆ (σ : ℂ) (_ : σ ≠ 0),
        Module.End.maxGenEigenspace F σ := Submodule.add_mem _
      (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ0 hu))
      (Submodule.mem_iSup_of_mem (star μ)
        (Submodule.mem_iSup_of_mem (star_ne_zero.2 hμ0) (hconj_mem hu)))
    have h0 := (Submodule.disjoint_def.1 (Module.End.independent_maxGenEigenspace F 0)) _
      h2u_0 ((two_smul_tmul_realPart u) ▸ hsum_mem)
    simpa using congrArg (TauCeti.realPart V) ((smul_eq_zero.1 h0).resolve_left (by norm_num))
  have hfinW : Module.finrank ℝ W = 1 := claim1 hf hne hdisj hW_iso
  have him : μ.im = 0 := by
    by_contra him0
    have heven := (claim3 (skewEnd ω f)
      (fun h ↦ him0 (by have := congrArg Complex.im h; simp at this; linarith))).2
    rw [show Submodule.map (TauCeti.realPart V)
        ((Module.End.maxGenEigenspace ((skewEnd ω f).baseChange ℂ) μ).restrictScalars ℝ) = W by
        dsimp only [W, realMaxGenEigenspace]; rw [complexSkewEnd_eq_baseChange ω f],
      hfinW] at heven; exact (by decide : ¬ Even 1) heven
  obtain ⟨x₀, hx₀W, hx₀0⟩ := (Submodule.ne_bot_iff W).1 hne
  have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := by
    rintro _ ⟨u, hu, rfl⟩; refine ⟨F u, Module.End.genEigenspace_mem_invtSubmodule F μ ⊤ hu, ?_⟩
    change TauCeti.realPart V (complexSkewEnd ω f u) = _
    rw [complexSkewEnd_eq_baseChange, TauCeti.realPart_baseChange]
  have hspanW : Submodule.span ℝ ({x₀} : Set V) = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 hx₀W))
    (by rw [finrank_span_singleton hx₀0, hfinW])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspanW.symm ▸ hW_inv x₀ hx₀W)
  have hx₀_max : (1 : ℂ) ⊗ₜ[ℝ] x₀ ∈ Module.End.maxGenEigenspace F μ := by
    obtain ⟨u, hu, rfl⟩ := hx₀W
    have h2mem := Submodule.add_mem _ hu
      ((Complex.ext (by simp) (by simp [him]) : star μ = μ) ▸ hconj_mem hu)
    rw [← two_smul_tmul_realPart u] at h2mem
    simpa [smul_smul] using Submodule.smul_mem _ (2⁻¹ : ℂ) h2mem
  have hx₀_eig : (1 : ℂ) ⊗ₜ[ℝ] x₀ ∈ Module.End.maxGenEigenspace F (c : ℂ) := by
    refine Module.End.eigenspace_le_maxGenEigenspace ((Module.End.mem_eigenspace_iff).2 ?_)
    change F ((1 : ℂ) ⊗ₜ[ℝ] x₀) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x₀)
    rw [complexSkewEnd_tmul, ← hc, ← TensorProduct.smul_tmul, Complex.real_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hc_eq : c = μ.re := by
    by_contra hcne
    have hdisjC := (Module.End.independent_maxGenEigenspace F (c : ℂ)).mono_right (le_iSup_of_le μ
      (le_iSup (fun (_ : μ ≠ (c : ℂ)) ↦ Module.End.maxGenEigenspace F μ)
        (fun h ↦ hcne (by simpa using congrArg Complex.re h.symm))))
    have h1 := congrArg (TauCeti.realPart V) ((Submodule.disjoint_def.1 hdisjC) _ hx₀_eig hx₀_max)
    rw [TauCeti.realPart_tmul, Complex.one_re, one_smul, map_zero] at h1; exact hx₀0 h1
  exact ⟨him, x₀, hx₀0, by rw [← hc, hc_eq], hx₀W, hfinW⟩

private lemma hormander_hyperbolic_of_re_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : _root_.sigNeg f = 1) {μ : ℂ} (hre : μ.re ≠ 0)
    (heig : Module.End.HasEigenvalue (complexSkewEnd ω f) μ) : HasHypNormalForm ω f := by
  let F := complexSkewEnd ω f; let r : ℝ := μ.re
  obtain ⟨_, x₀, hx₀0, hx₀F, _, _⟩ := realMaxGenEigenspace_props ω hf hre heig
  obtain ⟨z, hz⟩ : ∃ z : V, ω x₀ z ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hx₀0 (ω.separatingLeft x₀ hnone)
  obtain ⟨g, hg, hgz⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    ((Module.End.iSup_maxGenEigenspace_eq_top F).symm ▸ Submodule.mem_top :
      (1 : ℂ) ⊗ₜ[ℝ] z ∈ ⨆ σ : ℂ, Module.End.maxGenEigenspace F σ)
  have hx₀_eig : (1 : ℂ) ⊗ₜ[ℝ] x₀ ∈ Module.End.maxGenEigenspace F (r : ℂ) := by
    refine Module.End.eigenspace_le_maxGenEigenspace ((Module.End.mem_eigenspace_iff).2 ?_)
    change F ((1 : ℂ) ⊗ₜ[ℝ] x₀) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x₀)
    rw [complexSkewEnd_tmul, hx₀F, ← TensorProduct.smul_tmul, Complex.real_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have horth_ne : complexSymplectic ω ((1 : ℂ) ⊗ₜ[ℝ] x₀) (g (-((r : ℂ)))) ≠ 0 := by
    intro hneg_r
    apply (by simpa [complexSymplectic_tmul] using hz :
      complexSymplectic ω ((1 : ℂ) ⊗ₜ[ℝ] x₀) ((1 : ℂ) ⊗ₜ[ℝ] z) ≠ 0)
    rw [← hgz, Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hσ : σ = -((r : ℂ))
    · rwa [hσ]
    · exact complexSymplectic_eq_zero_of_mem_maxGenEigenspace hx₀_eig (hg σ)
        (fun hadd ↦ hσ (eq_neg_of_add_eq_zero_right hadd))
  have hw_mem := hg (-((r : ℂ)))
  obtain ⟨_, y₀, hy₀0, hy₀F, hy₀W, hfin_neg⟩ := realMaxGenEigenspace_props ω hf
    (by simpa [r] using hre) (hasEigenvalue_of_maxGenEigenspace_ne_bot F
      ((Submodule.ne_bot_iff _).2 ⟨_, hw_mem, fun h0 ↦ horth_ne (by rw [h0, map_zero])⟩))
  have hy₀F' : skewEnd ω f y₀ = (-r) • y₀ := by simpa [r] using hy₀F
  have hωxy : ω x₀ y₀ ≠ 0 := by
    have hspan_neg : Submodule.span ℝ ({y₀} : Set V) = realMaxGenEigenspace ω f (-((r : ℂ))) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.singleton_subset_iff.2 hy₀W))
        (by rw [finrank_span_singleton hy₀0, hfin_neg])
    intro h0; apply horth_ne
    have hmem_neg : ∀ v ∈ realMaxGenEigenspace ω f (-((r : ℂ))), ω.toBilinForm x₀ v = 0 := by
      intro v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hspan_neg.symm ▸ hv)
      change ω x₀ (c • y₀) = 0; rw [omega_smul_right, h0, mul_zero]
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart V (g (-((r : ℂ)))), map_add,
      complexSymplectic_tmul, complexSymplectic_tmul]; beta_reduce
    rw [hmem_neg _ ⟨_, hw_mem, rfl⟩, hmem_neg _ ⟨-Complex.I • g (-((r : ℂ))),
      Submodule.smul_mem _ _ hw_mem, by simp [TauCeti.realPart_smul]⟩]; simp
  have hpair_lam : ∃ (x₁ y₁ : V) (lam : ℝ), 0 < lam ∧ ω x₁ y₁ = 1 ∧
      skewEnd ω f x₁ = (-lam) • x₁ ∧ skewEnd ω f y₁ = lam • y₁ := by
    rcases lt_or_gt_of_ne hre with hr | hr
    · refine ⟨x₀, (ω x₀ y₀)⁻¹ • y₀, -r, neg_pos.2 hr,
        by rw [omega_smul_right, inv_mul_cancel₀ hωxy], by simpa using hx₀F,
        by rw [map_smul, hy₀F', smul_smul, smul_smul, mul_comm]⟩
    · have hωyx : ω y₀ x₀ ≠ 0 := by rw [← ω.neg_eq]; exact neg_ne_zero.2 hωxy
      refine ⟨y₀, (ω y₀ x₀)⁻¹ • x₀, r, hr, by rw [omega_smul_right, inv_mul_cancel₀ hωyx], hy₀F',
        by rw [map_smul, hx₀F, smul_smul, smul_smul, mul_comm]⟩
  obtain ⟨x₁, y₁, lam, hlam, hx₁y₁, hx₁F, hy₁F⟩ := hpair_lam
  let W := Submodule.span ℝ ({x₁, y₁} : Set V)
  have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
  have hW_inv : ∀ w ∈ W, skewEnd ω f w ∈ W := span_pair_inv_of_gens (skewEnd ω f)
    (hx₁F ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (hy₁F ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfw_eval : ∀ s t : ℝ, f (s • x₁ + t • y₁) = 2 * lam * s * t := fun s t ↦ by
    rw [quad_add_smul,
      show f x₁ = 0 by rw [← assocForm_self f, ← apply_skewEnd ω f, hx₁F, omega_smul_right,
        ω.self_eq_zero, mul_zero],
      show f y₁ = 0 by rw [← assocForm_self f, ← apply_skewEnd ω f, hy₁F, omega_smul_right,
        ω.self_eq_zero, mul_zero],
      show assocForm f x₁ y₁ = lam by rw [← apply_skewEnd ω f, hy₁F, omega_smul_right,
        hx₁y₁, mul_one]]; ring
  have hsigO := sigNeg_orthogonal_eq_zero_of_neg ω hf hW hW_inv (u := x₁ - y₁)
    (Submodule.sub_mem W (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    (by rw [show x₁ - y₁ = (1 : ℝ) • x₁ + (-1 : ℝ) • y₁ by module, hfw_eval]; linarith)
  exact hypNormalForm_of_posSemidef_last ω hx₁y₁ hW_inv hsigO (fun s t ↦ 2 * lam * s * t)
    hfw_eval (Or.inr ⟨lam, hlam, fun _ _ ↦ rfl⟩)

private lemma real_imag_linearIndependent_of_eigenvector {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {f : QuadraticForm ℝ V}
    {μ : ℝ} (hμ : μ ≠ 0) {v : ℂ ⊗[ℝ] V} (hv0 : v ≠ 0)
    (hv : v ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ : ℂ))) :
    LinearIndependent ℝ ![TauCeti.realPart V v, TauCeti.imaginaryPart V v] := by
  obtain ⟨hxF, hyF, _, _⟩ := eigenspace_purelyImaginary_real_imag_parts hv
  let x := TauCeti.realPart V v; let y := TauCeti.imaginaryPart V v
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
  have h2 : (c 1 * μ) • x - (c 0 * μ) • y = 0 := by
    have h2' := congrArg (skewEnd ω f) h1
    rw [map_add, map_smul, map_smul, hxF, hyF, map_zero] at h2'
    rw [sub_eq_neg_add]; simpa [smul_smul, x, y] using h2'
  have hx : ((c 0 ^ 2 + c 1 ^ 2) * μ) • x = 0 := by
    rw [show ((c 0 ^ 2 + c 1 ^ 2) * μ) • x = (c 0 * μ) • (c 0 • x + c 1 • y) +
      c 1 • ((c 1 * μ) • x - (c 0 * μ) • y) by module, h1, h2, smul_zero, smul_zero, add_zero]
  have hy : ((c 0 ^ 2 + c 1 ^ 2) * μ) • y = 0 := by
    rw [show ((c 0 ^ 2 + c 1 ^ 2) * μ) • y = (c 1 * μ) • (c 0 • x + c 1 • y) -
      c 0 • ((c 1 * μ) • x - (c 0 * μ) • y) by module, h1, h2, smul_zero, smul_zero, sub_zero]
  have hc_sq : c 0 ^ 2 + c 1 ^ 2 = 0 := by
    by_contra h0; exact hv0 (TauCeti.complexification_ext
      (((smul_eq_zero.1 hx).resolve_left (mul_ne_zero h0 hμ)).trans (map_zero _).symm)
      (((smul_eq_zero.1 hy).resolve_left (mul_ne_zero h0 hμ)).trans (map_zero _).symm))
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  fin_cases i <;> simp [hc0, hc1]

private lemma hnil_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V)
    (hnil : ∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd ω f) μ)
    {W : Submodule ℝ V} (hnd : (ω.toBilinForm.restrict W).Nondegenerate)
    (hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W) :
    ∀ μ : ℂ, μ ≠ 0 →
      ¬ Module.End.HasEigenvalue (complexSkewEnd (ω.restrict W hnd) (f.restrict W)) μ := by
  intro μ hμ0 heig; obtain ⟨u, hu_mem, hu0⟩ := heig.exists_hasEigenvector
  let ι : ℂ ⊗[ℝ] W →ₗ[ℂ] ℂ ⊗[ℝ] V := W.subtype.baseChange ℂ
  have hι_comm : ι (complexSkewEnd (ω.restrict W hnd) (f.restrict W) u) =
      complexSkewEnd ω f (ι u) := by
    apply TauCeti.complexification_ext <;>
      simp [ι, complexSkewEnd_eq_baseChange, TauCeti.realPart_baseChange,
        TauCeti.imaginaryPart_baseChange, skewEnd_restrict_apply ω f hnd hW_inv]
  refine hnil μ hμ0 (Module.End.hasEigenvalue_of_hasEigenvector ⟨(Module.End.mem_eigenspace_iff).2
    (by rw [← hι_comm, (Module.End.mem_eigenspace_iff).1 hu_mem, map_smul]), fun h ↦ hu0
      (TauCeti.complexification_ext
        (Subtype.ext (by simpa [ι] using congrArg (TauCeti.realPart V) h))
        (Subtype.ext (by simpa [ι] using congrArg (TauCeti.imaginaryPart V) h)))⟩)

private lemma skewEnd_isNilpotent_of_no_nonzero_eigenvalue {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V)
    (hnil : ∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd ω f) μ) :
    ∃ m : ℕ, skewEnd ω f ^ m = 0 := by
  let F := complexSkewEnd ω f; let m := Module.finrank ℂ (ℂ ⊗[ℝ] V)
  have htop : Module.End.maxGenEigenspace F 0 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top F]
    refine iSup_le fun ν ↦ ?_; by_cases hν : ν = 0
    · subst hν; exact le_rfl
    · rw [show Module.End.maxGenEigenspace F ν = ⊥ from by
        by_contra hne; exact hnil ν hν (hasEigenvalue_of_maxGenEigenspace_ne_bot F hne)]
      exact bot_le
  have hm_gen := (Module.End.maxGenEigenspace_eq_genEigenspace_finrank F 0).symm ▸ htop
  refine ⟨m, LinearMap.ext fun x ↦ ?_⟩
  have hx : ((F ^ m) ((1 : ℂ) ⊗ₜ[ℝ] x)) = 0 := by
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] x ∈ Module.End.genEigenspace F 0 m := hm_gen.symm ▸ Submodule.mem_top
    rwa [Module.End.mem_genEigenspace_nat, zero_smul, sub_zero, LinearMap.mem_ker] at hmem
  have hpow : F ^ m = (skewEnd ω f ^ m).baseChange ℂ := by
    change complexSkewEnd ω f ^ m = (skewEnd ω f ^ m).baseChange ℂ
    rw [complexSkewEnd_eq_baseChange ω f]
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, LinearMap.baseChange_mul]
  rw [hpow] at hx; have hre := congrArg (TauCeti.realPart V) hx
  rw [TauCeti.realPart_baseChange, map_zero] at hre; simpa [TauCeti.realPart_tmul] using hre

private lemma omega_pow_skew {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) (f : QuadraticForm ℝ V) (a b : ℕ) (u v : V) :
    ω ((skewEnd ω f ^ a) u) ((skewEnd ω f ^ b) v) =
      (-1 : ℝ) ^ a * ω u ((skewEnd ω f ^ (a + b)) v) := by
  induction a generalizing b u v with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, omega_skewEnd_left, ← mul_apply_eq_comp, ← pow_succ',
      ih (b + 1) u v, show a + (b + 1) = a + 1 + b by omega]; ring

private lemma finrank_span_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v : V} (h : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set V)) = 2 := by
  rw [show Submodule.span ℝ ({u, v} : Set V) = Submodule.span ℝ (Set.range ![u, v]) from
    congrArg _ (Set.ext fun z ↦ by simp; tauto),
    finrank_span_eq_card h, Fintype.card_fin]

private lemma hormander_hyperbolic_case3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V}
    (hf : _root_.sigNeg f = 1)
    (hnil : ∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd ω f) μ)
    (hnot2 : ¬ ∃ u ∈ LinearMap.ker (skewEnd ω f), ∃ v ∈ LinearMap.ker (skewEnd ω f), ω u v ≠ 0)
    (hnot1 : ¬ ∃ y ∈ LinearMap.ker (skewEnd ω f ^ 2), f y ≠ 0) : HasHypNormalForm ω f := by
  classical
  let F := skewEnd ω f; have hnil_ex := skewEnd_isNilpotent_of_no_nonzero_eigenvalue ω f hnil
  let N := Nat.find hnil_ex; have hFN : F ^ N = 0 := Nat.find_spec hnil_ex
  have hFNx : ∀ v : V, (F ^ N) v = 0 := fun v ↦ by simpa using LinearMap.congr_fun hFN v
  have hV : Nontrivial V := let ⟨W, hW, _⟩ := (sigNeg_isGreatest f).1; Module.finrank_pos_iff.1
    ((by rw [hW, hf]; omega : 0 < Module.finrank ℝ W).trans_le (Submodule.finrank_le W))
  have hN0 : N ≠ 0 := fun h ↦ let ⟨v, hv⟩ := exists_ne (0 : V); hv (by simpa [h] using hFNx v)
  have hN1 : N ≠ 1 := fun h1 ↦ absurd hf ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero f).1
    (fun v ↦ by rw [← assocForm_self f v, ← apply_skewEnd ω f,
      show F v = 0 by simpa [h1] using hFNx v, omega_zero_right']) ▸ by omega)
  obtain ⟨x, hx⟩ : ∃ x : V, (F ^ (N - 1)) x ≠ 0 := by
    by_contra h; push Not at h; exact Nat.find_min hnil_ex (by omega) (LinearMap.ext h)
  have hker_ne : LinearMap.ker F ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨(F ^ (N - 1)) x,
    LinearMap.mem_ker.2 (by
      have h1 := hFNx x; rwa [show N = 1 + (N - 1) by omega, pow_add_apply, pow_one] at h1), hx⟩
  have hB2' : LinearMap.ker F ≤ ω.orthogonal (LinearMap.ker F) := by
    push Not at hnot2; exact fun u hu ↦ (ω.mem_orthogonal_iff').2 fun v hv ↦ hnot2 u hu v hv
  have hB1' : ∀ y ∈ LinearMap.ker (F ^ 2), f y = 0 := by push Not at hnot1; exact hnot1
  have hker_dim : Module.finrank ℝ (LinearMap.ker F) = 1 := by
    let φ : LinearMap.ker (F ^ 2) →ₗ[ℝ] LinearMap.ker F :=
      { toFun := fun u ↦ ⟨F u.1, LinearMap.mem_ker.2
          (by rw [← mul_apply_eq_comp, ← sq]; exact LinearMap.mem_ker.1 u.2)⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add F _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul F _ _) }
    have hφ_surj : Function.Surjective φ := fun ⟨z, hz⟩ ↦ by
      obtain ⟨u, hu⟩ := LinearMap.mem_range.1
        (range_eq_orthogonal_ker_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) ▸ hB2' hz)
      exact ⟨⟨u, LinearMap.mem_ker.2 (by rw [sq, mul_apply_eq_comp, hu]; exact hz)⟩,
        Subtype.ext hu⟩
    have hfin_ker : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (LinearMap.ker F) := by
      rw [show LinearMap.ker φ = (LinearMap.ker F).comap (LinearMap.ker (F ^ 2)).subtype by
          ext ⟨u, _⟩; simp [φ], ← Submodule.finrank_map_subtype_eq (LinearMap.ker (F ^ 2)),
        Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 fun u hu ↦ by
          rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, LinearMap.mem_ker.1 hu, map_zero]]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hφ_surj, finrank_top, hfin_ker] at hrk
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
    have hsum := Submodule.finrank_add_eq_of_isCompl hC
    have hC'_le := finrank_le_one_of_sigNeg_eq_one_of_nonpos hf
      (W := C.map (LinearMap.ker (F ^ 2)).subtype) (by
        rw [← ker_skewEnd ω f, Submodule.disjoint_def]; rintro w ⟨⟨u, _⟩, huC, rfl⟩ hw
        exact congrArg Subtype.val ((Submodule.disjoint_def.1 hC.disjoint.symm) _ huC
          (LinearMap.mem_ker.2 (Subtype.ext (LinearMap.mem_ker.1 hw)))))
      (by rintro w ⟨⟨u, hu⟩, _, rfl⟩; exact le_of_eq (hB1' u hu))
    rw [Submodule.finrank_map_subtype_eq] at hC'_le
    obtain ⟨k0, hk0, hk00⟩ := (Submodule.ne_bot_iff _).1 hker_ne
    have : 0 < Module.finrank ℝ (LinearMap.ker F) :=
      Module.finrank_pos_iff.2 ⟨⟨⟨k0, hk0⟩, 0, fun h ↦ hk00 (congrArg Subtype.val h)⟩⟩
    omega
  have hker_pow_le : ∀ k : ℕ, Module.finrank ℝ (LinearMap.ker (F ^ k)) ≤ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, LinearMap.ker_eq_bot_of_injective (fun _ _ h ↦ h), finrank_bot]
    | succ k ih =>
      let ψ : LinearMap.ker (F ^ (k + 1)) →ₗ[ℝ] LinearMap.ker (F ^ k) :=
        { toFun := fun u ↦ ⟨F u.1, LinearMap.mem_ker.2
            (by rw [← mul_apply_eq_comp, ← pow_succ]; exact LinearMap.mem_ker.1 u.2)⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add F _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul F _ _) }
      let ιψ : LinearMap.ker ψ →ₗ[ℝ] LinearMap.ker F :=
        { toFun := fun u ↦ ⟨u.1.1, LinearMap.mem_ker.2 (congrArg Subtype.val u.2)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hker_ψ := (LinearMap.finrank_le_finrank_of_injective (f := ιψ) fun a b h ↦ Subtype.ext
        (Subtype.ext (congrArg (fun z : LinearMap.ker F ↦ (z : V)) h))).trans hker_dim.le
      have hrk := LinearMap.finrank_range_add_finrank_ker ψ
      have hrng := Submodule.finrank_le (LinearMap.range ψ); omega
  have hchain_lin : LinearIndependent ℝ (fun i : Fin N ↦ (F ^ (i : ℕ)) x) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    induction hidx : (i : ℕ) using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      have happ := congrArg (F ^ (N - 1 - k)) hc
      rw [map_zero, map_sum, Finset.sum_eq_single i] at happ
      · rw [map_smul, ← pow_add_apply, hidx, show N - 1 - k + k = N - 1 by omega] at happ
        exact (smul_eq_zero.1 happ).resolve_right hx
      · intro j _ hjk; rw [map_smul]
        rcases lt_or_gt_of_ne (fun h ↦ hjk (Fin.ext (h.trans hidx.symm))) with hlt | hgt
        · rw [ih j.1 (hidx ▸ hlt) j rfl, zero_smul]
        · rw [← pow_add_apply, show N - 1 - k + (j : ℕ) = (j - k - 1) + N by omega,
            pow_add_apply, hFNx, map_zero, smul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hdim_eq : Module.finrank ℝ V = N := le_antisymm
    (by have hle := hker_pow_le N; rwa [LinearMap.ker_eq_top.2 hFN, finrank_top] at hle)
    (by simpa [Fintype.card_fin] using hchain_lin.fintype_card_le_finrank)
  have hN_ne2 : N ≠ 2 := fun h2 ↦ absurd hf ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero f).1
    (fun v ↦ le_of_eq (hB1' v (LinearMap.mem_ker.2 (LinearMap.congr_fun (h2 ▸ hFN) v))).symm)
    ▸ by omega)
  have hpow0 : ∀ j k, N ≤ j + k → ∀ u v : V, ω ((F ^ j) u) ((F ^ k) v) = 0 := fun j k h u v ↦ by
    rw [omega_pow_skew, show j + k = (j + k - N) + N by omega, pow_add_apply,
      hFNx, map_zero, omega_zero_right', mul_zero]
  have hpair_lin : ∀ (j k : ℕ) (_ : j < N) (_ : k < N), j ≠ k →
      LinearIndependent ℝ ![(F ^ j) x, (F ^ k) x] := fun j k hj hk _ ↦
    (show ![(F ^ j) x, (F ^ k) x] = (fun i : Fin N ↦ (F ^ (i : ℕ)) x) ∘ ![⟨j, hj⟩, ⟨k, hk⟩] by
      ext i; fin_cases i <;> rfl) ▸ hchain_lin.comp _ fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  have hspan_disj : ∀ j, j + 2 < N →
      Disjoint (Submodule.span ℝ ({(F ^ j) x, (F ^ (j + 1)) x} : Set V)) f.radical := fun j _ ↦ by
    rw [← ker_skewEnd ω f, Submodule.disjoint_def]; intro z hz hz_ker
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz; have hFz := LinearMap.mem_ker.1 hz_ker
    rw [map_add, map_smul, map_smul, apply_pow_apply, apply_pow_apply] at hFz
    have hc := Fintype.linearIndependent_iff.1 (hpair_lin (j + 1) (j + 2) (by omega) (by omega)
      (by omega)) ![a, b] (by simpa [Fin.sum_univ_two] using hFz)
    rw [show a = 0 from hc 0, show b = 0 from hc 1, zero_smul, zero_smul, add_zero]
  have hf_pow : ∀ a b : ℕ, assocForm f ((F ^ a) x) ((F ^ b) x) =
      ω ((F ^ a) x) ((F ^ (b + 1)) x) := fun a b ↦ by rw [← apply_skewEnd ω f, apply_pow_apply]
  have hN_lt5 : N < 5 := by
    by_contra h5; push Not at h5
    refine (claim2 hf (W := Submodule.span ℝ ({(F ^ (N - 3)) x, (F ^ (N - 2)) x} : Set V))
      (by simpa [show N - 3 + 1 = N - 2 by omega] using hspan_disj (N - 3) (by omega))
      (finrank_span_pair (hpair_lin (N - 3) (N - 2) (by omega) (by omega)
      (by omega)))).1 fun z hz ↦ ?_
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
    rw [quad_add_smul, ← assocForm_self, ← assocForm_self f ((F ^ (N - 2)) x), hf_pow, hf_pow,
      hf_pow, hpow0 (N - 3) _ (by omega), hpow0 (N - 3) _ (by omega), hpow0 (N - 2) _ (by omega)]
    norm_num
  have hN4 : N = 4 := by obtain ⟨m, hm⟩ := hdim_eq ▸ even_finrank_of_symplectic ω; omega
  have hF4x : ∀ v : V, (F ^ 4) v = 0 := hN4 ▸ hFNx
  have hpow4 : ∀ j k, 4 ≤ j + k → ∀ u v : V, ω ((F ^ j) u) ((F ^ k) v) = 0 := hN4 ▸ hpow0
  have hω_neg : ω x ((F ^ 3) x) < 0 := by
    by_contra hge; push Not at hge
    have h12 : ω (F x) ((F ^ 2) x) ≤ 0 := by
      have := omega_pow_skew ω f 1 2 x x; rw [pow_one, pow_one] at this; linarith
    refine (claim2 hf (by simpa [pow_one] using hspan_disj 1 (by omega)) (finrank_span_pair
      (by simpa [pow_one] using hpair_lin 1 2 (by omega) (by omega) (by omega)))).1 fun z hz ↦ ?_
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
    rw [quad_add_smul, show f (F x) = ω (F x) ((F ^ 2) x) by
        simpa [pow_one] using (assocForm_self f _).symm.trans (hf_pow 1 1),
      show assocForm f (F x) ((F ^ 2) x) = 0 by
        simpa [pow_one] using (hf_pow 1 2).trans (hpow4 1 3 (by omega) x x),
      show f ((F ^ 2) x) = 0 by rw [← assocForm_self, hf_pow]; exact hpow4 2 3 (by omega) x x]
    nlinarith [sq_nonneg a]
  let c : ℝ := Real.sqrt (-ω x ((F ^ 3) x))⁻¹; let x₀ : V := c • x
  have hcsq : c * c * (-ω x ((F ^ 3) x)) = 1 := sqrt_inv_mul_self (neg_pos.2 hω_neg)
  have hx₀3 : ω x₀ ((F ^ 3) x₀) = -1 := by
    rw [map_smul (F ^ 3) c x, omega_smul_left, omega_smul_right]; linarith
  let t : ℝ := (2⁻¹ : ℝ) * ω x₀ (F x₀); let y : V := x₀ + t • (F ^ 2) x₀
  have hy3 : ω y ((F ^ 3) y) = -1 := by
    rw [show (F ^ 3) y = (F ^ 3) x₀ by
        dsimp [y]; rw [map_add, LinearMap.map_smul (F ^ 3) t, ← pow_add_apply,
          show (3 + 2 : ℕ) = 1 + 4 by rfl, pow_add_apply, hF4x, map_zero, smul_zero, add_zero],
      show y = x₀ + t • (F ^ 2) x₀ from rfl, omega_add_left, omega_smul_left ω t,
      hpow4 2 3 (by omega) x₀ x₀, mul_zero, add_zero, hx₀3]
  have hy1 : ω y (F y) = 0 := by
    have h21 : ω ((F ^ 2) x₀) (F x₀) = -1 := by
      have h := omega_pow_skew ω f 2 1 x₀ x₀; rw [pow_one] at h; linarith
    rw [show F y = F x₀ + t • (F ^ 3) x₀ by dsimp [y]; rw [map_add, LinearMap.map_smul F t,
        apply_pow_apply], show y = x₀ + t • (F ^ 2) x₀ from rfl, omega_add_left,
      omega_add_right, omega_add_right, omega_smul_left ω t, omega_smul_left ω t, omega_smul_right,
      omega_smul_right, hx₀3, h21, hpow4 2 3 (by omega) x₀ x₀]; dsimp only [t]; ring
  have hpair : ∀ j k : ℕ, 4 ≤ j + k → ω ((F ^ j) y) ((F ^ k) y) = 0 := fun j k h ↦ hpow4 j k h y y
  have h12 : ω (F y) ((F ^ 2) y) = 1 := by
    have := omega_pow_skew ω f 1 2 y y; rw [pow_one, pow_one] at this; linarith
  have h30 : ω ((F ^ 3) y) y = 1 := by rw [← ω.neg_eq]; linarith
  have h21' : ω ((F ^ 2) y) (F y) = -1 := by rw [← ω.neg_eq, h12]
  have h02 : ω y ((F ^ 2) y) = 0 := by
    have h11 := omega_pow_skew ω f 1 1 y y; simp only [pow_one, ω.self_eq_zero] at h11; linarith
  let vec : Fin 2 × Fin 2 → V := fun
    | (0, 0) => (F ^ 3) y | (1, 0) => F y | (0, 1) => y | (1, 1) => (F ^ 2) y
  have h31 : ω ((F ^ 3) y) (F y) = 0 := by simpa [pow_one] using hpair 3 1 (by omega)
  have h13 : ω (F y) ((F ^ 3) y) = 0 := by simpa [pow_one] using hpair 1 3 (by omega)
  have h00_rel : ∀ i j : Fin 2, ω (vec (i, 0)) (vec (j, 0)) = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [vec, ω.self_eq_zero, h31, h13]
  have h11_rel : ∀ i j : Fin 2, ω (vec (i, 1)) (vec (j, 1)) = 0 := fun i j ↦ by
    have h20 : ω ((F ^ 2) y) y = 0 := by rw [← ω.neg_eq, h02, neg_zero]
    fin_cases i <;> fin_cases j <;> simp [vec, ω.self_eq_zero, h02, h20]
  have h01_rel : ∀ i j : Fin 2, ω (vec (i, 0)) (vec (j, 1)) = if i = j then 1 else 0 :=
    fun i j ↦ by
      have h10 : ω (F y) y = 0 := by rw [← ω.neg_eq, hy1, neg_zero]
      fin_cases i <;> fin_cases j <;> simp [vec, h30, hpair 3 2 (by omega), h10, h12]
  have h10_rel : ∀ i j : Fin 2, ω (vec (i, 1)) (vec (j, 0)) = if i = j then -1 else 0 :=
    fun i j ↦ by rw [← ω.neg_eq, h01_rel j i]; split_ifs <;> simp_all
  have hvec_lin : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc ⟨i, a⟩
    have hcalc : ∀ b : Fin 2, ∑ p : Fin 2 × Fin 2, c p * ω (vec p) (vec (i, b)) = 0 := fun b ↦ by
      have hp := congrArg (fun z ↦ ω z (vec (i, b))) hc
      change (ω.toBilinForm (∑ p, c p • vec p)) (vec (i, b)) =
        (ω.toBilinForm 0) (vec (i, b)) at hp
      rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at hp
      simpa [map_smul, LinearMap.smul_apply, smul_eq_mul] using hp
    fin_cases a <;> [have hp := hcalc 1; have hp := hcalc 0] <;>
      rw [Fintype.sum_prod_type] at hp <;>
      [simp only [Fin.sum_univ_two, h01_rel, h11_rel, mul_zero, add_zero] at hp;
       simp only [Fin.sum_univ_two, h00_rel, h10_rel, mul_zero, zero_add] at hp] <;>
      fin_cases i <;> simp at hp ⊢ <;> linarith
  let b : Basis (Fin 2 × Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank hvec_lin
    (by rw [Fintype.card_prod, Fintype.card_fin, hdim_eq.trans hN4])
  have hb_eq : ∀ p, b p = vec p := fun p ↦ by simp [b]
  refine ⟨2, 0, 0, b, Fin.elim0, ⟨fun i j ↦ by simp [hb_eq, h00_rel],
    fun i j ↦ by simp [hb_eq, h11_rel], fun i j ↦ by simp [hb_eq, h01_rel]⟩,
    fun j ↦ j.elim0, Or.inl ⟨le_rfl, fun z ↦ ?_⟩⟩
  have hz_sum : z = b.repr z (0, 0) • (F ^ 3) y + b.repr z (1, 0) • F y +
      b.repr z (0, 1) • y + b.repr z (1, 1) • (F ^ 2) y := by
    conv_lhs => rw [← b.sum_repr z]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hb_eq, vec]; module
  have hFz_sum : F z = b.repr z (1, 0) • (F ^ 2) y + b.repr z (0, 1) • F y +
      b.repr z (1, 1) • (F ^ 3) y := by
    conv_lhs => rw [hz_sum]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      apply_pow_apply F 3 y, hF4x, show F (F y) = (F ^ 2) y by rw [sq, mul_apply_eq_comp],
      show F ((F ^ 2) y) = (F ^ 3) y from apply_pow_apply F 2 y, smul_zero, zero_add]
  have hf_val : f z = b.repr z (1, 0) ^ 2 - 2 * b.repr z (0, 1) * b.repr z (1, 1) := by
    rw [← assocForm_self f z, ← apply_skewEnd ω f,
      show ω z (F z) = ω (b.repr z (0, 0) • (F ^ 3) y + b.repr z (1, 0) • F y +
          b.repr z (0, 1) • y + b.repr z (1, 1) • (F ^ 2) y)
        (b.repr z (1, 0) • (F ^ 2) y + b.repr z (0, 1) • F y + b.repr z (1, 1) • (F ^ 3) y) by
        rw [← hz_sum, ← hFz_sum]]
    simp only [omega_add_left, omega_add_right, omega_smul_left, omega_smul_right, ω.self_eq_zero,
      h12, h02, hy1, hy3, h21', hpair 3 2 (by omega), hpair 2 3 (by omega), h31, h13]; ring
  simpa using hf_val

private lemma orthogonal_sigNeg_eq_one_and_dim {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) (f : QuadraticForm ℝ V) {d : ℕ}
    (hd : Module.finrank ℝ V = d) (hf : _root_.sigNeg f = 1) {x₁ y₁ : V} (hx₁y₁ : ω x₁ y₁ = 1)
    (hW_inv : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V),
      skewEnd ω f z ∈ Submodule.span ℝ ({x₁, y₁} : Set V))
    (hW_nonneg : ∀ z ∈ Submodule.span ℝ ({x₁, y₁} : Set V), 0 ≤ f z) :
    2 ≤ d ∧ Module.finrank ℝ (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V))) = d - 2 ∧
      _root_.sigNeg (f.restrict (ω.orthogonal (Submodule.span ℝ ({x₁, y₁} : Set V)))) = 1 := by
  let W := Submodule.span ℝ ({x₁, y₁} : Set V)
  have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
  have hWdim : Module.finrank ℝ W = 2 := by
    rw [Module.finrank_eq_card_basis (darbouxBasisSpanPair ω hx₁y₁),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdim_sum := ω.finrank_add_finrank_orthogonal W
  have hsigW : _root_.sigNeg (f.restrict W) = 0 :=
    (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun z ↦ hW_nonneg z z.2
  have hsig_split := sigNeg_eq_sigNeg_restrict_add_orthogonal ω f hW hW_inv
  dsimp only [W] at hWdim hdim_sum hsigW hsig_split; exact ⟨by omega, by omega, by omega⟩

private lemma hormander_hyperbolic_nilpotent_aux : ∀ (d : ℕ) {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V},
    Module.finrank ℝ V = d → _root_.sigNeg f = 1 →
    (∀ μ : ℂ, μ ≠ 0 → ¬ Module.End.HasEigenvalue (complexSkewEnd ω f) μ) →
    HasHypNormalForm ω f := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ω f hd hf hnil
    by_cases hB2 : ∃ u ∈ LinearMap.ker (skewEnd ω f),
        ∃ v ∈ LinearMap.ker (skewEnd ω f), ω u v ≠ 0
    · obtain ⟨u, hu, v, hv, huv⟩ := hB2; let x₁ : V := u; let y₁ : V := (ω u v)⁻¹ • v
      have hx₁y₁ : ω x₁ y₁ = 1 := by rw [omega_smul_right, inv_mul_cancel₀ huv]
      have hx₁F : skewEnd ω f x₁ = 0 := LinearMap.mem_ker.1 hu
      have hy₁F : skewEnd ω f y₁ = 0 := by
        dsimp [y₁]; rw [map_smul, LinearMap.mem_ker.1 hv, smul_zero]
      let W := Submodule.span ℝ ({x₁, y₁} : Set V)
      have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
      have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W :=
        span_pair_inv_of_gens (skewEnd ω f) (hx₁F ▸ W.zero_mem) (hy₁F ▸ W.zero_mem)
      have hfW0 : ∀ z ∈ W, f z = 0 := fun z hz ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
        rw [← assocForm_self f, ← apply_skewEnd ω f, map_add, LinearMap.map_smul _ a x₁,
          LinearMap.map_smul _ b y₁, hx₁F, hy₁F, smul_zero, smul_zero, add_zero]
        exact omega_zero_right' ω _
      obtain ⟨_, hOdim, hOsig⟩ := orthogonal_sigNeg_eq_one_and_dim ω f hd hf hx₁y₁ hW_inv
        (fun z hz ↦ le_of_eq (hfW0 z hz).symm)
      have hndO := ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
      obtain ⟨n', k', l', bO, μO, hbO, hμO, htail⟩ := ih (d - 2) (by omega)
        (ω.restrict (ω.orthogonal W) hndO) hOdim hOsig (hnil_orthogonal ω f hnil hndO
          (mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hW_inv))
      have hm_le : k' + l' ≤ n' := by rcases htail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      refine hasHypNormalForm_of_insert ω f hx₁y₁ hW_inv (m := k' + l') (k := k') (l := l')
        hm_le le_rfl (by omega) hbO hμO htail fun _ _ v₀ ↦ ?_
      dsimp only; obtain ⟨_, hlt, _⟩ := split_darboux_insert ω f hx₁y₁ hW_inv hm_le bO v₀
      rw [hfW0 _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))), zero_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · rw [← hlt j (by omega) 0, ← hlt j (by omega) 1]
      · rw [← hlt (k' + j) (by omega) 0]
    · by_cases hB1 : ∃ y ∈ LinearMap.ker (skewEnd ω f ^ 2), f y ≠ 0
      · obtain ⟨y, hy2, hfy0⟩ := hB1; let s : ℝ := if 0 < f y then 1 else -1
        have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
        have hfy_abs : 0 < s * f y := by
          dsimp [s]; split_ifs with h
          · simpa using h
          · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (le_of_not_gt h) hfy0)
        let c : ℝ := Real.sqrt (s * f y)⁻¹
        have hcsq : c * c * (s * f y) = 1 := sqrt_inv_mul_self hfy_abs
        let x₁ : V := c • y; let y₁ : V := (s * c) • skewEnd ω f y
        have hx₁y₁ : ω x₁ y₁ = 1 := by
          rw [omega_smul_left, omega_smul_right, apply_skewEnd, assocForm_self]
          linear_combination hcsq
        have hx₁F : skewEnd ω f x₁ = s • y₁ := by
          dsimp [x₁, y₁]; rw [map_smul, smul_smul, ← mul_assoc, hs_sq, one_mul]
        have hy₁F : skewEnd ω f y₁ = 0 := by
          dsimp [y₁]; rw [map_smul, ← mul_apply_eq_comp, ← sq, LinearMap.mem_ker.1 hy2, smul_zero]
        let W := Submodule.span ℝ ({x₁, y₁} : Set V)
        have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
        have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := span_pair_inv_of_gens (skewEnd ω f)
          (hx₁F ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (hy₁F ▸ W.zero_mem)
        have hfw_eval : ∀ a b : ℝ, f (a • x₁ + b • y₁) = s * a ^ 2 := fun a b ↦ by
          have hfx1 : f x₁ = s := by
            dsimp [x₁]; rw [QuadraticMap.map_smul, smul_eq_mul]
            linear_combination s * hcsq - (c * c * f y) * hs_sq
          rw [quad_add_smul, hfx1,
            show f y₁ = 0 by rw [← assocForm_self f, ← apply_skewEnd ω f, hy₁F, omega_zero_right'],
            show assocForm f x₁ y₁ = 0 by rw [← apply_skewEnd ω f, hy₁F, omega_zero_right']]; ring
        by_cases hpos : 0 < f y
        · have hs1 : s = 1 := ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)
          simp only [hs1, one_mul] at hfw_eval
          obtain ⟨_, hOdim, hOsig⟩ := orthogonal_sigNeg_eq_one_and_dim ω f hd hf hx₁y₁ hW_inv
            fun z hz ↦ by
              obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz; rw [hfw_eval]; positivity
          have hndO := ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
          obtain ⟨n', k', l', bO, μO, hbO, hμO, htail⟩ := ih (d - 2) (by omega)
            (ω.restrict (ω.orthogonal W) hndO) hOdim hOsig (hnil_orthogonal ω f hnil hndO
              (mapsTo_orthogonal_of_skewAdjoint ω (skewEnd_mem_skewAdjoint ω f) hW_inv))
          have hm_le : k' ≤ n' := by rcases htail with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          refine hasHypNormalForm_of_insert ω f hx₁y₁ hW_inv (m := k') (k := k') (l := l' + 1)
            hm_le (by omega) le_rfl hbO hμO htail fun _ _ v₀ ↦ ?_
          dsimp only; obtain ⟨_, hlt, hgt⟩ := split_darboux_insert ω f hx₁y₁ hW_inv hm_le bO v₀
          rw [Fin.sum_univ_succ, hfw_eval]; simp only [Fin.val_zero, add_zero]
          rw [add_left_comm, ← add_assoc]
          refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · rw [← hlt j (by omega) 0, ← hlt j (by omega) 1]
          · rw [show (⟨k' + ↑j.succ, by omega⟩ : Fin (n' + 1)) = ⟨k' + j + 1, by omega⟩ from
              Fin.ext (by simp [Nat.add_assoc]), ← hgt (k' + j) (by omega) (by omega) 0]
        · have hs1 : s = -1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)
          simp only [hs1, neg_one_mul] at hfw_eval
          have hsigO := sigNeg_orthogonal_eq_zero_of_neg ω hf hW hW_inv (u := x₁)
            (Submodule.subset_span (by simp))
            (by rw [show x₁ = (1 : ℝ) • x₁ + (0 : ℝ) • y₁ by module, hfw_eval]; norm_num)
          exact hypNormalForm_of_posSemidef_last ω hx₁y₁ hW_inv hsigO (fun s₀ _ ↦ -(s₀ ^ 2))
            hfw_eval (Or.inl fun _ _ ↦ rfl)
      · exact hormander_hyperbolic_case3 ω hf hnil hB2 hB1

private lemma hormander_hyperbolic_aux : ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ω : SymplecticForm V) {f : QuadraticForm ℝ V},
    Module.finrank ℝ V = d → _root_.sigNeg f = 1 → HasHypNormalForm ω f := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ω f hd hf
    by_cases hnonzero : ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue (complexSkewEnd ω f) μ
    · obtain ⟨lam, hlam0, hlam⟩ := hnonzero
      by_cases hre : lam.re ≠ 0
      · exact hormander_hyperbolic_of_re_ne_zero ω hf hre hlam
      · push Not at hre; have him0 : lam.im ≠ 0 := fun him ↦ hlam0 (Complex.ext hre him)
        obtain ⟨v, hvmem, hv0⟩ := hlam.exists_hasEigenvector
        obtain ⟨μ₁, w, hμ₁, hw0, hwmem⟩ : ∃ (μ₁ : ℝ) (w : ℂ ⊗[ℝ] V), 0 < μ₁ ∧ w ≠ 0 ∧
            w ∈ Module.End.eigenspace (complexSkewEnd ω f) (Complex.I * (μ₁ : ℂ)) := by
          rcases lt_or_gt_of_ne him0 with him | him
          · refine ⟨-lam.im, TauCeti.tmulConj V v, neg_pos.2 him, fun h0 ↦ hv0 (by
              have := congrArg (TauCeti.tmulConj V) h0
              rwa [TauCeti.tmulConj_tmulConj, map_zero] at this), ?_⟩
            rw [complexSkewEnd_eq_baseChange] at hvmem ⊢
            exact (Complex.ext (by simp [hre]) (by simp) :
              star lam = Complex.I * ((-lam.im : ℝ) : ℂ)) ▸
              tmulConj_mem_eigenspace (skewEnd ω f) hvmem
          · exact ⟨lam.im, v, him, hv0,
              (Complex.ext (by simp [hre]) (by simp) : lam = Complex.I * (lam.im : ℂ)) ▸ hvmem⟩
        obtain ⟨hxF, hyF, _, _⟩ := eigenspace_purelyImaginary_real_imag_parts hwmem
        let x := TauCeti.realPart V w; let y := TauCeti.imaginaryPart V w
        have hlin := real_imag_linearIndependent_of_eigenvector hμ₁.ne' hw0 hwmem
        have hW₀_disj : Disjoint (Submodule.span ℝ ({x, y} : Set V)) f.radical := by
          rw [← ker_skewEnd ω f, Submodule.disjoint_def]; intro z hz hz_ker
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
          have hFz := LinearMap.mem_ker.1 hz_ker
          rw [map_add, map_smul, map_smul, hxF, hyF] at hFz
          have hc := Fintype.linearIndependent_iff.1 hlin ![b * μ₁, -(a * μ₁)]
            (by simpa [Fin.sum_univ_two, smul_smul, neg_smul, add_comm] using hFz)
          rw [show a = 0 by simpa [hμ₁.ne'] using hc 1, show b = 0 by simpa [hμ₁.ne'] using hc 0,
            zero_smul, zero_smul, add_zero]
        have hfw₀ : ∀ a b : ℝ, f (a • x + b • y) = -(a ^ 2 + b ^ 2) * μ₁ * ω x y := fun a b ↦ by
          rw [quad_add_smul,
            show f x = -μ₁ * ω x y by rw [← assocForm_self f, ← apply_skewEnd ω f, hxF,
              omega_smul_right],
            show f y = -μ₁ * ω x y by
              rw [← assocForm_self f, ← apply_skewEnd ω f, hyF, omega_smul_right, ← ω.neg_eq x y]
              ring,
            show assocForm f x y = 0 by
              rw [← apply_skewEnd ω f, hyF, omega_smul_right, ω.self_eq_zero, mul_zero]]; ring
        obtain ⟨w₀, hw₀W, hw₀_pos⟩ := (claim2 hf hW₀_disj (finrank_span_pair hlin)).2
        obtain ⟨a₀, b₀, rfl⟩ := Submodule.mem_span_pair.1 hw₀W; rw [hfw₀] at hw₀_pos
        have hωlt : ω x y < 0 := by
          nlinarith [mul_nonneg (add_nonneg (sq_nonneg a₀) (sq_nonneg b₀)) hμ₁.le]
        let c : ℝ := Real.sqrt (-ω x y)⁻¹; let x₁ : V := c • y; let y₁ : V := c • x
        have hcsq : c * c * (-ω x y) = 1 := sqrt_inv_mul_self (neg_pos.2 hωlt)
        have hx₁y₁ : ω x₁ y₁ = 1 := by
          rw [omega_smul_left, omega_smul_right, ← ω.neg_eq x y]; linarith
        have hx₁F : skewEnd ω f x₁ = μ₁ • y₁ := by
          dsimp [x₁, y₁]; rw [map_smul, hyF, smul_smul, smul_smul, mul_comm]
        have hy₁F : skewEnd ω f y₁ = -μ₁ • x₁ := by
          dsimp [x₁, y₁]; rw [map_smul, hxF, smul_smul, smul_smul, mul_comm]
        let W := Submodule.span ℝ ({x₁, y₁} : Set V)
        have hW : ω.IsSymplectic W := isSymplectic_span_pair ω (by simp [hx₁y₁])
        have hW_inv : ∀ z ∈ W, skewEnd ω f z ∈ W := span_pair_inv_of_gens (skewEnd ω f)
          (hx₁F ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (hy₁F ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hfw_eval : ∀ s t : ℝ, f (s • x₁ + t • y₁) = μ₁ * (s ^ 2 + t ^ 2) := fun s t ↦ by
          rw [show s • x₁ + t • y₁ = (c * t) • x + (c * s) • y by dsimp [x₁, y₁]; module, hfw₀]
          linear_combination (μ₁ * (s ^ 2 + t ^ 2)) * hcsq
        obtain ⟨_, hOdim, hOsig⟩ := orthogonal_sigNeg_eq_one_and_dim ω f hd hf hx₁y₁ hW_inv
          fun z hz ↦ by
            obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz; rw [hfw_eval]; positivity
        have hndO := ω.nondegenerate_restrict_orthogonal_of_isCompl hW.isCompl
        obtain ⟨n', k', l', bO, μO, hbO, hμO, htail⟩ := ih (d - 2) (by omega)
          (ω.restrict (ω.orthogonal W) hndO) hOdim hOsig
        let μ : Fin (k' + 1) → ℝ := Fin.cons μ₁ μO
        refine hasHypNormalForm_of_insert ω f hx₁y₁ hW_inv (m := 0) (k := k' + 1) (l := l')
          (μ := μ) (Nat.zero_le n') (Nat.zero_le _) (by omega) hbO
          (Fin.forall_fin_succ.2 ⟨hμ₁, hμO⟩) htail fun _ _ v₀ ↦ ?_
        dsimp only; obtain ⟨_, _, hgt⟩ :=
          split_darboux_insert ω f hx₁y₁ hW_inv (Nat.zero_le n') bO v₀
        rw [Fin.sum_univ_succ, hfw_eval]
        simp only [μ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero]
        refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
          (Finset.sum_congr rfl fun j _ ↦ ?_)
        · rw [show (⟨↑j.succ, by omega⟩ : Fin (n' + 1)) = ⟨j + 1, by omega⟩ from
            Fin.ext (Fin.val_succ j), ← hgt j (Nat.zero_le _) (by omega) 0,
            ← hgt j (Nat.zero_le _) (by omega) 1]
        · rw [show (⟨k' + 1 + j, by omega⟩ : Fin (n' + 1)) = ⟨k' + j + 1, by omega⟩ from
            Fin.ext (Nat.add_right_comm k' 1 j), ← hgt (k' + j) (Nat.zero_le _) (by omega) 0]
    · push Not at hnonzero; exact hormander_hyperbolic_nilpotent_aux d ω hd hf hnonzero

/-- Theorem `horm2` (Hyperbolic Hörmander theorem): if `sigNeg f = 1` on a finite-dimensional
symplectic space `(V, ω)`, there exist `k, l : ℕ`, a Darboux basis
`b : Basis (Fin n × Fin 2) ℝ V`, and positive `μ : Fin k → ℝ` bringing `f` into one of the three
canonical normal forms. -/
theorem hormander_hyperbolic {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {f : QuadraticForm ℝ V} (hf : _root_.sigNeg f = 1) :
    ∃ (n k l : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (μ : Fin k → ℝ),
      ω.IsDarbouxBasis b ∧ (∀ j, 0 < μ j) ∧
      ((∃ (_ : k + l + 2 ≤ n), ∀ v, f v =
        (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
          b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
        (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) +
        (b.repr v (⟨n - 1, by omega⟩, 0) ^ 2 -
          2 * b.repr v (⟨n - 2, by omega⟩, 1) * b.repr v (⟨n - 1, by omega⟩, 1))) ∨
      (∃ (_ : k + l + 1 ≤ n), ∀ v, f v =
        (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
          b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
        (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) -
        b.repr v (⟨n - 1, by omega⟩, 0) ^ 2) ∨
      (∃ (_ : k + l + 1 ≤ n) (lam : ℝ), 0 < lam ∧ ∀ v, f v =
        (∑ j : Fin k, μ j * (b.repr v (⟨j, by omega⟩, 0) ^ 2 +
          b.repr v (⟨j, by omega⟩, 1) ^ 2)) +
        (∑ j : Fin l, b.repr v (⟨k + j, by omega⟩, 0) ^ 2) +
        2 * lam * b.repr v (⟨n - 1, by omega⟩, 0) * b.repr v (⟨n - 1, by omega⟩, 1))) :=
  hormander_hyperbolic_aux (Module.finrank ℝ V) ω rfl hf

private lemma matrix_block_eq_of_eval {n : ℕ}
    {M S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm)
    {b₀ : Basis (Fin n × Fin 2) ℝ (Fin n ⊕ Fin n → ℝ)}
    (hS_eq : ∀ q p : Fin n → ℝ,
      S *ᵥ Sum.elim q p = (∑ j, q j • b₀ (j, 0)) + ∑ j, p j • b₀ (j, 1))
    {A B C : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm)
    (heval : ∀ q p : Fin n → ℝ, (∀ (j : Fin n) (a : Fin 2),
        b₀.repr (S *ᵥ Sum.elim q p) (j, a) = if a = 0 then q j else p j) →
      q ⬝ᵥ (A *ᵥ q) + 2 * (q ⬝ᵥ (C *ᵥ p)) + p ⬝ᵥ (B *ᵥ p) =
        M.toBilin'.toQuadraticMap (S *ᵥ Sum.elim q p)) :
    Sᵀ * M * S = Matrix.fromBlocks A C C B := by
  refine eq_of_symm_toQuadraticMap_eq (by
      change (Sᵀ * M * S)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
        Matrix.mul_assoc])
    (by
      change (Matrix.fromBlocks A C C B)ᵀ = _
      rw [Matrix.fromBlocks_transpose, hA.eq, hB.eq, hC.eq]) fun x ↦ ?_
  let q : Fin n → ℝ := fun i ↦ x (Sum.inl i); let p : Fin n → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim q p := by ext (i | i) <;> rfl
  have hlhs : x ⬝ᵥ ((Sᵀ * M * S) *ᵥ x) = M.toBilin'.toQuadraticMap (S *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  have hrepr : ∀ (j : Fin n) (a : Fin 2),
      b₀.repr (S *ᵥ Sum.elim q p) (j, a) = if a = 0 then q j else p j := fun j a ↦ by
    have hSx : S *ᵥ Sum.elim q p =
        ∑ p' : Fin n × Fin 2, (if p'.2 = 0 then q p'.1 else p p'.1) • b₀ p' := by
      rw [hS_eq, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, Finset.sum_add_distrib]
    rw [← Basis.equivFun_apply, hSx, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply, Basis.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single (j, a) (fun ⟨_, _⟩ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hrhs : x ⬝ᵥ (Matrix.fromBlocks A C C B *ᵥ x) =
      q ⬝ᵥ (A *ᵥ q) + 2 * (q ⬝ᵥ (C *ᵥ p)) + p ⬝ᵥ (B *ᵥ p) := by
    have hCp : p ⬝ᵥ (C *ᵥ q) = q ⬝ᵥ (C *ᵥ p) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.eq, dotProduct_comm]
    rw [hx_eq, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change (q ⬝ᵥ (A *ᵥ q) + q ⬝ᵥ (C *ᵥ p)) + (p ⬝ᵥ (C *ᵥ q) + p ⬝ᵥ (B *ᵥ p)) = _; linarith
  rw [hlhs, hrhs, hx_eq, heval q p hrepr]

private lemma sum_fin_lt_eq {n m : ℕ} (hm : m ≤ n) (g : Fin m → ℝ) :
    (∑ i : Fin n, if h : (i : ℕ) < m then g ⟨i, h⟩ else 0) = ∑ j : Fin m, g j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin m, if h : (Fin.castAdd r j : ℕ) < m then g ⟨_, h⟩ else 0) =
      ∑ j : Fin m, g j := Finset.sum_congr rfl fun j _ ↦ by
    rw [dite_eq_left_of_eq_true (eq_true (by simp))]; exact congrArg g (Fin.ext rfl)
  have h2 : (∑ i : Fin r, if h : (Fin.natAdd m i : ℕ) < m then g ⟨_, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ dite_eq_right_of_eq_false (eq_false (by simp))
  rw [h1, h2, add_zero]

private lemma diag_quad_if_lt {n k : ℕ} (hk : k ≤ n) (μ : Fin k → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.diagonal (fun i : Fin n ↦ if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) *ᵥ v) =
      ∑ j : Fin k, μ j * v ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [show (∑ i : Fin n, v i * ((if h : (i : ℕ) < k then μ ⟨i, h⟩ else 0) * v i)) =
      ∑ i : Fin n, if h : (i : ℕ) < k then μ ⟨i, h⟩ * v ⟨i, by omega⟩ ^ 2 else 0 from
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring]
  exact sum_fin_lt_eq hk fun j ↦ μ j * v ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2

private lemma diag_quad_if_add_last {n k l : ℕ} (hkl : k + l + 1 ≤ n) (c : ℝ)
    (μ : Fin k → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.diagonal (fun i : Fin n ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
        else if (i : ℕ) < k + l then 1 else if (i : ℕ) = n - 1 then c else 0) *ᵥ v) =
      (∑ j : Fin k, μ j * v ⟨j, by omega⟩ ^ 2) + (∑ j : Fin l, v ⟨k + j, by omega⟩ ^ 2) +
        c * v ⟨n - 1, by omega⟩ ^ 2 := by
  have hpt : ∀ i : Fin n, v i * ((if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
        else if (i : ℕ) < k + l then 1 else if (i : ℕ) = n - 1 then c else 0) * v i) =
      (if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ * v ⟨i, by omega⟩ ^ 2 else 0) +
      (if h2 : (i : ℕ) < k + l then (if k ≤ (i : ℕ) then v ⟨i, by omega⟩ ^ 2 else 0) else 0) +
      (if (i : ℕ) = n - 1 then c * v i ^ 2 else 0) := fun i ↦ by
    split_ifs <;> first | omega | ring
  simp only [dotProduct, Matrix.mulVec_diagonal, hpt, Finset.sum_add_distrib]
  have hs2 := sum_fin_lt_eq (by omega : k + l ≤ n)
    (fun j : Fin (k + l) ↦ if k ≤ (j : ℕ) then v ⟨j, by omega⟩ ^ 2 else 0)
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun j _ ↦
      ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega)), zero_add] at hs2
  have hl : ∑ j : Fin l, (if k ≤ (Fin.natAdd k j : ℕ) then
      v ⟨Fin.natAdd k j, by omega⟩ ^ 2 else 0) = ∑ j : Fin l, v ⟨k + j, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ by simp at h)]; rfl
  have hlast : (∑ i : Fin n, if (i : ℕ) = n - 1 then c * v i ^ 2 else 0) =
      c * v ⟨n - 1, by omega⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun _ _ hi ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd (Fin.ext h) hi) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [sum_fin_lt_eq (by omega : k ≤ n) (fun j : Fin k ↦ μ j * v ⟨j, by omega⟩ ^ 2),
    hs2, hl, hlast]

private lemma bMat_quad_eval {n k : ℕ} (hk : k ≤ n) (h2 : 2 ≤ n) (μ : Fin k → ℝ) (p : Fin n → ℝ) :
    p ⬝ᵥ ((Matrix.of fun i j : Fin n ↦
      if i = j then (if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0)
      else if ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
        ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then -1 else 0) *ᵥ p) =
    (∑ j : Fin k, μ j * p ⟨j, Nat.lt_of_lt_of_le j.2 hk⟩ ^ 2) -
      2 * p ⟨n - 2, by omega⟩ * p ⟨n - 1, by omega⟩ := by
  let diag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0
  let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩
  let off : Fin n → Fin n → ℝ := fun i j ↦
    (if i = a ∧ j = b then -1 else 0) + (if i = b ∧ j = a then -1 else 0)
  have hM_eq : (Matrix.of fun i j : Fin n ↦ if i = j then diag i else if ((i : ℕ) = n - 2 ∧
      (j : ℕ) = n - 1) ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then -1 else 0) =
      Matrix.diagonal diag + Matrix.of off := by
    have ha : ∀ i : Fin n, i = a ↔ (i : ℕ) = n - 2 := fun i ↦ by simp [Fin.ext_iff, a]
    have hb : ∀ i : Fin n, i = b ↔ (i : ℕ) = n - 1 := fun i ↦ by simp [Fin.ext_iff, b]
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply, off, ha, hb]
    by_cases h1 : (i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1
    · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [hij, ↓reduceIte, eq_true h1, eq_false (by omega :
        ¬ ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2)), or_false, zero_add, add_zero]
    · by_cases h3 : (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        simp only [hij, ↓reduceIte, eq_false h1, eq_true h3, false_or, zero_add]
      · simp only [eq_false h1, eq_false h3, or_self, ↓reduceIte, add_zero]
  have hpair : ∀ u v : Fin n, (∑ i : Fin n, p i * ∑ j : Fin n,
      (if i = u ∧ j = v then (-1 : ℝ) else 0) * p j) = -(p u * p v) := fun u v ↦ by
    rw [Finset.sum_eq_single u (fun _ _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single v (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hM_eq, Matrix.add_mulVec, dotProduct_add, diag_quad_if_lt hk μ p]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, off, add_mul, Finset.sum_add_distrib,
    mul_add]; rw [hpair a b, hpair b a]; dsimp [a, b]; ring

/-- Block matrix form of Theorem `horm2` (L469–495): for any symmetric `2n × 2n` real matrix `M`
with `sigNeg M.toBilin'.toQuadraticMap = 1`, there exist `k, l : ℕ`,
`S ∈ Matrix.symplecticGroup (Fin n) ℝ`, and `μ : Fin k → ℝ` (`μ > 0`) such that
`Sᵀ * M * S = Matrix.fromBlocks A_n C_n C_n B_n` in one of the three canonical hyperbolic forms.
-/
theorem hormander_hyperbolic_matrix (n : ℕ)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm)
    (hsig : _root_.sigNeg M.toBilin'.toQuadraticMap = 1) :
    ∃ (k l : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (μ : Fin k → ℝ),
      S ∈ Matrix.symplecticGroup (Fin n) ℝ ∧ (∀ j, 0 < μ j) ∧
      ((∃ (_ : k + l + 2 ≤ n),
        let aDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
          else if (i : ℕ) < k + l then 1 else if (i : ℕ) = n - 1 then 1 else 0
        let bMat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
          if i = j then (if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0)
          else if ((i : ℕ) = n - 2 ∧ (j : ℕ) = n - 1) ∨
              ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) then -1 else 0
        Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal aDiag) 0 0 bMat) ∨
      (∃ (_ : k + l + 1 ≤ n),
        let aDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
          else if (i : ℕ) < k + l then 1 else if (i : ℕ) = n - 1 then -1 else 0
        let bDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0
        Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal aDiag) 0 0 (Matrix.diagonal bDiag)) ∨
      (∃ (_ : k + l + 1 ≤ n) (lam : ℝ), 0 < lam ∧
        let aDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩
          else if (i : ℕ) < k + l then 1 else 0
        let bDiag : Fin n → ℝ := fun i ↦ if h1 : (i : ℕ) < k then μ ⟨i, h1⟩ else 0
        let cDiag : Fin n → ℝ := fun i ↦ if (i : ℕ) = n - 1 then lam else 0
        Sᵀ * M * S = Matrix.fromBlocks (Matrix.diagonal aDiag) (Matrix.diagonal cDiag)
          (Matrix.diagonal cDiag) (Matrix.diagonal bDiag))) := by
  obtain ⟨m, k, l, b₀, μ, hb₀, hμ, htail⟩ := hormander_hyperbolic (matrixSymplecticForm n) hsig
  have hm : m = n := by
    have hcard := Module.finrank_eq_card_basis b₀
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at hcard
    omega
  subst m; obtain ⟨S, hS, hS_eq⟩ := exists_symplecticGroup_of_isDarbouxBasis n hb₀
  refine ⟨k, l, S, μ, hS, hμ, ?_⟩
  rcases htail with ⟨hkl2, hf_eq⟩ | ⟨hkl1, hf_eq⟩ | ⟨hkl1, lam, hlam, hf_eq⟩
  · refine Or.inl ⟨hkl2, matrix_block_eq_of_eval hM hS_eq (Matrix.isSymm_diagonal _) ?_
      Matrix.isSymm_zero fun q p hrepr ↦ ?_⟩
    · ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i = j <;> simp_all; split_ifs <;> tauto
    · rw [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero,
        diag_quad_if_add_last (by omega) 1 μ q, bMat_quad_eval (by omega) (by omega) μ p,
        hf_eq (S *ᵥ Sum.elim q p)]
      simp only [hrepr, ↓reduceIte, one_ne_zero, mul_add, Finset.sum_add_distrib]; ring
  · refine Or.inr (Or.inl ⟨hkl1, matrix_block_eq_of_eval hM hS_eq (Matrix.isSymm_diagonal _)
      (Matrix.isSymm_diagonal _) Matrix.isSymm_zero fun q p hrepr ↦ ?_⟩)
    rw [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero,
      diag_quad_if_add_last hkl1 (-1) μ q, diag_quad_if_lt (by omega) μ p,
      hf_eq (S *ᵥ Sum.elim q p)]
    simp only [hrepr, ↓reduceIte, one_ne_zero, mul_add, Finset.sum_add_distrib]; ring
  · refine Or.inr (Or.inr ⟨hkl1, lam, hlam, matrix_block_eq_of_eval hM hS_eq
      (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)
      fun q p hrepr ↦ ?_⟩)
    have hq_sq := diag_quad_if_add_last hkl1 0 μ q
    simp only [zero_mul, add_zero, ite_self] at hq_sq
    have hqp : q ⬝ᵥ (Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) = n - 1 then lam else 0) *ᵥ p) =
        lam * q ⟨n - 1, by omega⟩ * p ⟨n - 1, by omega⟩ := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun _ _ hi ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hi), zero_mul, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp; ring
    rw [hq_sq, hqp, diag_quad_if_lt (by omega) μ p, hf_eq (S *ᵥ Sum.elim q p)]
    simp only [hrepr, ↓reduceIte, one_ne_zero, mul_add, Finset.sum_add_distrib]; ring

end HyperbolicHormander
end Papers.arxiv_2308_00601
