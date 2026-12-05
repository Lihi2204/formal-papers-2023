module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09338.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lie Point Symmetries, Table 7 Lie Algebra, and Lorentz vs. Galilean Boosts

Formalization of Section 6 (`\label{DISCUSSION}`, Eqs. `(25.1)`–`(25.3)` and Table 7) of Khan,
Moodley, and Petruccione (`arXiv:2305.09338v1`) under standard Lean axioms. Second-order jet
prolongation (Appendix D) and multi-dimensional non-vacuity witnesses live in
`Papers.arxiv_2305_09338.LieProlongation`.

## Main declarations

* `Papers.arxiv_2305_09338.gamma1`, `Papers.arxiv_2305_09338.gamma2`,
  `Papers.arxiv_2305_09338.gamma3`: the $(1+1)$-dimensional Lie symmetry vector fields
  $\Gamma_1 = \partial_x$, $\Gamma_2 = \partial_t$, and $\Gamma_3 = t\partial_x + x\partial_t$,
  all 9 bracket entries of Table 7 under `VectorField.lieBracket ℝ`, their closure into the
  3-dimensional Lie subalgebra `poincare11Submodule` isomorphic to `iso11LieAlgebra`
  ($\mathfrak{iso}(1,1)$), and their counterparts `gamma1M`, `gamma2M`, `gamma3M` on
  `MinkowskiSpace 1`.
* `Papers.arxiv_2305_09338.spacetimeTranslate`, `Papers.arxiv_2305_09338.lorentzBoost`,
  `Papers.arxiv_2305_09338.galileanBoost`: finite translation and Lorentz boost symmetry
  invariance of `phi4Residual1DR` and `IsPhi4Sol 1`, together with the explicit erratum
  refuting Galilean boost invariance (`galileanBoost_not_phi4_symmetry`) using the global
  smooth `sech` soliton `sechSoliton1D`.
* `Papers.arxiv_2305_09338.sechProfile`, `Papers.arxiv_2305_09338.sechSoliton1D`: global
  smooth `sech` profile solving `u'' = u - u^3` and the $(1+1)$D `sech` soliton.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{25.1}`–`\label{25.3}`, and
`\label{DISCUSSION}`.

## Formalization Notes

* Section `\label{DISCUSSION}` states that the $\Phi^4$ equation is Galilean invariant and
  that quantum field theory requires invariance under Galilean boosts. In fact,
  $\Gamma_3 = t\partial_x + x\partial_t$ generates Lorentz boosts (hyperbolic rotations preserving
  $t^2 - x^2$), whereas Galilean boosts $(x, t) \mapsto (x - vt, t)$ fail to preserve the
  Minkowski interval and fail to preserve the $\Phi^4$ PDE for every $v \neq 0$
  (`galileanBoost_not_phi4_symmetry`).
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Section 6: Lie Symmetry Vector Fields and Table 7 Lie Algebra -/

/-- Eq. `(25.1)`: spatial translation generator `Γ₁ = ∂_x` on `ℝ × ℝ` with coords `(x, t)`. -/
def gamma1 (_ : ℝ × ℝ) : ℝ × ℝ :=
  (1, 0)

theorem gamma1_def : gamma1 = fun _ ↦ (1, 0) := by
  rfl

@[simp]
theorem gamma1_apply (p : ℝ × ℝ) : gamma1 p = (1, 0) := by
  rfl

/-- Eq. `(25.2)`: time translation generator `Γ₂ = ∂_t` on `ℝ × ℝ` with coords `(x, t)`. -/
def gamma2 (_ : ℝ × ℝ) : ℝ × ℝ :=
  (0, 1)

theorem gamma2_def : gamma2 = fun _ ↦ (0, 1) := by
  rfl

@[simp]
theorem gamma2_apply (p : ℝ × ℝ) : gamma2 p = (0, 1) := by
  rfl

/-- Eq. `(25.3)`: Lorentz boost generator `Γ₃ = t ∂_x + x ∂_t` on `ℝ × ℝ` with coords `(x, t)`. -/
def gamma3 (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1)

theorem gamma3_def : gamma3 = fun p : ℝ × ℝ ↦ (p.2, p.1) := by
  rfl

@[simp]
theorem gamma3_apply (p : ℝ × ℝ) : gamma3 p = (p.2, p.1) := by
  rfl

private noncomputable def gamma3CLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem gamma3_eq_clm : gamma3 = gamma3CLM := by
  ext p <;> rfl

private theorem differentiableAt_gamma1 (p : ℝ × ℝ) : DifferentiableAt ℝ gamma1 p := by
  rw [gamma1_def]
  exact differentiableAt_const _

private theorem differentiableAt_gamma2 (p : ℝ × ℝ) : DifferentiableAt ℝ gamma2 p := by
  rw [gamma2_def]
  exact differentiableAt_const _

private theorem differentiableAt_gamma3 (p : ℝ × ℝ) : DifferentiableAt ℝ gamma3 p := by
  rw [gamma3_eq_clm]
  exact gamma3CLM.differentiableAt

private theorem fderiv_gamma1 (p : ℝ × ℝ) : fderiv ℝ gamma1 p = 0 := by
  rw [gamma1_def]
  exact fderiv_const_apply (1, 0)

private theorem fderiv_gamma2 (p : ℝ × ℝ) : fderiv ℝ gamma2 p = 0 := by
  rw [gamma2_def]
  exact fderiv_const_apply (0, 1)

private theorem fderiv_gamma3 (p : ℝ × ℝ) : fderiv ℝ gamma3 p = gamma3CLM := by
  rw [gamma3_eq_clm]
  exact gamma3CLM.fderiv

theorem lieBracket_gamma1_gamma1 : VectorField.lieBracket ℝ gamma1 gamma1 = 0 :=
  VectorField.lieBracket_self

theorem lieBracket_gamma2_gamma2 : VectorField.lieBracket ℝ gamma2 gamma2 = 0 :=
  VectorField.lieBracket_self

theorem lieBracket_gamma3_gamma3 : VectorField.lieBracket ℝ gamma3 gamma3 = 0 :=
  VectorField.lieBracket_self

@[simp]
theorem lieBracket_gamma1_gamma2 : VectorField.lieBracket ℝ gamma1 gamma2 = 0 := by
  ext p <;> simp [VectorField.lieBracket_eq, fderiv_gamma1, fderiv_gamma2]

@[simp]
theorem lieBracket_gamma2_gamma1 : VectorField.lieBracket ℝ gamma2 gamma1 = 0 := by
  funext p
  rw [VectorField.lieBracket_swap, lieBracket_gamma1_gamma2]
  simp

@[simp]
theorem lieBracket_gamma1_gamma3 : VectorField.lieBracket ℝ gamma1 gamma3 = gamma2 := by
  ext p
  · simp [VectorField.lieBracket_eq, fderiv_gamma1, fderiv_gamma3, gamma3CLM]
  · simp [VectorField.lieBracket_eq, fderiv_gamma1, fderiv_gamma3, gamma3CLM]

@[simp]
theorem lieBracket_gamma3_gamma1 : VectorField.lieBracket ℝ gamma3 gamma1 = -gamma2 := by
  funext p
  rw [VectorField.lieBracket_swap, lieBracket_gamma1_gamma3]
  rfl

@[simp]
theorem lieBracket_gamma2_gamma3 : VectorField.lieBracket ℝ gamma2 gamma3 = gamma1 := by
  ext p
  · simp [VectorField.lieBracket_eq, fderiv_gamma2, fderiv_gamma3, gamma3CLM]
  · simp [VectorField.lieBracket_eq, fderiv_gamma2, fderiv_gamma3, gamma3CLM]

@[simp]
theorem lieBracket_gamma3_gamma2 : VectorField.lieBracket ℝ gamma3 gamma2 = -gamma1 := by
  funext p
  rw [VectorField.lieBracket_swap, lieBracket_gamma2_gamma3]
  rfl

/-- Generating family `![gamma1, gamma2, gamma3]` for the $(1+1)$D symmetry algebra. -/
def gammaBasisVec : Fin 3 → ((ℝ × ℝ) → ℝ × ℝ) :=
  ![gamma1, gamma2, gamma3]

theorem gammaBasisVec_def : gammaBasisVec = ![gamma1, gamma2, gamma3] := by
  rfl

/-- `gamma1`, `gamma2`, `gamma3` are linearly independent over `ℝ`. -/
theorem linearIndependent_gammaBasisVec : LinearIndependent ℝ gammaBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congr_fun hg (0, 0)
  have h1 := congr_fun hg (1, 0)
  simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, gammaBasisVec_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, gamma1_apply, gamma2_apply, gamma3_apply, Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add, Pi.zero_apply,
    Prod.zero_eq_mk, Prod.mk.injEq] at h0 h1
  have hg0 : g 0 = 0 := h0.1
  have hg1 : g 1 = 0 := h0.2
  have hg2 : g 2 = 0 := by linarith [h0.2, h1.2]
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- The 3-dimensional real vector space spanned by `Γ₁`, `Γ₂`, `Γ₃`. -/
noncomputable def poincare11Submodule : Submodule ℝ ((ℝ × ℝ) → ℝ × ℝ) :=
  Submodule.span ℝ (Set.range gammaBasisVec)

theorem gamma1_mem_poincare11Submodule : gamma1 ∈ poincare11Submodule :=
  Submodule.subset_span ⟨0, rfl⟩

theorem gamma2_mem_poincare11Submodule : gamma2 ∈ poincare11Submodule :=
  Submodule.subset_span ⟨1, rfl⟩

theorem gamma3_mem_poincare11Submodule : gamma3 ∈ poincare11Submodule :=
  Submodule.subset_span ⟨2, rfl⟩

theorem finrank_poincare11Submodule : Module.finrank ℝ poincare11Submodule = 3 := by
  rw [poincare11Submodule, finrank_span_eq_card linearIndependent_gammaBasisVec, Fintype.card_fin]

/-- Explicit Lie bracket of two elements in `span ℝ {Γ₁, Γ₂, Γ₃}`. -/
theorem lieBracket_gamma_comb (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    VectorField.lieBracket ℝ
        (a₁ • gamma1 + b₁ • gamma2 + c₁ • gamma3)
        (a₂ • gamma1 + b₂ • gamma2 + c₂ • gamma3) =
      (b₁ * c₂ - c₁ * b₂) • gamma1 + (a₁ * c₂ - c₁ * a₂) • gamma2 := by
  funext p
  have hd₁ : DifferentiableAt ℝ gamma1 p := differentiableAt_gamma1 p
  have hd₂ : DifferentiableAt ℝ gamma2 p := differentiableAt_gamma2 p
  have hd₃ : DifferentiableAt ℝ gamma3 p := differentiableAt_gamma3 p
  have hdL₁ : DifferentiableAt ℝ (a₁ • gamma1 + b₁ • gamma2) p :=
    (hd₁.const_smul a₁).add (hd₂.const_smul b₁)
  have hdR₁ : DifferentiableAt ℝ (a₂ • gamma1 + b₂ • gamma2) p :=
    (hd₁.const_smul a₂).add (hd₂.const_smul b₂)
  rw [VectorField.lieBracket_add_left hdL₁ (hd₃.const_smul c₁),
    VectorField.lieBracket_add_left (hd₁.const_smul a₁) (hd₂.const_smul b₁)]
  rw [VectorField.lieBracket_add_right hdR₁ (hd₃.const_smul c₂),
    VectorField.lieBracket_add_right hdR₁ (hd₃.const_smul c₂),
    VectorField.lieBracket_add_right hdR₁ (hd₃.const_smul c₂)]
  simp only [VectorField.lieBracket_add_right (hd₁.const_smul a₂) (hd₂.const_smul b₂),
    VectorField.lieBracket_const_smul_left hd₁, VectorField.lieBracket_const_smul_left hd₂,
    VectorField.lieBracket_const_smul_left hd₃, VectorField.lieBracket_const_smul_right hd₁,
    VectorField.lieBracket_const_smul_right hd₂, VectorField.lieBracket_const_smul_right hd₃]
  simp only [lieBracket_gamma1_gamma1, lieBracket_gamma2_gamma2, lieBracket_gamma3_gamma3,
    lieBracket_gamma1_gamma2, lieBracket_gamma2_gamma1, lieBracket_gamma1_gamma3,
    lieBracket_gamma3_gamma1, lieBracket_gamma2_gamma3, lieBracket_gamma3_gamma2,
    Pi.zero_apply, smul_zero, add_zero, zero_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    gamma1_apply, gamma2_apply, Prod.smul_mk, Prod.neg_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_ <;> ring

private theorem contDiff_poincare11Submodule {V : (ℝ × ℝ) → ℝ × ℝ}
    (hV : V ∈ poincare11Submodule) : ContDiff ℝ ⊤ V := by
  have hc1 : ContDiff ℝ ⊤ gamma1 := by
    rw [gamma1_def]
    exact contDiff_const
  have hc2 : ContDiff ℝ ⊤ gamma2 := by
    rw [gamma2_def]
    exact contDiff_const
  have hc3 : ContDiff ℝ ⊤ gamma3 := by
    rw [gamma3_eq_clm]
    exact gamma3CLM.contDiff
  change V ∈ Submodule.span ℝ (Set.range gammaBasisVec) at hV
  induction hV using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · exact hc1
      · exact hc2
      · exact hc3
  | zero => exact contDiff_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

theorem mem_poincare11Submodule_iff (V : (ℝ × ℝ) → ℝ × ℝ) :
    V ∈ poincare11Submodule ↔
      ∃ a b c : ℝ, V = a • gamma1 + b • gamma2 + c • gamma3 := by
  constructor
  · intro hV
    change V ∈ Submodule.span ℝ (Set.range gammaBasisVec) at hV
    induction hV using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        fin_cases i
        · exact ⟨1, 0, 0, by simp [gammaBasisVec_def]⟩
        · exact ⟨0, 1, 0, by simp [gammaBasisVec_def]⟩
        · exact ⟨0, 0, 1, by simp [gammaBasisVec_def]⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
        rcases hx with ⟨a₁, b₁, c₁, rfl⟩
        rcases hy with ⟨a₂, b₂, c₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
        ext p <;> simp <;> ring
    | smul r x _ hx =>
        rcases hx with ⟨a, b, c, rfl⟩
        refine ⟨r * a, r * b, r * c, ?_⟩
        ext p <;> simp <;> ring
  · rintro ⟨a, b, c, rfl⟩
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ a gamma1_mem_poincare11Submodule)
        (Submodule.smul_mem _ b gamma2_mem_poincare11Submodule))
      (Submodule.smul_mem _ c gamma3_mem_poincare11Submodule)

/-- Closure of `span ℝ {Γ₁, Γ₂, Γ₃}` under `VectorField.lieBracket ℝ`. -/
theorem lieBracket_mem_poincare11Submodule {V W : (ℝ × ℝ) → ℝ × ℝ}
    (hV : V ∈ poincare11Submodule) (hW : W ∈ poincare11Submodule) :
    VectorField.lieBracket ℝ V W ∈ poincare11Submodule := by
  rcases (mem_poincare11Submodule_iff V).mp hV with ⟨a₁, b₁, c₁, rfl⟩
  rcases (mem_poincare11Submodule_iff W).mp hW with ⟨a₂, b₂, c₂, rfl⟩
  rw [lieBracket_gamma_comb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ gamma1_mem_poincare11Submodule)
    (Submodule.smul_mem _ _ gamma2_mem_poincare11Submodule)

/-- Jacobi / Leibniz identity for `VectorField.lieBracket ℝ` on `poincare11Submodule`. -/
theorem leibniz_identity_poincare11Submodule {U V W : (ℝ × ℝ) → ℝ × ℝ}
    (hU : U ∈ poincare11Submodule) (hV : V ∈ poincare11Submodule)
    (hW : W ∈ poincare11Submodule) :
    VectorField.lieBracket ℝ U (VectorField.lieBracket ℝ V W) =
      VectorField.lieBracket ℝ (VectorField.lieBracket ℝ U V) W +
        VectorField.lieBracket ℝ V (VectorField.lieBracket ℝ U W) := by
  funext p
  exact VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := (2 : WithTop ℕ∞)) (by norm_num)
    ((contDiff_poincare11Submodule hU).contDiffAt.of_le (by simp))
    ((contDiff_poincare11Submodule hV).contDiffAt.of_le (by simp))
    ((contDiff_poincare11Submodule hW).contDiffAt.of_le (by simp))

/-- Canonical $3 \times 3$ matrix representation of $\mathfrak{iso}(1,1)$ generators matching
Table 7 under matrix commutator `[A, B] = A * B - B * A`. -/
def iso11MatBasisVec : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, -1, 0; -1, 0, 0; 0, 0, 0]]

theorem iso11MatBasisVec_def :
    iso11MatBasisVec =
      ![!![0, 0, 1; 0, 0, 0; 0, 0, 0],
        !![0, 0, 0; 0, 0, 1; 0, 0, 0],
        !![0, -1, 0; -1, 0, 0; 0, 0, 0]] := by
  rfl

private theorem linearIndependent_iso11MatBasisVec : LinearIndependent ℝ iso11MatBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h02 := congr_fun (congr_fun hg 0) 2
  have h12 := congr_fun (congr_fun hg 1) 2
  have h01 := congr_fun (congr_fun hg 0) 1
  simp only [Matrix.sum_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
    iso11MatBasisVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.of_apply, Matrix.zero_apply] at h02 h12 h01
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

section Iso11

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem iso11Mat_bracket_table (i j : Fin 3) :
    ⁅iso11MatBasisVec i, iso11MatBasisVec j⁆ ∈
      Submodule.span ℝ (Set.range iso11MatBasisVec) := by
  fin_cases i <;> fin_cases j <;> rw [LieRing.of_associative_ring_bracket]
  · simp [sub_self]
  · change iso11MatBasisVec 0 * iso11MatBasisVec 1 - iso11MatBasisVec 1 * iso11MatBasisVec 0 ∈ _
    have h : iso11MatBasisVec 0 * iso11MatBasisVec 1 -
        iso11MatBasisVec 1 * iso11MatBasisVec 0 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.zero_mem _
  · change iso11MatBasisVec 0 * iso11MatBasisVec 2 - iso11MatBasisVec 2 * iso11MatBasisVec 0 ∈ _
    have h : iso11MatBasisVec 0 * iso11MatBasisVec 2 -
        iso11MatBasisVec 2 * iso11MatBasisVec 0 = iso11MatBasisVec 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.subset_span ⟨1, rfl⟩
  · change iso11MatBasisVec 1 * iso11MatBasisVec 0 - iso11MatBasisVec 0 * iso11MatBasisVec 1 ∈ _
    have h : iso11MatBasisVec 1 * iso11MatBasisVec 0 -
        iso11MatBasisVec 0 * iso11MatBasisVec 1 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.zero_mem _
  · simp [sub_self]
  · change iso11MatBasisVec 1 * iso11MatBasisVec 2 - iso11MatBasisVec 2 * iso11MatBasisVec 1 ∈ _
    have h : iso11MatBasisVec 1 * iso11MatBasisVec 2 -
        iso11MatBasisVec 2 * iso11MatBasisVec 1 = iso11MatBasisVec 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.subset_span ⟨0, rfl⟩
  · change iso11MatBasisVec 2 * iso11MatBasisVec 0 - iso11MatBasisVec 0 * iso11MatBasisVec 2 ∈ _
    have h : iso11MatBasisVec 2 * iso11MatBasisVec 0 -
        iso11MatBasisVec 0 * iso11MatBasisVec 2 = -iso11MatBasisVec 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self 1))
  · change iso11MatBasisVec 2 * iso11MatBasisVec 1 - iso11MatBasisVec 1 * iso11MatBasisVec 2 ∈ _
    have h : iso11MatBasisVec 2 * iso11MatBasisVec 1 -
        iso11MatBasisVec 1 * iso11MatBasisVec 2 = -iso11MatBasisVec 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [iso11MatBasisVec_def]
    rw [h]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_range_self 0))
  · simp [sub_self]

/-- The 2D Poincaré Lie algebra $\mathfrak{iso}(1,1)$ realized as a `LieSubalgebra` of
`Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def iso11LieAlgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  toSubmodule := Submodule.span ℝ (Set.range iso11MatBasisVec)
  lie_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
        rcases hx' with ⟨i, rfl⟩
        induction hy using Submodule.span_induction with
        | mem y' hy' =>
            rcases hy' with ⟨j, rfl⟩
            exact iso11Mat_bracket_table i j
        | zero => simp
        | add a b _ _ ha hb =>
            rw [lie_add]
            exact Submodule.add_mem _ ha hb
        | smul r a _ ha =>
            rw [lie_smul]
            exact Submodule.smul_mem _ r ha
    | zero => simp
    | add a b _ _ ha hb =>
        rw [add_lie]
        exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
        rw [smul_lie]
        exact Submodule.smul_mem _ r ha

theorem iso11MatBasisVec_mem (i : Fin 3) : iso11MatBasisVec i ∈ iso11LieAlgebra :=
  Submodule.subset_span (Set.mem_range_self i)

theorem finrank_iso11LieAlgebra : Module.finrank ℝ iso11LieAlgebra = 3 := by
  change Module.finrank ℝ (Submodule.span ℝ (Set.range iso11MatBasisVec)) = 3
  rw [finrank_span_eq_card linearIndependent_iso11MatBasisVec, Fintype.card_fin]

private noncomputable def iso11SubmoduleEquiv :
    Submodule.span ℝ (Set.range iso11MatBasisVec) ≃ₗ[ℝ] iso11LieAlgebra where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def iso11Basis : Module.Basis (Fin 3) ℝ iso11LieAlgebra :=
  (Module.Basis.span linearIndependent_iso11MatBasisVec).map iso11SubmoduleEquiv

private theorem iso11Basis_val (i : Fin 3) :
    (iso11Basis i : Matrix (Fin 3) (Fin 3) ℝ) = iso11MatBasisVec i := by
  simp [iso11Basis, iso11SubmoduleEquiv, Module.Basis.span_apply]

private noncomputable def poincare11SubmoduleEquiv :
    Submodule.span ℝ (Set.range gammaBasisVec) ≃ₗ[ℝ] poincare11Submodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def poincare11Basis : Module.Basis (Fin 3) ℝ poincare11Submodule :=
  (Module.Basis.span linearIndependent_gammaBasisVec).map poincare11SubmoduleEquiv

private theorem poincare11Basis_val (i : Fin 3) :
    (poincare11Basis i : (ℝ × ℝ) → ℝ × ℝ) = gammaBasisVec i := by
  simp [poincare11Basis, poincare11SubmoduleEquiv, Module.Basis.span_apply]

/-- Canonical linear isomorphism between $\mathfrak{iso}(1,1)$ and `poincare11Submodule`. -/
noncomputable def iso11LinearEquiv : iso11LieAlgebra ≃ₗ[ℝ] poincare11Submodule :=
  iso11Basis.equiv poincare11Basis (Equiv.refl (Fin 3))

@[simp]
theorem iso11LinearEquiv_basis (i : Fin 3) :
    (iso11LinearEquiv ⟨iso11MatBasisVec i, iso11MatBasisVec_mem i⟩ :
        (ℝ × ℝ) → ℝ × ℝ) = gammaBasisVec i := by
  have h1 : (⟨iso11MatBasisVec i, iso11MatBasisVec_mem i⟩ :
      iso11LieAlgebra) = iso11Basis i :=
    Subtype.ext (iso11Basis_val i).symm
  rw [h1, iso11LinearEquiv, Module.Basis.equiv_apply, Equiv.refl_apply, poincare11Basis_val]

/-- `iso11LinearEquiv` intertwines the matrix Lie bracket of $\mathfrak{iso}(1,1)$ with
`VectorField.lieBracket ℝ` on `poincare11Submodule`. -/
theorem iso11LinearEquiv_bracket (X Y : iso11LieAlgebra) :
    (iso11LinearEquiv ⁅X, Y⁆ : (ℝ × ℝ) → ℝ × ℝ) =
      VectorField.lieBracket ℝ
        (iso11LinearEquiv X : (ℝ × ℝ) → ℝ × ℝ)
        (iso11LinearEquiv Y : (ℝ × ℝ) → ℝ × ℝ) := by
  let bM := iso11Basis
  let coeM : iso11LieAlgebra →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ := iso11LieAlgebra.toSubmodule.subtype
  let coeV : iso11LieAlgebra →ₗ[ℝ] ((ℝ × ℝ) → ℝ × ℝ) :=
    poincare11Submodule.subtype.comp iso11LinearEquiv.toLinearMap
  have hcoeM : ∀ z : iso11LieAlgebra, coeM z = (z : Matrix (Fin 3) (Fin 3) ℝ) := fun _ ↦ rfl
  have hX : (X : Matrix (Fin 3) (Fin 3) ℝ) = ∑ i : Fin 3, bM.repr X i • iso11MatBasisVec i := by
    have hs := congrArg coeM (bM.sum_repr X)
    rw [map_sum] at hs
    simp_rw [map_smul, hcoeM, bM, iso11Basis_val] at hs
    exact hs.symm
  have hY : (Y : Matrix (Fin 3) (Fin 3) ℝ) = ∑ j : Fin 3, bM.repr Y j • iso11MatBasisVec j := by
    have hs := congrArg coeM (bM.sum_repr Y)
    rw [map_sum] at hs
    simp_rw [map_smul, hcoeM, bM, iso11Basis_val] at hs
    exact hs.symm
  have hb : ∀ i : Fin 3, coeV (bM i) = gammaBasisVec i := by
    intro i
    have hbi : bM i = ⟨iso11MatBasisVec i, iso11MatBasisVec_mem i⟩ :=
      Subtype.ext (iso11Basis_val i)
    rw [hbi]
    exact iso11LinearEquiv_basis i
  have heq : ∀ Z : iso11LieAlgebra,
      (iso11LinearEquiv Z : (ℝ × ℝ) → ℝ × ℝ) =
        bM.repr Z 0 • gamma1 + bM.repr Z 1 • gamma2 + bM.repr Z 2 • gamma3 := by
    intro Z
    have hs := congrArg coeV (bM.sum_repr Z)
    rw [map_sum] at hs
    simp_rw [map_smul, hb] at hs
    rw [Fin.sum_univ_three, gammaBasisVec_def] at hs
    simpa [coeV, add_assoc] using hs.symm
  rw [heq X, heq Y, lieBracket_gamma_comb]
  have hbr : ((⁅X, Y⁆ : iso11LieAlgebra) : Matrix (Fin 3) (Fin 3) ℝ) =
      (bM.repr X 1 * bM.repr Y 2 - bM.repr X 2 * bM.repr Y 1) • iso11MatBasisVec 0 +
      (bM.repr X 0 * bM.repr Y 2 - bM.repr X 2 * bM.repr Y 0) • iso11MatBasisVec 1 := by
    rw [LieSubalgebra.coe_bracket, hX, hY, LieRing.of_associative_ring_bracket]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [iso11MatBasisVec_def, Fin.sum_univ_three] <;> ring
  have hbr_mem : ⁅X, Y⁆ =
      (bM.repr X 1 * bM.repr Y 2 - bM.repr X 2 * bM.repr Y 1) • bM 0 +
      (bM.repr X 0 * bM.repr Y 2 - bM.repr X 2 * bM.repr Y 0) • bM 1 := by
    apply Subtype.ext
    rw [hbr]
    simp [bM, iso11Basis_val]
  rw [hbr_mem]
  change coeV _ = _
  rw [map_add, map_smul, map_smul, hb 0, hb 1, gammaBasisVec_def]
  rfl

end Iso11

/-- Spatial translation generator on `MinkowskiSpace 1` corresponding to `Γ₁`. -/
noncomputable def gamma1M (_ : MinkowskiSpace 1) : MinkowskiSpace 1 :=
  spaceDir 0

/-- Time translation generator on `MinkowskiSpace 1` corresponding to `Γ₂`. -/
def gamma2M (_ : MinkowskiSpace 1) : MinkowskiSpace 1 :=
  timeDir 1

/-- Lorentz boost generator on `MinkowskiSpace 1` corresponding to `Γ₃`. -/
noncomputable def gamma3M (q : MinkowskiSpace 1) : MinkowskiSpace 1 :=
  (q.2 0, EuclideanSpace.single 0 q.1)

theorem gamma1M_def : gamma1M = fun _ : MinkowskiSpace 1 ↦ spaceDir 0 := by
  rfl

theorem gamma2M_def : gamma2M = fun _ : MinkowskiSpace 1 ↦ timeDir 1 := by
  rfl

theorem gamma3M_def :
    gamma3M = fun q : MinkowskiSpace 1 ↦ (q.2 0, EuclideanSpace.single 0 q.1) := by
  rfl

@[simp]
theorem gamma1M_apply (q : MinkowskiSpace 1) : gamma1M q = spaceDir 0 := by
  rfl

@[simp]
theorem gamma2M_apply (q : MinkowskiSpace 1) : gamma2M q = timeDir 1 := by
  rfl

@[simp]
theorem gamma3M_apply (q : MinkowskiSpace 1) :
    gamma3M q = (q.2 0, EuclideanSpace.single 0 q.1) := by
  rfl

private theorem timeDir_fst (d : ℕ) : (timeDir d).1 = 1 := by
  rw [← timeCoordCLM_apply, timeCoordCLM_timeDir]

private theorem timeDir_snd {d : ℕ} (i : Fin d) : (timeDir d).2 i = 0 := by
  rw [← spaceCoordCLM_apply, spaceCoordCLM_timeDir]

private theorem spaceDir_fst {d : ℕ} (i : Fin d) : (spaceDir i).1 = 0 := by
  rw [← timeCoordCLM_apply, timeCoordCLM_spaceDir]

private theorem spaceDir_snd {d : ℕ} (i j : Fin d) :
    (spaceDir j).2 i = if i = j then 1 else 0 := by
  rw [← spaceCoordCLM_apply, spaceCoordCLM_spaceDir]

theorem gamma1M_eq_pushforward (q : MinkowskiSpace 1) :
    gamma1M q = minkowski1Equiv (gamma1 (minkowski1Equiv.symm q)) := by
  refine Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · rw [gamma1M_apply, spaceDir_fst]
    simp
  · fin_cases i
    rw [gamma1M_apply, spaceDir_snd]
    simp

theorem gamma2M_eq_pushforward (q : MinkowskiSpace 1) :
    gamma2M q = minkowski1Equiv (gamma2 (minkowski1Equiv.symm q)) := by
  refine Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · rw [gamma2M_apply, timeDir_fst]
    simp
  · fin_cases i
    rw [gamma2M_apply, timeDir_snd]
    simp

theorem gamma3M_eq_pushforward (q : MinkowskiSpace 1) :
    gamma3M q = minkowski1Equiv (gamma3 (minkowski1Equiv.symm q)) := by
  refine Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · simp
  · fin_cases i
    simp

private noncomputable def gamma3MCLM : MinkowskiSpace 1 →L[ℝ] MinkowskiSpace 1 :=
  minkowski1Equiv.toContinuousLinearMap.comp
    (gamma3CLM.comp minkowski1Equiv.symm.toContinuousLinearMap)

private theorem gamma3M_eq_clm : gamma3M = gamma3MCLM := by
  ext q
  · simp [gamma3MCLM, gamma3CLM]
  · simp [gamma3MCLM, gamma3CLM]

@[simp]
theorem lieBracket_gamma1M_gamma2M : VectorField.lieBracket ℝ gamma1M gamma2M = 0 := by
  ext q i
  · simp [VectorField.lieBracket_eq, gamma1M_def, gamma2M_def, fderiv_const_apply]
  · simp [VectorField.lieBracket_eq, gamma1M_def, gamma2M_def, fderiv_const_apply]

@[simp]
theorem lieBracket_gamma2M_gamma1M : VectorField.lieBracket ℝ gamma2M gamma1M = 0 := by
  funext q
  rw [VectorField.lieBracket_swap, lieBracket_gamma1M_gamma2M]
  simp

@[simp]
theorem lieBracket_gamma1M_gamma3M : VectorField.lieBracket ℝ gamma1M gamma3M = gamma2M := by
  have h1 : ∀ q, fderiv ℝ gamma1M q = 0 := fun _ ↦ by
    rw [gamma1M_def]
    exact fderiv_const_apply (spaceDir 0)
  have h3 : ∀ q, fderiv ℝ gamma3M q = gamma3MCLM := fun _ ↦ by
    rw [gamma3M_eq_clm]
    exact gamma3MCLM.fderiv
  refine funext fun q ↦ Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · rw [VectorField.lieBracket_eq]
    dsimp only
    rw [h1, h3]
    simp only [zero_apply, sub_zero]
    change (gamma3MCLM (gamma1M q)).1 = (gamma2M q).1
    rw [← gamma3M_eq_clm, gamma3M_apply, gamma1M_apply, spaceDir_snd, gamma2M_apply, timeDir_fst]
    simp
  · fin_cases i
    rw [VectorField.lieBracket_eq]
    dsimp only
    rw [h1, h3]
    simp only [zero_apply, sub_zero]
    change (gamma3MCLM (gamma1M q)).2 0 = (gamma2M q).2 0
    rw [← gamma3M_eq_clm, gamma3M_apply, gamma1M_apply, spaceDir_fst, gamma2M_apply, timeDir_snd]
    simp

@[simp]
theorem lieBracket_gamma3M_gamma1M : VectorField.lieBracket ℝ gamma3M gamma1M = -gamma2M := by
  funext q
  rw [VectorField.lieBracket_swap, lieBracket_gamma1M_gamma3M]
  rfl

@[simp]
theorem lieBracket_gamma2M_gamma3M : VectorField.lieBracket ℝ gamma2M gamma3M = gamma1M := by
  have h2 : ∀ q, fderiv ℝ gamma2M q = 0 := fun _ ↦ by
    rw [gamma2M_def]
    exact fderiv_const_apply (timeDir 1)
  have h3 : ∀ q, fderiv ℝ gamma3M q = gamma3MCLM := fun _ ↦ by
    rw [gamma3M_eq_clm]
    exact gamma3MCLM.fderiv
  refine funext fun q ↦ Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · rw [VectorField.lieBracket_eq]
    dsimp only
    rw [h2, h3]
    simp only [zero_apply, sub_zero]
    change (gamma3MCLM (gamma2M q)).1 = (gamma1M q).1
    rw [← gamma3M_eq_clm, gamma3M_apply, gamma2M_apply, timeDir_snd, gamma1M_apply, spaceDir_fst]
  · fin_cases i
    rw [VectorField.lieBracket_eq]
    dsimp only
    rw [h2, h3]
    simp only [zero_apply, sub_zero]
    change (gamma3MCLM (gamma2M q)).2 0 = (gamma1M q).2 0
    rw [← gamma3M_eq_clm, gamma3M_apply, gamma2M_apply, timeDir_fst, gamma1M_apply, spaceDir_snd]
    simp

@[simp]
theorem lieBracket_gamma3M_gamma2M : VectorField.lieBracket ℝ gamma3M gamma2M = -gamma1M := by
  funext q
  rw [VectorField.lieBracket_swap, lieBracket_gamma2M_gamma3M]
  rfl

/-! ### Finite Symmetry Actions, Lorentz vs. Galilean Boosts, and Section 6 Erratum -/

/-- Spacetime translation `(x, t) ↦ (x + a, t + b)` generated by `a Γ₁ + b Γ₂`. -/
def spacetimeTranslate (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + a, p.2 + b)

theorem spacetimeTranslate_def (a b : ℝ) (p : ℝ × ℝ) :
    spacetimeTranslate a b p = (p.1 + a, p.2 + b) := by
  rfl

@[simp]
theorem spacetimeTranslate_apply (a b : ℝ) (p : ℝ × ℝ) :
    spacetimeTranslate a b p = (p.1 + a, p.2 + b) := by
  rfl

/-- Translation invariance of the $(1+1)$D real $\Phi^4$ residual under `Γ₁` and `Γ₂`. -/
theorem phi4Residual1DR_translate (a b m c : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi4Residual1DR m c (fun q ↦ φ (q.1 - a, q.2 - b)) (spacetimeTranslate a b p) =
      phi4Residual1DR m c φ p := by
  have hshift : (fun q : ℝ × ℝ ↦ φ (q.1 - a, q.2 - b)) = fun q ↦ φ (q + (-a, -b)) := by
    funext q
    rw [show (q.1 - a, q.2 - b) = q + (-a, -b) from
      Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)]
  have hdir : ∀ v : ℝ × ℝ,
      partialDir (fun q ↦ φ (q.1 - a, q.2 - b)) v = fun q ↦ partialDir φ v (q + (-a, -b)) := by
    intro v
    ext q
    rw [partialDir_def, hshift, fderiv_comp_add_right, partialDir_def]
  have hdir2 : ∀ v : ℝ × ℝ,
      partialDir (partialDir (fun q ↦ φ (q.1 - a, q.2 - b)) v) v (spacetimeTranslate a b p) =
        partialDir (partialDir φ v) v p := by
    intro v
    rw [hdir v, partialDir_def, fderiv_comp_add_right, ← partialDir_def]
    simp
  rw [phi4Residual1DR_def, hdir2 (0, 1), hdir2 (1, 0), phi4Residual1DR_def]
  simp

/-- Translation invariance for global $(1+1)$D real $\Phi^4$ solutions. -/
theorem phi4Residual1DR_translate_sol {a b m c : ℝ} {φ : ℝ × ℝ → ℝ}
    (hsol : ∀ q, phi4Residual1DR m c φ q = 0) (p : ℝ × ℝ) :
    phi4Residual1DR m c (fun q ↦ φ (q.1 - a, q.2 - b)) p = 0 := by
  have h := phi4Residual1DR_translate a b m c φ (p.1 - a, p.2 - b)
  simpa using h.trans (hsol (p.1 - a, p.2 - b))

/-- Hyperbolic rotation / Lorentz boost `(x, t) ↦ (x cosh θ + t sinh θ, x sinh θ + t cosh θ)`
generated by `Γ₃ = t ∂_x + x ∂_t`. -/
noncomputable def lorentzBoost (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cosh θ + p.2 * Real.sinh θ, p.1 * Real.sinh θ + p.2 * Real.cosh θ)

theorem lorentzBoost_def (θ : ℝ) (p : ℝ × ℝ) :
    lorentzBoost θ p =
      (p.1 * Real.cosh θ + p.2 * Real.sinh θ, p.1 * Real.sinh θ + p.2 * Real.cosh θ) := by
  rfl

@[simp]
theorem lorentzBoost_fst (θ : ℝ) (p : ℝ × ℝ) :
    (lorentzBoost θ p).1 = p.1 * Real.cosh θ + p.2 * Real.sinh θ := by
  rfl

@[simp]
theorem lorentzBoost_snd (θ : ℝ) (p : ℝ × ℝ) :
    (lorentzBoost θ p).2 = p.1 * Real.sinh θ + p.2 * Real.cosh θ := by
  rfl

@[simp]
theorem lorentzBoost_zero (p : ℝ × ℝ) : lorentzBoost 0 p = p := by
  ext <;> simp

theorem lorentzBoost_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    lorentzBoost (θ₁ + θ₂) p = lorentzBoost θ₁ (lorentzBoost θ₂ p) := by
  ext <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- `lorentzBoost θ` is the integral flow of `gamma3` (`Γ₃`). -/
theorem hasDerivAt_lorentzBoost (θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ lorentzBoost s p) (gamma3 (lorentzBoost θ p)) θ := by
  have h1 : HasDerivAt (fun s ↦ p.1 * Real.cosh s + p.2 * Real.sinh s)
      (p.1 * Real.sinh θ + p.2 * Real.cosh θ) θ :=
    ((Real.hasDerivAt_cosh θ).const_mul p.1).add ((Real.hasDerivAt_sinh θ).const_mul p.2)
  have h2 : HasDerivAt (fun s ↦ p.1 * Real.sinh s + p.2 * Real.cosh s)
      (p.1 * Real.cosh θ + p.2 * Real.sinh θ) θ :=
    ((Real.hasDerivAt_sinh θ).const_mul p.1).add ((Real.hasDerivAt_cosh θ).const_mul p.2)
  exact h1.prodMk h2

/-- Lorentz boosts preserve the $(1+1)$D Minkowski interval $t^2 - x^2$. -/
theorem lorentzBoost_preserves_interval (θ : ℝ) (p : ℝ × ℝ) :
    (lorentzBoost θ p).2 ^ 2 - (lorentzBoost θ p).1 ^ 2 = p.2 ^ 2 - p.1 ^ 2 := by
  have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  calc
    (lorentzBoost θ p).2 ^ 2 - (lorentzBoost θ p).1 ^ 2
        = (p.2 ^ 2 - p.1 ^ 2) * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by
          simp only [lorentzBoost_fst, lorentzBoost_snd]
          ring
    _ = p.2 ^ 2 - p.1 ^ 2 := by rw [hsq, mul_one]

/-- Lorentz boosts preserve `minkowskiInner` on `MinkowskiSpace 1`. -/
theorem minkowskiInner_lorentzBoost (θ : ℝ) (p q : ℝ × ℝ) :
    minkowskiInner (minkowski1Equiv (lorentzBoost θ p)) (minkowski1Equiv (lorentzBoost θ q)) =
      minkowskiInner (minkowski1Equiv p) (minkowski1Equiv q) := by
  rcases p with ⟨px, pt⟩
  rcases q with ⟨qx, qt⟩
  have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  simp only [minkowskiInner_apply, lorentzBoost_def, minkowski1Equiv_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply, ite_true,
    starRingEnd_apply, star_trivial]
  calc
    (px * Real.sinh θ + pt * Real.cosh θ) * (qx * Real.sinh θ + qt * Real.cosh θ) -
        (px * Real.cosh θ + pt * Real.sinh θ) * (qx * Real.cosh θ + qt * Real.sinh θ)
      = (pt * qt - px * qx) * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
    _ = pt * qt - px * qx := by rw [hsq, mul_one]

private noncomputable def lorentzBoostCLM (θ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Real.cosh θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.sinh θ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.sinh θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.cosh θ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem lorentzBoost_eq_clm (θ : ℝ) : lorentzBoost θ = lorentzBoostCLM θ := by
  ext p <;> simp [lorentzBoostCLM, smul_eq_mul] <;> ring

private theorem partialDir_pair_lin {φ : ℝ × ℝ → ℝ} (a b : ℝ) (q : ℝ × ℝ) :
    partialDir φ (a, b) q =
      a * partialDir φ (1, 0) q + b * partialDir φ (0, 1) q := by
  have hvec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [partialDir_def, hvec, map_add, map_smul, map_smul]
  simp [partialDir_def, smul_eq_mul]

private theorem partialDir_second_lin {φ : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ y) (a b : ℝ) :
    partialDir (partialDir φ (a, b)) (a, b) y =
      a ^ 2 * partialDir (partialDir φ (1, 0)) (1, 0) y +
        2 * a * b * partialDir (partialDir φ (0, 1)) (1, 0) y +
        b ^ 2 * partialDir (partialDir φ (0, 1)) (0, 1) y := by
  have hfn : partialDir φ (a, b) =
      fun q ↦ a * partialDir φ (1, 0) q + b * partialDir φ (0, 1) q := by
    ext q
    exact partialDir_pair_lin a b q
  have hd1 : DifferentiableAt ℝ (partialDir φ (1, 0)) y := differentiableAt_partialDir hφ
  have hd2 : DifferentiableAt ℝ (partialDir φ (0, 1)) y := differentiableAt_partialDir hφ
  have hcomm : partialDir (partialDir φ (1, 0)) (0, 1) y =
      partialDir (partialDir φ (0, 1)) (1, 0) y := partialDir_comm hφ
  rw [hfn, partialDir_add (hd1.const_mul a) (hd2.const_mul b),
    partialDir_const_mul a _ (a, b) y hd1, partialDir_const_mul b _ (a, b) y hd2,
    partialDir_pair_lin a b y, partialDir_pair_lin a b y, hcomm]
  ring

private theorem partialDir_second_comp_clm {φ : ℝ × ℝ → ℝ} (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ (L p)) (v : ℝ × ℝ) :
    partialDir (partialDir (fun q ↦ φ (L q)) v) v p =
      partialDir (partialDir φ (L v)) (L v) (L p) := by
  have hev : ∀ᶠ y in 𝓝 (L p), ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hmem : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 φ (L q) :=
    L.continuous.continuousAt.eventually hev
  have heq : partialDir (fun q ↦ φ (L q)) v =ᶠ[𝓝 p] fun q ↦ partialDir φ (L v) (L q) := by
    filter_upwards [hmem] with q hq
    exact partialDir_comp_clm L (hq.differentiableAt (by norm_num))
  rw [partialDir_def, heq.fderiv_eq, ← partialDir_def]
  exact partialDir_comp_clm L (differentiableAt_partialDir hφ)

/-- Lorentz boost invariance (`Γ₃`) of the $(1+1)$D real $\Phi^4$ residual. -/
theorem phi4Residual1DR_lorentzBoost (θ m c : ℝ) {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ (lorentzBoost θ p)) :
    phi4Residual1DR m c (fun q ↦ φ (lorentzBoost θ q)) p =
      phi4Residual1DR m c φ (lorentzBoost θ p) := by
  rw [lorentzBoost_eq_clm] at hφ ⊢
  have ht := partialDir_second_comp_clm (lorentzBoostCLM θ) hφ (0, 1)
  have hx := partialDir_second_comp_clm (lorentzBoostCLM θ) hφ (1, 0)
  have hLt : lorentzBoostCLM θ (0, 1) = (Real.sinh θ, Real.cosh θ) := by
    ext <;> simp [lorentzBoostCLM]
  have hLx : lorentzBoostCLM θ (1, 0) = (Real.cosh θ, Real.sinh θ) := by
    ext <;> simp [lorentzBoostCLM]
  rw [hLt] at ht
  rw [hLx] at hx
  rw [partialDir_second_lin hφ (Real.sinh θ) (Real.cosh θ)] at ht
  rw [partialDir_second_lin hφ (Real.cosh θ) (Real.sinh θ)] at hx
  have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  rw [phi4Residual1DR_def, ht, hx, phi4Residual1DR_def]
  calc
    (Real.sinh θ ^ 2 * partialDir (partialDir φ (1, 0)) (1, 0) (lorentzBoostCLM θ p) +
        2 * Real.sinh θ * Real.cosh θ *
          partialDir (partialDir φ (0, 1)) (1, 0) (lorentzBoostCLM θ p) +
        Real.cosh θ ^ 2 * partialDir (partialDir φ (0, 1)) (0, 1) (lorentzBoostCLM θ p)) -
      (Real.cosh θ ^ 2 * partialDir (partialDir φ (1, 0)) (1, 0) (lorentzBoostCLM θ p) +
        2 * Real.cosh θ * Real.sinh θ *
          partialDir (partialDir φ (0, 1)) (1, 0) (lorentzBoostCLM θ p) +
        Real.sinh θ ^ 2 * partialDir (partialDir φ (0, 1)) (0, 1) (lorentzBoostCLM θ p)) +
      m ^ 2 * φ (lorentzBoostCLM θ p) + c * φ (lorentzBoostCLM θ p) ^ 3
    = (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) *
        (partialDir (partialDir φ (0, 1)) (0, 1) (lorentzBoostCLM θ p) -
          partialDir (partialDir φ (1, 0)) (1, 0) (lorentzBoostCLM θ p)) +
        m ^ 2 * φ (lorentzBoostCLM θ p) + c * φ (lorentzBoostCLM θ p) ^ 3 := by ring
  _ = partialDir (partialDir φ (0, 1)) (0, 1) (lorentzBoostCLM θ p) -
        partialDir (partialDir φ (1, 0)) (1, 0) (lorentzBoostCLM θ p) +
        m ^ 2 * φ (lorentzBoostCLM θ p) + c * φ (lorentzBoostCLM θ p) ^ 3 := by
      rw [hsq, one_mul]

/-- Lorentz boost invariance for global `ContDiff ℝ 2` $(1+1)$D real $\Phi^4$ solutions. -/
theorem phi4Residual1DR_lorentzBoost_sol (θ m c : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsol : ∀ q, phi4Residual1DR m c φ q = 0) (p : ℝ × ℝ) :
    phi4Residual1DR m c (fun q ↦ φ (lorentzBoost θ q)) p = 0 := by
  rw [phi4Residual1DR_lorentzBoost θ m c hφ.contDiffAt, hsol]

/-- Lorentz boost invariance lifted to `MinkowskiSpace 1` (`IsPhi4Sol 1 m c`). -/
theorem isPhi4Sol_one_lorentzBoost (θ m c : ℝ) {φ : MinkowskiSpace 1 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsol : ∀ q, IsPhi4Sol 1 m c φ q) (q : MinkowskiSpace 1) :
    IsPhi4Sol 1 m c (fun r ↦ φ (minkowski1Equiv (lorentzBoost θ (minkowski1Equiv.symm r)))) q := by
  let ψ : ℝ × ℝ → ℝ := fun r ↦ φ (minkowski1Equiv r)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp minkowski1Equiv.contDiff
  have hψ_sol : ∀ r, phi4Residual1DR m c ψ r = 0 := by
    intro r
    have hcomp : (fun s ↦ ψ (minkowski1Equiv.symm s)) = φ := by
      ext s
      dsimp only [ψ]
      rw [minkowski1Equiv.apply_symm_apply]
    have h := phi4Residual_one_comp_minkowski1Equiv (m := m) (c := c) (p := r) hψ.contDiffAt
    rw [hcomp] at h
    rw [← h]
    exact (isPhi4Sol_iff 1 m c φ (minkowski1Equiv r)).mp (hsol (minkowski1Equiv r))
  have hboost := phi4Residual1DR_lorentzBoost_sol θ m c hψ hψ_sol (minkowski1Equiv.symm q)
  let ψθ : ℝ × ℝ → ℝ := fun r ↦ ψ (lorentzBoost θ r)
  have hψθ_eq : ψθ = fun r ↦ ψ (lorentzBoostCLM θ r) := by
    ext r
    simp [ψθ, lorentzBoost_eq_clm]
  have hψθ : ContDiff ℝ 2 ψθ := by
    rw [hψθ_eq]
    exact hψ.comp ((lorentzBoostCLM θ).contDiff.of_le le_top)
  have h2 := phi4Residual_one_comp_minkowski1Equiv (m := m) (c := c)
    (φ := ψθ) (p := minkowski1Equiv.symm q) hψθ.contDiffAt
  have hsimp : (fun s ↦ ψθ (minkowski1Equiv.symm s)) =
      fun r ↦ φ (minkowski1Equiv (lorentzBoost θ (minkowski1Equiv.symm r))) := by
    ext s
    rfl
  rw [hsimp, minkowski1Equiv.apply_symm_apply] at h2
  rw [isPhi4Sol_iff, h2]
  exact hboost

/-- Smooth global `sech` soliton profile `u(s) = √2 / cosh(s)` solving `u'' = u - u^3`. -/
noncomputable def sechProfile (s : ℝ) : ℝ :=
  Real.sqrt 2 * (Real.cosh s)⁻¹

theorem sechProfile_def (s : ℝ) : sechProfile s = Real.sqrt 2 * (Real.cosh s)⁻¹ := by
  rfl

theorem contDiff_sechProfile : ContDiff ℝ ⊤ sechProfile := by
  have hcosh : ContDiff ℝ ⊤ Real.cosh := contDiff_id.cosh
  have hne : ∀ s : ℝ, Real.cosh s ≠ 0 := fun s ↦ (Real.cosh_pos s).ne'
  rw [show sechProfile = fun s ↦ Real.sqrt 2 * (Real.cosh s)⁻¹ from funext sechProfile_def]
  exact contDiff_const.mul (hcosh.inv hne)

private theorem hasDerivAt_sechProfile (s : ℝ) :
    HasDerivAt sechProfile (-Real.sqrt 2 * Real.sinh s * (Real.cosh s ^ 2)⁻¹) s := by
  rw [show sechProfile = fun x ↦ Real.sqrt 2 * (Real.cosh x)⁻¹ from funext sechProfile_def]
  have hc := Real.hasDerivAt_cosh s
  have hinv : HasDerivAt (fun x ↦ (Real.cosh x)⁻¹) (-(Real.sinh s) / Real.cosh s ^ 2) s :=
    hc.inv (Real.cosh_pos s).ne'
  convert hinv.const_mul (Real.sqrt 2) using 1
  ring

private theorem deriv_sechProfile_eq :
    deriv sechProfile = fun s ↦ -Real.sqrt 2 * Real.sinh s * (Real.cosh s ^ 2)⁻¹ := by
  ext s
  exact (hasDerivAt_sechProfile s).deriv

theorem hasDerivAt_deriv_sechProfile (s : ℝ) :
    HasDerivAt (deriv sechProfile) (sechProfile s - sechProfile s ^ 3) s := by
  rw [deriv_sechProfile_eq]
  have hne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hpowne : Real.cosh s ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hs : HasDerivAt (fun x ↦ -Real.sqrt 2 * Real.sinh x) (-Real.sqrt 2 * Real.cosh s) s :=
    (Real.hasDerivAt_sinh s).const_mul (-Real.sqrt 2)
  have hc2 : HasDerivAt (fun x ↦ Real.cosh x ^ 2) (2 * Real.cosh s * Real.sinh s) s := by
    convert (Real.hasDerivAt_cosh s).pow 2 using 1
    ring
  have hc2inv : HasDerivAt (fun x ↦ (Real.cosh x ^ 2)⁻¹)
      (-(2 * Real.cosh s * Real.sinh s) / (Real.cosh s ^ 2) ^ 2) s := hc2.inv hpowne
  have hmul := hs.mul hc2inv
  convert hmul using 1
  have hsq : Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq s]
  rw [sechProfile_def]
  field_simp [hne]
  rw [hsq, Real.sq_sqrt (by norm_num)]
  ring

theorem differentiableAt_deriv_sechProfile (s : ℝ) :
    DifferentiableAt ℝ (deriv sechProfile) s :=
  (hasDerivAt_deriv_sechProfile s).differentiableAt

theorem deriv_deriv_sechProfile (s : ℝ) :
    deriv (deriv sechProfile) s = sechProfile s - sechProfile s ^ 3 :=
  (hasDerivAt_deriv_sechProfile s).deriv

/-- Global smooth $(1+1)$D `sech` soliton `φ(x, t) = √2 / cosh(x)` solving the $\Phi^4$ PDE
for `m = 1, c = -1`. -/
noncomputable def sechSoliton1D (p : ℝ × ℝ) : ℝ :=
  sechProfile p.1

theorem sechSoliton1D_def (p : ℝ × ℝ) : sechSoliton1D p = sechProfile p.1 := by
  rfl

theorem contDiff_sechSoliton1D : ContDiff ℝ ⊤ sechSoliton1D := by
  rw [show sechSoliton1D = fun p : ℝ × ℝ ↦ sechProfile p.1 from funext sechSoliton1D_def]
  exact contDiff_sechProfile.comp contDiff_fst

theorem phi4Residual1DR_sechSoliton1D (p : ℝ × ℝ) :
    phi4Residual1DR 1 (-1) sechSoliton1D p = 0 := by
  have hfn : sechSoliton1D = fun q : ℝ × ℝ ↦ sechProfile (ContinuousLinearMap.fst ℝ ℝ ℝ q) :=
    funext sechSoliton1D_def
  have ht1 : partialDir sechSoliton1D (0, 1) = fun _ ↦ 0 := by
    ext q
    have h := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (0, 1)) (p := q) (contDiff_sechProfile.differentiable (by simp) q.1)
    simpa [hfn] using h
  have hx1 : partialDir sechSoliton1D (1, 0) = fun q ↦ deriv sechProfile q.1 := by
    ext q
    have h := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (1, 0)) (p := q) (contDiff_sechProfile.differentiable (by simp) q.1)
    simpa [hfn] using h
  have ht2 : partialDir (partialDir sechSoliton1D (0, 1)) (0, 1) p = 0 := by
    rw [ht1]
    simp
  have hx2 : partialDir (partialDir sechSoliton1D (1, 0)) (1, 0) p =
      deriv (deriv sechProfile) p.1 := by
    rw [hx1]
    have h := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (1, 0)) (p := p) (differentiableAt_deriv_sechProfile p.1)
    simpa using h
  rw [phi4Residual1DR_def, ht2, hx2, deriv_deriv_sechProfile, sechSoliton1D_def]
  ring

/-- Galilean boost `(x, t) ↦ (x - v t, t)` referenced in Section `\label{DISCUSSION}`. -/
def galileanBoost (v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - v * p.2, p.2)

theorem galileanBoost_def (v : ℝ) (p : ℝ × ℝ) :
    galileanBoost v p = (p.1 - v * p.2, p.2) := by
  rfl

@[simp]
theorem galileanBoost_apply (v : ℝ) (p : ℝ × ℝ) :
    galileanBoost v p = (p.1 - v * p.2, p.2) := by
  rfl

/-- Galilean boosts do not preserve the Minkowski interval $t^2 - x^2$ for `v ≠ 0`. -/
theorem galileanBoost_not_preserves_interval {v : ℝ} (hv : v ≠ 0) :
    (galileanBoost v (0, 1)).2 ^ 2 - (galileanBoost v (0, 1)).1 ^ 2 ≠ (1 : ℝ) ^ 2 - 0 ^ 2 := by
  simp only [galileanBoost_apply, zero_sub, mul_one, one_pow, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero, neg_sq, ne_eq, sub_eq_self]
  exact pow_ne_zero 2 hv

private noncomputable def galileanBoostCLM (v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - v • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem galileanBoost_eq_clm (v : ℝ) : galileanBoost v = galileanBoostCLM v := by
  ext p <;> simp [galileanBoostCLM, smul_eq_mul]

/-- Exact transformation of `phi4Residual1DR` under a Galilean boost `(x, t) ↦ (x - v t, t)`. -/
theorem phi4Residual1DR_galileanBoost (v m c : ℝ) {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ (galileanBoost v p)) :
    phi4Residual1DR m c (fun q ↦ φ (galileanBoost v q)) p =
      phi4Residual1DR m c φ (galileanBoost v p) -
        2 * v * partialDir (partialDir φ (0, 1)) (1, 0) (galileanBoost v p) +
        v ^ 2 * partialDir (partialDir φ (1, 0)) (1, 0) (galileanBoost v p) := by
  rw [galileanBoost_eq_clm] at hφ ⊢
  have ht := partialDir_second_comp_clm (galileanBoostCLM v) hφ (0, 1)
  have hx := partialDir_second_comp_clm (galileanBoostCLM v) hφ (1, 0)
  have hGt : galileanBoostCLM v (0, 1) = (-v, 1) := by
    ext <;> simp [galileanBoostCLM]
  have hGx : galileanBoostCLM v (1, 0) = (1, 0) := by
    ext <;> simp [galileanBoostCLM]
  rw [hGt] at ht
  rw [hGx] at hx
  rw [partialDir_second_lin hφ (-v) 1] at ht
  rw [phi4Residual1DR_def, ht, hx, phi4Residual1DR_def]
  ring

theorem phi4Residual1DR_sechSoliton1D_galileanBoost_at_zero (v : ℝ) :
    phi4Residual1DR 1 (-1) (fun q ↦ sechSoliton1D (galileanBoost v q)) (0, 0) =
      -v ^ 2 * Real.sqrt 2 := by
  have hfn : sechSoliton1D = fun q : ℝ × ℝ ↦ sechProfile (ContinuousLinearMap.fst ℝ ℝ ℝ q) :=
    funext sechSoliton1D_def
  have h := phi4Residual1DR_galileanBoost v 1 (-1)
    (φ := sechSoliton1D) (p := (0, 0)) (contDiff_sechSoliton1D.contDiffAt.of_le (by simp))
  have h0 : galileanBoost v (0, 0) = (0, 0) := by simp
  have ht1 : partialDir sechSoliton1D (0, 1) = fun _ ↦ 0 := by
    ext q
    have hd := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (0, 1)) (p := q) (contDiff_sechProfile.differentiable (by simp) q.1)
    simpa [hfn] using hd
  have hxt : partialDir (partialDir sechSoliton1D (0, 1)) (1, 0) (0, 0) = 0 := by
    rw [ht1]
    simp
  have hx1 : partialDir sechSoliton1D (1, 0) = fun q ↦ deriv sechProfile q.1 := by
    ext q
    have hd := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (1, 0)) (p := q) (contDiff_sechProfile.differentiable (by simp) q.1)
    simpa [hfn] using hd
  have hxx : partialDir (partialDir sechSoliton1D (1, 0)) (1, 0) (0, 0) = -Real.sqrt 2 := by
    rw [hx1]
    have hcomp := partialDir_comp_linear_real (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (v := (1, 0)) (p := (0, 0)) (differentiableAt_deriv_sechProfile 0)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : deriv (deriv sechProfile) 0 = -Real.sqrt 2 := by
      rw [deriv_deriv_sechProfile, sechProfile_def, Real.cosh_zero]
      calc
        Real.sqrt 2 * (1 : ℝ)⁻¹ - (Real.sqrt 2 * (1 : ℝ)⁻¹) ^ 3
            = Real.sqrt 2 * (1 - Real.sqrt 2 ^ 2) := by ring
        _ = -Real.sqrt 2 := by rw [h2]; ring
    simpa [hval] using hcomp
  rw [h0, phi4Residual1DR_sechSoliton1D, hxt, hxx] at h
  linarith

/-- Erratum refuting the claim in Section `\label{DISCUSSION}` that the $\Phi^4$ equation is
invariant under Galilean boosts: for every `v ≠ 0`, `sechSoliton1D` is a smooth global solution
whose Galilean boost fails the PDE at `(0, 0)`. -/
theorem galileanBoost_not_phi4_symmetry {v : ℝ} (hv : v ≠ 0) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ p, phi4Residual1DR 1 (-1) φ p = 0) ∧
      phi4Residual1DR 1 (-1) (fun q ↦ φ (galileanBoost v q)) (0, 0) ≠ 0 := by
  refine ⟨sechSoliton1D, contDiff_sechSoliton1D.of_le (by simp), phi4Residual1DR_sechSoliton1D, ?_⟩
  rw [phi4Residual1DR_sechSoliton1D_galileanBoost_at_zero]
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hv)) hsqrt

end Papers.arxiv_2305_09338

end
