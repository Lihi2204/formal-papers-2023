module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15899.DGMatrix
public import Papers.arxiv_2307_15899.LawsonCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# 1dx-1dv Vlasov–Ampère Exponential DG Scheme and Discrete Poisson Conservation

Formalization of the 1dx-1dv Vlasov–Ampère semi-discrete exponential DG–FD system, the explicit
closed-form matrix exponential $\exp(t L)$, the concrete DG field-multiplication operator
$\tilde{\mathbf{E}}$, and Proposition 3 (discrete Poisson preservation for Lawson Euler and
explicit Lawson Runge–Kutta methods):

1. Block state index `VlasovAmpereIdx` and semi-discrete linear operator `vaLinearMatrix` ($L$,
   eq. (561)) coupling modal DG transport $v_j A$ on $\mathbf{f}_j$ with the projected Ampère
   current $-\Delta v\, v_j (I - \Pi)$ on $\mathbf{E}$.
2. Explicit closed-form matrix exponential `vaExpMatrix` (eq. (644)) and proof of
   `exp_vaLinearMatrix`: $\exp(t L) = \mathrm{vaExpMatrix}(t)$ for all $\Delta x \ne 0$ and
   $t \in \mathbb{R}$.
3. Local reference modal multiplication matrix `localMulMatrix`, global block-diagonal DG field
   multiplication operator `dgFieldMulMatrix` ($\tilde{\mathbf{E}}$, eq. (500)), and the
   velocity-difference nonlinearity `vaNonlinear` ($N(U)$, eq. (584)) with zero-sum conservation
   for conservative velocity difference operators (`centralDiff2`, `centralDiff4`).
4. Discrete Poisson linear invariant `vaPoissonResidual`, the exact Lawson Euler update identity
   (eq. (706)), and Proposition 3 (`proposition3_va_lawsonEuler`, `proposition3_va_lawsonRK`,
   `proposition3_va_lawsonRK_CD4`) proving preservation of
   $(A + \Pi)\mathbf{E}^n = -\Delta v \sum_j (I - \Pi)\mathbf{f}_j^n$ for all $n \in \mathbb{N}$.

## Main declarations

- `VlasovAmpereIdx`, `vaDistPart`, `vaFieldPart`, `vaState`, `vaLinearMatrix`
- `vaExpMatrix`, `exp_vaLinearMatrix`
- `localMulMatrix`, `localMulMatrix_eq_integral`, `dgFieldMulMatrix`, `vaNonlinear`,
  `sum_vaNonlinear_eq_zero`
- `vaPoissonResidual`, `vaPoissonResidual_vaLinearMatrix_eq_zero`, `vaPoissonResidual_exp_eq`
- `va_lawsonEulerStep_field_eq`, `proposition3_va_lawsonEuler`, `proposition3_va_lawsonRK`,
  `proposition3_va_lawsonRK_CD4`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 3.1: eq. `\eqref{VA_dg_1}`–`\eqref{eqn:VdiscretizationDG}`
  (L480–501), eq. `\eqref{discrete_poisson_dg}`–`\eqref{L_matrix}` (L514–594),
  eq. `\eqref{eq:Lawson}`–`\eqref{expL}` (L604–654), Proposition 3 and eq.
  `\eqref{eq:Poissoneequationpreserving}` (L659–712).
-/

namespace Papers.arxiv_2307_15899

open Matrix MeasureTheory

public section

noncomputable section

/-! ### 1. State Index, Projections, and Linear Operator `L` (eq. 561) -/

/-- State index for the 1dx-1dv Vlasov–Ampère DG–FD system: left indices correspond to the
velocity-indexed distribution blocks $\mathbf{f}_j \in \mathbb{R}^{(k+1)N_x}$ and right indices
correspond to the electric field $\mathbf{E} \in \mathbb{R}^{(k+1)N_x}$. -/
abbrev VlasovAmpereIdx (k Nx Nv : ℕ) :=
  (Fin Nv × (Fin Nx × Fin (k + 1))) ⊕ (Fin Nx × Fin (k + 1))

/-- Distribution component $\mathbf{f}_j \in \mathbb{R}^{(k+1)N_x}$ of a 1dx-1dv Vlasov–Ampère
state $U = (\vec{\mathbf{f}}, \mathbf{E})$. -/
def vaDistPart {k Nx Nv : ℕ} (U : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inl (j, p))

/-- Electric-field component $\mathbf{E} \in \mathbb{R}^{(k+1)N_x}$ of a 1dx-1dv Vlasov–Ampère
state $U = (\vec{\mathbf{f}}, \mathbf{E})$. -/
def vaFieldPart {k Nx Nv : ℕ} (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inr p)

/-- Assemble a 1dx-1dv Vlasov–Ampère state $U = (\vec{\mathbf{f}}, \mathbf{E})$ from its
distribution components and electric-field vector. -/
def vaState {k Nx Nv : ℕ} (f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (E : Fin Nx × Fin (k + 1) → ℝ) : VlasovAmpereIdx k Nx Nv → ℝ
  | Sum.inl (j, p) => f j p
  | Sum.inr p => E p

/-- Entry evaluation of `vaDistPart`. -/
@[simp]
lemma vaDistPart_apply {k Nx Nv : ℕ} (U : VlasovAmpereIdx k Nx Nv → ℝ)
    (j : Fin Nv) (p : Fin Nx × Fin (k + 1)) :
    vaDistPart U j p = U (Sum.inl (j, p)) := by
  rfl

/-- Entry evaluation of `vaFieldPart`. -/
@[simp]
lemma vaFieldPart_apply {k Nx Nv : ℕ} (U : VlasovAmpereIdx k Nx Nv → ℝ)
    (p : Fin Nx × Fin (k + 1)) :
    vaFieldPart U p = U (Sum.inr p) := by
  rfl

/-- Distribution component of `vaState`. -/
@[simp]
lemma vaDistPart_vaState {k Nx Nv : ℕ} (f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (E : Fin Nx × Fin (k + 1) → ℝ) (j : Fin Nv) :
    vaDistPart (vaState f E) j = f j := by
  rfl

/-- Electric-field component of `vaState`. -/
@[simp]
lemma vaFieldPart_vaState {k Nx Nv : ℕ} (f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (E : Fin Nx × Fin (k + 1) → ℝ) :
    vaFieldPart (vaState f E) = E := by
  rfl

/-- Reconstruction of a state from its distribution and field parts. -/
@[simp]
lemma vaState_vaDistPart_vaFieldPart {k Nx Nv : ℕ} (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaState (vaDistPart U) (vaFieldPart U) = U := by
  funext x
  rcases x with ⟨j, p⟩ | p <;> rfl

/-- Additivity of `vaDistPart`. -/
@[simp]
lemma vaDistPart_add {k Nx Nv : ℕ} (U V : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    vaDistPart (U + V) j = vaDistPart U j + vaDistPart V j := by
  rfl

/-- Additivity of `vaFieldPart`. -/
@[simp]
lemma vaFieldPart_add {k Nx Nv : ℕ} (U V : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaFieldPart (U + V) = vaFieldPart U + vaFieldPart V := by
  rfl

/-- Scalar homogeneity of `vaDistPart`. -/
@[simp]
lemma vaDistPart_smul {k Nx Nv : ℕ} (c : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    vaDistPart (c • U) j = c • vaDistPart U j := by
  rfl

/-- Scalar homogeneity of `vaFieldPart`. -/
@[simp]
lemma vaFieldPart_smul {k Nx Nv : ℕ} (c : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaFieldPart (c • U) = c • vaFieldPart U := by
  rfl

/-- Zero distribution part of the zero state. -/
@[simp]
lemma vaDistPart_zero {k Nx Nv : ℕ} (j : Fin Nv) :
    vaDistPart (0 : VlasovAmpereIdx k Nx Nv → ℝ) j = 0 := by
  rfl

/-- Zero field part of the zero state. -/
@[simp]
lemma vaFieldPart_zero {k Nx Nv : ℕ} :
    vaFieldPart (0 : VlasovAmpereIdx k Nx Nv → ℝ) = 0 := by
  rfl

/-- Extensionality for 1dx-1dv Vlasov–Ampère states via distribution and electric-field parts. -/
theorem vaState_ext {k Nx Nv : ℕ} {U V : VlasovAmpereIdx k Nx Nv → ℝ}
    (hf : ∀ j : Fin Nv, vaDistPart U j = vaDistPart V j)
    (hE : vaFieldPart U = vaFieldPart V) :
    U = V := by
  funext x
  rcases x with ⟨j, p⟩ | p
  · exact congr_fun (hf j) p
  · exact congr_fun hE p

/-- Linear block matrix $L$ of the semi-discrete 1dx-1dv Vlasov–Ampère system (eq. (561)):
diagonal transport blocks $v_j A$ on $\mathbf{f}_j$ and coupling blocks
$-\Delta v\, v_j (I - \Pi)$ in the Ampère row for $\mathbf{E}$. -/
def vaLinearMatrix (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) :
    Matrix (VlasovAmpereIdx k Nx Nv) (VlasovAmpereIdx k Nx Nv) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (j1, p1), Sum.inl (j2, p2) =>
        if j1 = j2 then v j1 * dgMatrix k Nx dx p1 p2 else 0
    | Sum.inr p1, Sum.inl (j2, p2) =>
        -(dv * v j2) * (1 - dgProjection k Nx) p1 p2
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inr _ => 0

/-- Distribution-distribution block entry of `vaLinearMatrix`. -/
@[simp]
lemma vaLinearMatrix_inl_inl (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (j1 j2 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaLinearMatrix k Nx Nv dx dv v (Sum.inl (j1, p1)) (Sum.inl (j2, p2)) =
      if j1 = j2 then v j1 * dgMatrix k Nx dx p1 p2 else 0 := by
  rfl

/-- Distribution-field block entry of `vaLinearMatrix`. -/
@[simp]
lemma vaLinearMatrix_inl_inr (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (j1 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaLinearMatrix k Nx Nv dx dv v (Sum.inl (j1, p1)) (Sum.inr p2) = 0 := by
  rfl

/-- Field-distribution block entry of `vaLinearMatrix`. -/
@[simp]
lemma vaLinearMatrix_inr_inl (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (j2 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaLinearMatrix k Nx Nv dx dv v (Sum.inr p1) (Sum.inl (j2, p2)) =
      -(dv * v j2) * (1 - dgProjection k Nx) p1 p2 := by
  rfl

/-- Field-field block entry of `vaLinearMatrix`. -/
@[simp]
lemma vaLinearMatrix_inr_inr (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaLinearMatrix k Nx Nv dx dv v (Sum.inr p1) (Sum.inr p2) = 0 := by
  rfl

/-- Action of `vaLinearMatrix` on the distribution component $\mathbf{f}_j$:
$(L U)_{\mathbf{f}_j} = v_j A \mathbf{f}_j$. -/
theorem vaDistPart_vaLinearMatrix_mulVec (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    vaDistPart (vaLinearMatrix k Nx Nv dx dv v *ᵥ U) j =
      v j • (dgMatrix k Nx dx *ᵥ vaDistPart U j) := by
  funext p
  simp only [vaDistPart_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    vaLinearMatrix_inl_inl, vaLinearMatrix_inl_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun q _ ↦ by simp [mul_assoc]
  · intro j2 _ hj2
    have hne : j ≠ j2 := Ne.symm hj2
    simp [hne]
  · simp

/-- Action of `vaLinearMatrix` on the electric-field component $\mathbf{E}$:
$(L U)_{\mathbf{E}} = -\Delta v \sum_j v_j (I - \Pi) \mathbf{f}_j$. -/
theorem vaFieldPart_vaLinearMatrix_mulVec (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaFieldPart (vaLinearMatrix k Nx Nv dx dv v *ᵥ U) =
      -(dv • ∑ j : Fin Nv, v j • ((1 - dgProjection k Nx) *ᵥ vaDistPart U j)) := by
  funext p
  simp only [vaFieldPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vaLinearMatrix_inr_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vaLinearMatrix_inr_inl, vaDistPart_apply]
  ring

/-! ### 2. Explicit Matrix Exponential `exp(t L)` (eq. 644) -/

private lemma hasDerivAt_matrix_entry {κ : Type*} [Finite κ]
    {f : ℝ → Matrix κ κ ℝ} {M' : Matrix κ κ ℝ} {t : ℝ}
    (hf : HasDerivAt f M' t) (p q : κ) :
    HasDerivAt (fun s : ℝ ↦ f s p q) (M' p q) t := by
  have : Fintype κ := Fintype.ofFinite κ
  open scoped Matrix.Norms.Operator in
  let e : Matrix κ κ ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ p q, continuous_id.matrix_elem p q⟩
  open scoped Matrix.Norms.Operator in
  exact e.hasFDerivAt.comp_hasDerivAt t hf

/-- Explicit closed-form matrix exponential $\exp(t L)$ of the 1dx-1dv Vlasov–Ampère linear
operator (eq. (644)). -/
def vaExpMatrix (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ) :
    Matrix (VlasovAmpereIdx k Nx Nv) (VlasovAmpereIdx k Nx Nv) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (j1, p1), Sum.inl (j2, p2) =>
        if j1 = j2 then NormedSpace.exp ((t * v j1) • dgMatrix k Nx dx) p1 p2 else 0
    | Sum.inr p1, Sum.inl (j2, p2) =>
        dv * ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
          (1 - NormedSpace.exp ((t * v j2) • dgMatrix k Nx dx))) p1 p2
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr p1, Sum.inr p2 =>
        (1 : Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ) p1 p2

/-- Distribution-distribution block entry of `vaExpMatrix`. -/
@[simp]
lemma vaExpMatrix_inl_inl (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ)
    (j1 j2 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaExpMatrix k Nx Nv dx dv v t (Sum.inl (j1, p1)) (Sum.inl (j2, p2)) =
      if j1 = j2 then NormedSpace.exp ((t * v j1) • dgMatrix k Nx dx) p1 p2 else 0 := by
  rfl

/-- Distribution-field block entry of `vaExpMatrix`. -/
@[simp]
lemma vaExpMatrix_inl_inr (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ)
    (j1 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaExpMatrix k Nx Nv dx dv v t (Sum.inl (j1, p1)) (Sum.inr p2) = 0 := by
  rfl

/-- Field-distribution block entry of `vaExpMatrix`. -/
@[simp]
lemma vaExpMatrix_inr_inl (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ)
    (j2 : Fin Nv) (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaExpMatrix k Nx Nv dx dv v t (Sum.inr p1) (Sum.inl (j2, p2)) =
      dv * ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
        (1 - NormedSpace.exp ((t * v j2) • dgMatrix k Nx dx))) p1 p2 := by
  rfl

/-- Field-field block entry of `vaExpMatrix`. -/
@[simp]
lemma vaExpMatrix_inr_inr (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ)
    (p1 p2 : Fin Nx × Fin (k + 1)) :
    vaExpMatrix k Nx Nv dx dv v t (Sum.inr p1) (Sum.inr p2) =
      (1 : Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ) p1 p2 := by
  rfl

/-- Action of `vaExpMatrix` on the distribution component $\mathbf{f}_j$ (eq. (615)). -/
theorem vaDistPart_vaExpMatrix_mulVec (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (t : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    vaDistPart (vaExpMatrix k Nx Nv dx dv v t *ᵥ U) j =
      NormedSpace.exp ((t * v j) • dgMatrix k Nx dx) *ᵥ vaDistPart U j := by
  funext p
  simp only [vaDistPart_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    vaExpMatrix_inl_inl, vaExpMatrix_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j2 _ hj2
    have hne : j ≠ j2 := Ne.symm hj2
    simp [hne]
  · simp

/-- Action of `vaExpMatrix` on the electric-field component $\mathbf{E}$ (eq. (639)). -/
theorem vaFieldPart_vaExpMatrix_mulVec (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (t : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaFieldPart (vaExpMatrix k Nx Nv dx dv v t *ᵥ U) =
      vaFieldPart U +
        dv • ∑ j : Fin Nv,
          ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            (1 - NormedSpace.exp ((t * v j) • dgMatrix k Nx dx))) *ᵥ vaDistPart U j := by
  funext p
  simp only [vaFieldPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vaExpMatrix_inr_inr, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, add_comm]
  congr 1
  · simp [Matrix.one_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [vaExpMatrix_inr_inl, vaDistPart_apply, mul_assoc]

/-- Initial value of `vaExpMatrix` at $t = 0$: $\mathrm{vaExpMatrix}(0) = I$. -/
theorem vaExpMatrix_zero (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ) :
    vaExpMatrix k Nx Nv dx dv v 0 = 1 := by
  ext r c
  rcases r with ⟨j1, p1⟩ | p1 <;> rcases c with ⟨j2, p2⟩ | p2
  · simp only [vaExpMatrix_inl_inl, zero_mul, zero_smul, NormedSpace.exp_zero, Matrix.one_apply,
      Sum.inl.injEq, Prod.mk.injEq]
    by_cases hj : j1 = j2
    · subst hj; simp
    · simp [hj]
  · simp
  · simp [NormedSpace.exp_zero]
  · simp [Matrix.one_apply]

/-- Closed-form matrix exponential of the 1dx-1dv Vlasov–Ampère linear operator (eq. (644)):
for every $\Delta x \ne 0$ and $t \in \mathbb{R}$, $\exp(t L) = \mathrm{vaExpMatrix}(t)$. -/
theorem exp_vaLinearMatrix {k Nx Nv : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    (dv : ℝ) (v : Fin Nv → ℝ) (t : ℝ) :
    NormedSpace.exp (t • vaLinearMatrix k Nx Nv dx dv v) =
      vaExpMatrix k Nx Nv dx dv v t := by
  symm
  refine eq_exp_smul_of_hasDerivAt (vaLinearMatrix k Nx Nv dx dv v)
    (vaExpMatrix k Nx Nv dx dv v) (vaExpMatrix_zero k Nx Nv dx dv v) (fun s ↦ ?_) t
  refine hasDerivAt_matrix_of_entries (vaExpMatrix k Nx Nv dx dv v)
    (fun u ↦ vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v u) s fun r c ↦ ?_
  open scoped Matrix.Norms.Operator in
  let A := dgMatrix k Nx dx
  let P := dgProjection k Nx
  rcases r with ⟨j1, p1⟩ | p1 <;> rcases c with ⟨j2, p2⟩ | p2
  · by_cases hj : j1 = j2
    · subst hj
      have hmul : (vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v s)
          (Sum.inl (j1, p1)) (Sum.inl (j1, p2)) =
          ((v j1 • A) * NormedSpace.exp ((s * v j1) • A)) p1 p2 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [vaLinearMatrix_inl_inl, vaLinearMatrix_inl_inr, vaExpMatrix_inl_inl,
          zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single j1]
        · simp [Matrix.mul_apply, A, mul_assoc]
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      rw [hmul]
      have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v j1) • A))
          ((v j1 • A) * NormedSpace.exp ((s * v j1) • A)) s := by
        simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v j1 • A) s
      simpa [vaExpMatrix_inl_inl, A] using hasDerivAt_matrix_entry hd p1 p2
    · have hmul : (vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v s)
          (Sum.inl (j1, p1)) (Sum.inl (j2, p2)) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [vaLinearMatrix_inl_inl, vaLinearMatrix_inl_inr, vaExpMatrix_inl_inl,
          zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases h1 : j1 = j
        · subst h1; simp [hj]
        · simp [h1]
      rw [hmul]
      simpa [vaExpMatrix_inl_inl, hj] using hasDerivAt_const s (0 : ℝ)
  · have hmul : (vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v s)
        (Sum.inl (j1, p1)) (Sum.inr p2) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp
    rw [hmul]
    simpa [vaExpMatrix_inl_inr] using hasDerivAt_const s (0 : ℝ)
  · have hmul : (vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v s)
        (Sum.inr p1) (Sum.inl (j2, p2)) =
        (dv • ((A + P)⁻¹ * -((v j2 • A) * NormedSpace.exp ((s * v j2) • A)))) p1 p2 := by
      have hinv : (A + P)⁻¹ * A = 1 - P := dgMatrix_add_dgProjection_inv_mul_dgMatrix hdx
      have hsimp : dv • ((A + P)⁻¹ * -((v j2 • A) * NormedSpace.exp ((s * v j2) • A))) =
          (-(dv * v j2)) • ((1 - P) * NormedSpace.exp ((s * v j2) • A)) := by
        rw [Matrix.mul_neg, smul_neg, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
          hinv, smul_smul, neg_smul]
      rw [hsimp, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [vaLinearMatrix_inr_inl, vaLinearMatrix_inr_inr, vaExpMatrix_inl_inl,
        zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j2]
      · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, A, P, mul_assoc]
      · intro j _ hj; simp [hj]
      · simp
    rw [hmul]
    have hd_exp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v j2) • A))
        ((v j2 • A) * NormedSpace.exp ((s * v j2) • A)) s := by
      simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v j2 • A) s
    have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - NormedSpace.exp ((u * v j2) • A))
        (-((v j2 • A) * NormedSpace.exp ((s * v j2) • A))) s :=
      hd_exp.const_sub 1
    have hd_mul : HasDerivAt
        (fun u : ℝ ↦ dv • ((A + P)⁻¹ * (1 - NormedSpace.exp ((u * v j2) • A))))
        (dv • ((A + P)⁻¹ * -((v j2 • A) * NormedSpace.exp ((s * v j2) • A)))) s :=
      (hd_sub.const_mul (A + P)⁻¹).const_smul dv
    simpa [vaExpMatrix_inr_inl, A, P, Matrix.smul_apply, smul_eq_mul] using
      hasDerivAt_matrix_entry hd_mul p1 p2
  · have hmul : (vaLinearMatrix k Nx Nv dx dv v * vaExpMatrix k Nx Nv dx dv v s)
        (Sum.inr p1) (Sum.inr p2) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp
    rw [hmul]
    simpa [vaExpMatrix_inr_inr] using
      hasDerivAt_const s ((1 : Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ) p1 p2)

/-- Invariance of the kernel projection under $\exp(\tau A)$: $\Pi \exp(\tau A) = \Pi$. -/
theorem dgProjection_mul_exp_dgMatrix (k Nx : ℕ) [NeZero Nx] (dx τ : ℝ) :
    dgProjection k Nx * NormedSpace.exp (τ • dgMatrix k Nx dx) = dgProjection k Nx := by
  open scoped Matrix.Norms.Operator in
  let A := dgMatrix k Nx dx
  let P := dgProjection k Nx
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ P * NormedSpace.exp (u • A)) 0 s := by
    intro s
    have h1 := (hasDerivAt_exp_real_smul_left A s).const_mul P
    have h0 : P * (A * NormedSpace.exp (s • A)) = 0 := by
      rw [← Matrix.mul_assoc, dgProjection_mul_dgMatrix, Matrix.zero_mul]
    rwa [h0] at h1
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) τ 0
  simpa [NormedSpace.exp_zero] using hconst

/-- Identity $(I - \Pi)(I - \exp(\tau A)) = I - \exp(\tau A)$ used in Propositions 3 and 5. -/
theorem one_sub_dgProjection_mul_one_sub_exp (k Nx : ℕ) [NeZero Nx] (dx τ : ℝ) :
    (1 - dgProjection k Nx) * (1 - NormedSpace.exp (τ • dgMatrix k Nx dx)) =
      1 - NormedSpace.exp (τ • dgMatrix k Nx dx) := by
  rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, dgProjection_mul_exp_dgMatrix,
    sub_self, sub_zero]

/-! ### 3. Concrete DG Field-Multiplication Operator `Ẽ` (eq. 500) and Nonlinearity `N(U)` -/

/-- Local reference modal multiplication matrix
$B^{\mathrm{ref}}(e) \in \mathbb{M}_{k+1,k+1}(\mathbb{R})$ associated to a cell's modal field
coefficients $e_0, \dots, e_k$, satisfying
$(B^{\mathrm{ref}}(e))_{\ell, m} = \sum_{r=0}^k e_r \int_{-1/2}^{1/2} s^{r + m + \ell}\,ds$
(so the physical cell matrix in eq. (481) is $B_i = \Delta x\, B^{\mathrm{ref}}(\mathbf{E}_i)$). -/
def localMulMatrix (k : ℕ) (e : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun l m ↦
    ∑ r : Fin (k + 1),
      e r * (((1 / 2 : ℝ) ^ (r.1 + m.1 + l.1 + 1) / ((r.1 + m.1 + l.1 + 1 : ℕ) : ℝ)) *
        (1 - (-1 : ℝ) ^ (r.1 + m.1 + l.1 + 1)))

/-- Entry formula for `localMulMatrix`. -/
@[simp]
lemma localMulMatrix_apply (k : ℕ) (e : Fin (k + 1) → ℝ) (l m : Fin (k + 1)) :
    localMulMatrix k e l m =
      ∑ r : Fin (k + 1),
        e r * (((1 / 2 : ℝ) ^ (r.1 + m.1 + l.1 + 1) / ((r.1 + m.1 + l.1 + 1 : ℕ) : ℝ)) *
          (1 - (-1 : ℝ) ^ (r.1 + m.1 + l.1 + 1))) := by
  rfl

/-- Exact reference-interval integral identity for `localMulMatrix` (eq. (481)):
$(B^{\mathrm{ref}}(e))_{\ell, m} = \sum_{r=0}^k e_r \int_{-1/2}^{1/2} s^{r + m + \ell}\,ds$. -/
theorem localMulMatrix_eq_integral (k : ℕ) (e : Fin (k + 1) → ℝ) (l m : Fin (k + 1)) :
    localMulMatrix k e l m =
      ∑ r : Fin (k + 1), e r * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), s ^ (r.1 + m.1 + l.1) := by
  rw [localMulMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [integral_pow]
  have hpow : (-1 / 2 : ℝ) ^ (r.1 + m.1 + l.1 + 1) =
      (-1 : ℝ) ^ (r.1 + m.1 + l.1 + 1) * (1 / 2 : ℝ) ^ (r.1 + m.1 + l.1 + 1) := by
    rw [← mul_pow]; norm_num
  rw [hpow]
  push_cast
  ring

/-- Symmetry of the local modal multiplication matrix $B^{\mathrm{ref}}(e)^T = B^{\mathrm{ref}}(e)$.
-/
theorem localMulMatrix_isSymm (k : ℕ) (e : Fin (k + 1) → ℝ) : (localMulMatrix k e).IsSymm := by
  ext l m
  simp only [transpose_apply, localMulMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadd : r.1 + l.1 + m.1 = r.1 + m.1 + l.1 := by omega
  rw [hadd]

/-- Additivity of `localMulMatrix` in the modal field coefficients. -/
lemma localMulMatrix_add (k : ℕ) (e1 e2 : Fin (k + 1) → ℝ) :
    localMulMatrix k (e1 + e2) = localMulMatrix k e1 + localMulMatrix k e2 := by
  ext l m
  simp [localMulMatrix_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `localMulMatrix` in the modal field coefficients. -/
lemma localMulMatrix_smul (k : ℕ) (c : ℝ) (e : Fin (k + 1) → ℝ) :
    localMulMatrix k (c • e) = c • localMulMatrix k e := by
  ext l m
  simp [localMulMatrix_apply, Finset.mul_sum, mul_assoc]

/-- Global block-diagonal DG field multiplication operator
$\tilde{\mathbf{E}} \in \mathbb{M}_{(k+1)N_x, (k+1)N_x}(\mathbb{R})$ (eq. (500)), whose
$i$-th diagonal block is $(\Delta x M)^{-1} B_i = M^{-1} B^{\mathrm{ref}}(\mathbf{E}_i)$. -/
def dgFieldMulMatrix (k Nx : ℕ) (E : Fin Nx × Fin (k + 1) → ℝ) :
    Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      ((localMassMatrix k)⁻¹ * localMulMatrix k (fun r ↦ E (p.1, r))) p.2 q.2
    else 0

/-- Entry formula for `dgFieldMulMatrix`. -/
@[simp]
lemma dgFieldMulMatrix_apply (k Nx : ℕ) (E : Fin Nx × Fin (k + 1) → ℝ)
    (p q : Fin Nx × Fin (k + 1)) :
    dgFieldMulMatrix k Nx E p q =
      if p.1 = q.1 then
        ((localMassMatrix k)⁻¹ * localMulMatrix k (fun r ↦ E (p.1, r))) p.2 q.2
      else 0 := by
  rfl

/-- Additivity of `dgFieldMulMatrix` in the DG field vector. -/
lemma dgFieldMulMatrix_add (k Nx : ℕ) (E1 E2 : Fin Nx × Fin (k + 1) → ℝ) :
    dgFieldMulMatrix k Nx (E1 + E2) = dgFieldMulMatrix k Nx E1 + dgFieldMulMatrix k Nx E2 := by
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [dgFieldMulMatrix_apply, Matrix.add_apply]
  split_ifs with hij
  · have hfun : (fun r ↦ (E1 + E2) (i, r)) = (fun r ↦ E1 (i, r)) + (fun r ↦ E2 (i, r)) := rfl
    rw [hfun, localMulMatrix_add, Matrix.mul_add, Matrix.add_apply]
  · simp

/-- Scalar homogeneity of `dgFieldMulMatrix` in the DG field vector. -/
lemma dgFieldMulMatrix_smul (k Nx : ℕ) (c : ℝ) (E : Fin Nx × Fin (k + 1) → ℝ) :
    dgFieldMulMatrix k Nx (c • E) = c • dgFieldMulMatrix k Nx E := by
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [dgFieldMulMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · have hfun : (fun r ↦ (c • E) (i, r)) = c • (fun r ↦ E (i, r)) := rfl
    rw [hfun, localMulMatrix_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · simp

/-- Mass-matrix identity $\mathcal{M} \tilde{\mathbf{E}} = \mathrm{blkdiag}(B^{\mathrm{ref}}_i)$,
matching eq. (477) and eq. (500). -/
theorem globalMassMatrix_mul_dgFieldMulMatrix (k Nx : ℕ) (E : Fin Nx × Fin (k + 1) → ℝ)
    (i j : Fin Nx) (l m : Fin (k + 1)) :
    (globalMassMatrix k Nx * dgFieldMulMatrix k Nx E) (i, l) (j, m) =
      if i = j then localMulMatrix k (fun r ↦ E (i, r)) l m else 0 := by
  have hdet : IsUnit (localMassMatrix k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_localMassMatrix k)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [globalMassMatrix_def, kroneckerMap_apply, Matrix.one_apply, dgFieldMulMatrix_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      have hmul : (localMassMatrix k *
          ((localMassMatrix k)⁻¹ * localMulMatrix k (fun r ↦ E (i, r)))) l m =
          localMulMatrix k (fun r ↦ E (i, r)) l m := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul]
      simpa [Matrix.mul_apply] using hmul
    · simp [hij]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
  · simp

/-- Nonlinear term $N(U)$ of the semi-discrete 1dx-1dv Vlasov–Ampère system (eq. (584)) for a
velocity finite-difference operator `velDiff`:
$N(U)_{\mathbf{f}_j} = -\tilde{\mathbf{E}} (\mathcal{D} \mathbf{f})_j$ and
$N(U)_{\mathbf{E}} = 0$. -/
def vaNonlinear (k Nx Nv : ℕ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) : VlasovAmpereIdx k Nx Nv → ℝ :=
  vaState
    (fun j ↦ -(dgFieldMulMatrix k Nx (vaFieldPart U) *ᵥ velDiff (vaDistPart U) j))
    0

/-- Distribution component of `vaNonlinear`. -/
@[simp]
lemma vaDistPart_vaNonlinear (k Nx Nv : ℕ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) (j : Fin Nv) :
    vaDistPart (vaNonlinear k Nx Nv velDiff U) j =
      -(dgFieldMulMatrix k Nx (vaFieldPart U) *ᵥ velDiff (vaDistPart U) j) := by
  rfl

/-- Electric-field component of `vaNonlinear` vanishes identically. -/
@[simp]
lemma vaFieldPart_vaNonlinear (k Nx Nv : ℕ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaFieldPart (vaNonlinear k Nx Nv velDiff U) = 0 := by
  rfl

/-- Velocity-sum conservation of `vaNonlinear`: for any conservative velocity difference operator
satisfying $\sum_j (\mathcal{D} f)_j = 0$, the distribution components of $N(U)$ sum to zero. -/
theorem sum_vaNonlinear_eq_zero (k Nx Nv : ℕ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (hcons : ∀ f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ, ∑ j : Fin Nv, velDiff f j = 0)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    ∑ j : Fin Nv, vaDistPart (vaNonlinear k Nx Nv velDiff U) j = 0 := by
  simp only [vaDistPart_vaNonlinear, Finset.sum_neg_distrib]
  have hlin : ∑ j : Fin Nv, dgFieldMulMatrix k Nx (vaFieldPart U) *ᵥ velDiff (vaDistPart U) j =
      dgFieldMulMatrix k Nx (vaFieldPart U) *ᵥ ∑ j : Fin Nv, velDiff (vaDistPart U) j := by
    symm
    exact map_sum (Matrix.mulVecLin (dgFieldMulMatrix k Nx (vaFieldPart U))) _ _
  rw [hlin, hcons, Matrix.mulVec_zero, neg_zero]

/-- Specialization of `sum_vaNonlinear_eq_zero` to second-order centered differences
`centralDiff2`. -/
theorem sum_vaNonlinear_centralDiff2 (k Nx Nv : ℕ) [NeZero Nv] (dv : ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    ∑ j : Fin Nv, vaDistPart (vaNonlinear k Nx Nv (centralDiff2 dv) U) j = 0 :=
  sum_vaNonlinear_eq_zero k Nx Nv (centralDiff2 dv) (sum_centralDiff2 dv) U

/-- Specialization of `sum_vaNonlinear_eq_zero` to fourth-order centered differences
`centralDiff4` (CD4). -/
theorem sum_vaNonlinear_centralDiff4 (k Nx Nv : ℕ) [NeZero Nv] (dv : ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    ∑ j : Fin Nv, vaDistPart (vaNonlinear k Nx Nv (centralDiff4 dv) U) j = 0 :=
  sum_vaNonlinear_eq_zero k Nx Nv (centralDiff4 dv) (sum_centralDiff4 dv) U

/-! ### 4. Proposition 3: Discrete Poisson Preservation (L659–712) -/

/-- Discrete Poisson residual linear functional
$\Phi_{\mathrm{VA}}(U) = (A + \Pi)\mathbf{E} + \Delta v \sum_j (I - \Pi)\mathbf{f}_j$. -/
def vaPoissonResidual (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) :
    (VlasovAmpereIdx k Nx Nv → ℝ) →ₗ[ℝ] (Fin Nx × Fin (k + 1) → ℝ) where
  toFun U :=
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U +
      dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j
  map_add' U V := by
    simp only [vaFieldPart_add, vaDistPart_add, Matrix.mulVec_add, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r U := by
    simp only [vaFieldPart_smul, vaDistPart_smul, Matrix.mulVec_smul, ← Finset.smul_sum,
      smul_comm dv r, smul_add, RingHom.id_apply]

/-- Evaluation formula for `vaPoissonResidual`. -/
@[simp]
lemma vaPoissonResidual_apply (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaPoissonResidual k Nx Nv dx dv U =
      (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U +
        dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j := by
  rfl

/-- Equivalence between vanishing of `vaPoissonResidual` and the discrete Poisson equation
$(A + \Pi)\mathbf{E} = -\Delta v \sum_j (I - \Pi)\mathbf{f}_j$ (eq. (516) / Prop. 3). -/
theorem vaPoissonResidual_eq_zero_iff (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaPoissonResidual k Nx Nv dx dv U = 0 ↔
      (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U =
        -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j) := by
  rw [vaPoissonResidual_apply, add_eq_zero_iff_eq_neg]

/-- The discrete Poisson residual annihilates the Vlasov–Ampère linear operator:
$\Phi_{\mathrm{VA}}(L U) = 0$ for all $U$. -/
theorem vaPoissonResidual_vaLinearMatrix_eq_zero (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (v : Fin Nv → ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaPoissonResidual k Nx Nv dx dv (vaLinearMatrix k Nx Nv dx dv v *ᵥ U) = 0 := by
  rw [vaPoissonResidual_apply, vaFieldPart_vaLinearMatrix_mulVec]
  simp only [vaDistPart_vaLinearMatrix_mulVec]
  have h1 : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
      (-(dv • ∑ j : Fin Nv, v j • ((1 - dgProjection k Nx) *ᵥ vaDistPart U j))) =
      -(dv • ∑ j : Fin Nv, v j • (dgMatrix k Nx dx *ᵥ vaDistPart U j)) := by
    have hlin : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
        ∑ j : Fin Nv, v j • ((1 - dgProjection k Nx) *ᵥ vaDistPart U j) =
        ∑ j : Fin Nv, (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
          (v j • ((1 - dgProjection k Nx) *ᵥ vaDistPart U j)) :=
      map_sum (Matrix.mulVecLin (dgMatrix k Nx dx + dgProjection k Nx)) _ _
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hlin]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_mulVec, dgMatrix_add_dgProjection_mul_one_sub]
  have h2 : ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ (v j • (dgMatrix k Nx dx *ᵥ vaDistPart U j)) =
      ∑ j : Fin Nv, v j • (dgMatrix k Nx dx *ᵥ vaDistPart U j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_mulVec, Matrix.sub_mul, one_mul, dgProjection_mul_dgMatrix,
      sub_zero]
  rw [h1, h2, neg_add_cancel]

/-- Invariance of the discrete Poisson residual under the exact linear flow $\exp(t L)$:
$\Phi_{\mathrm{VA}}(\exp(t L) U) = \Phi_{\mathrm{VA}}(U)$. -/
theorem vaPoissonResidual_exp_eq (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (t : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaPoissonResidual k Nx Nv dx dv (NormedSpace.exp (t • vaLinearMatrix k Nx Nv dx dv v) *ᵥ U) =
      vaPoissonResidual k Nx Nv dx dv U :=
  linear_invariant_exp_smul (vaLinearMatrix k Nx Nv dx dv v)
    (vaPoissonResidual k Nx Nv dx dv)
    (vaPoissonResidual_vaLinearMatrix_eq_zero k Nx Nv dx dv v) t U

/-- Any state increment with zero electric field and zero velocity-summed distribution lies in
the kernel of `vaPoissonResidual`. -/
theorem vaPoissonResidual_eq_zero_of_sum_eq_zero (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (V : VlasovAmpereIdx k Nx Nv → ℝ)
    (hE : vaFieldPart V = 0)
    (hf : ∑ j : Fin Nv, vaDistPart V j = 0) :
    vaPoissonResidual k Nx Nv dx dv V = 0 := by
  rw [vaPoissonResidual_apply, hE, Matrix.mulVec_zero, zero_add]
  have hsum : ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart V j =
      (1 - dgProjection k Nx) *ᵥ ∑ j : Fin Nv, vaDistPart V j := by
    symm
    exact map_sum (Matrix.mulVecLin (1 - dgProjection k Nx)) _ _
  rw [hsum, hf, Matrix.mulVec_zero, smul_zero]

/-- For any conservative velocity difference operator, `vaPoissonResidual` annihilates
`vaNonlinear`. -/
theorem vaPoissonResidual_vaNonlinear_eq_zero (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (hcons : ∀ f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ, ∑ j : Fin Nv, velDiff f j = 0)
    (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    vaPoissonResidual k Nx Nv dx dv (vaNonlinear k Nx Nv velDiff U) = 0 :=
  vaPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv dx dv _
    (vaFieldPart_vaNonlinear k Nx Nv velDiff U)
    (sum_vaNonlinear_eq_zero k Nx Nv velDiff hcons U)

/-- Exact electric-field update formula (eq. (706)) for one step of the Lawson Euler scheme with
any conservative nonlinearity $N$:
$\mathbf{E}^{n+1} = \mathbf{E}^n + \Delta v (A + \Pi)^{-1} \sum_j
((I - \Pi)\mathbf{f}_j^n - (I - \Pi)\mathbf{f}_j^{n+1})$. -/
theorem va_lawsonEulerStep_field_eq {k Nx Nv : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    (dv : ℝ) (v : Fin Nv → ℝ)
    (N : (VlasovAmpereIdx k Nx Nv → ℝ) → (VlasovAmpereIdx k Nx Nv → ℝ))
    (hN_field : ∀ U, vaFieldPart (N U) = 0)
    (hN_sum : ∀ U, ∑ j : Fin Nv, vaDistPart (N U) j = 0)
    (dt : ℝ) (U : VlasovAmpereIdx k Nx Nv → ℝ) :
    let U' := lawsonEulerStep (vaLinearMatrix k Nx Nv dx dv v) N dt U
    vaFieldPart U' = vaFieldPart U +
      dv • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
        ∑ j : Fin Nv, ((1 - dgProjection k Nx) *ᵥ vaDistPart U j -
          (1 - dgProjection k Nx) *ᵥ vaDistPart U' j)) := by
  intro U'
  have hΦN : ∀ V, vaPoissonResidual k Nx Nv dx dv (N V) = 0 := fun V ↦
    vaPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv dx dv (N V) (hN_field V) (hN_sum V)
  have hpres : vaPoissonResidual k Nx Nv dx dv U' = vaPoissonResidual k Nx Nv dx dv U := by
    have h1 := lawsonEulerIter_preserves_invariant (vaLinearMatrix k Nx Nv dx dv v) N
      (vaPoissonResidual k Nx Nv dx dv)
      (vaPoissonResidual_vaLinearMatrix_eq_zero k Nx Nv dx dv v) hΦN dt U 1
    simpa [lawsonEulerIter_succ, lawsonEulerIter_zero] using h1
  have hdiff : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ (vaFieldPart U' - vaFieldPart U) =
      dv • ∑ j : Fin Nv, ((1 - dgProjection k Nx) *ᵥ vaDistPart U j -
        (1 - dgProjection k Nx) *ᵥ vaDistPart U' j) := by
    rw [Matrix.mulVec_sub, Finset.sum_sub_distrib, smul_sub]
    rw [vaPoissonResidual_apply, vaPoissonResidual_apply] at hpres
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hpres, add_sub_cancel_left])
  have hdet : IsUnit (dgMatrix k Nx dx + dgProjection k Nx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection hdx)
  have hsub : vaFieldPart U' - vaFieldPart U =
      dv • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
        ∑ j : Fin Nv, ((1 - dgProjection k Nx) *ᵥ vaDistPart U j -
          (1 - dgProjection k Nx) *ᵥ vaDistPart U' j)) := by
    calc vaFieldPart U' - vaFieldPart U
        = ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            (dgMatrix k Nx dx + dgProjection k Nx)) *ᵥ (vaFieldPart U' - vaFieldPart U) := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      _ = (dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
            ((dgMatrix k Nx dx + dgProjection k Nx) *ᵥ (vaFieldPart U' - vaFieldPart U)) := by
          rw [mulVec_mulVec]
      _ = dv • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
            ∑ j : Fin Nv, ((1 - dgProjection k Nx) *ᵥ vaDistPart U j -
              (1 - dgProjection k Nx) *ᵥ vaDistPart U' j)) := by
          rw [hdiff, Matrix.mulVec_smul]
  exact eq_add_of_sub_eq' hsub

/-- Proposition 3 (first-order Lawson Euler, L659–712): for any conservative nonlinearity $N$,
the exponential DG Lawson Euler scheme preserves the discrete Poisson equation
$(A + \Pi)\mathbf{E}^n = -\Delta v \sum_j (I - \Pi)\mathbf{f}_j^n$ for all $n \in \mathbb{N}$
whenever it holds at $n = 0$. -/
theorem proposition3_va_lawsonEuler (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (N : (VlasovAmpereIdx k Nx Nv → ℝ) → (VlasovAmpereIdx k Nx Nv → ℝ))
    (hN_field : ∀ U, vaFieldPart (N U) = 0)
    (hN_sum : ∀ U, ∑ j : Fin Nv, vaDistPart (N U) j = 0)
    (dt : ℝ) (U₀ : VlasovAmpereIdx k Nx Nv → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j))
    (n : ℕ) :
    let Un := lawsonEulerIter (vaLinearMatrix k Nx Nv dx dv v) N dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart Un =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart Un j) := by
  intro Un
  rw [← vaPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, vaPoissonResidual k Nx Nv dx dv (N V) = 0 := fun V ↦
    vaPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv dx dv (N V) (hN_field V) (hN_sum V)
  rw [lawsonEulerIter_preserves_invariant (vaLinearMatrix k Nx Nv dx dv v) N
    (vaPoissonResidual k Nx Nv dx dv)
    (vaPoissonResidual_vaLinearMatrix_eq_zero k Nx Nv dx dv v) hΦN dt U₀ n]
  exact (vaPoissonResidual_eq_zero_iff k Nx Nv dx dv U₀).mpr hinit

/-- Proposition 3 (general explicit Lawson Runge–Kutta, L659–712): for any $s$-stage
`ButcherTableau` $T$ and any conservative nonlinearity $N$, the explicit Lawson–RK exponential DG
scheme preserves the discrete Poisson equation
$(A + \Pi)\mathbf{E}^n = -\Delta v \sum_j (I - \Pi)\mathbf{f}_j^n$ for all $n \in \mathbb{N}$. -/
theorem proposition3_va_lawsonRK {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (N : (VlasovAmpereIdx k Nx Nv → ℝ) → (VlasovAmpereIdx k Nx Nv → ℝ))
    (hN_field : ∀ U, vaFieldPart (N U) = 0)
    (hN_sum : ∀ U, ∑ j : Fin Nv, vaDistPart (N U) j = 0)
    (dt : ℝ) (U₀ : VlasovAmpereIdx k Nx Nv → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j))
    (n : ℕ) :
    let Un := lawsonRKIter T (vaLinearMatrix k Nx Nv dx dv v) N dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart Un =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart Un j) := by
  intro Un
  rw [← vaPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, vaPoissonResidual k Nx Nv dx dv (N V) = 0 := fun V ↦
    vaPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv dx dv (N V) (hN_field V) (hN_sum V)
  rw [lawsonRKIter_preserves_invariant T (vaLinearMatrix k Nx Nv dx dv v) N
    (vaPoissonResidual k Nx Nv dx dv)
    (vaPoissonResidual_vaLinearMatrix_eq_zero k Nx Nv dx dv v) hΦN dt U₀ n]
  exact (vaPoissonResidual_eq_zero_iff k Nx Nv dx dv U₀).mpr hinit

/-- Proposition 3 instantiated with the concrete DG field-multiplication nonlinearity `vaNonlinear`
and an arbitrary conservative velocity difference operator `velDiff`. -/
theorem proposition3_va_lawsonRK_nonlinear {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (velDiff : (Fin Nv → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv → Fin Nx × Fin (k + 1) → ℝ)
    (hcons : ∀ f : Fin Nv → Fin Nx × Fin (k + 1) → ℝ, ∑ j : Fin Nv, velDiff f j = 0)
    (dt : ℝ) (U₀ : VlasovAmpereIdx k Nx Nv → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j))
    (n : ℕ) :
    let Un := lawsonRKIter T (vaLinearMatrix k Nx Nv dx dv v)
      (vaNonlinear k Nx Nv velDiff) dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart Un =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart Un j) :=
  proposition3_va_lawsonRK T k Nx Nv dx dv v (vaNonlinear k Nx Nv velDiff)
    (vaFieldPart_vaNonlinear k Nx Nv velDiff)
    (sum_vaNonlinear_eq_zero k Nx Nv velDiff hcons) dt U₀ hinit n

/-- Proposition 3 concretely instantiated with the fourth-order centered finite difference
operator `centralDiff4` (CD4) and any explicit Lawson Runge–Kutta `ButcherTableau`. -/
theorem proposition3_va_lawsonRK_CD4 {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv : ℕ) [NeZero Nx] [NeZero Nv] (dx dv : ℝ) (v : Fin Nv → ℝ)
    (dt : ℝ) (U₀ : VlasovAmpereIdx k Nx Nv → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j))
    (n : ℕ) :
    let Un := lawsonRKIter T (vaLinearMatrix k Nx Nv dx dv v)
      (vaNonlinear k Nx Nv (centralDiff4 dv)) dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart Un =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart Un j) :=
  proposition3_va_lawsonRK_nonlinear T k Nx Nv dx dv v (centralDiff4 dv)
    (sum_centralDiff4 dv) dt U₀ hinit n

/-- Zero-projection consequence (L510): any state satisfying the discrete Poisson equation
$(A + \Pi)\mathbf{E} = -\Delta v \sum_j (I - \Pi)\mathbf{f}_j$ automatically satisfies
$\Pi \mathbf{E} = 0$. -/
theorem vaPoisson_implies_dgProjection_field_eq_zero (k Nx Nv : ℕ) [NeZero Nx] (dx dv : ℝ)
    (U : VlasovAmpereIdx k Nx Nv → ℝ)
    (hP : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j)) :
    dgProjection k Nx *ᵥ vaFieldPart U = 0 := by
  have hlhs : dgProjection k Nx *ᵥ ((dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U) =
      dgProjection k Nx *ᵥ vaFieldPart U := by
    rw [mulVec_mulVec, Matrix.mul_add, dgProjection_mul_dgMatrix, dgProjection_mul_self, zero_add]
  have hrhs : dgProjection k Nx *ᵥ
      (-(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j)) = 0 := by
    have hlin : dgProjection k Nx *ᵥ
        ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U j =
        ∑ j : Fin Nv, dgProjection k Nx *ᵥ ((1 - dgProjection k Nx) *ᵥ vaDistPart U j) :=
      map_sum (Matrix.mulVecLin (dgProjection k Nx)) _ _
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hlin]
    have hzero : ∀ j : Fin Nv,
        dgProjection k Nx *ᵥ ((1 - dgProjection k Nx) *ᵥ vaDistPart U j) = 0 := by
      intro j
      rw [mulVec_mulVec, Matrix.mul_sub, mul_one, dgProjection_mul_self, sub_self,
        Matrix.zero_mulVec]
    simp [hzero]
  rw [← hlhs, hP, hrhs]

/-- Exact discrete Poisson initial-data solver (eq. (516)): for any $\Delta x \ne 0$ and any
initial distribution $\mathbf{f}^0$, the constructed initial state $U_0 = (\mathbf{f}^0,
-\Delta v (A + \Pi)^{-1}\sum_j (I - \Pi)\mathbf{f}_j^0)$ satisfies the discrete Poisson
hypothesis of Proposition 3 together with $\Pi \mathbf{E}^0 = 0$. -/
theorem vaPoisson_initial_exists {k Nx Nv : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0) (dv : ℝ)
    (f₀ : Fin Nv → Fin Nx × Fin (k + 1) → ℝ) :
    let E₀ := -(dv • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
      ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ f₀ j))
    let U₀ := vaState f₀ E₀
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j) ∧
      dgProjection k Nx *ᵥ vaFieldPart U₀ = 0 := by
  intro E₀ U₀
  have hdet : IsUnit (dgMatrix k Nx dx + dgProjection k Nx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection hdx)
  have hP : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vaFieldPart U₀ =
      -(dv • ∑ j : Fin Nv, (1 - dgProjection k Nx) *ᵥ vaDistPart U₀ j) := by
    simp only [U₀, E₀, vaFieldPart_vaState, vaDistPart_vaState, Matrix.mulVec_neg,
      Matrix.mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  exact ⟨hP, vaPoisson_implies_dgProjection_field_eq_zero k Nx Nv dx dv U₀ hP⟩

end

end

end Papers.arxiv_2307_15899
