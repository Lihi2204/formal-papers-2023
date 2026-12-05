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
public import Papers.arxiv_2307_15899.VlasovAmpere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# 1dx-2dv Vlasov–Maxwell Exponential DG Scheme, Exact Exponential, and Discrete Poisson Conservation

Formalization of the 1dx-2dv Vlasov–Maxwell semi-discrete exponential DG–FD scheme, the
closed-form matrix exponential (Proposition 4), the concrete Lorentz-force DG–FD nonlinearity,
and discrete Poisson conservation (Proposition 5):

1. Block state index `VM1D2VIdx` and linear operator `vm1D2VLinearMatrix` ($L$, eq. (815)) acting
   on $U = (\vec{\mathbf{f}}, \mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)^T$.
2. Homogeneous $3 \times 3$ Maxwell block exponential `exp_homogeneousMaxwell1D` (L914–929),
   coupling matrices `vmAlpha` ($\alpha_{j_1}$) and `vmBeta` ($\beta_{j_1}$) with exact ODE
   derivatives, and Proposition 4 (`proposition4_exp_vm1D2V`, L854–1093) establishing the exact
   closed-form formula for $\exp(\Delta t\, L)$ whenever $\Delta x \ne 0$ and
   $v_{1, j_1} \ne \pm 1$.
3. Concrete 1dx-2dv Lorentz-force DG–FD nonlinearity `vm1D2VNonlinear` representing
   $-(\mathbf{E}_1 + v_2 \mathbf{B})\mathcal{D}_{v_1}\mathbf{f}
   - (\mathbf{E}_2 - v_1 \mathbf{B})\mathcal{D}_{v_2}\mathbf{f}$ via `dgFieldMulMatrix`, with
   exact velocity-sum conservation `sum_vm1D2VNonlinear_eq_zero`.
4. Discrete Poisson linear invariant `vm1D2VPoissonResidual`, the exact Lawson Euler update
   identity (eq. (1129)), and Proposition 5 (`proposition5_vm1D2V_lawsonEuler`,
   `proposition5_vm1D2V_lawsonRK`, `proposition5_vm1D2V_lawsonRK_CD4`) proving preservation of
   $(A + \Pi)\mathbf{E}_1^n = -\Delta v_1 \Delta v_2 \sum_{j_1, j_2}
   (I - \Pi)\mathbf{f}_{j_1,j_2}^n$.

## Main declarations

- `VM1D2VIdx`, `vm1D2VDistPart`, `vm1D2VBPart`, `vm1D2VE2Part`, `vm1D2VE1Part`, `vm1D2VState`,
  `vm1D2VLinearMatrix`
- `homogeneousMaxwell1DMatrix`, `homogeneousMaxwell1DExp`, `exp_homogeneousMaxwell1D`
- `vmAlpha`, `vmBeta`, `vmAlpha_zero`, `vmBeta_zero`, `hasDerivAt_vmAlpha`, `hasDerivAt_vmBeta`
- `vm1D2VExpMatrix`, `proposition4_exp_vm1D2V`
- `vm1D2VNonlinear`, `sum_vm1D2VNonlinear_eq_zero`
- `vm1D2VPoissonResidual`, `vm1D2VPoissonResidual_linear_eq_zero`, `vm1D2V_lawsonEulerStep_E1_eq`
- `proposition5_vm1D2V_lawsonEuler`, `proposition5_vm1D2V_lawsonRK`,
  `proposition5_vm1D2V_lawsonRK_CD4`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 3.2: eq. `\eqref{eq:model}`–`\eqref{L_matrix2D}` (L725–844),
  eq. `\eqref{expo_DG_1}` and Proposition 4 (`\label{prop_expo_2dv}`, L846–1093),
  Proposition 5 and eq. (1129) (L1098–1135).
-/

namespace Papers.arxiv_2307_15899

open Matrix

public section

noncomputable section

private lemma hasDerivAt_matrix_entry_vm {κ : Type*} [Finite κ]
    {f : ℝ → Matrix κ κ ℝ} {M' : Matrix κ κ ℝ} {t : ℝ}
    (hf : HasDerivAt f M' t) (p q : κ) :
    HasDerivAt (fun s : ℝ ↦ f s p q) (M' p q) t := by
  have : Fintype κ := Fintype.ofFinite κ
  open scoped Matrix.Norms.Operator in
  let e : Matrix κ κ ℝ →L[ℝ] ℝ :=
    ⟨Matrix.entryLinearMap ℝ ℝ p q, continuous_id.matrix_elem p q⟩
  open scoped Matrix.Norms.Operator in
  exact e.hasFDerivAt.comp_hasDerivAt t hf

/-! ### 1. State Index, Projections, and Linear Operator `L` (eq. 815) -/

/-- State index for the 1dx-2dv Vlasov–Maxwell DG–FD system (L790–799): left indices correspond
to velocity-indexed distribution blocks $\mathbf{f}_{j_2, j_1} \in \mathbb{R}^{(k+1)N_x}$, and
right indices `0, 1, 2` correspond to $(\mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)$. -/
abbrev VM1D2VIdx (k Nx Nv1 Nv2 : ℕ) :=
  ((Fin Nv2 × Fin Nv1) × (Fin Nx × Fin (k + 1))) ⊕ (Fin 3 × (Fin Nx × Fin (k + 1)))

/-- Distribution component $\mathbf{f}_{j_2, j_1} \in \mathbb{R}^{(k+1)N_x}$ of a 1dx-2dv
Vlasov–Maxwell state $U = (\vec{\mathbf{f}}, \mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)$. -/
def vm1D2VDistPart {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (j : Fin Nv2 × Fin Nv1) : Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inl (j, p))

/-- Magnetic-field component $\mathbf{B} \in \mathbb{R}^{(k+1)N_x}$ (field index `0`). -/
def vm1D2VBPart {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inr (0, p))

/-- Transverse electric-field component $\mathbf{E}_2 \in \mathbb{R}^{(k+1)N_x}$ (field index `1`).
-/
def vm1D2VE2Part {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inr (1, p))

/-- Longitudinal electric-field component $\mathbf{E}_1 \in \mathbb{R}^{(k+1)N_x}$ (field index
`2`). -/
def vm1D2VE1Part {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    Fin Nx × Fin (k + 1) → ℝ :=
  fun p ↦ U (Sum.inr (2, p))

/-- Assemble a 1dx-2dv Vlasov–Maxwell state
$U = (\vec{\mathbf{f}}, \mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)$ from its block components. -/
def vm1D2VState {k Nx Nv1 Nv2 : ℕ}
    (f : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B E2 E1 : Fin Nx × Fin (k + 1) → ℝ) : VM1D2VIdx k Nx Nv1 Nv2 → ℝ
  | Sum.inl (j, p) => f j p
  | Sum.inr (⟨0, _⟩, p) => B p
  | Sum.inr (⟨1, _⟩, p) => E2 p
  | Sum.inr (⟨2, _⟩, p) => E1 p

/-- Entry evaluation of `vm1D2VDistPart`. -/
@[simp]
lemma vm1D2VDistPart_apply {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (j : Fin Nv2 × Fin Nv1) (p : Fin Nx × Fin (k + 1)) :
    vm1D2VDistPart U j p = U (Sum.inl (j, p)) := by
  rfl

/-- Entry evaluation of `vm1D2VBPart`. -/
@[simp]
lemma vm1D2VBPart_apply {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (p : Fin Nx × Fin (k + 1)) :
    vm1D2VBPart U p = U (Sum.inr (0, p)) := by
  rfl

/-- Entry evaluation of `vm1D2VE2Part`. -/
@[simp]
lemma vm1D2VE2Part_apply {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (p : Fin Nx × Fin (k + 1)) :
    vm1D2VE2Part U p = U (Sum.inr (1, p)) := by
  rfl

/-- Entry evaluation of `vm1D2VE1Part`. -/
@[simp]
lemma vm1D2VE1Part_apply {k Nx Nv1 Nv2 : ℕ} (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (p : Fin Nx × Fin (k + 1)) :
    vm1D2VE1Part U p = U (Sum.inr (2, p)) := by
  rfl

/-- Distribution component of `vm1D2VState`. -/
@[simp]
lemma vm1D2VDistPart_vm1D2VState {k Nx Nv1 Nv2 : ℕ}
    (f : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B E2 E1 : Fin Nx × Fin (k + 1) → ℝ) (j : Fin Nv2 × Fin Nv1) :
    vm1D2VDistPart (vm1D2VState f B E2 E1) j = f j := by
  rfl

/-- Magnetic-field component of `vm1D2VState`. -/
@[simp]
lemma vm1D2VBPart_vm1D2VState {k Nx Nv1 Nv2 : ℕ}
    (f : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B E2 E1 : Fin Nx × Fin (k + 1) → ℝ) :
    vm1D2VBPart (vm1D2VState f B E2 E1) = B := by
  rfl

/-- Transverse electric-field component of `vm1D2VState`. -/
@[simp]
lemma vm1D2VE2Part_vm1D2VState {k Nx Nv1 Nv2 : ℕ}
    (f : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B E2 E1 : Fin Nx × Fin (k + 1) → ℝ) :
    vm1D2VE2Part (vm1D2VState f B E2 E1) = E2 := by
  rfl

/-- Longitudinal electric-field component of `vm1D2VState`. -/
@[simp]
lemma vm1D2VE1Part_vm1D2VState {k Nx Nv1 Nv2 : ℕ}
    (f : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B E2 E1 : Fin Nx × Fin (k + 1) → ℝ) :
    vm1D2VE1Part (vm1D2VState f B E2 E1) = E1 := by
  rfl

/-- Additivity of `vm1D2VDistPart`. -/
@[simp]
lemma vm1D2VDistPart_add {k Nx Nv1 Nv2 : ℕ} (U V : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (j : Fin Nv2 × Fin Nv1) :
    vm1D2VDistPart (U + V) j = vm1D2VDistPart U j + vm1D2VDistPart V j := by
  rfl

/-- Additivity of `vm1D2VE1Part`. -/
@[simp]
lemma vm1D2VE1Part_add {k Nx Nv1 Nv2 : ℕ} (U V : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE1Part (U + V) = vm1D2VE1Part U + vm1D2VE1Part V := by
  rfl

/-- Scalar homogeneity of `vm1D2VDistPart`. -/
@[simp]
lemma vm1D2VDistPart_smul {k Nx Nv1 Nv2 : ℕ} (c : ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (j : Fin Nv2 × Fin Nv1) :
    vm1D2VDistPart (c • U) j = c • vm1D2VDistPart U j := by
  rfl

/-- Scalar homogeneity of `vm1D2VE1Part`. -/
@[simp]
lemma vm1D2VE1Part_smul {k Nx Nv1 Nv2 : ℕ} (c : ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE1Part (c • U) = c • vm1D2VE1Part U := by
  rfl

/-- Linear block matrix $L$ of the semi-discrete 1dx-2dv Vlasov–Maxwell system (eq. (815)):
transport blocks $v_{1,j_1} A$ on $\mathbf{f}_{j_2,j_1}$, Maxwell curl couplings $A$ between
$\mathbf{B}$ and $\mathbf{E}_2$, and projected currents $\mathcal{E}_{2,j_2}$ and
$\mathcal{E}_1$ on $\mathbf{E}_2$ and $\mathbf{E}_1$. -/
def vm1D2VLinearMatrix (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) :
    Matrix (VM1D2VIdx k Nx Nv1 Nv2) (VM1D2VIdx k Nx Nv1 Nv2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl ((j2, j1), p), Sum.inl ((j2', j1'), q) =>
        if j2 = j2' ∧ j1 = j1' then v1 j1 * dgMatrix k Nx dx p q else 0
    | Sum.inr (⟨0, _⟩, p), Sum.inr (⟨1, _⟩, q) => dgMatrix k Nx dx p q
    | Sum.inr (⟨1, _⟩, p), Sum.inr (⟨0, _⟩, q) => dgMatrix k Nx dx p q
    | Sum.inr (⟨1, _⟩, p), Sum.inl ((j2, _), q) =>
        -(dv1 * dv2 * v2 j2) * (1 - dgProjection k Nx) p q
    | Sum.inr (⟨2, _⟩, p), Sum.inl ((_, j1), q) =>
        -(dv1 * dv2 * v1 j1) * (1 - dgProjection k Nx) p q
    | _, _ => 0

/-- Distribution-distribution block entry of `vm1D2VLinearMatrix`. -/
@[simp]
lemma vm1D2VLinearMatrix_inl_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (j2 j2' : Fin Nv2) (j1 j1' : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
        (Sum.inl ((j2, j1), p)) (Sum.inl ((j2', j1'), q)) =
      if j2 = j2' ∧ j1 = j1' then v1 j1 * dgMatrix k Nx dx p q else 0 := by
  rfl

/-- Distribution-field block entry of `vm1D2VLinearMatrix` vanishes. -/
@[simp]
lemma vm1D2VLinearMatrix_inl_inr (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (x : (Fin Nv2 × Fin Nv1) × (Fin Nx × Fin (k + 1)))
    (y : Fin 3 × (Fin Nx × Fin (k + 1))) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inl x) (Sum.inr y) = 0 := by
  rfl

/-- `B`-distribution block entry of `vm1D2VLinearMatrix` vanishes. -/
@[simp]
lemma vm1D2VLinearMatrix_inr0_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (p : Fin Nx × Fin (k + 1)) (x : (Fin Nv2 × Fin Nv1) × (Fin Nx × Fin (k + 1))) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (0, p)) (Sum.inl x) = 0 := by
  rfl

/-- `E₂`-distribution block entry of `vm1D2VLinearMatrix`. -/
@[simp]
lemma vm1D2VLinearMatrix_inr1_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (1, p)) (Sum.inl ((j2, j1), q)) =
      -(dv1 * dv2 * v2 j2) * (1 - dgProjection k Nx) p q := by
  rfl

/-- `E₁`-distribution block entry of `vm1D2VLinearMatrix`. -/
@[simp]
lemma vm1D2VLinearMatrix_inr2_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (2, p)) (Sum.inl ((j2, j1), q)) =
      -(dv1 * dv2 * v1 j1) * (1 - dgProjection k Nx) p q := by
  rfl

/-- `B`-`E₂` coupling entry of `vm1D2VLinearMatrix`. -/
@[simp]
lemma vm1D2VLinearMatrix_inr0_inr1 (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (0, p)) (Sum.inr (1, q)) =
      dgMatrix k Nx dx p q := by
  rfl

/-- `E₂`-`B` coupling entry of `vm1D2VLinearMatrix`. -/
@[simp]
lemma vm1D2VLinearMatrix_inr1_inr0 (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (1, p)) (Sum.inr (0, q)) =
      dgMatrix k Nx dx p q := by
  rfl

/-- `E₁`-field block entries of `vm1D2VLinearMatrix` all vanish. -/
@[simp]
lemma vm1D2VLinearMatrix_inr2_inr (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (p : Fin Nx × Fin (k + 1)) (y : Fin 3 × (Fin Nx × Fin (k + 1))) :
    vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 (Sum.inr (2, p)) (Sum.inr y) = 0 := by
  rcases y with ⟨b, q⟩
  fin_cases b <;> rfl

/-- Action of `vm1D2VLinearMatrix` on $\mathbf{f}_{j_2, j_1}$:
$(L U)_{\mathbf{f}_{j_2, j_1}} = v_{1, j_1} A \mathbf{f}_{j_2, j_1}$. -/
theorem vm1D2VDistPart_linear_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) (j2 : Fin Nv2) (j1 : Fin Nv1) :
    vm1D2VDistPart (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 *ᵥ U) (j2, j1) =
      v1 j1 • (dgMatrix k Nx dx *ᵥ vm1D2VDistPart U (j2, j1)) := by
  funext p
  simp only [vm1D2VDistPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vm1D2VLinearMatrix_inl_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vm1D2VLinearMatrix_inl_inl]
  rw [Finset.sum_eq_single j2]
  · rw [Finset.sum_eq_single j1]
    · refine Finset.sum_congr rfl fun q _ ↦ by simp [mul_assoc]
    · intro j1' _ hj1'; simp [Ne.symm hj1']
    · simp
  · intro j2' _ hj2'
    refine Finset.sum_eq_zero fun j1' _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hj2']
  · simp

/-- Action of `vm1D2VLinearMatrix` on $\mathbf{E}_1$:
$(L U)_{\mathbf{E}_1} = -\Delta v_1 \Delta v_2 \sum_{j_2, j_1} v_{1, j_1} (I - \Pi)
\mathbf{f}_{j_2, j_1}$. -/
theorem vm1D2VE1Part_linear_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE1Part (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 *ᵥ U) =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1))) := by
  funext p
  simp only [vm1D2VE1Part_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vm1D2VLinearMatrix_inr2_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vm1D2VLinearMatrix_inr2_inl, vm1D2VDistPart_apply]
  ring

/-- Action of `vm1D2VLinearMatrix` on $\mathbf{B}$ (eq. (762)):
$(L U)_{\mathbf{B}} = A \mathbf{E}_2$. -/
theorem vm1D2VBPart_linear_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VBPart (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 *ᵥ U) =
      dgMatrix k Nx dx *ᵥ vm1D2VE2Part U := by
  funext p
  simp only [vm1D2VBPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vm1D2VLinearMatrix_inr0_inl, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have h00 : ∀ q, vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
      (Sum.inr (0, p)) (Sum.inr (0, q)) = 0 := fun _ ↦ rfl
  have h02 : ∀ q, vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
      (Sum.inr (0, p)) (Sum.inr (2, q)) = 0 := fun _ ↦ rfl
  simp [h00, h02, vm1D2VE2Part_apply]

/-- Action of `vm1D2VLinearMatrix` on $\mathbf{E}_2$ (eq. (764)):
$(L U)_{\mathbf{E}_2} = A \mathbf{B} - \Delta v_1 \Delta v_2 \sum_{j_2, j_1} v_{2, j_2}
(I - \Pi)\mathbf{f}_{j_2, j_1}$. -/
theorem vm1D2VE2Part_linear_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE2Part (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 *ᵥ U) =
      dgMatrix k Nx dx *ᵥ vm1D2VBPart U -
        (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          v2 j2 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) := by
  funext p
  simp only [vm1D2VE2Part_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h11 : ∀ q, vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
      (Sum.inr (1, p)) (Sum.inr (1, q)) = 0 := fun _ ↦ rfl
  have h12 : ∀ q, vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
      (Sum.inr (1, p)) (Sum.inr (2, q)) = 0 := fun _ ↦ rfl
  simp only [h11, h12, zero_mul, Finset.sum_const_zero, add_zero,
    vm1D2VLinearMatrix_inr1_inr0, vm1D2VLinearMatrix_inr1_inl, vm1D2VBPart_apply]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vm1D2VDistPart_apply]
  ring

/-! ### 2. Homogeneous Maxwell Block Exponential (L914–929) & Proposition 4 (L854–1093) -/

/-- Homogeneous 1dx-2dv Maxwell $3 \times 3$ block operator (L914–920) acting on
$(\mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)^T$: off-diagonal blocks $(0, 1)$ and $(1, 0)$ equal
$A$, all other blocks vanish. -/
def homogeneousMaxwell1DMatrix {κ : Type*} (A : Matrix κ κ ℝ) :
    Matrix (Fin 3 × κ) (Fin 3 × κ) ℝ :=
  Matrix.of fun r c ↦
    match r.1.1, c.1.1 with
    | 0, 1 => A r.2 c.2
    | 1, 0 => A r.2 c.2
    | _, _ => 0

/-- Explicit closed-form exponential of the homogeneous 1dx-2dv Maxwell $3 \times 3$ block
operator (L923–929): hyperbolic cosine/sine blocks $\frac{1}{2}(e^{\Delta t A} \pm e^{-\Delta t A})$
on $(\mathbf{B}, \mathbf{E}_2)$ and identity on $\mathbf{E}_1$. -/
def homogeneousMaxwell1DExp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (dt : ℝ) :
    Matrix (Fin 3 × κ) (Fin 3 × κ) ℝ :=
  Matrix.of fun r c ↦
    match r.1.1, c.1.1 with
    | 0, 0 =>
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • A) + NormedSpace.exp ((-dt) • A))) r.2 c.2
    | 0, 1 =>
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • A) - NormedSpace.exp ((-dt) • A))) r.2 c.2
    | 1, 0 =>
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • A) - NormedSpace.exp ((-dt) • A))) r.2 c.2
    | 1, 1 =>
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • A) + NormedSpace.exp ((-dt) • A))) r.2 c.2
    | 2, 2 => (1 : Matrix κ κ ℝ) r.2 c.2
    | _, _ => 0

private lemma hasDerivAt_exp_neg_smul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
      (-(A * NormedSpace.exp ((-t) • A))) t := by
  have h := hasDerivAt_exp_real_smul_left (-A) t
  simpa [smul_neg, neg_smul, Matrix.neg_mul] using h

private lemma hasDerivAt_cosh_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) • (NormedSpace.exp (u • A) + NormedSpace.exp ((-u) • A)))
      (A * ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) - NormedSpace.exp ((-t) • A)))) t := by
  open scoped Matrix.Norms.Operator in
  have h := ((hasDerivAt_exp_real_smul_left A t).add (hasDerivAt_exp_neg_smul A t)).const_smul
    (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (A * NormedSpace.exp (t • A) + -(A * NormedSpace.exp ((-t) • A))) =
      A * ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) - NormedSpace.exp ((-t) • A))) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, sub_eq_add_neg]
  rwa [heq] at h

private lemma hasDerivAt_sinh_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) • (NormedSpace.exp (u • A) - NormedSpace.exp ((-u) • A)))
      (A * ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) + NormedSpace.exp ((-t) • A)))) t := by
  open scoped Matrix.Norms.Operator in
  have h := ((hasDerivAt_exp_real_smul_left A t).sub (hasDerivAt_exp_neg_smul A t)).const_smul
    (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (A * NormedSpace.exp (t • A) - -(A * NormedSpace.exp ((-t) • A))) =
      A * ((1 / 2 : ℝ) • (NormedSpace.exp (t • A) + NormedSpace.exp ((-t) • A))) := by
    rw [Matrix.mul_smul, Matrix.mul_add, sub_neg_eq_add]
  rwa [heq] at h

/-- Closed-form exponential of the homogeneous $3 \times 3$ 1dx-2dv Maxwell block (L914–929):
$\exp(\Delta t\, M_{\mathrm{hom}}) = \mathrm{homogeneousMaxwell1DExp}(A, \Delta t)$. -/
theorem exp_homogeneousMaxwell1D {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (dt : ℝ) :
    NormedSpace.exp (dt • homogeneousMaxwell1DMatrix A) = homogeneousMaxwell1DExp A dt := by
  symm
  refine eq_exp_smul_of_hasDerivAt (homogeneousMaxwell1DMatrix A)
    (homogeneousMaxwell1DExp A) ?_ (fun s ↦ ?_) dt
  · ext ⟨a, p⟩ ⟨b, q⟩
    fin_cases a <;> fin_cases b <;>
      simp [homogeneousMaxwell1DExp, Matrix.one_apply, NormedSpace.exp_zero]
    · ring
    · ring
  · refine hasDerivAt_matrix_of_entries (homogeneousMaxwell1DExp A)
      (fun u ↦ homogeneousMaxwell1DMatrix A * homogeneousMaxwell1DExp A u) s fun ⟨a, p⟩ ⟨b, q⟩ ↦ ?_
    have hmul : ∀ (i j : Fin 3),
        (homogeneousMaxwell1DMatrix A * homogeneousMaxwell1DExp A s) (i, p) (j, q) =
        ∑ m : Fin 3, ∑ r : κ,
          homogeneousMaxwell1DMatrix A (i, p) (m, r) *
            homogeneousMaxwell1DExp A s (m, r) (j, q) := fun i j ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hmul a b]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.sum_univ_three, Fin.isValue, homogeneousMaxwell1DMatrix,
        homogeneousMaxwell1DExp, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    · simpa [Matrix.mul_apply] using hasDerivAt_matrix_entry_vm (hasDerivAt_cosh_exp A s) p q
    · simpa [Matrix.mul_apply, mul_add] using
        hasDerivAt_matrix_entry_vm (hasDerivAt_sinh_exp A s) p q
    · exact hasDerivAt_const s (0 : ℝ)
    · simpa [Matrix.mul_apply, mul_add] using
        hasDerivAt_matrix_entry_vm (hasDerivAt_sinh_exp A s) p q
    · simpa [Matrix.mul_apply] using hasDerivAt_matrix_entry_vm (hasDerivAt_cosh_exp A s) p q
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s (0 : ℝ)
    · exact hasDerivAt_const s ((1 : Matrix κ κ ℝ) p q)

/-- Coupling matrix $\alpha(v_1, \Delta t)$ from Proposition 4 (L904):
$\alpha_{j_1} = -\frac{e^{\Delta t A}}{2(1 - v_{1,j_1})} - \frac{e^{-\Delta t A}}{2(1 + v_{1,j_1})}
  + \frac{e^{\Delta t v_{1,j_1} A}}{1 - v_{1,j_1}^2}$. -/
def vmAlpha (k Nx : ℕ) [NeZero Nx] (dx v1val dt : ℝ) :
    Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ :=
  (-(2 * (1 - v1val))⁻¹) • NormedSpace.exp (dt • dgMatrix k Nx dx) -
    ((2 * (1 + v1val))⁻¹) • NormedSpace.exp ((-dt) • dgMatrix k Nx dx) +
    ((1 - v1val ^ 2)⁻¹) • NormedSpace.exp ((dt * v1val) • dgMatrix k Nx dx)

/-- Coupling matrix $\beta(v_1, \Delta t)$ from Proposition 4 (L905):
$\beta_{j_1} = -\frac{e^{\Delta t A}}{2(1 - v_{1,j_1})} + \frac{e^{-\Delta t A}}{2(1 + v_{1,j_1})}
  + \frac{v_{1,j_1} e^{\Delta t v_{1,j_1} A}}{1 - v_{1,j_1}^2}$. -/
def vmBeta (k Nx : ℕ) [NeZero Nx] (dx v1val dt : ℝ) :
    Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ :=
  (-(2 * (1 - v1val))⁻¹) • NormedSpace.exp (dt • dgMatrix k Nx dx) +
    ((2 * (1 + v1val))⁻¹) • NormedSpace.exp ((-dt) • dgMatrix k Nx dx) +
    (v1val / (1 - v1val ^ 2)) • NormedSpace.exp ((dt * v1val) • dgMatrix k Nx dx)

/-- Initial value $\alpha(v_1, 0) = 0$ whenever $v_1 \ne \pm 1$. -/
theorem vmAlpha_zero (k Nx : ℕ) [NeZero Nx] (dx : ℝ) {v1val : ℝ}
    (hv1 : v1val ≠ 1 ∧ v1val ≠ -1) :
    vmAlpha k Nx dx v1val 0 = 0 := by
  unfold vmAlpha
  simp only [zero_mul, neg_zero, zero_smul, NormedSpace.exp_zero]
  rw [sub_eq_add_neg, ← neg_smul, ← add_smul, ← add_smul]
  have h1 : 1 - v1val ≠ 0 := sub_ne_zero.mpr hv1.1.symm
  have h2 : 1 + v1val ≠ 0 := by intro h; apply hv1.2; linarith
  have h3 : 1 - v1val ^ 2 ≠ 0 := by
    have hfac : 1 - v1val ^ 2 = (1 - v1val) * (1 + v1val) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  have hcoeff : -(2 * (1 - v1val))⁻¹ + -(2 * (1 + v1val))⁻¹ + (1 - v1val ^ 2)⁻¹ = 0 := by
    field_simp [h1, h2, h3]; ring
  rw [hcoeff, zero_smul]

/-- Initial value $\beta(v_1, 0) = 0$ whenever $v_1 \ne \pm 1$. -/
theorem vmBeta_zero (k Nx : ℕ) [NeZero Nx] (dx : ℝ) {v1val : ℝ}
    (hv1 : v1val ≠ 1 ∧ v1val ≠ -1) :
    vmBeta k Nx dx v1val 0 = 0 := by
  unfold vmBeta
  simp only [zero_mul, neg_zero, zero_smul, NormedSpace.exp_zero]
  rw [← add_smul, ← add_smul]
  have h1 : 1 - v1val ≠ 0 := sub_ne_zero.mpr hv1.1.symm
  have h2 : 1 + v1val ≠ 0 := by intro h; apply hv1.2; linarith
  have h3 : 1 - v1val ^ 2 ≠ 0 := by
    have hfac : 1 - v1val ^ 2 = (1 - v1val) * (1 + v1val) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  have hcoeff : -(2 * (1 - v1val))⁻¹ + (2 * (1 + v1val))⁻¹ + v1val / (1 - v1val ^ 2) = 0 := by
    field_simp [h1, h2, h3]; ring
  rw [hcoeff, zero_smul]

/-- Exact derivative identity $\frac{d}{dt}\alpha(v_1, t) = A \beta(v_1, t)$. -/
theorem hasDerivAt_vmAlpha (k Nx : ℕ) [NeZero Nx] (dx v1val t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ vmAlpha k Nx dx v1val u)
      (dgMatrix k Nx dx * vmBeta k Nx dx v1val t) t := by
  open scoped Matrix.Norms.Operator in
  let A := dgMatrix k Nx dx
  have hd1 := (hasDerivAt_exp_real_smul_left A t).const_smul (-(2 * (1 - v1val))⁻¹)
  have hd2 := (hasDerivAt_exp_neg_smul A t).const_smul ((2 * (1 + v1val))⁻¹)
  have hd3_base : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v1val) • A))
      ((v1val • A) * NormedSpace.exp ((t * v1val) • A)) t := by
    simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v1val • A) t
  have hd3 := hd3_base.const_smul ((1 - v1val ^ 2)⁻¹)
  have h := (hd1.sub hd2).add hd3
  have heq :
      (-(2 * (1 - v1val))⁻¹) • (A * NormedSpace.exp (t • A)) -
        ((2 * (1 + v1val))⁻¹) • -(A * NormedSpace.exp ((-t) • A)) +
        ((1 - v1val ^ 2)⁻¹) • ((v1val • A) * NormedSpace.exp ((t * v1val) • A)) =
      A * vmBeta k Nx dx v1val t := by
    unfold vmBeta
    simp only [A, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_neg, sub_neg_eq_add,
      smul_smul, div_eq_mul_inv, mul_comm v1val]
  rwa [heq] at h

/-- Exact derivative identity
$\frac{d}{dt}\beta(v_1, t) = A \alpha(v_1, t) - A \exp(t v_1 A)$ whenever $v_1 \ne \pm 1$. -/
theorem hasDerivAt_vmBeta (k Nx : ℕ) [NeZero Nx] (dx : ℝ) {v1val : ℝ}
    (hv1 : v1val ≠ 1 ∧ v1val ≠ -1) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ vmBeta k Nx dx v1val u)
      (dgMatrix k Nx dx * vmAlpha k Nx dx v1val t -
        dgMatrix k Nx dx * NormedSpace.exp ((t * v1val) • dgMatrix k Nx dx)) t := by
  open scoped Matrix.Norms.Operator in
  let A := dgMatrix k Nx dx
  have hd1 := (hasDerivAt_exp_real_smul_left A t).const_smul (-(2 * (1 - v1val))⁻¹)
  have hd2 := (hasDerivAt_exp_neg_smul A t).const_smul ((2 * (1 + v1val))⁻¹)
  have hd3_base : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v1val) • A))
      ((v1val • A) * NormedSpace.exp ((t * v1val) • A)) t := by
    simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v1val • A) t
  have hd3 := hd3_base.const_smul (v1val / (1 - v1val ^ 2))
  have h := (hd1.add hd2).add hd3
  have h1 : 1 - v1val ≠ 0 := sub_ne_zero.mpr hv1.1.symm
  have h2 : 1 + v1val ≠ 0 := by intro h0; apply hv1.2; linarith
  have h3 : 1 - v1val ^ 2 ≠ 0 := by
    have hfac : 1 - v1val ^ 2 = (1 - v1val) * (1 + v1val) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  have hcoeff : v1val / (1 - v1val ^ 2) * v1val = (1 - v1val ^ 2)⁻¹ - 1 := by
    field_simp [h3]; ring
  have heq :
      (-(2 * (1 - v1val))⁻¹) • (A * NormedSpace.exp (t • A)) +
        ((2 * (1 + v1val))⁻¹) • -(A * NormedSpace.exp ((-t) • A)) +
        (v1val / (1 - v1val ^ 2)) • ((v1val • A) * NormedSpace.exp ((t * v1val) • A)) =
      A * vmAlpha k Nx dx v1val t - A * NormedSpace.exp ((t * v1val) • A) := by
    unfold vmAlpha
    simp only [A, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      smul_smul, hcoeff, sub_smul, one_smul]
    abel
  rwa [heq] at h

/-- Closed-form matrix exponential $\exp(\Delta t\, L)$ of the 1dx-2dv Vlasov–Maxwell linear
operator from Proposition 4 (`prop_expo_2dv`, L858–906). -/
def vm1D2VExpMatrix (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) :
    Matrix (VM1D2VIdx k Nx Nv1 Nv2) (VM1D2VIdx k Nx Nv1 Nv2) ℝ :=
  let A := dgMatrix k Nx dx
  let Ainv := (A + dgProjection k Nx)⁻¹
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl ((j2, j1), p), Sum.inl ((j2', j1'), q) =>
        if j2 = j2' ∧ j1 = j1' then NormedSpace.exp ((dt * v1 j1) • A) p q else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (a, p), Sum.inl ((j2, j1), q) =>
        match a.1 with
        | 0 => (dv1 * dv2 * v2 j2) * (Ainv * vmAlpha k Nx dx (v1 j1) dt) p q
        | 1 => (dv1 * dv2 * v2 j2) * (Ainv * vmBeta k Nx dx (v1 j1) dt) p q
        | _ => (dv1 * dv2) * (Ainv * (1 - NormedSpace.exp ((dt * v1 j1) • A))) p q
    | Sum.inr (a, p), Sum.inr (b, q) =>
        homogeneousMaxwell1DExp A dt (a, p) (b, q)

/-- Distribution-distribution block entry of `vm1D2VExpMatrix`. -/
@[simp]
lemma vm1D2VExpMatrix_inl_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (j2 j2' : Fin Nv2) (j1 j1' : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt
        (Sum.inl ((j2, j1), p)) (Sum.inl ((j2', j1'), q)) =
      if j2 = j2' ∧ j1 = j1' then
        NormedSpace.exp ((dt * v1 j1) • dgMatrix k Nx dx) p q
      else 0 := by
  rfl

/-- Distribution-field block entry of `vm1D2VExpMatrix` vanishes. -/
@[simp]
lemma vm1D2VExpMatrix_inl_inr (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (x : (Fin Nv2 × Fin Nv1) × (Fin Nx × Fin (k + 1)))
    (y : Fin 3 × (Fin Nx × Fin (k + 1))) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt (Sum.inl x) (Sum.inr y) = 0 := by
  rfl

/-- `B`-distribution block entry of `vm1D2VExpMatrix`. -/
@[simp]
lemma vm1D2VExpMatrix_inr0_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt (Sum.inr (0, p)) (Sum.inl ((j2, j1), q)) =
      (dv1 * dv2 * v2 j2) *
        ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ * vmAlpha k Nx dx (v1 j1) dt) p q := by
  rfl

/-- `E₂`-distribution block entry of `vm1D2VExpMatrix`. -/
@[simp]
lemma vm1D2VExpMatrix_inr1_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt (Sum.inr (1, p)) (Sum.inl ((j2, j1), q)) =
      (dv1 * dv2 * v2 j2) *
        ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ * vmBeta k Nx dx (v1 j1) dt) p q := by
  rfl

/-- `E₁`-distribution block entry of `vm1D2VExpMatrix`. -/
@[simp]
lemma vm1D2VExpMatrix_inr2_inl (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt (Sum.inr (2, p)) (Sum.inl ((j2, j1), q)) =
      (dv1 * dv2) *
        ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
          (1 - NormedSpace.exp ((dt * v1 j1) • dgMatrix k Nx dx))) p q := by
  rfl

/-- Field-field block entry of `vm1D2VExpMatrix` agrees with `homogeneousMaxwell1DExp`. -/
@[simp]
lemma vm1D2VExpMatrix_inr_inr (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (a b : Fin 3) (p q : Fin Nx × Fin (k + 1)) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt (Sum.inr (a, p)) (Sum.inr (b, q)) =
      homogeneousMaxwell1DExp (dgMatrix k Nx dx) dt (a, p) (b, q) := by
  rfl

/-- Initial value of `vm1D2VExpMatrix` at $\Delta t = 0$: $\mathrm{vm1D2VExpMatrix}(0) = I$
whenever $v_{1, j_1} \ne \pm 1$. -/
theorem vm1D2VExpMatrix_zero (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    {v1 : Fin Nv1 → ℝ} (hv1 : ∀ j1 : Fin Nv1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1)
    (v2 : Fin Nv2 → ℝ) :
    vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 0 = 1 := by
  ext r c
  rcases r with ⟨⟨j2, j1⟩, p⟩ | ⟨a, p⟩ <;> rcases c with ⟨⟨j2', j1'⟩, q⟩ | ⟨b, q⟩
  · simp only [vm1D2VExpMatrix_inl_inl, zero_mul, zero_smul, NormedSpace.exp_zero,
      Matrix.one_apply, Sum.inl.injEq, Prod.mk.injEq]
    by_cases h2 : j2 = j2' <;> by_cases h1 : j1 = j1' <;> simp [h2, h1]
  · simp
  · fin_cases a
    · simp [vmAlpha_zero k Nx dx (hv1 j1')]
    · simp [vmBeta_zero k Nx dx (hv1 j1')]
    · simp [NormedSpace.exp_zero]
  · fin_cases a <;> fin_cases b <;>
      simp [vm1D2VExpMatrix_inr_inr, homogeneousMaxwell1DExp, Matrix.one_apply,
        NormedSpace.exp_zero]
    · ring
    · ring

/-- Proposition 4 (`prop_expo_2dv`, L854–1093): exact closed-form matrix exponential of the
1dx-2dv Vlasov–Maxwell linear operator $L$ (eq. (815)): for every $\Delta x \ne 0$, velocity grid
satisfying $v_{1, j_1} \ne \pm 1$, and $\Delta t \in \mathbb{R}$,
$\exp(\Delta t\, L) = \mathrm{vm1D2VExpMatrix}(\Delta t)$. -/
theorem proposition4_exp_vm1D2V {k Nx Nv1 Nv2 : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    (dv1 dv2 : ℝ) {v1 : Fin Nv1 → ℝ} (hv1 : ∀ j1 : Fin Nv1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1)
    (v2 : Fin Nv2 → ℝ) (dt : ℝ) :
    NormedSpace.exp (dt • vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) =
      vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt := by
  symm
  let L := vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
  let E := vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
  refine eq_exp_smul_of_hasDerivAt L E (vm1D2VExpMatrix_zero k Nx Nv1 Nv2 dx dv1 dv2 hv1 v2)
    (fun s ↦ ?_) dt
  refine hasDerivAt_matrix_of_entries E (fun u ↦ L * E u) s fun r c ↦ ?_
  open scoped Matrix.Norms.Operator in
  let A := dgMatrix k Nx dx
  let P := dgProjection k Nx
  have hcomm : A * (A + P)⁻¹ = (A + P)⁻¹ * A :=
    commute_dgMatrix_dgMatrix_add_dgProjection_inv hdx
  have hinv : (A + P)⁻¹ * A = 1 - P := dgMatrix_add_dgProjection_inv_mul_dgMatrix hdx
  rcases r with ⟨⟨j2, j1⟩, p⟩ | ⟨a, p⟩ <;> rcases c with ⟨⟨j2', j1'⟩, q⟩ | ⟨b, q⟩
  · by_cases hj : j2 = j2' ∧ j1 = j1'
    · rcases hj with ⟨rfl, rfl⟩
      have hmul : (L * E s) (Sum.inl ((j2, j1), p)) (Sum.inl ((j2, j1), q)) =
          ((v1 j1 • A) * NormedSpace.exp ((s * v1 j1) • A)) p q := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [L, E, vm1D2VLinearMatrix_inl_inl, vm1D2VLinearMatrix_inl_inr,
          vm1D2VExpMatrix_inl_inl, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single j2]
        · rw [Finset.sum_eq_single j1]
          · simp [Matrix.mul_apply, A, mul_assoc]
          · intro i1 _ hi1; simp [Ne.symm hi1]
          · simp
        · intro i2 _ hi2
          refine Finset.sum_eq_zero fun i1 _ ↦ Finset.sum_eq_zero fun r' _ ↦
            by simp [Ne.symm hi2]
        · simp
      rw [hmul]
      have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v1 j1) • A))
          ((v1 j1 • A) * NormedSpace.exp ((s * v1 j1) • A)) s := by
        simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v1 j1 • A) s
      simpa [E, vm1D2VExpMatrix_inl_inl, A] using hasDerivAt_matrix_entry_vm hd p q
    · have hmul : (L * E s) (Sum.inl ((j2, j1), p)) (Sum.inl ((j2', j1'), q)) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [L, E, vm1D2VLinearMatrix_inl_inl, vm1D2VLinearMatrix_inl_inr,
          vm1D2VExpMatrix_inl_inl, zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_eq_zero fun i2 _ ↦ Finset.sum_eq_zero fun i1 _ ↦
          Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases h1 : j2 = i2 ∧ j1 = i1
        · rcases h1 with ⟨rfl, rfl⟩; simp [hj]
        · simp [h1]
      rw [hmul]
      simpa [E, vm1D2VExpMatrix_inl_inl, hj] using hasDerivAt_const s (0 : ℝ)
  · have hmul : (L * E s) (Sum.inl ((j2, j1), p)) (Sum.inr (b, q)) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [L, E]
    rw [hmul]
    simpa [E, vm1D2VExpMatrix_inl_inr] using hasDerivAt_const s (0 : ℝ)
  · fin_cases a
    · change HasDerivAt (fun u ↦ E u (Sum.inr (0, p)) (Sum.inl ((j2', j1'), q)))
        ((L * E s) (Sum.inr (0, p)) (Sum.inl ((j2', j1'), q))) s
      have hmul : (L * E s) (Sum.inr (0, p)) (Sum.inl ((j2', j1'), q)) =
          ((dv1 * dv2 * v2 j2') • ((A + P)⁻¹ * (A * vmBeta k Nx dx (v1 j1') s))) p q := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [L, E, vm1D2VLinearMatrix_inr0_inl, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        have h00 : ∀ r', vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
            (Sum.inr (0, p)) (Sum.inr (0, r')) = 0 := fun _ ↦ rfl
        have h02 : ∀ r', vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
            (Sum.inr (0, p)) (Sum.inr (2, r')) = 0 := fun _ ↦ rfl
        simp only [h00, h02, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
          vm1D2VLinearMatrix_inr0_inr1, vm1D2VExpMatrix_inr1_inl]
        have hrew : (dv1 * dv2 * v2 j2') • ((A + P)⁻¹ * (A * vmBeta k Nx dx (v1 j1') s)) =
            (dv1 * dv2 * v2 j2') • (A * ((A + P)⁻¹ * vmBeta k Nx dx (v1 j1') s)) := by
          rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
        rw [hrew, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ by ring
      rw [hmul]
      have hd := ((hasDerivAt_vmAlpha k Nx dx (v1 j1') s).const_mul (A + P)⁻¹).const_smul
        (dv1 * dv2 * v2 j2')
      simpa [E, vm1D2VExpMatrix_inr0_inl, A, P, Matrix.smul_apply, smul_eq_mul] using
        hasDerivAt_matrix_entry_vm hd p q
    · change HasDerivAt (fun u ↦ E u (Sum.inr (1, p)) (Sum.inl ((j2', j1'), q)))
        ((L * E s) (Sum.inr (1, p)) (Sum.inl ((j2', j1'), q))) s
      have hmul : (L * E s) (Sum.inr (1, p)) (Sum.inl ((j2', j1'), q)) =
          ((dv1 * dv2 * v2 j2') • ((A + P)⁻¹ *
            (A * vmAlpha k Nx dx (v1 j1') s -
              A * NormedSpace.exp ((s * v1 j1') • A)))) p q := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [L, E, vm1D2VLinearMatrix_inr1_inl, vm1D2VExpMatrix_inl_inl]
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        have h11 : ∀ r', vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
            (Sum.inr (1, p)) (Sum.inr (1, r')) = 0 := fun _ ↦ rfl
        have h12 : ∀ r', vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
            (Sum.inr (1, p)) (Sum.inr (2, r')) = 0 := fun _ ↦ rfl
        simp only [h11, h12, zero_mul, Finset.sum_const_zero, add_zero,
          vm1D2VLinearMatrix_inr1_inr0, vm1D2VExpMatrix_inr0_inl]
        have hleft :
            ∑ i2 : Fin Nv2, ∑ i1 : Fin Nv1, ∑ r' : Fin Nx × Fin (k + 1),
              -(dv1 * dv2 * v2 i2) * (1 - P) p r' *
                (if i2 = j2' ∧ i1 = j1' then NormedSpace.exp ((s * v1 i1) • A) r' q else 0) =
            (-(dv1 * dv2 * v2 j2')) * ((1 - P) * NormedSpace.exp ((s * v1 j1') • A)) p q := by
          rw [Finset.sum_eq_single j2']
          · rw [Finset.sum_eq_single j1']
            · simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
            · intro i1 _ hi1; simp [hi1]
            · simp
          · intro i2 _ hi2
            refine Finset.sum_eq_zero fun i1 _ ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [hi2]
          · simp
        have hright :
            ∑ r' : Fin Nx × Fin (k + 1),
              A p r' * ((dv1 * dv2 * v2 j2') * ((A + P)⁻¹ * vmAlpha k Nx dx (v1 j1') s) r' q) =
            (dv1 * dv2 * v2 j2') * (A * ((A + P)⁻¹ * vmAlpha k Nx dx (v1 j1') s)) p q := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ ↦ by ring
        have hrew :
            (dv1 * dv2 * v2 j2') • ((A + P)⁻¹ *
              (A * vmAlpha k Nx dx (v1 j1') s - A * NormedSpace.exp ((s * v1 j1') • A))) =
            (dv1 * dv2 * v2 j2') • (A * ((A + P)⁻¹ * vmAlpha k Nx dx (v1 j1') s)) +
              (-(dv1 * dv2 * v2 j2')) • ((1 - P) * NormedSpace.exp ((s * v1 j1') • A)) := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc (A + P)⁻¹ A (NormedSpace.exp _), hinv,
            ← Matrix.mul_assoc (A + P)⁻¹ A (vmAlpha _ _ _ _ _), ← hcomm, Matrix.mul_assoc,
            smul_sub, sub_eq_add_neg, neg_smul]
        rw [hleft, hright, hrew, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul, add_comm]
      rw [hmul]
      have hd := ((hasDerivAt_vmBeta k Nx dx (hv1 j1') s).const_mul (A + P)⁻¹).const_smul
        (dv1 * dv2 * v2 j2')
      simpa [E, vm1D2VExpMatrix_inr1_inl, A, P, Matrix.smul_apply, smul_eq_mul] using
        hasDerivAt_matrix_entry_vm hd p q
    · change HasDerivAt (fun u ↦ E u (Sum.inr (2, p)) (Sum.inl ((j2', j1'), q)))
        ((L * E s) (Sum.inr (2, p)) (Sum.inl ((j2', j1'), q))) s
      have hmul : (L * E s) (Sum.inr (2, p)) (Sum.inl ((j2', j1'), q)) =
          ((dv1 * dv2) • ((A + P)⁻¹ *
            -((v1 j1' • A) * NormedSpace.exp ((s * v1 j1') • A)))) p q := by
        have hsimp : (dv1 * dv2) • ((A + P)⁻¹ *
              -((v1 j1' • A) * NormedSpace.exp ((s * v1 j1') • A))) =
            (-(dv1 * dv2 * v1 j1')) • ((1 - P) * NormedSpace.exp ((s * v1 j1') • A)) := by
          rw [Matrix.mul_neg, smul_neg, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
            hinv, smul_smul, neg_smul]
        rw [hsimp, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        simp only [L, E, vm1D2VLinearMatrix_inr2_inl, vm1D2VLinearMatrix_inr2_inr,
          vm1D2VExpMatrix_inl_inl, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single j2']
        · rw [Finset.sum_eq_single j1']
          · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, A, P, mul_assoc]
          · intro i1 _ hi1; simp [hi1]
          · simp
        · intro i2 _ hi2
          refine Finset.sum_eq_zero fun i1 _ ↦ Finset.sum_eq_zero fun r' _ ↦ by simp [hi2]
        · simp
      rw [hmul]
      have hd_exp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u * v1 j1') • A))
          ((v1 j1' • A) * NormedSpace.exp ((s * v1 j1') • A)) s := by
        simpa [mul_smul] using hasDerivAt_exp_real_smul_left (v1 j1' • A) s
      have hd := ((hd_exp.const_sub 1).const_mul (A + P)⁻¹).const_smul (dv1 * dv2)
      simpa [E, vm1D2VExpMatrix_inr2_inl, A, P, Matrix.smul_apply, smul_eq_mul] using
        hasDerivAt_matrix_entry_vm hd p q
  · have hmul : (L * E s) (Sum.inr (a, p)) (Sum.inr (b, q)) =
        (homogeneousMaxwell1DMatrix A * homogeneousMaxwell1DExp A s) (a, p) (b, q) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [L, E, vm1D2VExpMatrix_inl_inr, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r' _ ↦ ?_
      have hL : vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
          (Sum.inr (a, p)) (Sum.inr (m, r')) = homogeneousMaxwell1DMatrix A (a, p) (m, r') := by
        fin_cases a <;> fin_cases m <;> rfl
      rw [hL, vm1D2VExpMatrix_inr_inr]
    rw [hmul]
    have hhd : HasDerivAt (fun u : ℝ ↦ homogeneousMaxwell1DExp A u)
        (homogeneousMaxwell1DMatrix A * homogeneousMaxwell1DExp A s) s := by
      have heq : (fun u : ℝ ↦ homogeneousMaxwell1DExp A u) =
          fun u : ℝ ↦ NormedSpace.exp (u • homogeneousMaxwell1DMatrix A) :=
        funext fun u ↦ (exp_homogeneousMaxwell1D A u).symm
      rw [heq, ← exp_homogeneousMaxwell1D A s]
      exact hasDerivAt_exp_real_smul_left (homogeneousMaxwell1DMatrix A) s
    simpa [E, vm1D2VExpMatrix_inr_inr] using hasDerivAt_matrix_entry_vm hhd (a, p) (b, q)

/-- Action of `vm1D2VExpMatrix` on the distribution component $\mathbf{f}_{j_2, j_1}$ (L937). -/
theorem vm1D2VDistPart_exp_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) (j2 : Fin Nv2) (j1 : Fin Nv1) :
    vm1D2VDistPart (vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt *ᵥ U) (j2, j1) =
      NormedSpace.exp ((dt * v1 j1) • dgMatrix k Nx dx) *ᵥ vm1D2VDistPart U (j2, j1) := by
  funext p
  simp only [vm1D2VDistPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    vm1D2VExpMatrix_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vm1D2VExpMatrix_inl_inl]
  rw [Finset.sum_eq_single j2]
  · rw [Finset.sum_eq_single j1]
    · simp
    · intro j1' _ hj1'; simp [Ne.symm hj1']
    · simp
  · intro j2' _ hj2'
    refine Finset.sum_eq_zero fun j1' _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hj2']
  · simp

/-- Action of `vm1D2VExpMatrix` on the longitudinal electric field $\mathbf{E}_1$ (L943). -/
theorem vm1D2VE1Part_exp_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE1Part (vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt *ᵥ U) =
      vm1D2VE1Part U +
        (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            (1 - NormedSpace.exp ((dt * v1 j1) • dgMatrix k Nx dx))) *ᵥ
            vm1D2VDistPart U (j2, j1) := by
  funext p
  simp only [vm1D2VE1Part_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, vm1D2VExpMatrix_inr2_inl, vm1D2VExpMatrix_inr_inr,
    homogeneousMaxwell1DExp, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [add_comm]
  congr 1
  · simp [Matrix.one_apply]
  · refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
      Finset.sum_congr rfl fun q _ ↦ by simp [vm1D2VDistPart_apply, mul_assoc]

/-- Action of `vm1D2VExpMatrix` on the magnetic field $\mathbf{B}$ (L1057). -/
theorem vm1D2VBPart_exp_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VBPart (vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt *ᵥ U) =
      ((1 / 2 : ℝ) • (NormedSpace.exp (dt • dgMatrix k Nx dx) +
          NormedSpace.exp ((-dt) • dgMatrix k Nx dx))) *ᵥ vm1D2VBPart U +
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • dgMatrix k Nx dx) -
          NormedSpace.exp ((-dt) • dgMatrix k Nx dx))) *ᵥ vm1D2VE2Part U +
        (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          v2 j2 • (((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            vmAlpha k Nx dx (v1 j1) dt) *ᵥ vm1D2VDistPart U (j2, j1)) := by
  funext p
  simp only [vm1D2VBPart_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, vm1D2VExpMatrix_inr0_inl, vm1D2VExpMatrix_inr_inr,
    homogeneousMaxwell1DExp, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_mul, Finset.sum_const_zero, add_zero, vm1D2VE2Part_apply]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vm1D2VDistPart_apply]
  ring

/-- Action of `vm1D2VExpMatrix` on the transverse electric field $\mathbf{E}_2$ (L1056). -/
theorem vm1D2VE2Part_exp_mulVec (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE2Part (vm1D2VExpMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 dt *ᵥ U) =
      ((1 / 2 : ℝ) • (NormedSpace.exp (dt • dgMatrix k Nx dx) -
          NormedSpace.exp ((-dt) • dgMatrix k Nx dx))) *ᵥ vm1D2VBPart U +
        ((1 / 2 : ℝ) • (NormedSpace.exp (dt • dgMatrix k Nx dx) +
          NormedSpace.exp ((-dt) • dgMatrix k Nx dx))) *ᵥ vm1D2VE2Part U +
        (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          v2 j2 • (((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            vmBeta k Nx dx (v1 j1) dt) *ᵥ vm1D2VDistPart U (j2, j1)) := by
  funext p
  simp only [vm1D2VE2Part_apply, mulVec, dotProduct, Fintype.sum_sum_type,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.isValue, vm1D2VExpMatrix_inr1_inl, vm1D2VExpMatrix_inr_inr,
    homogeneousMaxwell1DExp, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_mul, Finset.sum_const_zero, add_zero, vm1D2VBPart_apply]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [vm1D2VDistPart_apply]
  ring

/-! ### 3. Concrete 1dx-2dv Lorentz-Force Nonlinearity & Proposition 5 (L1098–1135) -/

/-- Concrete 1dx-2dv Lorentz-force DG–FD nonlinearity $N(U)$ (L734, L753, L804–811):
$N(U)_{\mathbf{f}_{j_2, j_1}} = -\widetilde{(\mathbf{E}_1 + v_{2, j_2}\mathbf{B})}
  (\mathcal{D}_{v_1} \mathbf{f})_{j_2, j_1}
  - \widetilde{(\mathbf{E}_2 - v_{1, j_1}\mathbf{B})}
  (\mathcal{D}_{v_2} \mathbf{f})_{j_2, j_1}$,
with zero components on $(\mathbf{B}, \mathbf{E}_2, \mathbf{E}_1)$. -/
def vm1D2VNonlinear (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) : VM1D2VIdx k Nx Nv1 Nv2 → ℝ :=
  vm1D2VState
    (fun j ↦
      -(dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j.1 • vm1D2VBPart U) *ᵥ
          velDiff1 (fun i1 ↦ vm1D2VDistPart U (j.1, i1)) j.2) -
      dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j.2 • vm1D2VBPart U) *ᵥ
          velDiff2 (fun i2 ↦ vm1D2VDistPart U (i2, j.2)) j.1)
    0 0 0

/-- Distribution component of `vm1D2VNonlinear`. -/
@[simp]
lemma vm1D2VDistPart_nonlinear (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) (j2 : Fin Nv2) (j1 : Fin Nv1) :
    vm1D2VDistPart (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 U) (j2, j1) =
      -(dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j2 • vm1D2VBPart U) *ᵥ
          velDiff1 (fun i1 ↦ vm1D2VDistPart U (j2, i1)) j1) -
      dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j1 • vm1D2VBPart U) *ᵥ
          velDiff2 (fun i2 ↦ vm1D2VDistPart U (i2, j1)) j2 := by
  rfl

/-- Magnetic-field component of `vm1D2VNonlinear` vanishes. -/
@[simp]
lemma vm1D2VBPart_nonlinear (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VBPart (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 U) = 0 := by
  rfl

/-- Transverse electric-field component of `vm1D2VNonlinear` vanishes. -/
@[simp]
lemma vm1D2VE2Part_nonlinear (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE2Part (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 U) = 0 := by
  rfl

/-- Longitudinal electric-field component of `vm1D2VNonlinear` vanishes. -/
@[simp]
lemma vm1D2VE1Part_nonlinear (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VE1Part (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 U) = 0 := by
  rfl

/-- Velocity-sum conservation of `vm1D2VNonlinear`: because $\mathbf{E}_1 + v_2 \mathbf{B}$ is
independent of $v_1$ and $\mathbf{E}_2 - v_1 \mathbf{B}$ is independent of $v_2$, summing over
$(j_2, j_1)$ vanishes whenever `velDiff1` and `velDiff2` are conservative. -/
theorem sum_vm1D2VNonlinear_eq_zero (k Nx Nv1 Nv2 : ℕ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (hcons1 : ∀ g : Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ, ∑ j1 : Fin Nv1, velDiff1 g j1 = 0)
    (hcons2 : ∀ g : Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ, ∑ j2 : Fin Nv2, velDiff2 g j2 = 0)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      vm1D2VDistPart (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 U) (j2, j1) = 0 := by
  simp only [vm1D2VDistPart_nonlinear, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j2 • vm1D2VBPart U) *ᵥ
        velDiff1 (fun i1 ↦ vm1D2VDistPart U (j2, i1)) j1 = 0 := by
    refine Finset.sum_eq_zero fun j2 _ ↦ ?_
    have hlin : ∑ j1 : Fin Nv1,
        dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j2 • vm1D2VBPart U) *ᵥ
          velDiff1 (fun i1 ↦ vm1D2VDistPart U (j2, i1)) j1 =
        dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j2 • vm1D2VBPart U) *ᵥ
          ∑ j1 : Fin Nv1, velDiff1 (fun i1 ↦ vm1D2VDistPart U (j2, i1)) j1 :=
      (map_sum (Matrix.mulVecLin (dgFieldMulMatrix k Nx (vm1D2VE1Part U + v2 j2 • vm1D2VBPart U)))
        _ _).symm
    rw [hlin, hcons1, Matrix.mulVec_zero]
  have h2 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j1 • vm1D2VBPart U) *ᵥ
        velDiff2 (fun i2 ↦ vm1D2VDistPart U (i2, j1)) j2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j1 _ ↦ ?_
    have hlin : ∑ j2 : Fin Nv2,
        dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j1 • vm1D2VBPart U) *ᵥ
          velDiff2 (fun i2 ↦ vm1D2VDistPart U (i2, j1)) j2 =
        dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j1 • vm1D2VBPart U) *ᵥ
          ∑ j2 : Fin Nv2, velDiff2 (fun i2 ↦ vm1D2VDistPart U (i2, j1)) j2 :=
      (map_sum (Matrix.mulVecLin (dgFieldMulMatrix k Nx (vm1D2VE2Part U - v1 j1 • vm1D2VBPart U)))
        _ _).symm
    rw [hlin, hcons2, Matrix.mulVec_zero]
  rw [h1, h2, neg_zero, sub_zero]

/-- Discrete Poisson residual linear functional for the 1dx-2dv Vlasov–Maxwell system:
$\Phi_{\mathrm{VM}}(U) = (A + \Pi)\mathbf{E}_1 + \Delta v_1 \Delta v_2 \sum_{j_2, j_1}
(I - \Pi)\mathbf{f}_{j_2, j_1}$. -/
def vm1D2VPoissonResidual (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ) :
    (VM1D2VIdx k Nx Nv1 Nv2 → ℝ) →ₗ[ℝ] (Fin Nx × Fin (k + 1) → ℝ) where
  toFun U :=
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U +
      (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)
  map_add' U V := by
    simp only [vm1D2VE1Part_add, vm1D2VDistPart_add, Matrix.mulVec_add, Finset.sum_add_distrib,
      smul_add]
    abel
  map_smul' r U := by
    simp only [vm1D2VE1Part_smul, vm1D2VDistPart_smul, Matrix.mulVec_smul, ← Finset.smul_sum,
      smul_comm (dv1 * dv2) r, smul_add, RingHom.id_apply]

/-- Evaluation formula for `vm1D2VPoissonResidual`. -/
@[simp]
lemma vm1D2VPoissonResidual_apply (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 U =
      (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U +
        (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) := by
  rfl

/-- Equivalence between vanishing of `vm1D2VPoissonResidual` and the discrete Poisson equation
$(A + \Pi)\mathbf{E}_1 = -\Delta v_1 \Delta v_2 \sum_{j_2, j_1} (I - \Pi)\mathbf{f}_{j_2, j_1}$
(Proposition 5, L1101). -/
theorem vm1D2VPoissonResidual_eq_zero_iff (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 U = 0 ↔
      (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U =
        -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) := by
  rw [vm1D2VPoissonResidual_apply, add_eq_zero_iff_eq_neg]

/-- The discrete Poisson residual annihilates the 1dx-2dv Vlasov–Maxwell linear operator:
$\Phi_{\mathrm{VM}}(L U) = 0$ for all $U$. -/
theorem vm1D2VPoissonResidual_linear_eq_zero (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2
      (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2 *ᵥ U) = 0 := by
  rw [vm1D2VPoissonResidual_apply, vm1D2VE1Part_linear_mulVec]
  simp only [vm1D2VDistPart_linear_mulVec]
  have h1 : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
      (-((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)))) =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        v1 j1 • (dgMatrix k Nx dx *ᵥ vm1D2VDistPart U (j2, j1))) := by
    have hlin1 : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) =
        ∑ j2 : Fin Nv2, (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
          ∑ j1 : Fin Nv1, v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) :=
      map_sum (Matrix.mulVecLin (dgMatrix k Nx dx + dgProjection k Nx)) _ _
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hlin1]
    congr 2
    refine Finset.sum_congr rfl fun j2 _ ↦ ?_
    have hlin2 : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
        ∑ j1 : Fin Nv1, v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) =
        ∑ j1 : Fin Nv1, (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ
          (v1 j1 • ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1))) :=
      map_sum (Matrix.mulVecLin (dgMatrix k Nx dx + dgProjection k Nx)) _ _
    rw [hlin2]
    refine Finset.sum_congr rfl fun j1 _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_mulVec, dgMatrix_add_dgProjection_mul_one_sub]
  have h2 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      (1 - dgProjection k Nx) *ᵥ (v1 j1 • (dgMatrix k Nx dx *ᵥ vm1D2VDistPart U (j2, j1))) =
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        v1 j1 • (dgMatrix k Nx dx *ᵥ vm1D2VDistPart U (j2, j1)) := by
    refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ ?_
    rw [Matrix.mulVec_smul, mulVec_mulVec, Matrix.sub_mul, one_mul, dgProjection_mul_dgMatrix,
      sub_zero]
  rw [h1, h2, neg_add_cancel]

/-- Invariance of `vm1D2VPoissonResidual` under the exact linear flow $\exp(t L)$. -/
theorem vm1D2VPoissonResidual_exp_eq (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (t : ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2
      (NormedSpace.exp (t • vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) *ᵥ U) =
      vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 U :=
  linear_invariant_exp_smul (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2)
    (vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2)
    (vm1D2VPoissonResidual_linear_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) t U

/-- Any state increment with zero $\mathbf{E}_1$ component and zero velocity-summed distribution
lies in the kernel of `vm1D2VPoissonResidual`. -/
theorem vm1D2VPoissonResidual_eq_zero_of_sum_eq_zero (k Nx Nv1 Nv2 : ℕ) [NeZero Nx]
    (dx dv1 dv2 : ℝ) (V : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hE1 : vm1D2VE1Part V = 0)
    (hf : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart V (j2, j1) = 0) :
    vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 V = 0 := by
  rw [vm1D2VPoissonResidual_apply, hE1, Matrix.mulVec_zero, zero_add]
  have hsum : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart V (j2, j1) =
      (1 - dgProjection k Nx) *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart V (j2, j1) := by
    have h1 : (1 - dgProjection k Nx) *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart V (j2, j1) =
        ∑ j2 : Fin Nv2, (1 - dgProjection k Nx) *ᵥ ∑ j1 : Fin Nv1, vm1D2VDistPart V (j2, j1) :=
      map_sum (Matrix.mulVecLin (1 - dgProjection k Nx)) _ _
    rw [h1]
    refine Finset.sum_congr rfl fun j2 _ ↦ ?_
    exact (map_sum (Matrix.mulVecLin (1 - dgProjection k Nx)) _ _).symm
  rw [hsum, hf, Matrix.mulVec_zero, smul_zero]

/-- Exact longitudinal electric-field update identity (eq. (1129)) for one step of the Lawson
Euler scheme with any conservative nonlinearity $N$:
$\mathbf{E}_1^{n+1} = \mathbf{E}_1^n + \Delta v_1 \Delta v_2 (A + \Pi)^{-1} \sum_{j_2, j_1}
((I - \Pi)\mathbf{f}_{j_2, j_1}^n - (I - \Pi)\mathbf{f}_{j_2, j_1}^{n+1})$. -/
theorem vm1D2V_lawsonEulerStep_E1_eq {k Nx Nv1 Nv2 : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    (dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (VM1D2VIdx k Nx Nv1 Nv2 → ℝ) → (VM1D2VIdx k Nx Nv1 Nv2 → ℝ))
    (hN_E1 : ∀ U, vm1D2VE1Part (N U) = 0)
    (hN_sum : ∀ U, ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart (N U) (j2, j1) = 0)
    (dt : ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ) :
    let U' := lawsonEulerStep (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N dt U
    vm1D2VE1Part U' = vm1D2VE1Part U +
      (dv1 * dv2) • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) -
            (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U' (j2, j1))) := by
  intro U'
  have hΦN : ∀ V, vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 (N V) = 0 := fun V ↦
    vm1D2VPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 (N V)
      (hN_E1 V) (hN_sum V)
  have hpres : vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 U' =
      vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 U := by
    have h1 := lawsonEulerIter_preserves_invariant
      (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N
      (vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2)
      (vm1D2VPoissonResidual_linear_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) hΦN dt U 1
    simpa [lawsonEulerIter_succ, lawsonEulerIter_zero] using h1
  have hdiff : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ (vm1D2VE1Part U' - vm1D2VE1Part U) =
      (dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) -
          (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U' (j2, j1)) := by
    rw [Matrix.mulVec_sub]
    simp only [Finset.sum_sub_distrib, smul_sub]
    rw [vm1D2VPoissonResidual_apply, vm1D2VPoissonResidual_apply] at hpres
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hpres, add_sub_cancel_left])
  have hdet : IsUnit (dgMatrix k Nx dx + dgProjection k Nx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection hdx)
  have hsub : vm1D2VE1Part U' - vm1D2VE1Part U =
      (dv1 * dv2) • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) -
            (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U' (j2, j1))) := by
    calc vm1D2VE1Part U' - vm1D2VE1Part U
        = ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *
            (dgMatrix k Nx dx + dgProjection k Nx)) *ᵥ (vm1D2VE1Part U' - vm1D2VE1Part U) := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      _ = (dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
            ((dgMatrix k Nx dx + dgProjection k Nx) *ᵥ (vm1D2VE1Part U' - vm1D2VE1Part U)) := by
          rw [mulVec_mulVec]
      _ = (dv1 * dv2) • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
            ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
              ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) -
                (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U' (j2, j1))) := by
          rw [hdiff, Matrix.mulVec_smul]
  exact eq_add_of_sub_eq' hsub

/-- Proposition 5 (first-order Lawson Euler, L1098–1135): for any conservative nonlinearity $N$,
the 1dx-2dv exponential DG Lawson Euler scheme preserves the discrete Poisson equation
$(A + \Pi)\mathbf{E}_1^n = -\Delta v_1 \Delta v_2 \sum_{j_2, j_1} (I - \Pi)\mathbf{f}_{j_2, j_1}^n$
for all $n \in \mathbb{N}$ whenever it holds at $n = 0$. -/
theorem proposition5_vm1D2V_lawsonEuler (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (VM1D2VIdx k Nx Nv1 Nv2 → ℝ) → (VM1D2VIdx k Nx Nv1 Nv2 → ℝ))
    (hN_E1 : ∀ U, vm1D2VE1Part (N U) = 0)
    (hN_sum : ∀ U, ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart (N U) (j2, j1) = 0)
    (dt : ℝ) (U₀ : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)))
    (n : ℕ) :
    let Un := lawsonEulerIter (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part Un =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart Un (j2, j1)) := by
  intro Un
  rw [← vm1D2VPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 (N V) = 0 := fun V ↦
    vm1D2VPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 (N V)
      (hN_E1 V) (hN_sum V)
  rw [lawsonEulerIter_preserves_invariant (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N
    (vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2)
    (vm1D2VPoissonResidual_linear_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (vm1D2VPoissonResidual_eq_zero_iff k Nx Nv1 Nv2 dx dv1 dv2 U₀).mpr hinit

/-- Proposition 5 (general explicit Lawson Runge–Kutta, L1098–1135): for any $s$-stage
`ButcherTableau` $T$ and any conservative nonlinearity $N$, the 1dx-2dv explicit Lawson–RK
exponential DG scheme preserves the discrete Poisson equation for all $n \in \mathbb{N}$. -/
theorem proposition5_vm1D2V_lawsonRK {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (VM1D2VIdx k Nx Nv1 Nv2 → ℝ) → (VM1D2VIdx k Nx Nv1 Nv2 → ℝ))
    (hN_E1 : ∀ U, vm1D2VE1Part (N U) = 0)
    (hN_sum : ∀ U, ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, vm1D2VDistPart (N U) (j2, j1) = 0)
    (dt : ℝ) (U₀ : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)))
    (n : ℕ) :
    let Un := lawsonRKIter T (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part Un =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart Un (j2, j1)) := by
  intro Un
  rw [← vm1D2VPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2 (N V) = 0 := fun V ↦
    vm1D2VPoissonResidual_eq_zero_of_sum_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 (N V)
      (hN_E1 V) (hN_sum V)
  rw [lawsonRKIter_preserves_invariant T (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) N
    (vm1D2VPoissonResidual k Nx Nv1 Nv2 dx dv1 dv2)
    (vm1D2VPoissonResidual_linear_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (vm1D2VPoissonResidual_eq_zero_iff k Nx Nv1 Nv2 dx dv1 dv2 U₀).mpr hinit

/-- Proposition 5 instantiated with the concrete Lorentz-force DG–FD nonlinearity
`vm1D2VNonlinear` and arbitrary conservative velocity difference operators `velDiff1`,
`velDiff2`. -/
theorem proposition5_vm1D2V_lawsonRK_nonlinear {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] (dx dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (velDiff1 : (Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (velDiff2 : (Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ) → Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ)
    (hcons1 : ∀ g : Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ, ∑ j1 : Fin Nv1, velDiff1 g j1 = 0)
    (hcons2 : ∀ g : Fin Nv2 → Fin Nx × Fin (k + 1) → ℝ, ∑ j2 : Fin Nv2, velDiff2 g j2 = 0)
    (dt : ℝ) (U₀ : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)))
    (n : ℕ) :
    let Un := lawsonRKIter T (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2)
      (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2) dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part Un =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart Un (j2, j1)) :=
  proposition5_vm1D2V_lawsonRK T k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
    (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2)
    (vm1D2VE1Part_nonlinear k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2)
    (sum_vm1D2VNonlinear_eq_zero k Nx Nv1 Nv2 v1 v2 velDiff1 velDiff2 hcons1 hcons2)
    dt U₀ hinit n

/-- Proposition 5 concretely instantiated with fourth-order centered finite differences
`centralDiff4` (CD4) in both $v_1$ and $v_2$ and any explicit Lawson Runge–Kutta
`ButcherTableau`. -/
theorem proposition5_vm1D2V_lawsonRK_CD4 {s : ℕ} (T : ButcherTableau s)
    (k Nx Nv1 Nv2 : ℕ) [NeZero Nx] [NeZero Nv1] [NeZero Nv2]
    (dx dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (dt : ℝ) (U₀ : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hinit : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)))
    (n : ℕ) :
    let Un := lawsonRKIter T (vm1D2VLinearMatrix k Nx Nv1 Nv2 dx dv1 dv2 v1 v2)
      (vm1D2VNonlinear k Nx Nv1 Nv2 v1 v2 (centralDiff4 dv1) (centralDiff4 dv2)) dt U₀ n
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part Un =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart Un (j2, j1)) :=
  proposition5_vm1D2V_lawsonRK_nonlinear T k Nx Nv1 Nv2 dx dv1 dv2 v1 v2
    (centralDiff4 dv1) (centralDiff4 dv2) (sum_centralDiff4 dv1) (sum_centralDiff4 dv2)
    dt U₀ hinit n

/-- Zero-projection consequence (L1107): any 1dx-2dv state satisfying the discrete Poisson
equation $(A + \Pi)\mathbf{E}_1 = -\Delta v_1 \Delta v_2 \sum_{j_2, j_1}
(I - \Pi)\mathbf{f}_{j_2, j_1}$ automatically satisfies $\Pi \mathbf{E}_1 = 0$. -/
theorem vm1D2VPoisson_implies_dgProjection_E1_eq_zero (k Nx Nv1 Nv2 : ℕ) [NeZero Nx]
    (dx dv1 dv2 : ℝ) (U : VM1D2VIdx k Nx Nv1 Nv2 → ℝ)
    (hP : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1))) :
    dgProjection k Nx *ᵥ vm1D2VE1Part U = 0 := by
  have hlhs : dgProjection k Nx *ᵥ ((dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U) =
      dgProjection k Nx *ᵥ vm1D2VE1Part U := by
    rw [mulVec_mulVec, Matrix.mul_add, dgProjection_mul_dgMatrix, dgProjection_mul_self, zero_add]
  have hrhs : dgProjection k Nx *ᵥ
      (-((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1))) = 0 := by
    have hlin1 : dgProjection k Nx *ᵥ
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) =
        ∑ j2 : Fin Nv2, dgProjection k Nx *ᵥ
          ∑ j1 : Fin Nv1, (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) :=
      map_sum (Matrix.mulVecLin (dgProjection k Nx)) _ _
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, hlin1]
    have hzero : ∀ j2 : Fin Nv2, dgProjection k Nx *ᵥ
        ∑ j1 : Fin Nv1, (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) = 0 := by
      intro j2
      have hlin2 : dgProjection k Nx *ᵥ
          ∑ j1 : Fin Nv1, (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1) =
          ∑ j1 : Fin Nv1, dgProjection k Nx *ᵥ
            ((1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U (j2, j1)) :=
        map_sum (Matrix.mulVecLin (dgProjection k Nx)) _ _
      rw [hlin2]
      refine Finset.sum_eq_zero fun j1 _ ↦ ?_
      rw [mulVec_mulVec, Matrix.mul_sub, mul_one, dgProjection_mul_self, sub_self,
        Matrix.zero_mulVec]
    simp [hzero]
  rw [← hlhs, hP, hrhs]

/-- Exact discrete Poisson initial-data solver for 1dx-2dv Vlasov–Maxwell (Proposition 5): for any
$\Delta x \ne 0$ and any initial $(\mathbf{f}^0, \mathbf{B}^0, \mathbf{E}_2^0)$, the constructed
initial state $U_0 = (\mathbf{f}^0, \mathbf{B}^0, \mathbf{E}_2^0,
-\Delta v_1 \Delta v_2 (A + \Pi)^{-1}\sum_{j_2, j_1} (I - \Pi)\mathbf{f}_{j_2, j_1}^0)$
satisfies the discrete Poisson hypothesis together with $\Pi \mathbf{E}_1^0 = 0$. -/
theorem vm1D2VPoisson_initial_exists {k Nx Nv1 Nv2 : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    (dv1 dv2 : ℝ) (f₀ : Fin Nv2 × Fin Nv1 → Fin Nx × Fin (k + 1) → ℝ)
    (B₀ E2₀ : Fin Nx × Fin (k + 1) → ℝ) :
    let E1₀ := -((dv1 * dv2) • ((dgMatrix k Nx dx + dgProjection k Nx)⁻¹ *ᵥ
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (1 - dgProjection k Nx) *ᵥ f₀ (j2, j1)))
    let U₀ := vm1D2VState f₀ B₀ E2₀ E1₀
    (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)) ∧
      dgProjection k Nx *ᵥ vm1D2VE1Part U₀ = 0 := by
  intro E1₀ U₀
  have hdet : IsUnit (dgMatrix k Nx dx + dgProjection k Nx).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dgMatrix_add_dgProjection hdx)
  have hP : (dgMatrix k Nx dx + dgProjection k Nx) *ᵥ vm1D2VE1Part U₀ =
      -((dv1 * dv2) • ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (1 - dgProjection k Nx) *ᵥ vm1D2VDistPart U₀ (j2, j1)) := by
    simp only [U₀, E1₀, vm1D2VE1Part_vm1D2VState, vm1D2VDistPart_vm1D2VState, Matrix.mulVec_neg,
      Matrix.mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  exact ⟨hP, vm1D2VPoisson_implies_dgProjection_E1_eq_zero k Nx Nv1 Nv2 dx dv1 dv2 U₀ hP⟩

end

end

end Papers.arxiv_2307_15899
