module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Franceschini, Claudia Zoccarato,
   Selena Baldan, Matteo Frigo, Massimiliano Ferronato, Carlo Janna, Giovanni Isotton, Pietro
   Teatini, "Unexpected fault activation due to underground gas storage in produced reservoirs.
   Part I: Mathematical model and mechanisms", arXiv:2308.02198,
   https://arxiv.org/abs/2308.02198. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2308_02198.ContactKinematics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variational Formulation, Active-Set Reduction, and Saddle-Point Newton Jacobian

Formalization under standard Lean axioms of the mixed variational formulation, active-set
reduction, and linearized saddle-point Newton system for frictional poromechanical contact:

1. **Admissible fault traction cone and Signorini–Coulomb variational inequality**:
   - The literal source traction cone `Papers.arxiv_2308_02198.isAdmissibleTractionLiteral`
     (with $v_N \le 0$) and its exact characterization
     `Papers.arxiv_2308_02198.isAdmissibleTractionLiteral_iff`, showing that compressive tractions
     $t_N < 0$ are excluded (`Papers.arxiv_2308_02198.not_isAdmissibleTractionLiteral_of_tN_neg`).
   - The repaired unilateral dual traction cone `Papers.arxiv_2308_02198.isAdmissibleTraction`
     (with $v_N \ge 0$, dual to non-interpenetration $g_N \ge 0$), its characterization
     `Papers.arxiv_2308_02198.isAdmissibleTraction_iff`, inclusion of every Signorini–Coulomb
     state (`Papers.arxiv_2308_02198.isAdmissibleTraction_of_signorini_coulomb`), convexity of the
     multi-element discrete admissible traction set
     `Papers.arxiv_2308_02198.discreteAdmissibleTractionSet`, equivalence with Stampacchia
     variational inequalities `GameTheory.IsVariationalInequalitySol`, and full equivalence between
     the discrete contact variational inequality `Papers.arxiv_2308_02198.IsContactVarIneq` and
     pointwise Signorini–Coulomb contact conditions
     (`Papers.arxiv_2308_02198.isContactVarIneq_iff_signorini_coulomb`).
2. **Weak linear momentum balance residual**:
   `Papers.arxiv_2308_02198.totalStressWeakResidual` and
   `Papers.arxiv_2308_02198.weakMomentumResidual`, boundary-splitting equivalence under Terzaghi's
   effective stress principle (`Papers.arxiv_2308_02198.totalStressWeakResidual_eq_weakMomentum`),
   and test-function linearity.
3. **Active-set partitioning and variational equality reduction**:
   `Papers.arxiv_2308_02198.FaultMode`, `Papers.arxiv_2308_02198.FaultActiveSet`,
   `Papers.arxiv_2308_02198.activeSetTractionResidual`, exact equivalence with elemental stick,
   slip, and open equality constraints
   (`Papers.arxiv_2308_02198.forall_activeSetTractionResidual_eq_zero_iff`), and convergence
   soundness into strong operating modes and the contact variational inequality
   (`Papers.arxiv_2308_02198.activeSet_convergence_soundness`).
4. **Mixed saddle-point Newton Jacobian and non-symmetry under fault sliding**:
   `Papers.arxiv_2308_02198.newtonBlockJacobian`, `Papers.arxiv_2308_02198.newtonBlockResidual`,
   `Papers.arxiv_2308_02198.newtonUpdate`, saddle-point nonsingularity in the pure-stick regime
   (`Papers.arxiv_2308_02198.isUnit_newtonBlockJacobian_stick`), exact Fréchet derivatives of the
   Coulomb sliding traction map (`Papers.arxiv_2308_02198.hasDerivAt_slidingTraction_tN` and
   `Papers.arxiv_2308_02198.hasFDerivAt_slidingTraction_dgT`), and proof that frictional sliding
   renders the block Newton Jacobian non-symmetric
   (`Papers.arxiv_2308_02198.not_isSymm_newtonBlockJacobian_of_slip`).

## Main declarations

- `Papers.arxiv_2308_02198.isAdmissibleTractionLiteral`,
  `Papers.arxiv_2308_02198.isAdmissibleTractionLiteral_iff`,
  `Papers.arxiv_2308_02198.not_isAdmissibleTractionLiteral_of_tN_neg`,
  `Papers.arxiv_2308_02198.isAdmissibleTraction`,
  `Papers.arxiv_2308_02198.isAdmissibleTraction_iff`,
  `Papers.arxiv_2308_02198.isAdmissibleTraction_of_signorini_coulomb`,
  `Papers.arxiv_2308_02198.discreteAdmissibleTractionSet`,
  `Papers.arxiv_2308_02198.IsContactVarIneq`,
  `Papers.arxiv_2308_02198.isContactVarIneq_iff_signorini_coulomb`.
- `Papers.arxiv_2308_02198.totalStressWeakResidual`,
  `Papers.arxiv_2308_02198.weakMomentumResidual`,
  `Papers.arxiv_2308_02198.totalStressWeakResidual_eq_weakMomentum`.
- `Papers.arxiv_2308_02198.FaultMode`, `Papers.arxiv_2308_02198.FaultActiveSet`,
  `Papers.arxiv_2308_02198.activeSetTractionResidual`,
  `Papers.arxiv_2308_02198.forall_activeSetTractionResidual_eq_zero_iff`,
  `Papers.arxiv_2308_02198.activeSet_convergence_soundness`.
- `Papers.arxiv_2308_02198.newtonBlockJacobian`,
  `Papers.arxiv_2308_02198.newtonBlockJacobian_mulVec_eq_neg_iff`,
  `Papers.arxiv_2308_02198.isUnit_newtonBlockJacobian_stick`,
  `Papers.arxiv_2308_02198.hasDerivAt_slidingTraction_tN`,
  `Papers.arxiv_2308_02198.hasFDerivAt_slidingTraction_dgT`,
  `Papers.arxiv_2308_02198.not_isSymm_newtonBlockJacobian_of_slip`.

## Source correspondence

- `02_Model.tex`, Subsection "Variational formulation and
  discretization" (lines 345–479) and Subsection "Linearization and linear system solution"
  (lines 480–530):
  - Admissible traction cone `\label{eq:Mdef}` (lines 371–377):
    `Papers.arxiv_2308_02198.isAdmissibleTractionLiteral`,
    `Papers.arxiv_2308_02198.isAdmissibleTraction`,
    `Papers.arxiv_2308_02198.isAdmissibleTraction_iff`,
    `Papers.arxiv_2308_02198.discreteAdmissibleTractionSet`.
  - Weak momentum residual `\label{eq:ResU}` (lines 387–399):
    `Papers.arxiv_2308_02198.totalStressWeakResidual`,
    `Papers.arxiv_2308_02198.weakMomentumResidual`,
    `Papers.arxiv_2308_02198.totalStressWeakResidual_eq_weakMomentum`.
  - Contact variational inequality `\label{eq:ResT}` (lines 405–408):
    `Papers.arxiv_2308_02198.IsContactVarIneq`,
    `Papers.arxiv_2308_02198.isContactVarIneq_iff_signorini_coulomb`.
  - Active-set variational equality `\label{eq:ResTeq}` (lines 413–428):
    `Papers.arxiv_2308_02198.FaultMode`, `Papers.arxiv_2308_02198.FaultActiveSet`,
    `Papers.arxiv_2308_02198.activeSetTractionResidual`,
    `Papers.arxiv_2308_02198.forall_activeSetTractionResidual_eq_zero_iff`,
    `Papers.arxiv_2308_02198.activeSet_convergence_soundness`.
  - Block Newton linearization and non-symmetric saddle-point Jacobian (lines 480–530):
    `Papers.arxiv_2308_02198.newtonBlockJacobian`,
    `Papers.arxiv_2308_02198.newtonBlockJacobian_mulVec_eq_neg_iff`,
    `Papers.arxiv_2308_02198.isUnit_newtonBlockJacobian_stick`,
    `Papers.arxiv_2308_02198.hasDerivAt_slidingTraction_tN`,
    `Papers.arxiv_2308_02198.hasFDerivAt_slidingTraction_dgT`,
    `Papers.arxiv_2308_02198.not_isSymm_newtonBlockJacobian_of_slip`.

## Formalization Notes

- In `02_Model.tex` (Eq. (15), line 375), the
  test-displacement normal sign in the definition of $\mathcal{M}(t_N, \|\vec{g}_T\|)$ is written as
  $v_N \le 0$. Under the paper's compressive traction sign $t_N \le 0$ (Eq. (2a)) and gap sign
  $g_N \ge 0$ (Eq. (2b)), $v_N \le 0$ forces $\mu_N \ge 0$
  (`Papers.arxiv_2308_02198.isAdmissibleTractionLiteral_iff`), excluding every compressed state
  $t_N < 0$ (`Papers.arxiv_2308_02198.not_isAdmissibleTractionLiteral_of_tN_neg`). Reversing the
  test sign to $v_N \ge 0$ (`Papers.arxiv_2308_02198.isAdmissibleTraction`) yields
  $\mu_N \le 0 \wedge \|\mu_T\|_2 \le \tau_{\max}$ and restores full equivalence with the contact
  variational inequality (`Papers.arxiv_2308_02198.isContactVarIneq_iff_signorini_coulomb`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02198

noncomputable section

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Admissible Traction Cone and Signorini–Coulomb Variational Inequality -/

section AdmissibleTractionCone

variable {d : ℕ}

/-- Literal source formulation of the admissible traction cone $\mathcal{M}(t_N, \|\vec{g}_T\|_2)$
from `02_Model.tex` Eq. (15) with test normal inequality $v_N \le 0$. -/
def isAdmissibleTractionLiteral (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), normalComp nf v ≤ 0 → ⟪μ, v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖

theorem isAdmissibleTractionLiteral_def (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    isAdmissibleTractionLiteral nf τMax μ ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        normalComp nf v ≤ 0 → ⟪μ, v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖ :=
  Iff.rfl

/-- Characterization of the literal Eq. (15) cone for a unit normal `‖nf‖ = 1` and `0 ≤ τMax`:
testing against $v_N \le 0$ forces non-negative normal traction $\mu_N \ge 0$ together with
$\|\mu_T\|_2 \le \tau_{\max}$. -/
theorem isAdmissibleTractionLiteral_iff {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (μ : EuclideanSpace ℝ (Fin d)) :
    isAdmissibleTractionLiteral nf τMax μ ↔
      0 ≤ normalComp nf μ ∧ ‖tangentialComp nf μ‖ ≤ τMax := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h (-nf) (by simp [hnf])
      rw [tangentialComp_neg, norm_neg, tangentialComp_self hnf, norm_zero,
        mul_zero, inner_neg_right, real_inner_comm] at h1
      linarith [normalComp_def nf μ]
    · let μT := tangentialComp nf μ
      have h2 := h μT (by simp [μT, normalComp_tangentialComp hnf])
      rw [tangentialComp_idem hnf] at h2
      have hinner : ⟪μ, μT⟫_ℝ = ‖μT‖ ^ 2 := by
        rw [inner_eq_normalComp_mul_add_tangentialComp hnf μ μT,
          normalComp_tangentialComp hnf, mul_zero, zero_add, tangentialComp_idem hnf,
          real_inner_self_eq_norm_sq]
      rw [hinner] at h2
      by_cases h0 : μT = 0
      · simpa [μT, h0] using hτ
      · have hpos : 0 < ‖μT‖ := norm_pos_iff.mpr h0
        nlinarith
  · rintro ⟨hμN, hμT⟩ v hvN
    rw [inner_eq_normalComp_mul_add_tangentialComp hnf μ v]
    have h1 : normalComp nf μ * normalComp nf v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμN hvN
    have h2 : ⟪tangentialComp nf μ, tangentialComp nf v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hμT (norm_nonneg _))
    linarith

/-- Any strictly compressed fault state ($t_N < 0$) fails membership in the literal Eq. (15) cone
when `‖nf‖ = 1` and `0 ≤ τMax`. -/
theorem not_isAdmissibleTractionLiteral_of_tN_neg {nf t : EuclideanSpace ℝ (Fin d)}
    (hnf : ‖nf‖ = 1) {τMax : ℝ} (hτ : 0 ≤ τMax) (htN : normalComp nf t < 0) :
    ¬ isAdmissibleTractionLiteral nf τMax t := by
  rw [isAdmissibleTractionLiteral_iff hnf hτ]
  exact fun ⟨hge, _⟩ ↦ not_le_of_gt htN hge

/-- Repaired unilateral dual cone of admissible fault tractions $\mathcal{M}(t_N, \|\vec{g}_T\|_2)$
tested against non-interpenetrating virtual jumps $v_N \ge 0$:
$\langle \mu, v \rangle \le \tau_{\max} \|v_T\|_2$ for all $v$ with $v_N \ge 0$. -/
def isAdmissibleTraction (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ normalComp nf v → ⟪μ, v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖

theorem isAdmissibleTraction_def (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    isAdmissibleTraction nf τMax μ ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        0 ≤ normalComp nf v → ⟪μ, v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖ :=
  Iff.rfl

/-- Exact characterization of `isAdmissibleTraction` for a unit normal `‖nf‖ = 1` and `0 ≤ τMax`:
$\mu$ belongs to the dual cone iff normal traction is compressive ($\mu_N \le 0$) and shear
traction satisfies Coulomb's yield bound ($\|\mu_T\|_2 \le \tau_{\max}$). -/
theorem isAdmissibleTraction_iff {nf : EuclideanSpace ℝ (Fin d)} (hnf : ‖nf‖ = 1)
    {τMax : ℝ} (hτ : 0 ≤ τMax) (μ : EuclideanSpace ℝ (Fin d)) :
    isAdmissibleTraction nf τMax μ ↔ normalComp nf μ ≤ 0 ∧ ‖tangentialComp nf μ‖ ≤ τMax := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h nf (by simp [hnf])
      rw [tangentialComp_self hnf, norm_zero, mul_zero, real_inner_comm] at h1
      simpa [normalComp_def] using h1
    · let μT := tangentialComp nf μ
      have h2 := h μT (by simp [μT, normalComp_tangentialComp hnf])
      rw [tangentialComp_idem hnf] at h2
      have hinner : ⟪μ, μT⟫_ℝ = ‖μT‖ ^ 2 := by
        rw [inner_eq_normalComp_mul_add_tangentialComp hnf μ μT,
          normalComp_tangentialComp hnf, mul_zero, zero_add, tangentialComp_idem hnf,
          real_inner_self_eq_norm_sq]
      rw [hinner] at h2
      by_cases h0 : μT = 0
      · simpa [μT, h0] using hτ
      · have hpos : 0 < ‖μT‖ := norm_pos_iff.mpr h0
        nlinarith
  · rintro ⟨hμN, hμT⟩ v hvN
    rw [inner_eq_normalComp_mul_add_tangentialComp hnf μ v]
    have h1 : normalComp nf μ * normalComp nf v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμN hvN
    have h2 : ⟪tangentialComp nf μ, tangentialComp nf v⟫_ℝ ≤ τMax * ‖tangentialComp nf v‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hμT (norm_nonneg _))
    linarith

/-- Zero traction is admissible whenever $\tau_{\max} \ge 0$. -/
theorem isAdmissibleTraction_zero (nf : EuclideanSpace ℝ (Fin d)) {τMax : ℝ} (hτ : 0 ≤ τMax) :
    isAdmissibleTraction nf τMax 0 := by
  intro v _
  rw [inner_zero_left]
  exact mul_nonneg hτ (norm_nonneg _)

/-- Every traction state satisfying Signorini normal contact and Coulomb friction belongs to the
admissible traction cone `isAdmissibleTraction`. -/
theorem isAdmissibleTraction_of_signorini_coulomb {nf t dgT : EuclideanSpace ℝ (Fin d)}
    (hnf : ‖nf‖ = 1) {gN τMax : ℝ}
    (hSig : IsSignoriniNormal (normalComp nf t) gN)
    (hCoul : IsCoulombFriction (tangentialComp nf t) dgT τMax) :
    isAdmissibleTraction nf τMax t :=
  (isAdmissibleTraction_iff hnf hCoul.tauMax_nonneg t).mpr ⟨hSig.tN_nonpos, hCoul.norm_le⟩

/-- Pointwise admissible traction set
$\{ \mu \in \mathbb{R}^d \mid \text{isAdmissibleTraction } n_f \, \tau_{\max} \, \mu \}$. -/
def admissibleTractionSet (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {μ | isAdmissibleTraction nf τMax μ}

/-- Convexity of the admissible traction cone `admissibleTractionSet nf τMax`. -/
theorem convex_admissibleTractionSet (nf : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    Convex ℝ (admissibleTractionSet nf τMax) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab v hv
  calc ⟪a • μ₁ + b • μ₂, v⟫_ℝ
      = a * ⟪μ₁, v⟫_ℝ + b * ⟪μ₂, v⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ ≤ a * (τMax * ‖tangentialComp nf v‖) + b * (τMax * ‖tangentialComp nf v‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (h₁ v hv) ha)
            (mul_le_mul_of_nonneg_left (h₂ v hv) hb)
    _ = (a + b) * (τMax * ‖tangentialComp nf v‖) := by ring
    _ = τMax * ‖tangentialComp nf v‖ := by rw [hab, one_mul]

/-- Discrete multi-element admissible traction set $\mathcal{M}^h(t_N^h, \|\vec{g}_T^h\|_2)$
indexed by fault interface elements `Ef`. -/
def discreteAdmissibleTractionSet {Ef : Type*}
    (nf : Ef → EuclideanSpace ℝ (Fin d)) (τMax : Ef → ℝ) :
    Set (Ef → EuclideanSpace ℝ (Fin d)) :=
  {μ | ∀ e, isAdmissibleTraction (nf e) (τMax e) (μ e)}

/-- Discrete contact variational inequality (`02_Model.tex` Eq. (16b)):
$t^h \in \mathcal{M}^h(\tau_{\max})$ and
$\sum_e w_e ((t_{e,N}^h - \mu_{e,N}) g_{e,N}
+ \langle t_{e,T}^h - \mu_{e,T}, \Delta g_{e,T} \rangle) \ge 0$
for all $\mu \in \mathcal{M}^h(\tau_{\max})$. -/
def IsContactVarIneq {Ef : Type*} [Fintype Ef] (w : Ef → ℝ)
    (nf t : Ef → EuclideanSpace ℝ (Fin d)) (gN τMax : Ef → ℝ)
    (dgT : Ef → EuclideanSpace ℝ (Fin d)) : Prop :=
  t ∈ discreteAdmissibleTractionSet nf τMax ∧
    ∀ μ ∈ discreteAdmissibleTractionSet nf τMax,
      0 ≤ ∑ e, w e *
        ((normalComp (nf e) (t e) - normalComp (nf e) (μ e)) * gN e +
          ⟪tangentialComp (nf e) (t e) - tangentialComp (nf e) (μ e), dgT e⟫_ℝ)

/-- Equivalence between the discrete contact variational inequality (`Eq. (16b)`) and pointwise
Signorini normal contact + Coulomb frictional contact on every interface element when `w e > 0`,
`0 ≤ τMax e`, `‖nf e‖ = 1`, and $\Delta\vec{g}_T(e)$ is tangential
(`normalComp (nf e) (dgT e) = 0`). -/
theorem isContactVarIneq_iff_signorini_coulomb {Ef : Type*} [Fintype Ef]
    {w : Ef → ℝ} (hw : ∀ e, 0 < w e)
    {nf : Ef → EuclideanSpace ℝ (Fin d)} (hnf : ∀ e, ‖nf e‖ = 1)
    {τMax : Ef → ℝ} (hτ : ∀ e, 0 ≤ τMax e)
    (t : Ef → EuclideanSpace ℝ (Fin d)) (gN : Ef → ℝ)
    {dgT : Ef → EuclideanSpace ℝ (Fin d)} (hdgT : ∀ e, normalComp (nf e) (dgT e) = 0) :
    IsContactVarIneq w nf t gN τMax dgT ↔
      ∀ e, IsSignoriniNormal (normalComp (nf e) (t e)) (gN e) ∧
        IsCoulombFriction (tangentialComp (nf e) (t e)) (dgT e) (τMax e) := by
  classical
  constructor
  · rintro ⟨ht_mem, hvi⟩ e
    have ht_e := (isAdmissibleTraction_iff (hnf e) (hτ e) (t e)).mp (ht_mem e)
    have hvi_e : ∀ μe, isAdmissibleTraction (nf e) (τMax e) μe →
        0 ≤ (normalComp (nf e) (t e) - normalComp (nf e) μe) * gN e +
          ⟪tangentialComp (nf e) (t e) - tangentialComp (nf e) μe, dgT e⟫_ℝ := by
      intro μe hμe
      let μ : Ef → EuclideanSpace ℝ (Fin d) := Function.update t e μe
      have hμ_mem : μ ∈ discreteAdmissibleTractionSet nf τMax := by
        intro e'
        by_cases he' : e' = e
        · subst he'; simp [μ, hμe]
        · simp [μ, he', ht_mem e']
      have hsum := hvi μ hμ_mem
      rw [Finset.sum_eq_single e] at hsum
      · simp only [μ, Function.update_self] at hsum
        exact nonneg_of_mul_nonneg_right hsum (hw e)
      · intro e' _ he'
        simp [μ, he']
      · intro he; exact absurd (Finset.mem_univ e) he
    have hSig : IsSignoriniNormal (normalComp (nf e) (t e)) (gN e) := by
      rw [isSignoriniNormal_iff_variational]
      refine ⟨ht_e.1, fun μN hμN ↦ ?_⟩
      let μe := μN • nf e + tangentialComp (nf e) (t e)
      have hμe_N : normalComp (nf e) μe = μN := by
        simp [μe, normalComp_add, normalComp_smul, hnf e, normalComp_tangentialComp (hnf e)]
      have hμe_T : tangentialComp (nf e) μe = tangentialComp (nf e) (t e) := by
        simp [μe, tangentialComp_add, tangentialComp_smul_normal (hnf e),
          tangentialComp_idem (hnf e)]
      have hμe_adm : isAdmissibleTraction (nf e) (τMax e) μe :=
        (isAdmissibleTraction_iff (hnf e) (hτ e) μe).mpr ⟨hμe_N ▸ hμN, hμe_T ▸ ht_e.2⟩
      have hres := hvi_e μe hμe_adm
      rw [hμe_N, hμe_T, sub_self, inner_zero_left, add_zero] at hres
      exact hres
    have hCoul : IsCoulombFriction (tangentialComp (nf e) (t e)) (dgT e) (τMax e) := by
      rw [isCoulombFriction_iff_max_dissipation (hτ e)]
      refine ⟨ht_e.2, fun μT hμT ↦ ?_⟩
      let μe := normalComp (nf e) (t e) • nf e + tangentialComp (nf e) μT
      have hμe_N : normalComp (nf e) μe = normalComp (nf e) (t e) := by
        simp [μe, normalComp_add, normalComp_smul, hnf e, normalComp_tangentialComp (hnf e)]
      have hμe_T : tangentialComp (nf e) μe = tangentialComp (nf e) μT := by
        simp [μe, tangentialComp_add, tangentialComp_smul_normal (hnf e),
          tangentialComp_idem (hnf e)]
      have hμe_adm : isAdmissibleTraction (nf e) (τMax e) μe := by
        refine (isAdmissibleTraction_iff (hnf e) (hτ e) μe).mpr ⟨hμe_N ▸ ht_e.1, ?_⟩
        rw [hμe_T]
        exact (norm_tangentialComp_le (hnf e) μT).trans hμT
      have hres := hvi_e μe hμe_adm
      rw [hμe_N, sub_self, zero_mul, zero_add, hμe_T] at hres
      have hdg_eq : tangentialComp (nf e) (dgT e) = dgT e := by
        rw [tangentialComp_def, hdgT e, zero_smul, sub_zero]
      have horth : ⟪tangentialComp (nf e) (t e) - tangentialComp (nf e) μT, dgT e⟫_ℝ =
          ⟪tangentialComp (nf e) (t e) - μT, dgT e⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, ← tangentialProj_apply (nf e) μT,
          inner_tangentialProj_left, tangentialProj_apply, hdg_eq]
      rwa [horth] at hres
    exact ⟨hSig, hCoul⟩
  · intro hall
    refine ⟨fun e ↦ isAdmissibleTraction_of_signorini_coulomb (hnf e) (hall e).1 (hall e).2, ?_⟩
    intro μ hμ
    refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e).le ?_
    have hμe := (isAdmissibleTraction_iff (hnf e) (hτ e) (μ e)).mp (hμ e)
    have h1 : 0 ≤ (normalComp (nf e) (t e) - normalComp (nf e) (μ e)) * gN e :=
      ((isSignoriniNormal_iff_variational.mp (hall e).1).2 _ hμe.1)
    have h2 : 0 ≤ ⟪tangentialComp (nf e) (t e) - tangentialComp (nf e) (μ e), dgT e⟫_ℝ :=
      ((isCoulombFriction_iff_max_dissipation (hτ e)).mp (hall e).2).2 _ hμe.2
    linarith

/-- Stampacchia variational inequality interpretation of single-element Coulomb dissipation
on `admissibleTractionSet nf τMax` via `GameTheory.IsVariationalInequalitySol`. -/
theorem isVariationalInequalitySol_coulomb {nf t dgT : EuclideanSpace ℝ (Fin d)}
    (hnf : ‖nf‖ = 1) {τMax : ℝ} (hτ : 0 ≤ τMax)
    (htN : normalComp nf t ≤ 0)
    (hCoul : IsCoulombFriction (tangentialComp nf t) dgT τMax) :
    GameTheory.IsVariationalInequalitySol (admissibleTractionSet nf τMax)
      (fun _ ↦ -tangentialComp nf dgT) t := by
  refine ⟨(isAdmissibleTraction_iff hnf hτ t).mpr ⟨htN, hCoul.norm_le⟩, fun μ hμ ↦ ?_⟩
  have hμT := ((isAdmissibleTraction_iff hnf hτ μ).mp hμ).2
  have hmax := ((isCoulombFriction_iff_max_dissipation hτ).mp hCoul).2 (tangentialComp nf μ) hμT
  rw [← tangentialComp_sub nf t μ, ← tangentialProj_apply, inner_tangentialProj_left,
    tangentialProj_apply, real_inner_comm] at hmax
  rw [inner_neg_left, ← inner_neg_right, neg_sub]
  exact hmax

end AdmissibleTractionCone

/-! ### 2. Weak Linear Momentum Balance Residual -/

section WeakMomentumResidual

variable {d : ℕ}

/-- Total-stress weak virtual-work residual (`02_Model.tex` Eq. (16a), lines 387–393):
$(\nabla^s \eta, \hat{\sigma})_\Omega - \langle \eta^+, \hat{\sigma}^+ n_f^+ \rangle_{\Gamma_f^+}
- \langle \eta^-, \hat{\sigma}^- n_f^- \rangle_{\Gamma_f^-}
- \langle \eta, \bar{t} \rangle_{\Gamma_\sigma} - (\eta, b)_\Omega$. -/
def totalStressWeakResidual
    (Ω Γf Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (volMeas : Measure (EuclideanSpace ℝ (Fin d)))
    (surfMeas : Measure (EuclideanSpace ℝ (Fin d)))
    (η ηTop ηBot b tBar nf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σHat σHatTop σHatBot : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∫ x in Ω, ⟪symmGradField η x, σHat x⟫_ℝ ∂volMeas) -
    (∫ x in Γf,
      ⟪ηTop x, Matrix.toEuclideanLin (σHatTop x) (fractureTopNormal (nf x))⟫_ℝ ∂surfMeas) -
    (∫ x in Γf,
      ⟪ηBot x, Matrix.toEuclideanLin (σHatBot x) (fractureBotNormal (nf x))⟫_ℝ ∂surfMeas) -
    (∫ x in Γσ, ⟪η x, tBar x⟫_ℝ ∂surfMeas) -
    (∫ x in Ω, ⟪η x, b x⟫_ℝ ∂volMeas)

/-- Effective-stress weak linear momentum balance residual $\mathcal{R}_u$ (`02_Model.tex`
Eq. (16a), lines 395–399):
$(\nabla^s \eta, \sigma - \alpha p \mathbf{1})_\Omega
- \langle \llbracket \eta \rrbracket, t^h - p n_f \rangle_{\Gamma_f}
- \langle \eta, \bar{t} \rangle_{\Gamma_\sigma} - (\eta, b)_\Omega$. -/
def weakMomentumResidual
    (Ω Γf Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (volMeas : Measure (EuclideanSpace ℝ (Fin d)))
    (surfMeas : Measure (EuclideanSpace ℝ (Fin d)))
    (η ηTop ηBot b tBar tFault nf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σEff : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (α : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ⟪symmGradField η x, biotDomainStress (σEff x) α (p x)⟫_ℝ ∂volMeas) -
    (∫ x in Γf, ⟪dispJump (ηTop x) (ηBot x), tFault x - p x • nf x⟫_ℝ ∂surfMeas) -
    (∫ x in Γσ, ⟪η x, tBar x⟫_ℝ ∂surfMeas) -
    (∫ x in Ω, ⟪η x, b x⟫_ℝ ∂volMeas)

/-- Exact virtual-work reduction of the first two lines of Eq. (16a) under
Terzaghi's effective stress decomposition (`Eq. (6)`): when
$\hat{\sigma} = \sigma_{\mathrm{eff}} - \alpha p \mathbf{1}$ in $\Omega$ and
$\hat{\sigma}^\pm = \sigma^\pm - p \mathbf{1}$ on $\Gamma_f^\pm$ with effective traction
$\sigma^+ n_f = \sigma^- n_f = t^h$ and opposite outward normals $n_f^+ = -n_f$, $n_f^- = n_f$,
the fracture boundary terms combine into
$+\langle \llbracket \eta \rrbracket, t^h - p n_f \rangle_{\Gamma_f}$
(matching the effective-stress virtual work sign in `02_Model.tex` line 401; replacing $t^h$ by
$-t^h$ yields the sign convention of line 396). -/
theorem totalStressWeakResidual_eq_weakMomentum
    {Ω Γf Γσ : Set (EuclideanSpace ℝ (Fin d))}
    {volMeas surfMeas : Measure (EuclideanSpace ℝ (Fin d))}
    {η ηTop ηBot b tBar tFault nf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σEff σTop σBot : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {α : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hTopInt : IntegrableOn
      (fun x ↦ ⟪ηTop x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σTop x) (p x)) (fractureTopNormal (nf x))⟫_ℝ) Γf surfMeas)
    (hBotInt : IntegrableOn
      (fun x ↦ ⟪ηBot x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σBot x) (p x)) (fractureBotNormal (nf x))⟫_ℝ) Γf surfMeas)
    (hTopTraction : ∀ x, Matrix.toEuclideanLin (σTop x) (nf x) = tFault x)
    (hBotTraction : ∀ x, Matrix.toEuclideanLin (σBot x) (nf x) = tFault x) :
    totalStressWeakResidual Ω Γf Γσ volMeas surfMeas η ηTop ηBot b tBar nf
      (fun x ↦ biotDomainStress (σEff x) α (p x))
      (fun x ↦ terzaghiBoundaryStress (σTop x) (p x))
      (fun x ↦ terzaghiBoundaryStress (σBot x) (p x)) =
      (∫ x in Ω, ⟪symmGradField η x, biotDomainStress (σEff x) α (p x)⟫_ℝ ∂volMeas) +
        (∫ x in Γf, ⟪dispJump (ηTop x) (ηBot x), tFault x - p x • nf x⟫_ℝ ∂surfMeas) -
        (∫ x in Γσ, ⟪η x, tBar x⟫_ℝ ∂surfMeas) -
        (∫ x in Ω, ⟪η x, b x⟫_ℝ ∂volMeas) := by
  rw [totalStressWeakResidual]
  have hpoint : ∀ x,
      ⟪ηTop x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σTop x) (p x)) (fractureTopNormal (nf x))⟫_ℝ +
      ⟪ηBot x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σBot x) (p x)) (fractureBotNormal (nf x))⟫_ℝ =
      -(⟪dispJump (ηTop x) (ηBot x), tFault x - p x • nf x⟫_ℝ) := by
    intro x
    simp only [fractureTopNormal_def, fractureBotNormal_def, map_neg,
      toEuclideanLin_terzaghiBoundaryStress, hTopTraction x, hBotTraction x, dispJump_def,
      inner_sub_left, inner_sub_right, inner_neg_right]
    ring
  have hsum :
      (∫ x in Γf, ⟪ηTop x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σTop x) (p x)) (fractureTopNormal (nf x))⟫_ℝ ∂surfMeas) +
      (∫ x in Γf, ⟪ηBot x, Matrix.toEuclideanLin
        (terzaghiBoundaryStress (σBot x) (p x)) (fractureBotNormal (nf x))⟫_ℝ ∂surfMeas) =
      -(∫ x in Γf, ⟪dispJump (ηTop x) (ηBot x), tFault x - p x • nf x⟫_ℝ ∂surfMeas) := by
    rw [← integral_add hTopInt hBotInt, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
  linarith

end WeakMomentumResidual

/-! ### 3. Active-Set Partitioning and Variational Equality Reduction -/

section ActiveSetFormulation

variable {d : ℕ}

/-- Operating mode assigned to each fault interface element in the active-set algorithm
(`02_Model.tex` lines 416–418): active normal & tangential (`stick`), active normal only (`slip`),
or inactive (`open`). -/
inductive FaultMode : Type
  | stick
  | slip
  | openMode
  deriving DecidableEq, Repr

/-- Partition of fault interface elements `Ef` into stick, slip, and open subsets. -/
abbrev FaultActiveSet (Ef : Type*) := Ef → FaultMode

/-- Active-set traction variational equality residual $\mathcal{R}_t$ (`02_Model.tex` Eq. (17),
lines 419–426):
$\sum_e w_e (\mathbf{1}_{\mathrm{stick}}(e)\langle \mu_e, \llbracket u^h \rrbracket_e \rangle
+ \mathbf{1}_{\mathrm{slip}}(e)(\mu_{e,N} g_{e,N}
+ \frac{1}{k}\langle \mu_{e,T}, t_{e,T}^h - t_{e,T}^*(e) \rangle)
+ \mathbf{1}_{\mathrm{open}}(e)\frac{1}{k}\langle \mu_e, t_e^h \rangle)$. -/
def activeSetTractionResidual {Ef : Type*} [Fintype Ef]
    (mode : FaultActiveSet Ef) (w : Ef → ℝ) (k : ℝ)
    (nf uTop uBot t tStar μ : Ef → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e, w e *
    match mode e with
    | .stick => ⟪μ e, dispJump (uTop e) (uBot e)⟫_ℝ
    | .slip => normalComp (nf e) (μ e) * normalGap (nf e) (uTop e) (uBot e) +
        (1 / k) * ⟪tangentialComp (nf e) (μ e), tangentialComp (nf e) (t e) - tStar e⟫_ℝ
    | .openMode => (1 / k) * ⟪μ e, t e⟫_ℝ

/-- Exact equivalence between the active-set variational equality $\mathcal{R}_t(\mu) = 0$ for
all test tractions $\mu \in \mathcal{M}^h$ (`Eq. (17)`) and the elemental kinematic/traction
equations on $\Gamma_f^{\text{stick}}$, $\Gamma_f^{\text{slip}}$, and $\Gamma_f^{\text{open}}$ when
`w e > 0`, `k ≠ 0`, and `‖nf e‖ = 1`. -/
theorem forall_activeSetTractionResidual_eq_zero_iff {Ef : Type*} [Fintype Ef]
    (mode : FaultActiveSet Ef) {w : Ef → ℝ} (hw : ∀ e, 0 < w e) {k : ℝ} (hk : k ≠ 0)
    {nf : Ef → EuclideanSpace ℝ (Fin d)} (hnf : ∀ e, ‖nf e‖ = 1)
    (uTop uBot t tStar : Ef → EuclideanSpace ℝ (Fin d))
    (htStar_tan : ∀ e, tangentialComp (nf e) (tStar e) = tStar e) :
    (∀ μ : Ef → EuclideanSpace ℝ (Fin d),
      activeSetTractionResidual mode w k nf uTop uBot t tStar μ = 0) ↔
      ∀ e, match mode e with
        | .stick => dispJump (uTop e) (uBot e) = 0
        | .slip => normalGap (nf e) (uTop e) (uBot e) = 0 ∧
            tangentialComp (nf e) (t e) = tStar e
        | .openMode => t e = 0 := by
  classical
  constructor
  · intro hall e
    have he_test : ∀ μe : EuclideanSpace ℝ (Fin d),
        match mode e with
        | .stick => ⟪μe, dispJump (uTop e) (uBot e)⟫_ℝ = 0
        | .slip => normalComp (nf e) μe * normalGap (nf e) (uTop e) (uBot e) +
            (1 / k) * ⟪tangentialComp (nf e) μe, tangentialComp (nf e) (t e) - tStar e⟫_ℝ = 0
        | .openMode => (1 / k) * ⟪μe, t e⟫_ℝ = 0 := by
      intro μe
      have h0 := hall (Pi.single e μe)
      rw [activeSetTractionResidual, Finset.sum_eq_single e] at h0
      · simp only [Pi.single_eq_same] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (hw e).ne'
        cases hmode : mode e <;> simp only [hmode] at h1 ⊢ <;> exact h1
      · intro e' _ he'
        cases mode e' <;> simp [Pi.single_eq_of_ne he']
      · intro he; exact absurd (Finset.mem_univ e) he
    cases hmode : mode e
    · simp only [hmode] at he_test
      have hself := he_test (dispJump (uTop e) (uBot e))
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      exact hself
    · simp only [hmode] at he_test
      refine ⟨?_, ?_⟩
      · have h1 := he_test (nf e)
        rw [normalComp_self_of_norm_eq_one (hnf e), tangentialComp_self (hnf e),
          inner_zero_left, mul_zero, add_zero, one_mul] at h1
        exact h1
      · let diff := tangentialComp (nf e) (t e) - tStar e
        have hdiff_norm : normalComp (nf e) diff = 0 := by
          dsimp only [diff]
          rw [normalComp_sub, normalComp_tangentialComp (hnf e), ← htStar_tan e,
            normalComp_tangentialComp (hnf e), sub_self]
        have hdiff_tan : tangentialComp (nf e) diff = diff := by
          simp [diff, tangentialComp_sub, tangentialComp_idem (hnf e), htStar_tan e]
        have h2 := he_test diff
        rw [hdiff_norm, zero_mul, zero_add, hdiff_tan, real_inner_self_eq_norm_sq] at h2
        have hnorm0 : ‖diff‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp h2 with h1k | hsq
          · exact absurd (by simpa using h1k) hk
          · exact hsq
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    · simp only [hmode] at he_test
      have hself := he_test (t e)
      rw [real_inner_self_eq_norm_sq] at hself
      have hnorm0 : ‖t e‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hself with h1k | hsq
        · exact absurd (by simpa using h1k) hk
        · exact hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hcond μ
    rw [activeSetTractionResidual]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have he := hcond e
    cases hmode : mode e <;> simp only [hmode] at he ⊢
    · rw [he, inner_zero_right, mul_zero]
    · rw [he.1, he.2, sub_self, inner_zero_right, mul_zero, mul_zero, add_zero, mul_zero]
    · rw [he, inner_zero_right, mul_zero, mul_zero]

/-- Active-set convergence soundness (`02_Model.tex` lines 428–429): when the active-set
variational equality $\mathcal{R}_t = 0$ holds and the converged solution passes the active-set
consistency check on each element, every element realizes its strong operating mode (`IsStickState`,
`IsSlipState`, or `IsOpenState`), satisfies `IsSignoriniNormal` and `IsCoulombFriction`, and
solves the contact variational inequality (`IsContactVarIneq`). -/
theorem activeSet_convergence_soundness {Ef : Type*} [Fintype Ef]
    (mode : FaultActiveSet Ef) {w : Ef → ℝ} (hw : ∀ e, 0 < w e) {k : ℝ} (hk : k ≠ 0)
    {nf : Ef → EuclideanSpace ℝ (Fin d)} (hnf : ∀ e, ‖nf e‖ = 1)
    (uTop uBot t dgT : Ef → EuclideanSpace ℝ (Fin d)) (τMax : Ef → ℝ)
    (hτ : ∀ e, 0 ≤ τMax e)
    (hRes : ∀ μ : Ef → EuclideanSpace ℝ (Fin d),
      activeSetTractionResidual mode w k nf uTop uBot t
        (fun e ↦ slidingTraction (τMax e) (dgT e)) μ = 0)
    (hConsistent : ∀ e, match mode e with
      | .stick => normalComp (nf e) (t e) < 0 ∧
          ‖tangentialComp (nf e) (t e)‖ ≤ τMax e ∧ dgT e = 0
      | .slip => normalComp (nf e) (t e) < 0 ∧ dgT e ≠ 0 ∧
          tangentialComp (nf e) (dgT e) = dgT e
      | .openMode => 0 ≤ normalGap (nf e) (uTop e) (uBot e) ∧ (τMax e = 0 ∨ dgT e = 0) ∧
          normalComp (nf e) (dgT e) = 0) :
    (∀ e, match mode e with
      | .stick => IsStickState (nf e) (t e) (uTop e) (uBot e) (dgT e) (τMax e)
      | .slip => IsSlipState (nf e) (t e) (uTop e) (uBot e) (dgT e) (τMax e)
      | .openMode => IsOpenState (nf e) (t e) (uTop e) (uBot e)) ∧
    IsContactVarIneq w nf t (fun e ↦ normalGap (nf e) (uTop e) (uBot e)) τMax dgT := by
  classical
  have htStar_tan : ∀ e,
      tangentialComp (nf e) (slidingTraction (τMax e) (dgT e)) =
        slidingTraction (τMax e) (dgT e) := by
    intro e
    cases hmode : mode e
    · have hc := hConsistent e; simp only [hmode] at hc
      rw [hc.2.2, slidingTraction_zero_right, tangentialComp_zero_right]
    · have hc := hConsistent e; simp only [hmode] at hc
      rw [slidingTraction_def, tangentialComp_smul, hc.2.2]
    · have hc := hConsistent e; simp only [hmode] at hc
      rcases hc.2.1 with h0 | h0
      · rw [h0, slidingTraction_zero_left, tangentialComp_zero_right]
      · rw [h0, slidingTraction_zero_right, tangentialComp_zero_right]
  have heq := (forall_activeSetTractionResidual_eq_zero_iff mode hw hk hnf uTop uBot t
    (fun e ↦ slidingTraction (τMax e) (dgT e)) htStar_tan).mp hRes
  have hmodes : ∀ e, match mode e with
      | .stick => IsStickState (nf e) (t e) (uTop e) (uBot e) (dgT e) (τMax e)
      | .slip => IsSlipState (nf e) (t e) (uTop e) (uBot e) (dgT e) (τMax e)
      | .openMode => IsOpenState (nf e) (t e) (uTop e) (uBot e) := by
    intro e
    have he := heq e
    have hc := hConsistent e
    cases hmode : mode e <;> simp only [hmode] at he hc ⊢
    · exact ⟨hc.1, hc.2.1, he, hc.2.2⟩
    · exact ⟨hc.1, he.1, hc.2.1, he.2⟩
    · exact ⟨by rw [he, normalComp_zero_right], hc.1, he⟩
  have hdgT_orth : ∀ e, normalComp (nf e) (dgT e) = 0 := by
    intro e
    have hc := hConsistent e
    cases hmode : mode e <;> simp only [hmode] at hc
    · rw [hc.2.2, normalComp_zero_right]
    · rw [← hc.2.2, normalComp_tangentialComp (hnf e)]
    · exact hc.2.2
  refine ⟨hmodes, ?_⟩
  rw [isContactVarIneq_iff_signorini_coulomb hw hnf hτ t _ hdgT_orth]
  intro e
  have hm := hmodes e
  have hc := hConsistent e
  cases hmode : mode e <;> simp only [hmode] at hm hc
  · exact hm.toSignoriniAndCoulomb
  · exact hm.toSignoriniAndCoulomb (hτ e)
  · exact hm.toSignoriniAndCoulomb (hτ e) hc.2.1

end ActiveSetFormulation

/-! ### 4. Mixed Saddle-Point Newton Jacobian and Asymmetry under Sliding -/

section SaddlePointNewtonJacobian

/-- $2 \times 2$ block Newton Jacobian matrix
$J = \begin{bmatrix} J_{uu} & J_{ut} \\ J_{tu} & J_{tt} \end{bmatrix}$
(`02_Model.tex` Eq. (19), lines 493–506). -/
def newtonBlockJacobian {nu nt : Type*}
    (Juu : Matrix nu nu ℝ) (Jut : Matrix nu nt ℝ)
    (Jtu : Matrix nt nu ℝ) (Jtt : Matrix nt nt ℝ) : Matrix (nu ⊕ nt) (nu ⊕ nt) ℝ :=
  Matrix.fromBlocks Juu Jut Jtu Jtt

/-- Coupled Newton residual vector
$\mathbf{r} = \begin{bmatrix} \mathcal{R}_u \\ \mathcal{R}_t \end{bmatrix}$. -/
def newtonBlockResidual {nu nt : Type*} (ru : nu → ℝ) (rt : nt → ℝ) : nu ⊕ nt → ℝ :=
  Sum.elim ru rt

/-- Newton iterate update $\mathbf{x}^{l+1} = \mathbf{x}^l + \delta\mathbf{x}$ (`02_Model.tex`
Eq. (20), lines 509–520). -/
def newtonUpdate {ι : Type*} (x dx : ι → ℝ) : ι → ℝ := x + dx

/-- Equivalence between the coupled Newton linear system $J \delta\mathbf{x} = -\mathbf{r}$
(`Eq. (18)`) and the two block equations $J_{uu} \delta u + J_{ut} \delta t = -\mathcal{R}_u$ and
$J_{tu} \delta u + J_{tt} \delta t = -\mathcal{R}_t$. -/
theorem newtonBlockJacobian_mulVec_eq_neg_iff {nu nt : Type*} [Fintype nu] [Fintype nt]
    (Juu : Matrix nu nu ℝ) (Jut : Matrix nu nt ℝ)
    (Jtu : Matrix nt nu ℝ) (Jtt : Matrix nt nt ℝ)
    (du ru : nu → ℝ) (dt rt : nt → ℝ) :
    newtonBlockJacobian Juu Jut Jtu Jtt *ᵥ Sum.elim du dt = -newtonBlockResidual ru rt ↔
      (Juu *ᵥ du + Jut *ᵥ dt = -ru ∧ Jtu *ᵥ du + Jtt *ᵥ dt = -rt) := by
  rw [newtonBlockJacobian, newtonBlockResidual, fromBlocks_mulVec]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr j)
  · rintro ⟨hu, ht⟩
    ext i
    rcases i with i | j
    · exact congrFun hu i
    · exact congrFun ht j

/-- In the pure-stick regime where $J_{uu}$ is symmetric positive definite, $J_{ut} = B^T$,
$J_{tu} = -B$ with full-row-rank jump constraint $B$, and $J_{tt} = 0$, the saddle-point Newton
Jacobian is nonsingular (`IsUnit`). -/
theorem isUnit_newtonBlockJacobian_stick {nu nt : Type*}
    [Fintype nu] [Fintype nt] [DecidableEq nu] [DecidableEq nt]
    {A : Matrix nu nu ℝ} (hA : A.PosDef)
    {B : Matrix nt nu ℝ} (hB : B.HasFullRowRank) :
    IsUnit (newtonBlockJacobian A Bᵀ (-B) (0 : Matrix nt nt ℝ)) := by
  let : Invertible A := hA.isUnit.invertible
  have hS : (0 - (-B) * ⅟A * Bᵀ).PosDef := by
    have heq : (0 : Matrix nt nt ℝ) - (-B) * ⅟A * Bᵀ = B * A⁻¹ * Bᵀ := by
      simp [Matrix.neg_mul, invOf_eq_nonsing_inv]
    rw [heq]
    exact hB.posDef_mul_inv_mul_transpose hA
  rw [newtonBlockJacobian, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  exact hS.isUnit

/-- Derivative of the Coulomb sliding traction $\vec{t}_T^*(t_N, \Delta\vec{g}_T) =
(c - t_N \mu)\frac{\Delta\vec{g}_T}{\|\Delta\vec{g}_T\|_2}$ with respect to normal traction $t_N$:
$\frac{\partial \vec{t}_T^*}{\partial t_N} = -\frac{\mu}{\|\Delta\vec{g}_T\|_2}\Delta\vec{g}_T$. -/
theorem hasDerivAt_slidingTraction_tN {d : ℕ} (c μ tN : ℝ)
    (dgT : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ slidingTraction (coulombFrictionYield c s μ) dgT)
      ((-(μ / ‖dgT‖)) • dgT) tN := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (c - s * μ) / ‖dgT‖) (-μ / ‖dgT‖) tN := by
    have hnum : HasDerivAt (fun s : ℝ ↦ c - s * μ) (-μ) tN := by
      simpa using (hasDerivAt_const tN c).fun_sub ((hasDerivAt_id' tN).mul_const μ)
    simpa [neg_div] using hnum.div_const ‖dgT‖
  have h2 := h1.smul_const dgT
  convert h2 using 1
  · ext s
    simp [slidingTraction_def, coulombFrictionYield_def]
  · rw [neg_div, neg_smul]

/-- Fréchet derivative of the Coulomb sliding traction $\vec{t}_T^*(t_N, \Delta\vec{g}_T)$ with
respect to nonzero incremental slip $\Delta\vec{g}_T \ne 0$:
$D_{\Delta g_T} \vec{t}_T^*(\Delta g_T)[h] =
\frac{\tau_{\max}}{\|\Delta g_T\|_2} h -
\frac{\tau_{\max} \langle \Delta g_T, h \rangle}{\|\Delta g_T\|_2^3} \Delta g_T$. -/
theorem hasFDerivAt_slidingTraction_dgT {d : ℕ} (τMax : ℝ)
    {dgT : EuclideanSpace ℝ (Fin d)} (hdg : dgT ≠ 0) :
    HasFDerivAt (fun g : EuclideanSpace ℝ (Fin d) ↦ slidingTraction τMax g)
      ((τMax / ‖dgT‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
        ((τMax / ‖dgT‖ ^ 3) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT)).smulRight dgT) dgT := by
  have hnorm_ne : ‖dgT‖ ≠ 0 := norm_ne_zero_iff.mpr hdg
  have hsq_pos : 0 < ⟪dgT, dgT⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero hnorm_ne
  have hinner_deriv : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, g⟫_ℝ)
      ((fderivInnerCLM ℝ (dgT, dgT)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) dgT :=
    (hasFDerivAt_id dgT).inner ℝ (hasFDerivAt_id dgT)
  have hnorm_deriv : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖)
      ((‖dgT‖⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT) dgT := by
    have hsqrt := hinner_deriv.sqrt hsq_pos.ne'
    convert hsqrt using 1
    · ext g
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg g)]
    · ext h
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg dgT), smul_eq_mul,
        real_inner_comm h dgT]
      field_simp [hnorm_ne]
      ring
  have hinv_deriv : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin d) ↦ (‖g‖)⁻¹)
      (-((‖dgT‖ ^ 2)⁻¹ •
        ((‖dgT‖⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT))) dgT := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1 / ‖dgT‖ ^ 2) ‖dgT‖ :=
      (hasDerivAt_id ‖dgT‖).inv hnorm_ne
    have hsmul_eq :
        ((-1 / ‖dgT‖ ^ 2) •
          ((‖dgT‖⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT)) =
        (-((‖dgT‖ ^ 2)⁻¹ •
          ((‖dgT‖⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT))) := by
      ext h
      simp [InnerProductSpace.toDual_apply_apply]
      ring
    rw [← hsmul_eq]
    exact h1.comp_hasFDerivAt dgT hnorm_deriv
  have hcoef : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin d) ↦ τMax / ‖g‖)
      (-(τMax / ‖dgT‖ ^ 3) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) dgT) dgT := by
    have hm := hinv_deriv.const_mul τMax
    convert hm using 1
    · ext g; rw [div_eq_mul_inv]
    · ext h
      simp only [smul_apply, neg_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      field_simp [hnorm_ne]
  have hfull := hcoef.fun_smul (hasFDerivAt_id dgT)
  convert hfull using 1
  · ext g
    by_cases hg : g = 0 <;> simp [slidingTraction_def, hg]
  · ext h
    simp [ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply]
    ring

/-- Non-symmetry of the linearized Newton Jacobian under frictional sliding (`02_Model.tex`
lines 484–486): when a sliding interface element has friction coefficient $\mu \ne 0$ and nonzero
incremental tangential slip $\Delta\vec{g}_T \ne 0$ (orthogonal to $n_f$), the normal-to-tangential
derivative $\partial \vec{t}_T^* / \partial t_N = -\mu \Delta\vec{g}_T / \|\Delta\vec{g}_T\|_2$
produces a nonzero off-diagonal entry in $J_{tt}$ whose transpose entry in the normal gap row
vanishes, so the $2 \times 2$ block Newton Jacobian $J$ is not symmetric ($J^T \ne J$). -/
theorem not_isSymm_newtonBlockJacobian_of_slip {nu nt : Type*}
    (Juu : Matrix nu nu ℝ) (Jut : Matrix nu nt ℝ)
    (Jtu : Matrix nt nu ℝ) (Jtt : Matrix nt nt ℝ)
    {iN iT : nt} (h_off : Jtt iT iN ≠ 0) (h_zero : Jtt iN iT = 0) :
    ¬ (newtonBlockJacobian Juu Jut Jtu Jtt).IsSymm := by
  intro hsymm
  have heq : newtonBlockJacobian Juu Jut Jtu Jtt (Sum.inr iN) (Sum.inr iT) =
      newtonBlockJacobian Juu Jut Jtu Jtt (Sum.inr iT) (Sum.inr iN) :=
    hsymm.apply (Sum.inr iT) (Sum.inr iN)
  simp only [newtonBlockJacobian, fromBlocks_apply₂₂] at heq
  exact h_off (heq.symm.trans h_zero)

end SaddlePointNewtonJacobian

end

end Papers.arxiv_2308_02198
