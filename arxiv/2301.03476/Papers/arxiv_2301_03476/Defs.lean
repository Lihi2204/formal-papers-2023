module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v2),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Topology.Sets.Opens

/-!
# Marine Mucilage Chemostat State Space, Parameter Bounds, and Auxiliary Cutoff Function

State-space conventions, parameter carriers, standing parameter bounds, constant-parameter
hypercubes, and the regularized Droop–Liebig cutoff function $\mathbb{A}$ for Charles Pierre and
Guy Vallet, *A mathematical model of marine mucilage, the case of the liga on the Basque coast*
(`arXiv:2301.03476v2`, 2023-01-09), proved under standard Lean axioms.

## Source correspondence (`arXiv:2301.03476v2`, `hal_2023_01.tex`)

- **Section 3.2** (`\eqref{eq:system-S}`, lines 590, 674–707): state indices `idxN`..`idxM` for
  $X = (N, C, Q_N, Q_C, D, M)^T \in \mathbb{R}^6$, positive part $x^+ = \max(0, x)$, and the 15
  constant and time-dependent biological parameters (`MucilageParameters`).
- **Section 4** (`\eqref{bornes}`–`\eqref{bornes2}`, lines 714–729, Theorem 1(4)
  `\label{theo:main-result}`, lines 746–760): nonnegativity $X \ge 0$ (`IsNonnegState`), standing
  parameter regularity and bounds (`MucilageParameters.HasBounds`, allowing $m_D(t) \ge 0$ to
  vanish per line 720), and constant-parameter boxes
  $\mathcal{A} = (1/\mathcal{M}, \mathcal{M})^{15}$ (`paramBox`) and
  $\overline{\mathcal{A}} = [1/\mathcal{M}, \mathcal{M}]^{15}$ (`closedParamBox`).
- **Section 4.1** (`\eqref{eq:system-S+}`, lines 809–849, `\eqref{def:FonctionA}`, Lemma 1
  `\label{lem:FonctionA}`, lines 852–919): coordinatewise projection `posPartVec`, auxiliary
  function `auxA`, quota-formula equivalences (`auxA_eq_min_of_pos`, `auxA_eq_min_of_nonneg`),
  range bound (`auxA_mem_Icc`), and global Lipschitz bounds (`abs_auxA_sub_auxA_le`,
  `abs_auxA_sub_auxA_same_le`).
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function MeasureTheory Metric ODE Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## 1. State Indices, Nonnegative Orthant, and Positive-Part Vector -/

section StateSpace

/-- Coordinate index `0` for extracellular nitrogen concentration $N$. -/
abbrev idxN : Fin 6 := 0
/-- Coordinate index `1` for extracellular carbon concentration $C$. -/
abbrev idxC : Fin 6 := 1
/-- Coordinate index `2` for cellular nitrogen quota $Q_N$. -/
abbrev idxQN : Fin 6 := 2
/-- Coordinate index `3` for cellular carbon quota $Q_C$. -/
abbrev idxQC : Fin 6 := 3
/-- Coordinate index `4` for diatom biomass concentration $D$. -/
abbrev idxD : Fin 6 := 4
/-- Coordinate index `5` for extracellular mucilage concentration $M$. -/
abbrev idxM : Fin 6 := 5

theorem idxN_def : idxN = 0 := rfl
theorem idxC_def : idxC = 1 := rfl
theorem idxQN_def : idxQN = 2 := rfl
theorem idxQC_def : idxQC = 3 := rfl
theorem idxD_def : idxD = 4 := rfl
theorem idxM_def : idxM = 5 := rfl

/-- Coordinatewise nonnegativity predicate for chemostat state vectors $X \in \mathbb{R}^6$. -/
def IsNonnegState (X : EuclideanSpace ℝ (Fin 6)) : Prop := X ∈ ODE.nonnegOrthant (Fin 6)
theorem isNonnegState_def (X : EuclideanSpace ℝ (Fin 6)) :
    IsNonnegState X = (X ∈ ODE.nonnegOrthant (Fin 6)) := by rfl

@[simp, grind =] theorem isNonnegState_iff {X : EuclideanSpace ℝ (Fin 6)} :
    IsNonnegState X ↔ ∀ i, 0 ≤ X i := Iff.rfl

/-- Explicit six-coordinate characterization of `IsNonnegState`. -/
theorem isNonnegState_iff_coords {X : EuclideanSpace ℝ (Fin 6)} :
    IsNonnegState X ↔ 0 ≤ X 0 ∧ 0 ≤ X 1 ∧ 0 ≤ X 2 ∧ 0 ≤ X 3 ∧ 0 ≤ X 4 ∧ 0 ≤ X 5 := by
  simp only [isNonnegState_iff, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]; rfl

/-- The zero state vector in `EuclideanSpace ℝ (Fin 6)` is nonnegative. -/
theorem zero_isNonnegState : IsNonnegState 0 := ODE.zero_mem_nonnegOrthant (Fin 6)
/-- Coordinatewise nonnegativity extracted from `IsNonnegState`. -/
theorem IsNonnegState.coord_nonneg {X : EuclideanSpace ℝ (Fin 6)} (hX : IsNonnegState X)
    (i : Fin 6) : 0 ≤ X i := hX i
/-- Membership in `ODE.nonnegOrthant (Fin 6)` extracted from `IsNonnegState`. -/
theorem IsNonnegState.mem_nonnegOrthant {X : EuclideanSpace ℝ (Fin 6)} (hX : IsNonnegState X) :
    X ∈ ODE.nonnegOrthant (Fin 6) := hX
/-- Construction of `IsNonnegState` from membership in `ODE.nonnegOrthant (Fin 6)`. -/
theorem isNonnegState_of_mem_nonnegOrthant {X : EuclideanSpace ℝ (Fin 6)}
    (hX : X ∈ ODE.nonnegOrthant (Fin 6)) : IsNonnegState X := hX

/-- Coordinatewise positive-part projection $X^+ = (\max(X_i, 0))_{i=0}^5$. -/
def posPartVec (X : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i ↦ max (X i) 0)
theorem posPartVec_def (X : EuclideanSpace ℝ (Fin 6)) :
    posPartVec X = WithLp.toLp 2 (fun i ↦ max (X i) 0) := by rfl

@[simp, grind =] theorem posPartVec_apply (X : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    posPartVec X i = max (X i) 0 := by rfl

/-- Every projected vector `posPartVec X` belongs to `ODE.nonnegOrthant (Fin 6)`. -/
theorem posPartVec_mem_nonnegOrthant (X : EuclideanSpace ℝ (Fin 6)) :
    posPartVec X ∈ ODE.nonnegOrthant (Fin 6) := fun _ ↦ le_max_right _ _
/-- Every projected vector `posPartVec X` satisfies `IsNonnegState`. -/
theorem isNonnegState_posPartVec (X : EuclideanSpace ℝ (Fin 6)) :
    IsNonnegState (posPartVec X) := posPartVec_mem_nonnegOrthant X
/-- The positive-part projection fixes nonnegative states. -/
theorem posPartVec_eq_self {X : EuclideanSpace ℝ (Fin 6)} (hX : IsNonnegState X) :
    posPartVec X = X := by ext i; exact max_eq_left (hX i)

/-- A state vector is fixed by `posPartVec` if and only if it is nonnegative. -/
theorem posPartVec_eq_self_iff {X : EuclideanSpace ℝ (Fin 6)} :
    posPartVec X = X ↔ IsNonnegState X := by
  refine ⟨fun h i ↦ ?_, posPartVec_eq_self⟩
  have hi : posPartVec X i = X i := congrArg (fun Y : EuclideanSpace ℝ (Fin 6) ↦ Y i) h
  rw [posPartVec_apply] at hi; exact hi ▸ le_max_right (X i) 0

/-- Scalar `1`-Lipschitz inequality $|x^+ - y^+| \le |x - y|$ for $x^+ = \max(x, 0)$. -/
theorem abs_posPart_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact (le_trans (by linarith) (le_abs_self (y - x))).trans_eq (abs_sub_comm y x)
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · rw [max_eq_left hx, max_eq_left hy]

/-- The positive-part projection `posPartVec` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 6)`. -/
theorem lipschitzWith_one_posPartVec : LipschitzWith 1 posPartVec := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, posPartVec_apply]
  exact sq_le_sq.mpr
    (by simpa only [Real.norm_eq_abs, abs_abs] using abs_posPart_sub_le (X i) (Y i))

/-- Continuity of the coordinatewise positive-part projection `posPartVec`. -/
theorem continuous_posPartVec : Continuous posPartVec := lipschitzWith_one_posPartVec.continuous

end StateSpace

/-! ## 2. Model Parameters, Standing Bounds, and Constant-Parameter Boxes -/

section Parameters

/-- Parameters of the two-nutrient marine mucilage chemostat system: four scalar constants
$(a, Q_{\mathrm{min}}^C, Q_{\mathrm{min}}^N, \alpha)$ and eleven time-dependent functions
$(N_{\mathrm{in}}, C_{\mathrm{in}}, V_{\max}^N, K_N, V_{\max}^C, K_C, \mu_D, \mu_M,
\Theta_D, \Theta_M, m_D)$. -/
@[ext] structure MucilageParameters where
  /-- Chemostat inflow/outflow dilution rate $a$. -/
  a : ℝ
  /-- Minimal cellular carbon quota $Q_{\mathrm{min}}^C$. -/
  QCMin : ℝ
  /-- Minimal cellular nitrogen quota $Q_{\mathrm{min}}^N$. -/
  QNMin : ℝ
  /-- Diatom $C : N$ stoichiometric ratio $\alpha$. -/
  α : ℝ
  /-- Chemostat inlet nitrogen concentration $N_{\mathrm{in}}(t)$. -/
  Nin : ℝ → ℝ
  /-- Chemostat inlet carbon concentration $C_{\mathrm{in}}(t)$. -/
  Cin : ℝ → ℝ
  /-- Maximal nitrogen uptake rate $V_{\max}^N(t)$. -/
  VNmax : ℝ → ℝ
  /-- Nitrogen uptake half-saturation parameter $K_N(t)$. -/
  KN : ℝ → ℝ
  /-- Maximal carbon uptake rate $V_{\max}^C(t)$. -/
  VCmax : ℝ → ℝ
  /-- Carbon uptake half-saturation parameter $K_C(t)$. -/
  KC : ℝ → ℝ
  /-- Maximal diatom division rate $\mu_D(t)$ at infinite quota. -/
  μD : ℝ → ℝ
  /-- Maximal extracellular mucilage release rate $\mu_M(t)$. -/
  μM : ℝ → ℝ
  /-- Maximal nitrogen consumption rate $\Theta_D(t)$ for diatom growth. -/
  θD : ℝ → ℝ
  /-- Maximal carbon consumption rate $\Theta_M(t)$ for mucilage secretion. -/
  θM : ℝ → ℝ
  /-- Diatom mortality rate $m_D(t)$. -/
  mD : ℝ → ℝ

namespace MucilageParameters

/-- Standing regularity and uniform boundedness predicate on `P : MucilageParameters` with bound
$M > 0$: $a, Q_{\mathrm{min}}^C, Q_{\mathrm{min}}^N, \alpha \in (1/M, M)$,
$m_D \in C([0, +\infty), [0, M))$ (allowing zero mortality), and the remaining ten time-dependent
biological rates belong to $C([0, +\infty), (1/M, M))$. -/
def HasBounds (P : MucilageParameters) (M : ℝ) : Prop :=
  0 < M ∧ P.a ∈ Ioo (1 / M) M ∧ P.QCMin ∈ Ioo (1 / M) M ∧ P.QNMin ∈ Ioo (1 / M) M ∧
  P.α ∈ Ioo (1 / M) M ∧ ContinuousOn P.mD (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ P.mD t ∧ P.mD t < M) ∧
  (ContinuousOn P.Nin (Ici 0) ∧ ∀ t ≥ 0, P.Nin t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.Cin (Ici 0) ∧ ∀ t ≥ 0, P.Cin t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.VNmax (Ici 0) ∧ ∀ t ≥ 0, P.VNmax t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.KN (Ici 0) ∧ ∀ t ≥ 0, P.KN t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.VCmax (Ici 0) ∧ ∀ t ≥ 0, P.VCmax t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.KC (Ici 0) ∧ ∀ t ≥ 0, P.KC t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.μD (Ici 0) ∧ ∀ t ≥ 0, P.μD t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.μM (Ici 0) ∧ ∀ t ≥ 0, P.μM t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.θD (Ici 0) ∧ ∀ t ≥ 0, P.θD t ∈ Ioo (1 / M) M) ∧
  (ContinuousOn P.θM (Ici 0) ∧ ∀ t ≥ 0, P.θM t ∈ Ioo (1 / M) M)

theorem hasBounds_def (P : MucilageParameters) (M : ℝ) : P.HasBounds M =
    (0 < M ∧ P.a ∈ Ioo (1 / M) M ∧ P.QCMin ∈ Ioo (1 / M) M ∧ P.QNMin ∈ Ioo (1 / M) M ∧
    P.α ∈ Ioo (1 / M) M ∧ ContinuousOn P.mD (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ P.mD t ∧ P.mD t < M) ∧
    (ContinuousOn P.Nin (Ici 0) ∧ ∀ t ≥ 0, P.Nin t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.Cin (Ici 0) ∧ ∀ t ≥ 0, P.Cin t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.VNmax (Ici 0) ∧ ∀ t ≥ 0, P.VNmax t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.KN (Ici 0) ∧ ∀ t ≥ 0, P.KN t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.VCmax (Ici 0) ∧ ∀ t ≥ 0, P.VCmax t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.KC (Ici 0) ∧ ∀ t ≥ 0, P.KC t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.μD (Ici 0) ∧ ∀ t ≥ 0, P.μD t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.μM (Ici 0) ∧ ∀ t ≥ 0, P.μM t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.θD (Ici 0) ∧ ∀ t ≥ 0, P.θD t ∈ Ioo (1 / M) M) ∧
    (ContinuousOn P.θM (Ici 0) ∧ ∀ t ≥ 0, P.θM t ∈ Ioo (1 / M) M)) := by rfl

theorem hasBounds_iff (P : MucilageParameters) (M : ℝ) : P.HasBounds M ↔
    0 < M ∧ P.a ∈ Ioo (1 / M) M ∧ P.QCMin ∈ Ioo (1 / M) M ∧ P.QNMin ∈ Ioo (1 / M) M ∧
    P.α ∈ Ioo (1 / M) M ∧ ContinuousOn P.mD (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ P.mD t ∧ P.mD t < M) ∧
    ContinuousOn P.Nin (Ici 0) ∧ (∀ t ≥ 0, P.Nin t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.Cin (Ici 0) ∧ (∀ t ≥ 0, P.Cin t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.VNmax (Ici 0) ∧ (∀ t ≥ 0, P.VNmax t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.KN (Ici 0) ∧ (∀ t ≥ 0, P.KN t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.VCmax (Ici 0) ∧ (∀ t ≥ 0, P.VCmax t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.KC (Ici 0) ∧ (∀ t ≥ 0, P.KC t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.μD (Ici 0) ∧ (∀ t ≥ 0, P.μD t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.μM (Ici 0) ∧ (∀ t ≥ 0, P.μM t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.θD (Ici 0) ∧ (∀ t ≥ 0, P.θD t ∈ Ioo (1 / M) M) ∧
    ContinuousOn P.θM (Ici 0) ∧ (∀ t ≥ 0, P.θM t ∈ Ioo (1 / M) M) := by
  simp only [HasBounds, and_assoc]

/-- Constructor for `HasBounds` when mortality satisfies $0 < m_D(t) < M$ for all $t \ge 0$. -/
theorem HasBounds.of_strictPosMortality {P : MucilageParameters} {M : ℝ}
    (hM : 0 < M) (ha : P.a ∈ Ioo (1 / M) M) (hQC : P.QCMin ∈ Ioo (1 / M) M)
    (hQN : P.QNMin ∈ Ioo (1 / M) M) (hα : P.α ∈ Ioo (1 / M) M)
    (hmDc : ContinuousOn P.mD (Ici 0)) (hmDb : ∀ t ≥ 0, 0 < P.mD t ∧ P.mD t < M)
    (hNinc : ContinuousOn P.Nin (Ici 0)) (hNinb : ∀ t ≥ 0, P.Nin t ∈ Ioo (1 / M) M)
    (hCinc : ContinuousOn P.Cin (Ici 0)) (hCinb : ∀ t ≥ 0, P.Cin t ∈ Ioo (1 / M) M)
    (hVNc : ContinuousOn P.VNmax (Ici 0)) (hVNb : ∀ t ≥ 0, P.VNmax t ∈ Ioo (1 / M) M)
    (hKNc : ContinuousOn P.KN (Ici 0)) (hKNb : ∀ t ≥ 0, P.KN t ∈ Ioo (1 / M) M)
    (hVCc : ContinuousOn P.VCmax (Ici 0)) (hVCb : ∀ t ≥ 0, P.VCmax t ∈ Ioo (1 / M) M)
    (hKCc : ContinuousOn P.KC (Ici 0)) (hKCb : ∀ t ≥ 0, P.KC t ∈ Ioo (1 / M) M)
    (hμDc : ContinuousOn P.μD (Ici 0)) (hμDb : ∀ t ≥ 0, P.μD t ∈ Ioo (1 / M) M)
    (hμMc : ContinuousOn P.μM (Ici 0)) (hμMb : ∀ t ≥ 0, P.μM t ∈ Ioo (1 / M) M)
    (hθDc : ContinuousOn P.θD (Ici 0)) (hθDb : ∀ t ≥ 0, P.θD t ∈ Ioo (1 / M) M)
    (hθMc : ContinuousOn P.θM (Ici 0)) (hθMb : ∀ t ≥ 0, P.θM t ∈ Ioo (1 / M) M) :
    P.HasBounds M :=
  ⟨hM, ha, hQC, hQN, hα, hmDc, fun t ht ↦ ⟨(hmDb t ht).1.le, (hmDb t ht).2⟩,
    ⟨hNinc, hNinb⟩, ⟨hCinc, hCinb⟩, ⟨hVNc, hVNb⟩, ⟨hKNc, hKNb⟩, ⟨hVCc, hVCb⟩,
    ⟨hKCc, hKCb⟩, ⟨hμDc, hμDb⟩, ⟨hμMc, hμMb⟩, ⟨hθDc, hθDb⟩, ⟨hθMc, hθMb⟩⟩

namespace HasBounds
section Accessors
variable {P : MucilageParameters} {M t : ℝ}

/-- Positivity of the uniform bound parameter $M$. -/
theorem bound_pos (h : P.HasBounds M) : 0 < M := h.1
/-- Positivity of the reciprocal lower bound $1 / M$. -/
theorem inv_bound_pos (h : P.HasBounds M) : 0 < 1 / M := one_div_pos.mpr h.bound_pos
/-- Every bound parameter $M$ witnessing `P.HasBounds M` satisfies $1 < M$. -/
theorem one_lt_bound (h : P.HasBounds M) : 1 < M := by
  nlinarith [h.bound_pos, (div_lt_iff₀ h.bound_pos).mp (h.2.1.1.trans h.2.1.2)]
theorem a_mem (h : P.HasBounds M) : P.a ∈ Ioo (1 / M) M := h.2.1
theorem a_pos (h : P.HasBounds M) : 0 < P.a := h.inv_bound_pos.trans h.a_mem.1
theorem QCMin_mem (h : P.HasBounds M) : P.QCMin ∈ Ioo (1 / M) M := h.2.2.1
theorem QCMin_pos (h : P.HasBounds M) : 0 < P.QCMin := h.inv_bound_pos.trans h.QCMin_mem.1
theorem QNMin_mem (h : P.HasBounds M) : P.QNMin ∈ Ioo (1 / M) M := h.2.2.2.1
theorem QNMin_pos (h : P.HasBounds M) : 0 < P.QNMin := h.inv_bound_pos.trans h.QNMin_mem.1
theorem α_mem (h : P.HasBounds M) : P.α ∈ Ioo (1 / M) M := h.2.2.2.2.1
theorem α_pos (h : P.HasBounds M) : 0 < P.α := h.inv_bound_pos.trans h.α_mem.1
theorem continuousOn_mD (h : P.HasBounds M) : ContinuousOn P.mD (Ici 0) := h.2.2.2.2.2.1
theorem mD_nonneg (h : P.HasBounds M) (ht : 0 ≤ t) : 0 ≤ P.mD t := (h.2.2.2.2.2.2.1 t ht).1
theorem mD_lt (h : P.HasBounds M) (ht : 0 ≤ t) : P.mD t < M := (h.2.2.2.2.2.2.1 t ht).2
theorem continuousOn_Nin (h : P.HasBounds M) : ContinuousOn P.Nin (Ici 0) := h.2.2.2.2.2.2.2.1.1
theorem Nin_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.Nin t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.1.2 t ht
theorem Nin_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.Nin t :=
  h.inv_bound_pos.trans (h.Nin_mem ht).1
theorem continuousOn_Cin (h : P.HasBounds M) : ContinuousOn P.Cin (Ici 0) :=
  h.2.2.2.2.2.2.2.2.1.1
theorem Cin_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.Cin t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.1.2 t ht
theorem Cin_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.Cin t :=
  h.inv_bound_pos.trans (h.Cin_mem ht).1
theorem continuousOn_VNmax (h : P.HasBounds M) : ContinuousOn P.VNmax (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.1.1
theorem VNmax_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.VNmax t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem VNmax_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.VNmax t :=
  h.inv_bound_pos.trans (h.VNmax_mem ht).1
theorem continuousOn_KN (h : P.HasBounds M) : ContinuousOn P.KN (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.1.1
theorem KN_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.KN t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem KN_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.KN t :=
  h.inv_bound_pos.trans (h.KN_mem ht).1
theorem continuousOn_VCmax (h : P.HasBounds M) : ContinuousOn P.VCmax (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.1.1
theorem VCmax_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.VCmax t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem VCmax_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.VCmax t :=
  h.inv_bound_pos.trans (h.VCmax_mem ht).1
theorem continuousOn_KC (h : P.HasBounds M) : ContinuousOn P.KC (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
theorem KC_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.KC t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem KC_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.KC t :=
  h.inv_bound_pos.trans (h.KC_mem ht).1
theorem continuousOn_μD (h : P.HasBounds M) : ContinuousOn P.μD (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
theorem μD_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.μD t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem μD_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.μD t :=
  h.inv_bound_pos.trans (h.μD_mem ht).1
theorem continuousOn_μM (h : P.HasBounds M) : ContinuousOn P.μM (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
theorem μM_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.μM t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem μM_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.μM t :=
  h.inv_bound_pos.trans (h.μM_mem ht).1
theorem continuousOn_θD (h : P.HasBounds M) : ContinuousOn P.θD (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
theorem θD_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.θD t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 t ht
theorem θD_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.θD t :=
  h.inv_bound_pos.trans (h.θD_mem ht).1
theorem continuousOn_θM (h : P.HasBounds M) : ContinuousOn P.θM (Ici 0) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem θM_mem (h : P.HasBounds M) (ht : 0 ≤ t) : P.θM t ∈ Ioo (1 / M) M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht
theorem θM_pos (h : P.HasBounds M) (ht : 0 ≤ t) : 0 < P.θM t :=
  h.inv_bound_pos.trans (h.θM_mem ht).1

/-- Monotonicity of `MucilageParameters.HasBounds` when enlarging the uniform bound $M \le M'$. -/
theorem mono (h : P.HasBounds M) {M' : ℝ} (hMM' : M ≤ M') : P.HasBounds M' := by
  have hs : Ioo (1 / M) M ⊆ Ioo (1 / M') M' := fun x hx ↦
    ⟨(one_div_le_one_div_of_le h.bound_pos hMM').trans_lt hx.1, hx.2.trans_le hMM'⟩
  exact ⟨h.bound_pos.trans_le hMM', hs h.a_mem, hs h.QCMin_mem, hs h.QNMin_mem, hs h.α_mem,
    h.continuousOn_mD, fun _ ht ↦ ⟨h.mD_nonneg ht, (h.mD_lt ht).trans_le hMM'⟩,
    ⟨h.continuousOn_Nin, fun _ ht ↦ hs (h.Nin_mem ht)⟩,
    ⟨h.continuousOn_Cin, fun _ ht ↦ hs (h.Cin_mem ht)⟩,
    ⟨h.continuousOn_VNmax, fun _ ht ↦ hs (h.VNmax_mem ht)⟩,
    ⟨h.continuousOn_KN, fun _ ht ↦ hs (h.KN_mem ht)⟩,
    ⟨h.continuousOn_VCmax, fun _ ht ↦ hs (h.VCmax_mem ht)⟩,
    ⟨h.continuousOn_KC, fun _ ht ↦ hs (h.KC_mem ht)⟩,
    ⟨h.continuousOn_μD, fun _ ht ↦ hs (h.μD_mem ht)⟩,
    ⟨h.continuousOn_μM, fun _ ht ↦ hs (h.μM_mem ht)⟩,
    ⟨h.continuousOn_θD, fun _ ht ↦ hs (h.θD_mem ht)⟩,
    ⟨h.continuousOn_θM, fun _ ht ↦ hs (h.θM_mem ht)⟩⟩

end Accessors
end HasBounds

/-- Embedding of a 15-dimensional constant parameter vector
$A = (a, N_{\mathrm{in}}, C_{\mathrm{in}}, V_{\max}^N, K_N, V_{\max}^C, K_C, Q_{\mathrm{min}}^C,
Q_{\mathrm{min}}^N, \alpha, \mu_D, \mu_M, \Theta_D, \Theta_M, m_D) \in \mathbb{R}^{15}$
into `MucilageParameters`. -/
def ofConst (A : EuclideanSpace ℝ (Fin 15)) : MucilageParameters where
  a := A 0; QCMin := A 7; QNMin := A 8; α := A 9
  Nin := fun _ ↦ A 1; Cin := fun _ ↦ A 2; VNmax := fun _ ↦ A 3; KN := fun _ ↦ A 4
  VCmax := fun _ ↦ A 5; KC := fun _ ↦ A 6; μD := fun _ ↦ A 10; μM := fun _ ↦ A 11
  θD := fun _ ↦ A 12; θM := fun _ ↦ A 13; mD := fun _ ↦ A 14

theorem ofConst_def (A : EuclideanSpace ℝ (Fin 15)) :
    ofConst A =
      { a := A 0, QCMin := A 7, QNMin := A 8, α := A 9,
        Nin := fun _ ↦ A 1, Cin := fun _ ↦ A 2, VNmax := fun _ ↦ A 3, KN := fun _ ↦ A 4,
        VCmax := fun _ ↦ A 5, KC := fun _ ↦ A 6, μD := fun _ ↦ A 10, μM := fun _ ↦ A 11,
        θD := fun _ ↦ A 12, θM := fun _ ↦ A 13, mD := fun _ ↦ A 14 } := by rfl

section OfConstSimp
variable (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ)
@[simp] theorem ofConst_a : (ofConst A).a = A 0 := by rfl
@[simp] theorem ofConst_Nin : (ofConst A).Nin t = A 1 := by rfl
@[simp] theorem ofConst_Cin : (ofConst A).Cin t = A 2 := by rfl
@[simp] theorem ofConst_VNmax : (ofConst A).VNmax t = A 3 := by rfl
@[simp] theorem ofConst_KN : (ofConst A).KN t = A 4 := by rfl
@[simp] theorem ofConst_VCmax : (ofConst A).VCmax t = A 5 := by rfl
@[simp] theorem ofConst_KC : (ofConst A).KC t = A 6 := by rfl
@[simp] theorem ofConst_QCMin : (ofConst A).QCMin = A 7 := by rfl
@[simp] theorem ofConst_QNMin : (ofConst A).QNMin = A 8 := by rfl
@[simp] theorem ofConst_α : (ofConst A).α = A 9 := by rfl
@[simp] theorem ofConst_μD : (ofConst A).μD t = A 10 := by rfl
@[simp] theorem ofConst_μM : (ofConst A).μM t = A 11 := by rfl
@[simp] theorem ofConst_θD : (ofConst A).θD t = A 12 := by rfl
@[simp] theorem ofConst_θM : (ofConst A).θM t = A 13 := by rfl
@[simp] theorem ofConst_mD : (ofConst A).mD t = A 14 := by rfl
end OfConstSimp

end MucilageParameters

/-- Open constant-parameter hypercube $\mathcal{A} = (1 / M, M)^{15}$ in `ℝ¹⁵`. -/
def paramBox (M : ℝ) : Opens (EuclideanSpace ℝ (Fin 15)) where
  carrier := {A | ∀ i, A i ∈ Ioo (1 / M) M}
  is_open' := by
    have heq : {A : EuclideanSpace ℝ (Fin 15) | ∀ i, A i ∈ Ioo (1 / M) M} =
        ⋂ i : Fin 15, (fun A : EuclideanSpace ℝ (Fin 15) ↦ A i) ⁻¹' Ioo (1 / M) M := by ext; simp
    exact heq ▸ isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
theorem paramBox_coe (M : ℝ) :
    (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) = {A | ∀ i, A i ∈ Ioo (1 / M) M} := by rfl
@[simp, grind =] theorem mem_paramBox_iff {M : ℝ} {A : EuclideanSpace ℝ (Fin 15)} :
    A ∈ paramBox M ↔ ∀ i, A i ∈ Ioo (1 / M) M := Iff.rfl

/-- Closed constant-parameter hypercube $\overline{\mathcal{A}} = [1 / M, M]^{15}$ in `ℝ¹⁵`. -/
def closedParamBox (M : ℝ) : Set (EuclideanSpace ℝ (Fin 15)) := {A | ∀ i, A i ∈ Icc (1 / M) M}
theorem closedParamBox_def (M : ℝ) :
    closedParamBox M = {A : EuclideanSpace ℝ (Fin 15) | ∀ i, A i ∈ Icc (1 / M) M} := by rfl
@[simp, grind =] theorem mem_closedParamBox_iff {M : ℝ} {A : EuclideanSpace ℝ (Fin 15)} :
    A ∈ closedParamBox M ↔ ∀ i, A i ∈ Icc (1 / M) M := Iff.rfl

/-- The open parameter hypercube `paramBox M` is contained in `closedParamBox M`. -/
theorem paramBox_subset_closedParamBox (M : ℝ) :
    (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) ⊆ closedParamBox M :=
  fun _ hA i ↦ Ioo_subset_Icc_self (hA i)

/-- Closedness of `closedParamBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem isClosed_closedParamBox (M : ℝ) : IsClosed (closedParamBox M) := by
  have heq : closedParamBox M =
      ⋂ i : Fin 15, (fun A : EuclideanSpace ℝ (Fin 15) ↦ A i) ⁻¹' Icc (1 / M) M := by
    ext A; simp [mem_closedParamBox_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Metric boundedness of `closedParamBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem isBounded_closedParamBox (M : ℝ) : Bornology.IsBounded (closedParamBox M) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (15 * (max |1 / M| |M|) ^ 2), fun A hA ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (by positivity)]
  calc ∑ i : Fin 15, A i ^ 2
    _ ≤ ∑ _i : Fin 15, (max |1 / M| |M|) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hbi : |A i| ≤ max |1 / M| |M| := abs_le.mpr
          ⟨by linarith [neg_abs_le (1 / M), (hA i).1, le_max_left |1 / M| |M|],
           (hA i).2.trans ((le_abs_self M).trans (le_max_right |1 / M| |M|))⟩
        rw [← sq_abs (A i)]; exact pow_le_pow_left₀ (abs_nonneg _) hbi 2
    _ = 15 * (max |1 / M| |M|) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Metric boundedness of `paramBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem isBounded_paramBox (M : ℝ) :
    Bornology.IsBounded (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) :=
  (isBounded_closedParamBox M).subset (paramBox_subset_closedParamBox M)
/-- Compactness of `closedParamBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem isCompact_closedParamBox (M : ℝ) : IsCompact (closedParamBox M) :=
  isCompact_of_isClosed_isBounded (isClosed_closedParamBox M) (isBounded_closedParamBox M)
/-- Convexity of `paramBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem convex_paramBox (M : ℝ) : Convex ℝ (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) :=
  fun _ hA _ hB _ _ ha hb hab i ↦ convex_Ioo (1 / M) M (hA i) (hB i) ha hb hab
/-- Convexity of `closedParamBox M` in `EuclideanSpace ℝ (Fin 15)`. -/
theorem convex_closedParamBox (M : ℝ) : Convex ℝ (closedParamBox M) :=
  fun _ hA _ hB _ _ ha hb hab i ↦ convex_Icc (1 / M) M (hA i) (hB i) ha hb hab

/-- For $1 < M$, the topological closure of `paramBox M` equals `closedParamBox M`. -/
theorem closure_paramBox_eq {M : ℝ} (hM : 1 < M) :
    closure (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) = closedParamBox M := by
  have hinv_lt : 1 / M < M := (div_lt_iff₀ (zero_lt_one.trans hM)).mpr (by nlinarith)
  let e : EuclideanSpace ℝ (Fin 15) ≃ₜ (Fin 15 → ℝ) :=
    (EuclideanSpace.equiv (Fin 15) ℝ).toHomeomorph
  have h1 : (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) =
      e ⁻¹' (Set.pi univ fun _ : Fin 15 ↦ Ioo (1 / M) M) := by ext; exact Set.mem_univ_pi.symm
  have h2 : closedParamBox M = e ⁻¹' (Set.pi univ fun _ : Fin 15 ↦ Icc (1 / M) M) := by
    ext; exact Set.mem_univ_pi.symm
  rw [h1, h2, ← e.preimage_closure, closure_pi_set]; simp_rw [closure_Ioo hinv_lt.ne]

/-- For $1 < M$, the open parameter hypercube `paramBox M` is nonempty. -/
theorem nonempty_paramBox {M : ℝ} (hM : 1 < M) :
    (paramBox M : Set (EuclideanSpace ℝ (Fin 15))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ ⟨(div_lt_one (zero_lt_one.trans hM)).mpr hM, hM⟩⟩

/-- Every constant parameter vector $A \in \mathcal{A}$ with $0 < M$ satisfies `HasBounds M`. -/
theorem hasBounds_ofConst_of_mem_paramBox {M : ℝ} (hM : 0 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ paramBox M) :
    (MucilageParameters.ofConst A).HasBounds M := by
  have h0 : ∀ i, 0 ≤ A i := fun i ↦ ((one_div_pos.mpr hM).trans (hA i).1).le
  exact ⟨hM, hA 0, hA 7, hA 8, hA 9, continuousOn_const, fun _ _ ↦ ⟨h0 14, (hA 14).2⟩,
    ⟨continuousOn_const, fun _ _ ↦ hA 1⟩, ⟨continuousOn_const, fun _ _ ↦ hA 2⟩,
    ⟨continuousOn_const, fun _ _ ↦ hA 3⟩, ⟨continuousOn_const, fun _ _ ↦ hA 4⟩,
    ⟨continuousOn_const, fun _ _ ↦ hA 5⟩, ⟨continuousOn_const, fun _ _ ↦ hA 6⟩,
    ⟨continuousOn_const, fun _ _ ↦ hA 10⟩, ⟨continuousOn_const, fun _ _ ↦ hA 11⟩,
    ⟨continuousOn_const, fun _ _ ↦ hA 12⟩, ⟨continuousOn_const, fun _ _ ↦ hA 13⟩⟩

/-- Every constant parameter vector $A \in \overline{\mathcal{A}}$ with $1 < M$ satisfies
`HasBounds (2 * M)`. -/
theorem hasBounds_ofConst_of_mem_closedParamBox {M : ℝ} (hM : 1 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) :
    (MucilageParameters.ofConst A).HasBounds (2 * M) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hinv_lt : 1 / (2 * M) < 1 / M := one_div_lt_one_div_of_lt hM0 (by linarith)
  have hm : ∀ i : Fin 15, A i ∈ Ioo (1 / (2 * M)) (2 * M) := fun i ↦
    ⟨hinv_lt.trans_le (hA i).1, (hA i).2.trans_lt (by linarith)⟩
  exact ⟨by positivity, hm 0, hm 7, hm 8, hm 9, continuousOn_const,
    fun _ _ ↦ ⟨((one_div_pos.mpr hM0).trans_le (hA 14).1).le, (hm 14).2⟩,
    ⟨continuousOn_const, fun _ _ ↦ hm 1⟩, ⟨continuousOn_const, fun _ _ ↦ hm 2⟩,
    ⟨continuousOn_const, fun _ _ ↦ hm 3⟩, ⟨continuousOn_const, fun _ _ ↦ hm 4⟩,
    ⟨continuousOn_const, fun _ _ ↦ hm 5⟩, ⟨continuousOn_const, fun _ _ ↦ hm 6⟩,
    ⟨continuousOn_const, fun _ _ ↦ hm 10⟩, ⟨continuousOn_const, fun _ _ ↦ hm 11⟩,
    ⟨continuousOn_const, fun _ _ ↦ hm 12⟩, ⟨continuousOn_const, fun _ _ ↦ hm 13⟩⟩

end Parameters

/-! ## 3. Auxiliary Function $\mathbb{A}$ and Lemma 1 -/

section AuxA

/-- Regularized minimum-quota and excess-ratio cutoff function
$\mathbb{A}(a, b, c, d) = \min(1 - a^+ / \max(a^+, b^+), 1 - c^+ / \max(c^+, d^+))$
under the real division convention $0 / 0 = 0$. -/
noncomputable def auxA (a b c d : ℝ) : ℝ :=
  min (1 - max a 0 / max (max a 0) (max b 0)) (1 - max c 0 / max (max c 0) (max d 0))
theorem auxA_def (a b c d : ℝ) : auxA a b c d =
    min (1 - max a 0 / max (max a 0) (max b 0)) (1 - max c 0 / max (max c 0) (max d 0)) := by rfl

private lemma one_sub_div_max_mem_Icc (x y : ℝ) :
    0 ≤ 1 - max x 0 / max (max x 0) (max y 0) ∧ 1 - max x 0 / max (max x 0) (max y 0) ≤ 1 := by
  have hx : 0 ≤ max x 0 := le_max_right x 0
  have hm : 0 ≤ max (max x 0) (max y 0) := hx.trans (le_max_left _ _)
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (le_max_left _ _) hm), sub_le_self 1 (div_nonneg hx hm)⟩

/-- Nonnegativity $0 \le \mathbb{A}(a, b, c, d)$ for all $(a, b, c, d) \in \mathbb{R}^4$. -/
theorem auxA_nonneg (a b c d : ℝ) : 0 ≤ auxA a b c d :=
  le_min (one_sub_div_max_mem_Icc a b).1 (one_sub_div_max_mem_Icc c d).1
/-- Upper bound $\mathbb{A}(a, b, c, d) \le 1$ for all $(a, b, c, d) \in \mathbb{R}^4$. -/
theorem auxA_le_one (a b c d : ℝ) : auxA a b c d ≤ 1 :=
  (min_le_left _ _).trans (one_sub_div_max_mem_Icc a b).2
/-- Unit-interval range $0 \le \mathbb{A}(a, b, c, d) \le 1$ on $\mathbb{R}^4$. -/
theorem auxA_mem_Icc (a b c d : ℝ) : 0 ≤ auxA a b c d ∧ auxA a b c d ≤ 1 :=
  ⟨auxA_nonneg a b c d, auxA_le_one a b c d⟩

/-- Vanishing of `auxA a b c d` when $0 < a$ and $b \le a$. -/
theorem auxA_eq_zero_of_le_left {a b c d : ℝ} (ha : 0 < a) (hba : b ≤ a) : auxA a b c d = 0 := by
  have hl : 1 - max a 0 / max (max a 0) (max b 0) = 0 := by
    rw [max_eq_left ha.le, max_eq_left (max_le hba ha.le), div_self ha.ne', sub_self]
  rw [auxA_def, hl, min_eq_left (one_sub_div_max_mem_Icc c d).1]

/-- Vanishing of `auxA a b c d` when $0 < c$ and $d \le c$. -/
theorem auxA_eq_zero_of_le_right {a b c d : ℝ} (hc : 0 < c) (hdc : d ≤ c) : auxA a b c d = 0 := by
  have hr : 1 - max c 0 / max (max c 0) (max d 0) = 0 := by
    rw [max_eq_left hc.le, max_eq_left (max_le hdc hc.le), div_self hc.ne', sub_self]
  rw [auxA_def, hr, min_eq_right (one_sub_div_max_mem_Icc a b).1]

private lemma one_sub_div_max_eq_max_sub_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    1 - max x 0 / max (max x 0) (max y 0) = max (1 - x / y) 0 := by
  rw [max_eq_left hx, max_eq_left hy.le]
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy, max_eq_left (sub_nonneg.mpr ((div_le_one hy).mpr hxy))]
  · rw [max_eq_left hxy, max_eq_right (sub_nonpos.mpr ((one_le_div hy).mpr hxy)),
      div_self (hy.trans_le hxy).ne', sub_self]

/-- Equivalence of `auxA a b c d` with $\min((1 - a/b)^+, (1 - c/d)^+)$ when $0 \le a, c$ and
$0 < b, d$. -/
theorem auxA_eq_min_of_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) :
    auxA a b c d = min (max (1 - a / b) 0) (max (1 - c / d) 0) := by
  rw [auxA_def, one_sub_div_max_eq_max_sub_div ha hb, one_sub_div_max_eq_max_sub_div hc hd]

/-- Representation of `auxA a b c d` as $\min(1 - a / \max(a, b), 1 - c / \max(c, d))$ for
nonnegative arguments $0 \le a, b, c, d$ (under $0 / 0 = 0$). -/
theorem auxA_eq_min_of_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    auxA a b c d = min (1 - a / max a b) (1 - c / max c d) := by
  rw [auxA_def, max_eq_left ha, max_eq_left hb, max_eq_left hc, max_eq_left hd]

private lemma abs_min_sub_min_le (u₁ v₁ u₂ v₂ : ℝ) :
    |min u₁ v₁ - min u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  have hu := abs_le.mp (le_refl |u₁ - u₂|); have hv := abs_le.mp (le_refl |v₁ - v₂|)
  have h1 : min u₂ v₂ - (|u₁ - u₂| + |v₁ - v₂|) ≤ min u₁ v₁ :=
    le_min (by linarith [min_le_left u₂ v₂, abs_nonneg (v₁ - v₂)])
      (by linarith [min_le_right u₂ v₂, abs_nonneg (u₁ - u₂)])
  have h2 : min u₁ v₁ - (|u₁ - u₂| + |v₁ - v₂|) ≤ min u₂ v₂ :=
    le_min (by linarith [min_le_left u₁ v₁, abs_nonneg (v₁ - v₂)])
      (by linarith [min_le_right u₁ v₁, abs_nonneg (u₁ - u₂)])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_max_sub_max_le (u₁ v₁ u₂ v₂ : ℝ) :
    |max u₁ v₁ - max u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  simpa only [min_neg_neg, neg_sub_neg, abs_neg, abs_sub_comm] using
    abs_min_sub_min_le (-u₁) (-v₁) (-u₂) (-v₂)

private lemma abs_div_max_sub_le {δ x₁ y₁ x₂ y₂ : ℝ} (hδ : 0 < δ)
    (hx₂ : 0 ≤ x₂) (hm₁ : δ ≤ max x₁ y₁) (hm₂ : δ ≤ max x₂ y₂) :
    |x₁ / max x₁ y₁ - x₂ / max x₂ y₂| ≤ (|x₁ - x₂| + |max x₁ y₁ - max x₂ y₂|) / δ := by
  set m₁ := max x₁ y₁; set m₂ := max x₂ y₂
  have hm₁_pos : 0 < m₁ := hδ.trans_le hm₁; have hm₂_pos : 0 < m₂ := hδ.trans_le hm₂
  have hx₂_le : x₂ ≤ m₂ := le_max_left _ _
  have hident : x₁ / m₁ - x₂ / m₂ = ((x₁ - x₂) * m₂ + x₂ * (m₂ - m₁)) / (m₁ * m₂) := by
    field_simp [hm₁_pos.ne', hm₂_pos.ne']; ring
  rw [hident, abs_div, abs_of_pos (mul_pos hm₁_pos hm₂_pos)]
  calc |(x₁ - x₂) * m₂ + x₂ * (m₂ - m₁)| / (m₁ * m₂)
    _ ≤ (|x₁ - x₂| * m₂ + x₂ * |m₁ - m₂|) / (m₁ * m₂) := by
        gcongr; exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos hm₂_pos, abs_of_nonneg hx₂, abs_sub_comm m₂ m₁])
    _ ≤ (|x₁ - x₂| * m₂ + m₂ * |m₁ - m₂|) / (m₁ * m₂) := by gcongr
    _ = (|x₁ - x₂| + |m₁ - m₂|) / m₁ := by
        rw [show |x₁ - x₂| * m₂ + m₂ * |m₁ - m₂| = (|x₁ - x₂| + |m₁ - m₂|) * m₂ by ring,
          mul_div_mul_right _ _ hm₂_pos.ne']
    _ ≤ (|x₁ - x₂| + |m₁ - m₂|) / δ := div_le_div_of_nonneg_left (by positivity) hδ hm₁

private lemma abs_auxA_one_branch_le {δ x₁ y₁ x₂ y₂ : ℝ} (hδ : 0 < δ)
    (hx₁ : δ ≤ x₁) (hx₂ : δ ≤ x₂) :
    |max x₁ 0 / max (max x₁ 0) (max y₁ 0) - max x₂ 0 / max (max x₂ 0) (max y₂ 0)| ≤
      (2 * |x₁ - x₂| + |y₁ - y₂|) / δ := by
  have hstep := abs_div_max_sub_le (x₁ := max x₁ 0) (y₁ := max y₁ 0)
    (x₂ := max x₂ 0) (y₂ := max y₂ 0) hδ (le_max_right x₂ 0)
    ((hx₁.trans (le_max_left x₁ 0)).trans (le_max_left _ _))
    ((hx₂.trans (le_max_left x₂ 0)).trans (le_max_left _ _))
  have hmax_le : |max (max x₁ 0) (max y₁ 0) - max (max x₂ 0) (max y₂ 0)| ≤
      |x₁ - x₂| + |y₁ - y₂| := (abs_max_sub_max_le _ _ _ _).trans
    (add_le_add (abs_posPart_sub_le x₁ x₂) (abs_posPart_sub_le y₁ y₂))
  exact hstep.trans (div_le_div_of_nonneg_right (by linarith [abs_posPart_sub_le x₁ x₂]) hδ.le)

/-- Global Lipschitz bound for `auxA` in all four arguments when the first and third arguments are
bounded below by $\delta > 0$. -/
theorem abs_auxA_sub_auxA_le {δ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hδ : 0 < δ)
    (ha₁ : δ ≤ a₁) (ha₂ : δ ≤ a₂) (hc₁ : δ ≤ c₁) (hc₂ : δ ≤ c₂) :
    |auxA a₁ b₁ c₁ d₁ - auxA a₂ b₂ c₂ d₂| ≤
      2 * (|a₁ - a₂| + |c₁ - c₂|) / δ + (|b₁ - b₂| + |d₁ - d₂|) / δ := by
  have h1 : |auxA a₁ b₁ c₁ d₁ - auxA a₂ b₂ c₂ d₂| ≤
      |max a₁ 0 / max (max a₁ 0) (max b₁ 0) - max a₂ 0 / max (max a₂ 0) (max b₂ 0)| +
      |max c₁ 0 / max (max c₁ 0) (max d₁ 0) - max c₂ 0 / max (max c₂ 0) (max d₂ 0)| := by
    simpa only [auxA_def, sub_sub_sub_cancel_left, abs_neg, abs_sub_comm] using abs_min_sub_min_le
      (1 - max a₁ 0 / max (max a₁ 0) (max b₁ 0)) (1 - max c₁ 0 / max (max c₁ 0) (max d₁ 0))
      (1 - max a₂ 0 / max (max a₂ 0) (max b₂ 0)) (1 - max c₂ 0 / max (max c₂ 0) (max d₂ 0))
  exact (h1.trans (add_le_add (abs_auxA_one_branch_le hδ ha₁ ha₂)
    (abs_auxA_one_branch_le hδ hc₁ hc₂))).trans_eq (by ring)

private lemma auxA_same_zero_lt_case {δ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hδ : 0 < δ)
    (ha₁ : δ ≤ a₁) (ha₂ : δ ≤ a₂) (hb₁ : b₁ ≤ a₁) (hb₂ : a₂ < b₂) :
    |auxA a₁ b₁ c₁ b₁ - auxA a₂ b₂ c₂ b₂| ≤ 2 * (|a₁ - a₂| + |c₁ - c₂| + |b₁ - b₂|) / δ := by
  have ha₁_pos : 0 < a₁ := hδ.trans_le ha₁; have ha₂_pos : 0 < a₂ := hδ.trans_le ha₂
  have hb₂_pos : 0 < b₂ := ha₂_pos.trans hb₂
  rw [auxA_eq_zero_of_le_left ha₁_pos hb₁, zero_sub, abs_neg,
    abs_of_nonneg (auxA_nonneg a₂ b₂ c₂ b₂)]
  have hm : max (max a₂ 0) (max b₂ 0) = b₂ := by
    rw [max_eq_left ha₂_pos.le, max_eq_left hb₂_pos.le, max_eq_right hb₂.le]
  have hle_left : auxA a₂ b₂ c₂ b₂ ≤ (b₂ - a₂) / b₂ := by
    rw [show (b₂ - a₂) / b₂ = 1 - a₂ / b₂ by field_simp [hb₂_pos.ne']]
    exact (min_le_left _ _).trans_eq (by rw [hm, max_eq_left ha₂_pos.le])
  have hnum : b₂ - a₂ ≤ |a₁ - a₂| + |b₁ - b₂| := by
    linarith [le_abs_self (a₁ - a₂), le_abs_self (b₂ - b₁), abs_sub_comm b₂ b₁]
  exact ((hle_left.trans (div_le_div_of_nonneg_right hnum hb₂_pos.le)).trans
    (div_le_div_of_nonneg_left (by positivity) hδ (ha₂.trans hb₂.le))).trans
    (div_le_div_of_nonneg_right
      (by linarith [abs_nonneg (a₁ - a₂), abs_nonneg (c₁ - c₂), abs_nonneg (b₁ - b₂)]) hδ.le)

/-- Global Lipschitz bound for `auxA a b c b` without any lower bound on $c$ when $\delta \le a_1$
and $\delta \le a_2$ for $\delta > 0$. -/
theorem abs_auxA_sub_auxA_same_le {δ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hδ : 0 < δ)
    (ha₁ : δ ≤ a₁) (ha₂ : δ ≤ a₂) :
    |auxA a₁ b₁ c₁ b₁ - auxA a₂ b₂ c₂ b₂| ≤ 2 * (|a₁ - a₂| + |c₁ - c₂| + |b₁ - b₂|) / δ := by
  have ha₁_pos : 0 < a₁ := hδ.trans_le ha₁; have ha₂_pos : 0 < a₂ := hδ.trans_le ha₂
  rcases le_or_gt b₁ a₁ with hb₁ | hb₁ <;> rcases le_or_gt b₂ a₂ with hb₂ | hb₂
  · rw [auxA_eq_zero_of_le_left ha₁_pos hb₁, auxA_eq_zero_of_le_left ha₂_pos hb₂,
      sub_self, abs_zero]; positivity
  · exact auxA_same_zero_lt_case hδ ha₁ ha₂ hb₁ hb₂
  · rw [abs_sub_comm]
    simpa only [abs_sub_comm a₂ a₁, abs_sub_comm c₂ c₁, abs_sub_comm b₂ b₁] using
      auxA_same_zero_lt_case (c₁ := c₂) (c₂ := c₁) hδ ha₂ ha₁ hb₂ hb₁
  · have hb₁_ge : δ ≤ b₁ := ha₁.trans hb₁.le; have hb₂_ge : δ ≤ b₂ := ha₂.trans hb₂.le
    have h1 : |auxA a₁ b₁ c₁ b₁ - auxA a₂ b₂ c₂ b₂| ≤
        |max a₁ 0 / max (max a₁ 0) (max b₁ 0) - max a₂ 0 / max (max a₂ 0) (max b₂ 0)| +
        |max c₁ 0 / max (max c₁ 0) (max b₁ 0) - max c₂ 0 / max (max c₂ 0) (max b₂ 0)| := by
      simpa only [auxA_def, sub_sub_sub_cancel_left, abs_neg, abs_sub_comm] using abs_min_sub_min_le
        (1 - max a₁ 0 / max (max a₁ 0) (max b₁ 0)) (1 - max c₁ 0 / max (max c₁ 0) (max b₁ 0))
        (1 - max a₂ 0 / max (max a₂ 0) (max b₂ 0)) (1 - max c₂ 0 / max (max c₂ 0) (max b₂ 0))
    have hC : |max c₁ 0 / max (max c₁ 0) (max b₁ 0) - max c₂ 0 / max (max c₂ 0) (max b₂ 0)| ≤
        (2 * |c₁ - c₂| + |b₁ - b₂|) / δ := by
      have hstep := abs_div_max_sub_le (x₁ := max c₁ 0) (y₁ := max b₁ 0)
        (x₂ := max c₂ 0) (y₂ := max b₂ 0) hδ (le_max_right c₂ 0)
        ((hb₁_ge.trans (le_max_left b₁ 0)).trans (le_max_right _ _))
        ((hb₂_ge.trans (le_max_left b₂ 0)).trans (le_max_right _ _))
      have hmax_le : |max (max c₁ 0) (max b₁ 0) - max (max c₂ 0) (max b₂ 0)| ≤
          |c₁ - c₂| + |b₁ - b₂| := (abs_max_sub_max_le _ _ _ _).trans
        (add_le_add (abs_posPart_sub_le c₁ c₂) (abs_posPart_sub_le b₁ b₂))
      exact hstep.trans (div_le_div_of_nonneg_right (by linarith [abs_posPart_sub_le c₁ c₂]) hδ.le)
    exact (h1.trans (add_le_add (abs_auxA_one_branch_le hδ ha₁ ha₂) hC)).trans_eq (by ring)

end AuxA
end Papers.arxiv_2301_03476
