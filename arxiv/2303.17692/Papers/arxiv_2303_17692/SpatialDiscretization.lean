module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.GasNetwork
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul

/-!
# Spatial Discretization and Partial-Density ODE System for Gas Mixture Networks

Formalization of Section 3 (`arXiv:2303.17692`, ): graph-refinement
bounds, finite-volume pipe discretization, weighted and signed network incidence matrices, mass
matrix diagonality and positivity (under `GasNetwork.NoIncomingToSlack`), flux elimination, the
reduced finite-volume system, and the partial-density ODE system.

## Main declarations

- Graph refinement: `IsEdgeRefined`, `IsNetworkRefined`, `IsPressureRefined`,
  `refinement_pressure_diff_lt`, `isNetworkRefined_pressure_diff_lt`,
  `isPressureRefined_diff_lt`, `isPressureRefined_two_mul_sub_pos`.
- Finite-volume pipe & flux: `IsFiniteVolumePipe`, `fluxElim`, `fluxVec`,
  `fluxVec_iff_fvMomentum`.
- Network matrices & mass matrix: `lengthDiag`, `areaDiag`, `weightedIncidence`,
  `weightedSlackIncidence`, `weightedNonSlackIncidence`, `weightedNonSlackPos`,
  `weightedNonSlackNeg`, `signedIncidence`, `signedSlackIncidence`, `signedNonSlackIncidence`,
  `signedNonSlackPos`, `signedNonSlackNeg`, `signedSlackNeg`, `absMat`, `injProjMat`,
  `withdrawProjMat`, `weightedNonSlackIncidence_eq_pos_add_neg`,
  `absMat_weightedNonSlackIncidence_eq_pos_sub_neg`, `signedNonSlackIncidence_eq_pos_add_neg`,
  `line234_half_splitting_discrepancy`, `massMatrix`, `massMatrix_isDiag`,
  `massMatrix_eq_diagonal`, `massMatrix_diag_eq`, `massMatrix_diag_pos`,
  `threeNodeNetwork_massMatrix_pos`.
- Partial-density ODE: `vecMassFraction`,
  `partialDensityFlux`, `IsReducedFV`, `IsPartialDensityODE`,
  `isPartialDensityODE_of_isReducedFV`, `isPartialDensityODE_apply`.

## Source correspondence

- `main.tex`:
  -  through .

## Formalization Notes

- `main.tex` line 234 defines $\overline{M}_d$ and $\underline{M}_d$ via
  $M_d = (\overline{M}_d + \underline{M}_d)/2$ and $|M_d| = (\overline{M}_d - \underline{M}_d)/2$,
  which yields $2\max(M_d, 0)$ and doubles entries relative to lines 252, 257, and 848–849; we
  use $\max(M_d, 0)$ and $\min(M_d, 0)$ and prove the discrepancy in
  `line234_half_splitting_discrepancy`.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2303_17692

/-! ### 1. Graph Refinement Bounds -/

section GraphRefinement

/-- Relative density difference bound $|\overline{\rho} - \underline{\rho}| / \underline{\rho} <
\varepsilon$ and $|\overline{\rho} - \underline{\rho}| / \overline{\rho} < \varepsilon$. -/
def IsEdgeRefined (ε ρUnder ρOver : ℝ) : Prop :=
  |ρOver - ρUnder| / ρUnder < ε ∧ |ρOver - ρUnder| / ρOver < ε

@[simp, grind =] theorem isEdgeRefined_iff (ε ρUnder ρOver : ℝ) : IsEdgeRefined ε ρUnder ρOver ↔
    |ρOver - ρUnder| / ρUnder < ε ∧ |ρOver - ρUnder| / ρOver < ε := Iff.rfl

/-- Network-wide graph refinement predicate with positivity guards on every edge and species. -/
def IsNetworkRefined (G : GasNetwork) (ε : ℝ) (ρUnder ρOver : Fin G.edgeCount → Fin 2 → ℝ) :
    Prop := ∀ k m, 0 < ρUnder k m ∧ 0 < ρOver k m ∧ IsEdgeRefined ε (ρUnder k m) (ρOver k m)

@[simp, grind =] theorem isNetworkRefined_iff (G : GasNetwork) (ε : ℝ)
    (ρUnder ρOver : Fin G.edgeCount → Fin 2 → ℝ) : IsNetworkRefined G ε ρUnder ρOver ↔
    ∀ k m, 0 < ρUnder k m ∧ 0 < ρOver k m ∧ IsEdgeRefined ε (ρUnder k m) (ρOver k m) := Iff.rfl

/-- Pressure-level refinement predicate with positivity guards on `pUnder` and `pOver`. -/
def IsPressureRefined (ε pUnder pOver : ℝ) : Prop :=
  0 < pUnder ∧ 0 < pOver ∧ IsEdgeRefined ε pUnder pOver

@[simp, grind =] theorem isPressureRefined_iff (ε pUnder pOver : ℝ) :
    IsPressureRefined ε pUnder pOver ↔ 0 < pUnder ∧ 0 < pOver ∧ IsEdgeRefined ε pUnder pOver :=
  Iff.rfl

/-- Dalton pressure difference bound under edge refinement. -/
theorem refinement_pressure_diff_lt {ε σ₁ σ₂ : ℝ} {ρUnder ρOver : Fin 2 → ℝ}
    (hε : ε ≤ 1) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hOver : ∀ m, 0 < ρOver m) (href : ∀ m, IsEdgeRefined ε (ρUnder m) (ρOver m)) :
    let pUnder := daltonPressure σ₁ σ₂ (ρUnder 0) (ρUnder 1)
    let pOver := daltonPressure σ₁ σ₂ (ρOver 0) (ρOver 1)
    |pOver - pUnder| < ε * pOver ∧ ε * pOver ≤ pOver ∧
      (pOver < pUnder → 0 < 2 * pOver - pUnder) := by
  intro pUnder pOver
  have h0 := (div_lt_iff₀ (hOver 0)).mp (href 0).2
  have h1 := (div_lt_iff₀ (hOver 1)).mp (href 1).2
  have hpPos := daltonPressure_pos hσ₁ hσ₂ (hOver 0).le (hOver 1).le (add_pos (hOver 0) (hOver 1))
  have hdiff : pOver - pUnder = σ₁ ^ 2 * (ρOver 0 - ρUnder 0) + σ₂ ^ 2 * (ρOver 1 - ρUnder 1) := by
    dsimp only [pOver, pUnder]; rw [daltonPressure_def, daltonPressure_def]; ring
  have hlt : |pOver - pUnder| < ε * pOver := calc
    |pOver - pUnder| ≤ |σ₁ ^ 2 * (ρOver 0 - ρUnder 0)| + |σ₂ ^ 2 * (ρOver 1 - ρUnder 1)| := by
          rw [hdiff]; exact abs_add_le _ _
      _ = σ₁ ^ 2 * |ρOver 0 - ρUnder 0| + σ₂ ^ 2 * |ρOver 1 - ρUnder 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hσ₁), abs_of_pos (sq_pos_of_pos hσ₂)]
      _ < σ₁ ^ 2 * (ε * ρOver 0) + σ₂ ^ 2 * (ε * ρOver 1) := by gcongr
      _ = ε * pOver := by dsimp only [pOver]; rw [daltonPressure_def]; ring
  refine ⟨hlt, mul_le_of_le_one_left hpPos.le hε, fun hgt ↦ ?_⟩
  have habs : |pOver - pUnder| = pUnder - pOver := by rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
  linarith [mul_le_of_le_one_left hpPos.le hε]

/-- Specialization of `refinement_pressure_diff_lt` to every edge of a refined network. -/
theorem isNetworkRefined_pressure_diff_lt {G : GasNetwork} {ε : ℝ}
    {ρUnder ρOver : Fin G.edgeCount → Fin 2 → ℝ}
    (href : IsNetworkRefined G ε ρUnder ρOver) (hε : ε ≤ 1) (k : Fin G.edgeCount) :
    let pUnder := daltonPressure G.waves.sigma1 G.waves.sigma2 (ρUnder k 0) (ρUnder k 1)
    let pOver := daltonPressure G.waves.sigma1 G.waves.sigma2 (ρOver k 0) (ρOver k 1)
    |pOver - pUnder| < ε * pOver ∧ ε * pOver ≤ pOver ∧
      (pOver < pUnder → 0 < 2 * pOver - pUnder) :=
  refinement_pressure_diff_lt hε G.waves.sigma1_pos G.waves.sigma2_pos
    (fun m ↦ (href k m).2.1) (fun m ↦ (href k m).2.2)

/-- Pressure-level difference bound $|p_{\mathrm{over}} - p_{\mathrm{under}}| < \varepsilon\,
p_{\mathrm{over}}$ from `IsPressureRefined`. -/
theorem isPressureRefined_diff_lt {ε pUnder pOver : ℝ}
    (href : IsPressureRefined ε pUnder pOver) : |pOver - pUnder| < ε * pOver :=
  (div_lt_iff₀ href.2.1).mp href.2.2.2

/-- Pressure-level positivity of $2 p_{\mathrm{over}} - p_{\mathrm{under}}$ from
`IsPressureRefined`, `pUnder > pOver`, and `ε ≤ 1`. -/
theorem isPressureRefined_two_mul_sub_pos {ε pUnder pOver : ℝ}
    (href : IsPressureRefined ε pUnder pOver) (hgt : pUnder > pOver) (hε : ε ≤ 1) :
    0 < 2 * pOver - pUnder := by
  have hlt := isPressureRefined_diff_lt href
  have hle : ε * pOver ≤ pOver := mul_le_of_le_one_left href.2.1.le hε
  have habs : |pOver - pUnder| = pUnder - pOver := by rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
  linarith

end GraphRefinement

/-! ### 2. Finite-Volume Pipe Discretization and Flux Elimination -/

section FiniteVolumePipe

/-- Discretized finite-volume equations `(9)-(10)` on a single pipe segment. -/
def IsFiniteVolumePipe (p : GasPipe) (w : GasMixtureWaveSpeeds)
    (ρUnder ρOver ηUnder ηOver : Fin 2 → ℝ) (φUnder φOver : ℝ) (ρOverDeriv : Fin 2 → ℝ) : Prop :=
  0 < ρOver 0 + ρOver 1 ∧
    (∀ m : Fin 2, p.length * ρOverDeriv m = ηUnder m * φUnder - ηOver m * φOver) ∧
    w.sigma1 ^ 2 * (ρOver 0 - ρUnder 0) + w.sigma2 ^ 2 * (ρOver 1 - ρUnder 1) =
      -(p.friction * p.length / (2 * p.diameter)) * (φUnder * |φUnder| / (ρOver 0 + ρOver 1))

/-- Componentwise flux-elimination map
$f_k(y, z) = -\mathrm{sign}(z_k) \Lambda_k |y_k z_k|^{1/2}$. -/
noncomputable def fluxElim (G : GasNetwork) (k : Fin G.edgeCount) (y z : Fin G.edgeCount → ℝ) : ℝ :=
  -Real.sign (z k) * (G.pipe k).hydraulicFactor * Real.sqrt |y k * z k|

/-- Unfolding formula for `fluxElim`. -/
theorem fluxElim_def (G : GasNetwork) (k : Fin G.edgeCount) (y z : Fin G.edgeCount → ℝ) :
    fluxElim G k y z = -Real.sign (z k) * (G.pipe k).hydraulicFactor * Real.sqrt |y k * z k| := rfl

/-- Vector-valued flux-elimination map $f(y, z) : \mathbb{R}^E$. -/
noncomputable def fluxVec (G : GasNetwork) (y z : Fin G.edgeCount → ℝ) : Fin G.edgeCount → ℝ :=
  fun k ↦ fluxElim G k y z

@[simp, grind =] theorem fluxVec_apply (G : GasNetwork) (y z : Fin G.edgeCount → ℝ)
    (k : Fin G.edgeCount) : fluxVec G y z k = fluxElim G k y z := rfl

private lemma absMulSelf_strictMono : StrictMono (fun x : ℝ ↦ x * |x|) := by
  intro a b hab; dsimp only
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_pos (lt_of_le_of_lt ha hab)]; nlinarith
  · rcases le_or_gt b 0 with hb | hb <;> [rw [abs_of_neg ha, abs_of_nonpos hb];
      rw [abs_of_neg ha, abs_of_pos hb]] <;> nlinarith

private lemma fluxElim_mul_abs (G : GasNetwork) (k : Fin G.edgeCount)
    {y : Fin G.edgeCount → ℝ} (z : Fin G.edgeCount → ℝ) (hy : 0 < y k) :
    fluxElim G k y z * |fluxElim G k y z| = -((G.pipe k).hydraulicFactor ^ 2 * (y k * z k)) := by
  rw [fluxElim_def]; set Λ := (G.pipe k).hydraulicFactor; have hΛ := (G.pipe k).hydraulicFactor_pos
  rcases lt_trichotomy (z k) 0 with hz | hz | hz
  · have hneg : y k * z k < 0 := mul_neg_of_pos_of_neg hy hz
    rw [Real.sign_of_neg hz, neg_neg, one_mul, abs_of_neg hneg,
      abs_of_nonneg (mul_nonneg hΛ.le (Real.sqrt_nonneg _))]
    calc (Λ * Real.sqrt (-(y k * z k))) * (Λ * Real.sqrt (-(y k * z k)))
        = Λ ^ 2 * (Real.sqrt (-(y k * z k)) * Real.sqrt (-(y k * z k))) := by ring
      _ = -(Λ ^ 2 * (y k * z k)) := by rw [Real.mul_self_sqrt (by linarith)]; ring
  · simp [hz]
  · have hpos : 0 < y k * z k := mul_pos hy hz
    have hnonpos : -(1 : ℝ) * Λ * Real.sqrt (y k * z k) ≤ 0 := by
      nlinarith only [hΛ, Real.sqrt_nonneg (y k * z k)]
    rw [Real.sign_of_pos hz, abs_of_pos hpos, abs_of_nonpos hnonpos]
    calc (-1 * Λ * Real.sqrt (y k * z k)) * (-(-1 * Λ * Real.sqrt (y k * z k)))
        = -(Λ ^ 2 * (Real.sqrt (y k * z k) * Real.sqrt (y k * z k))) := by ring
      _ = -(Λ ^ 2 * (y k * z k)) := by rw [Real.mul_self_sqrt hpos.le]

/-- Equivalence between finite-volume momentum balance and $\underline{\varphi}_k = f_k(y, z)$
for positive outlet density $y_k > 0$. -/
theorem fluxVec_iff_fvMomentum (G : GasNetwork) (k : Fin G.edgeCount)
    (ρUnder ρOver : Fin 2 → ℝ) (φUnder : ℝ) (y z : Fin G.edgeCount → ℝ)
    (hy : y k = ρOver 0 + ρOver 1) (hpos : 0 < ρOver 0 + ρOver 1)
    (hz : z k = G.waves.sigma1 ^ 2 * (ρOver 0 - ρUnder 0) +
      G.waves.sigma2 ^ 2 * (ρOver 1 - ρUnder 1)) :
    G.waves.sigma1 ^ 2 * (ρOver 0 - ρUnder 0) + G.waves.sigma2 ^ 2 * (ρOver 1 - ρUnder 1) =
        -((G.pipe k).friction * (G.pipe k).length / (2 * (G.pipe k).diameter)) *
          (φUnder * |φUnder| / (ρOver 0 + ρOver 1)) ↔ φUnder = fluxVec G y z k := by
  have hy_pos : 0 < y k := hy ▸ hpos
  have hΛ_sq := (G.pipe k).hydraulicFactor_sq; have hf := (G.pipe k).friction_pos.ne'
  have hl := (G.pipe k).length_pos.ne'; have hd := (G.pipe k).diameter_pos.ne'
  have htarget := fluxElim_mul_abs G k z hy_pos; rw [← hz, ← hy]
  refine ⟨fun heq ↦ absMulSelf_strictMono.injective ?_, fun hφ ↦ ?_⟩
  · rw [fluxVec_apply, htarget, hΛ_sq]
    have heq' : z k * (2 * (G.pipe k).diameter / ((G.pipe k).friction * (G.pipe k).length) *
        y k) = -(φUnder * |φUnder|) := by rw [heq]; field_simp [hf, hl, hd, hy_pos.ne']
    linarith
  · rw [fluxVec_apply] at hφ; rw [hφ, htarget, hΛ_sq]; field_simp [hf, hl, hd, hy_pos.ne']

end FiniteVolumePipe

/-! ### 3. Network Incidence Matrices, Positive/Negative Splittings, and Mass Matrix -/

section NetworkMatrices

/-- Diagonal pipe-length matrix $L$ with $L_{kk} = \ell_k$. -/
def lengthDiag (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.edgeCount) ℝ :=
  Matrix.diagonal fun k ↦ (G.pipe k).length
/-- Diagonal cross-sectional area matrix $X$ with $X_{kk} = \chi_k$. -/
noncomputable def areaDiag (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.edgeCount) ℝ :=
  Matrix.diagonal fun k ↦ (G.pipe k).crossSectionArea
/-- Weighted transposed incidence matrix $M \in \mathbb{R}^{E \times V}$. -/
def weightedIncidence (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.edgeCount) (Fin G.nodeCount) ℝ := Matrix.of fun k j ↦
  if G.tgt k = j then ctrl.muOver k else if G.src k = j then -ctrl.muUnder k else 0
/-- Weighted slack-node incidence submatrix $M_s \in \mathbb{R}^{E \times V_s}$. -/
def weightedSlackIncidence (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.edgeCount) (Fin G.slackCount) ℝ :=
  (weightedIncidence G ctrl).submatrix id G.slackNode
/-- Weighted non-slack-node incidence submatrix $M_d \in \mathbb{R}^{E \times V_d}$. -/
def weightedNonSlackIncidence (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  (weightedIncidence G ctrl).submatrix id G.nonSlackNode
/-- Componentwise positive part $\overline{M}_d = \max(M_d, 0)$. -/
def weightedNonSlackPos (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  Matrix.of fun k j ↦ max (weightedNonSlackIncidence G ctrl k j) 0
/-- Componentwise negative part $\underline{M}_d = \min(M_d, 0)$. -/
def weightedNonSlackNeg (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  Matrix.of fun k j ↦ min (weightedNonSlackIncidence G ctrl k j) 0
/-- Topological transposed signed incidence matrix $Q \in \mathbb{R}^{E \times V}$. -/
def signedIncidence (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.nodeCount) ℝ :=
  Matrix.of fun k j ↦ if G.tgt k = j then 1 else if G.src k = j then -1 else 0
/-- Signed slack-node incidence submatrix $Q_s \in \mathbb{R}^{E \times V_s}$. -/
def signedSlackIncidence (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.slackCount) ℝ :=
  (signedIncidence G).submatrix id G.slackNode
/-- Signed non-slack-node incidence submatrix $Q_d \in \mathbb{R}^{E \times V_d}$. -/
def signedNonSlackIncidence (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  (signedIncidence G).submatrix id G.nonSlackNode
/-- Componentwise positive part $\overline{Q}_d = \max(Q_d, 0)$. -/
def signedNonSlackPos (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  Matrix.of fun k j ↦ max (signedNonSlackIncidence G k j) 0
/-- Componentwise negative part $\underline{Q}_d = \min(Q_d, 0)$. -/
def signedNonSlackNeg (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.nonSlackCount) ℝ :=
  Matrix.of fun k j ↦ min (signedNonSlackIncidence G k j) 0
/-- Componentwise negative part $\underline{Q}_s = \min(Q_s, 0)$. -/
def signedSlackNeg (G : GasNetwork) : Matrix (Fin G.edgeCount) (Fin G.slackCount) ℝ :=
  Matrix.of fun k i ↦ min (signedSlackIncidence G k i) 0
/-- Componentwise absolute value $|A|$ of a real matrix `A`. -/
def absMat {α β : Type*} (A : Matrix α β ℝ) : Matrix α β ℝ := Matrix.of fun i j ↦ |A i j|
/-- Injection-node projection submatrix $I_q \in \mathbb{R}^{V_d \times V_q}$. -/
def injProjMat (G : GasNetwork) : Matrix (Fin G.nonSlackCount) (Fin G.injCount) ℝ :=
  Matrix.of fun j i ↦ if j = G.injNonSlackNode i then 1 else 0
/-- Withdrawal-node projection matrix $I_w \in \mathbb{R}^{V_d \times V_d}$. -/
def withdrawProjMat (G : GasNetwork) : Matrix (Fin G.nonSlackCount) (Fin G.nonSlackCount) ℝ :=
  Matrix.of fun j j' ↦ if j = j' ∧ G.injCount ≤ j'.val then 1 else 0

@[simp, grind =] theorem lengthDiag_apply (G : GasNetwork) (k k' : Fin G.edgeCount) :
    lengthDiag G k k' = if k = k' then (G.pipe k).length else 0 := Matrix.diagonal_apply _ k k'
@[simp, grind =] theorem areaDiag_apply (G : GasNetwork) (k k' : Fin G.edgeCount) :
    areaDiag G k k' = if k = k' then (G.pipe k).crossSectionArea else 0 :=
  Matrix.diagonal_apply _ k k'
@[simp, grind =] theorem areaDiag_mulVec_apply (G : GasNetwork) (v : Fin G.edgeCount → ℝ)
    (k : Fin G.edgeCount) : (areaDiag G *ᵥ v) k = (G.pipe k).crossSectionArea * v k := by
  change (Matrix.diagonal _ *ᵥ v) k = _; rw [Matrix.mulVec_diagonal]
@[simp, grind =] theorem absMat_apply {α β : Type*} (A : Matrix α β ℝ) (i : α) (j : β) :
    absMat A i j = |A i j| := rfl
@[simp, grind =] theorem weightedSlackIncidence_apply (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (k : Fin G.edgeCount) (i : Fin G.slackCount) :
    weightedSlackIncidence G ctrl k i = if G.tgt k = G.slackNode i then ctrl.muOver k
      else if G.src k = G.slackNode i then -ctrl.muUnder k else 0 := rfl
@[simp, grind =] theorem weightedNonSlackIncidence_apply (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (k : Fin G.edgeCount) (j : Fin G.nonSlackCount) :
    weightedNonSlackIncidence G ctrl k j = if G.tgt k = G.nonSlackNode j then ctrl.muOver k
      else if G.src k = G.nonSlackNode j then -ctrl.muUnder k else 0 := rfl

private lemma max_ite_pos_neg {p q : Prop} [Decidable p] [Decidable q] {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 0) :
    max (if p then a else if q then b else 0) 0 = if p then a else 0 := by
  split_ifs <;> simp [ha, hb]
private lemma min_ite_pos_neg {p q : Prop} [Decidable p] [Decidable q] {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 0) (hn : ¬ (p ∧ q)) :
    min (if p then a else if q then b else 0) 0 = if q then b else 0 := by
  split_ifs with hp hq <;> [exact (hn ⟨hp, hq⟩).elim; simp [ha]; simp [hb]; simp]

@[simp, grind =] theorem weightedNonSlackPos_apply (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (k : Fin G.edgeCount) (j : Fin G.nonSlackCount) :
    weightedNonSlackPos G ctrl k j = if G.tgt k = G.nonSlackNode j then ctrl.muOver k else 0 := by
  change max (weightedNonSlackIncidence G ctrl k j) 0 = _; rw [weightedNonSlackIncidence_apply]
  exact max_ite_pos_neg (by linarith [ctrl.one_le_muOver k]) (by linarith [ctrl.one_le_muUnder k])
@[simp, grind =] theorem weightedNonSlackNeg_apply (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (k : Fin G.edgeCount) (j : Fin G.nonSlackCount) :
    weightedNonSlackNeg G ctrl k j =
      if G.src k = G.nonSlackNode j then -ctrl.muUnder k else 0 := by
  change min (weightedNonSlackIncidence G ctrl k j) 0 = _; rw [weightedNonSlackIncidence_apply]
  exact min_ite_pos_neg (by linarith [ctrl.one_le_muOver k]) (by linarith [ctrl.one_le_muUnder k])
    fun ⟨ht, hs⟩ ↦ G.noSelfLoop k (hs.trans ht.symm)
@[simp, grind =] theorem signedNonSlackPos_apply (G : GasNetwork) (k : Fin G.edgeCount)
    (j : Fin G.nonSlackCount) :
    signedNonSlackPos G k j = if G.tgt k = G.nonSlackNode j then 1 else 0 := by
  change max (if G.tgt k = G.nonSlackNode j then (1 : ℝ)
    else if G.src k = G.nonSlackNode j then -1 else 0) 0 = _
  exact max_ite_pos_neg (by norm_num) (by norm_num)
@[simp, grind =] theorem signedNonSlackNeg_apply (G : GasNetwork) (k : Fin G.edgeCount)
    (j : Fin G.nonSlackCount) :
    signedNonSlackNeg G k j = if G.src k = G.nonSlackNode j then -1 else 0 := by
  change min (if G.tgt k = G.nonSlackNode j then (1 : ℝ)
    else if G.src k = G.nonSlackNode j then -1 else 0) 0 = _
  exact min_ite_pos_neg (by norm_num) (by norm_num) fun ⟨ht, hs⟩ ↦ G.noSelfLoop k (hs.trans ht.symm)
@[simp, grind =] theorem signedSlackNeg_apply (G : GasNetwork) (k : Fin G.edgeCount)
    (i : Fin G.slackCount) : signedSlackNeg G k i = if G.src k = G.slackNode i then -1 else 0 := by
  change min (if G.tgt k = G.slackNode i then (1 : ℝ)
    else if G.src k = G.slackNode i then -1 else 0) 0 = _
  exact min_ite_pos_neg (by norm_num) (by norm_num) fun ⟨ht, hs⟩ ↦ G.noSelfLoop k (hs.trans ht.symm)

/-- Decomposition $M_d = \overline{M}_d + \underline{M}_d$. -/
theorem weightedNonSlackIncidence_eq_pos_add_neg (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) :
    weightedNonSlackIncidence G ctrl = weightedNonSlackPos G ctrl + weightedNonSlackNeg G ctrl := by
  ext k j; exact (add_zero _).symm.trans (max_add_min (weightedNonSlackIncidence G ctrl k j) 0).symm

/-- Decomposition $|M_d| = \overline{M}_d - \underline{M}_d$. -/
theorem absMat_weightedNonSlackIncidence_eq_pos_sub_neg (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) : absMat (weightedNonSlackIncidence G ctrl) =
    weightedNonSlackPos G ctrl - weightedNonSlackNeg G ctrl := by
  ext k j; change |weightedNonSlackIncidence G ctrl k j| =
    max (weightedNonSlackIncidence G ctrl k j) 0 - min (weightedNonSlackIncidence G ctrl k j) 0
  rcases le_total (weightedNonSlackIncidence G ctrl k j) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, min_eq_left h, zero_sub]
  · rw [abs_of_nonneg h, max_eq_left h, min_eq_right h, sub_zero]

/-- Decomposition $Q_d = \overline{Q}_d + \underline{Q}_d$. -/
theorem signedNonSlackIncidence_eq_pos_add_neg (G : GasNetwork) :
    signedNonSlackIncidence G = signedNonSlackPos G + signedNonSlackNeg G := by
  ext k j; exact (add_zero _).symm.trans (max_add_min (signedNonSlackIncidence G k j) 0).symm

/-- Topological signed incidence `Q` equals componentwise `Real.sign` of `M`. -/
theorem signedIncidence_eq_sign_weightedIncidence (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (k : Fin G.edgeCount) (j : Fin G.nodeCount) :
    signedIncidence G k j = Real.sign (weightedIncidence G ctrl k j) := by
  have ha : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
  have hb : -ctrl.muUnder k < 0 := by linarith [ctrl.one_le_muUnder k]
  change (if G.tgt k = j then (1 : ℝ) else if G.src k = j then -1 else 0) =
    Real.sign (if G.tgt k = j then ctrl.muOver k else if G.src k = j then -ctrl.muUnder k else 0)
  split_ifs <;> simp [Real.sign_of_pos ha, Real.sign_of_neg hb]

/-- `signedNonSlackPos` equals componentwise `Real.sign` of `weightedNonSlackPos`. -/
theorem signedNonSlackPos_eq_sign_pos (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (k : Fin G.edgeCount) (j : Fin G.nonSlackCount) :
    signedNonSlackPos G k j = Real.sign (weightedNonSlackPos G ctrl k j) := by
  rw [signedNonSlackPos_apply, weightedNonSlackPos_apply]
  have ha : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
  split_ifs <;> simp [Real.sign_of_pos ha]

/-- `signedNonSlackNeg` equals componentwise `Real.sign` of `weightedNonSlackNeg`. -/
theorem signedNonSlackNeg_eq_sign_neg (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (k : Fin G.edgeCount) (j : Fin G.nonSlackCount) :
    signedNonSlackNeg G k j = Real.sign (weightedNonSlackNeg G ctrl k j) := by
  rw [signedNonSlackNeg_apply, weightedNonSlackNeg_apply]
  have hb : -ctrl.muUnder k < 0 := by linarith [ctrl.one_le_muUnder k]
  split_ifs <;> simp [Real.sign_of_neg hb]

/-- Errata witness for `main.tex` line 234: solving $M_d = (A_+ + A_-)/2$ and
$|M_d| = (A_+ - A_-)/2$ on `threeNodeNetwork` / `threeNodeControls` gives $(A_+)_{0,0} =
2\,\overline{\mu}_0 \neq \overline{\mu}_0$ and doubles the `(0, 0)` mass-matrix entry. -/
theorem line234_half_splitting_discrepancy
    (A_pos A_neg : Matrix (Fin threeNodeNetwork.edgeCount) (Fin threeNodeNetwork.nonSlackCount) ℝ)
    (hSum : weightedNonSlackIncidence threeNodeNetwork threeNodeControls =
      (1 / 2 : ℝ) • (A_pos + A_neg))
    (hDiff : absMat (weightedNonSlackIncidence threeNodeNetwork threeNodeControls) =
      (1 / 2 : ℝ) • (A_pos - A_neg)) :
    let e0 : Fin threeNodeNetwork.edgeCount := ⟨0, by decide⟩
    let v0 : Fin threeNodeNetwork.nonSlackCount := ⟨0, by decide⟩
    A_pos e0 v0 = 2 * threeNodeControls.muOver e0 ∧ A_pos e0 v0 ≠ threeNodeControls.muOver e0 ∧
      ((signedNonSlackPos threeNodeNetwork)ᵀ * areaDiag threeNodeNetwork *
        lengthDiag threeNodeNetwork * A_pos) v0 v0 ≠
        ∑ k ∈ threeNodeNetwork.inEdges (threeNodeNetwork.nonSlackNode v0),
          (threeNodeNetwork.pipe k).crossSectionArea *
            (threeNodeNetwork.pipe k).length * threeNodeControls.muOver k := by
  intro e0 v0; let e1 : Fin threeNodeNetwork.edgeCount := ⟨1, by decide⟩
  have htgt0 : threeNodeNetwork.tgt e0 = threeNodeNetwork.nonSlackNode v0 := rfl
  have htgt1 : threeNodeNetwork.tgt e1 ≠ threeNodeNetwork.nonSlackNode v0 := by decide
  have hμ0 : threeNodeControls.muOver e0 = 1.02 := rfl
  have hMd00 : weightedNonSlackIncidence threeNodeNetwork threeNodeControls e0 v0 =
      threeNodeControls.muOver e0 := by
    rw [weightedNonSlackIncidence_apply threeNodeNetwork threeNodeControls]; simp [htgt0]
  have hAbs00 : absMat (weightedNonSlackIncidence threeNodeNetwork threeNodeControls) e0 v0 =
      threeNodeControls.muOver e0 := by rw [absMat_apply, hMd00, abs_of_pos (by linarith [hμ0])]
  have hS00 := congrFun (congrFun hSum e0) v0; have hD00 := congrFun (congrFun hDiff e0) v0
  change _ = (1 / 2 : ℝ) * (A_pos e0 v0 + A_neg e0 v0) at hS00
  change _ = (1 / 2 : ℝ) * (A_pos e0 v0 - A_neg e0 v0) at hD00
  have hA00 : A_pos e0 v0 = 2 * threeNodeControls.muOver e0 := by linarith
  refine ⟨hA00, by linarith, ?_⟩
  have hin0 : threeNodeNetwork.inEdges (threeNodeNetwork.nonSlackNode v0) = {e0} := by
    ext k; fin_cases k <;> simp only [GasNetwork.mem_inEdges, Finset.mem_singleton]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ htgt0⟩
    · exact ⟨fun h ↦ (htgt1 h).elim, fun h ↦ absurd h (by decide)⟩
  have hlhs : ((signedNonSlackPos threeNodeNetwork)ᵀ * areaDiag threeNodeNetwork *
      lengthDiag threeNodeNetwork * A_pos) v0 v0 = (threeNodeNetwork.pipe e0).crossSectionArea *
        (threeNodeNetwork.pipe e0).length * A_pos e0 v0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single e0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single e0 (fun k _ hk ↦ by simp [hk]) (by simp),
        Matrix.mul_apply, Finset.sum_eq_single e0 (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp [Matrix.transpose_apply, htgt0]
    · intro k _ hk
      rw [Matrix.mul_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hk']) (by simp),
        Matrix.mul_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hk']) (by simp)]
      have hne : threeNodeNetwork.tgt k ≠ threeNodeNetwork.nonSlackNode v0 := by
        fin_cases k <;> [exact (hk rfl).elim; exact htgt1]
      simp [Matrix.transpose_apply, hne]
    · simp
  rw [hlhs, hin0, Finset.sum_singleton, hA00]
  have hne := mul_ne_zero (mul_pos (threeNodeNetwork.pipe e0).crossSectionArea_pos
    (threeNodeNetwork.pipe e0).length_pos).ne' (by linarith [hμ0] : threeNodeControls.muOver e0 ≠ 0)
  intro heq; apply hne; linear_combination heq

/-- Mass matrix $R = \overline{Q}_d^T X L \overline{M}_d \in \mathbb{R}^{V_d \times V_d}$. -/
noncomputable def massMatrix (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    Matrix (Fin G.nonSlackCount) (Fin G.nonSlackCount) ℝ :=
  (signedNonSlackPos G)ᵀ * areaDiag G * lengthDiag G * weightedNonSlackPos G ctrl

/-- Entrywise expansion of `massMatrix`. -/
theorem massMatrix_apply (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (j j' : Fin G.nonSlackCount) : massMatrix G ctrl j j' = if j = j' then
      ∑ k ∈ G.inEdges (G.nonSlackNode j),
        (G.pipe k).crossSectionArea * (G.pipe k).length * ctrl.muOver k else 0 := by
  change (((signedNonSlackPos G)ᵀ * areaDiag G * lengthDiag G) *
    weightedNonSlackPos G ctrl) j j' = _
  rw [Matrix.mul_apply]
  have hrow : ∀ k : Fin G.edgeCount, ((signedNonSlackPos G)ᵀ * areaDiag G * lengthDiag G) j k *
      weightedNonSlackPos G ctrl k j' = if j = j' ∧ G.tgt k = G.nonSlackNode j then
      (G.pipe k).crossSectionArea * (G.pipe k).length * ctrl.muOver k else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hk']) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [hk']) (by simp)]
    simp only [Matrix.transpose_apply, signedNonSlackPos_apply, areaDiag_apply, lengthDiag_apply,
      ite_true, weightedNonSlackPos_apply]
    by_cases hk1 : G.tgt k = G.nonSlackNode j <;> by_cases hk2 : G.tgt k = G.nonSlackNode j'
    · have hjj : j = j' := G.nonSlackNode.injective (hk1.symm.trans hk2); simp [hk1, hjj]
    · have hjj : j ≠ j' := fun h ↦ hk2 (h ▸ hk1); simp [hk1, hjj]
    · simp [hk2, eq_comm]
    · simp [hk1]
  simp_rw [hrow]; by_cases hjj : j = j'
  · subst hjj; simp [GasNetwork.inEdges_def, Finset.sum_filter]
  · simp [hjj]

/-- Off-diagonal entries of `massMatrix` vanish. -/
theorem massMatrix_isDiag (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    {j j' : Fin G.nonSlackCount} (h : j ≠ j') : massMatrix G ctrl j j' = 0 := by
  rw [massMatrix_apply]; simp [h]

/-- `massMatrix` equals a `Matrix.diagonal` matrix. -/
theorem massMatrix_eq_diagonal (G : GasNetwork) (ctrl : NetworkControls G.edgeCount) :
    massMatrix G ctrl = Matrix.diagonal (fun j ↦ massMatrix G ctrl j j) := by
  ext j j'; by_cases h : j = j'
  · subst h; simp
  · rw [massMatrix_isDiag G ctrl h, Matrix.diagonal_apply_ne _ h]

/-- Exact diagonal entry formula $\bm{r}_j = \sum_{k \in {}_{\mapsto} j} \chi_k \ell_k
\overline{\mu}_k$ for `massMatrix`. -/
theorem massMatrix_diag_eq (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (j : Fin G.nonSlackCount) : massMatrix G ctrl j j =
      ∑ k ∈ G.inEdges (G.nonSlackNode j),
        (G.pipe k).crossSectionArea * (G.pipe k).length * ctrl.muOver k := by
  rw [massMatrix_apply]; simp

/-- Every diagonal entry of `massMatrix` is nonnegative. -/
theorem massMatrix_diag_nonneg (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (j : Fin G.nonSlackCount) : 0 ≤ massMatrix G ctrl j j := by
  rw [massMatrix_diag_eq]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (G.pipe k).crossSectionArea_pos.le
    (G.pipe k).length_pos.le) (by linarith [ctrl.one_le_muOver k])

/-- A diagonal entry `massMatrix G ctrl j j` is positive whenever node `j` has an incoming edge. -/
theorem massMatrix_diag_pos (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    {j : Fin G.nonSlackCount} (hin : (G.inEdges (G.nonSlackNode j)).Nonempty) :
    0 < massMatrix G ctrl j j := by
  rw [massMatrix_diag_eq]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (mul_pos (G.pipe k).crossSectionArea_pos
    (G.pipe k).length_pos) (by linarith [ctrl.one_le_muOver k])) hin

/-- Coordinatewise evaluation of `massMatrix G ctrl *ᵥ v`. -/
theorem massMatrix_mulVec_apply (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (v : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) :
    (massMatrix G ctrl *ᵥ v) j = massMatrix G ctrl j j * v j := by
  rw [massMatrix_eq_diagonal, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

/-- Strict positivity of every diagonal entry of `massMatrix threeNodeNetwork threeNodeControls`. -/
theorem threeNodeNetwork_massMatrix_pos (j : Fin threeNodeNetwork.nonSlackCount) :
    0 < massMatrix threeNodeNetwork threeNodeControls j j := by
  refine massMatrix_diag_pos threeNodeNetwork threeNodeControls ?_
  fin_cases j
  · refine ⟨⟨0, by decide⟩, ?_⟩; rw [GasNetwork.mem_inEdges]; rfl
  · refine ⟨⟨1, by decide⟩, ?_⟩; rw [GasNetwork.mem_inEdges]; rfl

end NetworkMatrices

/-! ### 4. Reduced Finite-Volume System and Partial-Density ODE System -/

section PartialDensityODE

/-- Mass-fraction vector $\eta^{(m)}_i = \rho^{(m)}_i / (\rho^{(0)}_i + \rho^{(1)}_i)$. -/
noncomputable def vecMassFraction {ι : Type*} (ρ : Fin 2 → ι → ℝ) (m : Fin 2) : ι → ℝ :=
  fun i ↦ massFraction (ρ 0 i) (ρ 1 i) m

@[simp, grind =] theorem vecMassFraction_apply {ι : Type*} (ρ : Fin 2 → ι → ℝ) (m : Fin 2)
    (i : ι) : vecMassFraction ρ m i = massFraction (ρ 0 i) (ρ 1 i) m := rfl

/-- Eliminated inlet mass flux vector $F$. -/
noncomputable def partialDensityFlux (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (s : Fin 2 → Fin G.slackCount → ℝ) (ρNode : Fin 2 → Fin G.nonSlackCount → ℝ) :
    Fin G.edgeCount → ℝ :=
  fluxVec G (weightedNonSlackPos G ctrl *ᵥ (ρNode 0 + ρNode 1))
    (G.waves.sigma1 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 0 +
        weightedNonSlackIncidence G ctrl *ᵥ ρNode 0) +
      G.waves.sigma2 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 1 +
        weightedNonSlackIncidence G ctrl *ᵥ ρNode 1))

/-- Unfolding formula for `partialDensityFlux`. -/
theorem partialDensityFlux_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (s : Fin 2 → Fin G.slackCount → ℝ) (ρNode : Fin 2 → Fin G.nonSlackCount → ℝ) :
    partialDensityFlux G ctrl s ρNode =
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ (ρNode 0 + ρNode 1))
        (G.waves.sigma1 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 0 +
            weightedNonSlackIncidence G ctrl *ᵥ ρNode 0) +
          G.waves.sigma2 ^ 2 • (weightedSlackIncidence G ctrl *ᵥ s 1 +
            weightedNonSlackIncidence G ctrl *ᵥ ρNode 1)) := rfl

private lemma sum_abs_ite_emb {n m : ℕ} (e : Fin n ↪ Fin m) {i₀ : Fin n} (f : Fin n → ℝ) :
    (∑ i : Fin n, |if e i₀ = e i then (-1 : ℝ) else 0| * f i) = f i₀ := by
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e.injective.ne hi.symm]) (by simp)]; simp

private lemma sum_abs_ite_disjoint {n m : ℕ} (e : Fin n ↪ Fin m) (y : Fin m)
    (hne : ∀ i, y ≠ e i) (f : Fin n → ℝ) :
    (∑ i : Fin n, |if y = e i then (-1 : ℝ) else 0| * f i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [hne i]

/-- Evaluation of $(|\underline{Q}_s| \bm{\alpha} + |\underline{Q}_d| \bm{\eta})_k$ at a slack
source edge. -/
theorem inletVec_apply_slack (G : GasNetwork) (α : Fin G.slackCount → ℝ)
    (η : Fin G.nonSlackCount → ℝ) {k : Fin G.edgeCount} {i : Fin G.slackCount}
    (hsrc : G.src k = G.slackNode i) :
    (absMat (signedSlackNeg G) *ᵥ α + absMat (signedNonSlackNeg G) *ᵥ η) k = α i := by
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, absMat_apply, signedSlackNeg_apply,
    signedNonSlackNeg_apply, hsrc]
  rw [sum_abs_ite_emb G.slackNode α,
    sum_abs_ite_disjoint G.nonSlackNode _ (G.slackNode_ne_nonSlackNode i) η, add_zero]

/-- Evaluation of $(|\underline{Q}_s| \bm{\alpha} + |\underline{Q}_d| \bm{\eta})_k$ at a
non-slack source edge. -/
theorem inletVec_apply_nonSlack (G : GasNetwork) (α : Fin G.slackCount → ℝ)
    (η : Fin G.nonSlackCount → ℝ) {k : Fin G.edgeCount} {j : Fin G.nonSlackCount}
    (hsrc : G.src k = G.nonSlackNode j) :
    (absMat (signedSlackNeg G) *ᵥ α + absMat (signedNonSlackNeg G) *ᵥ η) k = η j := by
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, absMat_apply, signedSlackNeg_apply,
    signedNonSlackNeg_apply, hsrc]
  rw [sum_abs_ite_disjoint G.slackNode _ (fun i ↦ (G.slackNode_ne_nonSlackNode i j).symm) α,
    sum_abs_ite_emb G.nonSlackNode η, zero_add]

/-- Evaluation of $(I_q \bm{\beta} + I_w \bm{\eta})_j$ at an injection node. -/
theorem demandCoeff_apply_inj (G : GasNetwork) (β : Fin G.injCount → ℝ)
    (η : Fin G.nonSlackCount → ℝ) (i : Fin G.injCount) :
    (injProjMat G *ᵥ β + withdrawProjMat G *ᵥ η) (G.injNonSlackNode i) = β i := by
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum]
  have h1 : (∑ i' : Fin G.injCount, injProjMat G (G.injNonSlackNode i) i' * β i') = β i := by
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by
      change (if G.injNonSlackNode i = G.injNonSlackNode i' then (1 : ℝ) else 0) * _ = 0
      simp [G.injNonSlackNode.injective.ne hi'.symm]) (by simp)]
    change (if G.injNonSlackNode i = G.injNonSlackNode i then (1 : ℝ) else 0) * _ = _; simp
  have hlt : ¬ G.injCount ≤ (G.injNonSlackNode i).val := by
    rw [GasNetwork.injNonSlackNode_val]; exact Nat.not_le_of_lt i.isLt
  have h2 : (∑ j' : Fin G.nonSlackCount, withdrawProjMat G (G.injNonSlackNode i) j' * η j') =
      0 := Finset.sum_eq_zero fun j' _ ↦ by
    change (if G.injNonSlackNode i = j' ∧ G.injCount ≤ j'.val then (1 : ℝ) else 0) * η j' = 0
    split_ifs with h <;> [exact (hlt (h.1 ▸ h.2)).elim; simp]
  rw [h1, h2, add_zero]

/-- Evaluation of $(I_q \bm{\beta} + I_w \bm{\eta})_j$ at a withdrawal node. -/
theorem demandCoeff_apply_withdraw (G : GasNetwork) (β : Fin G.injCount → ℝ)
    (η : Fin G.nonSlackCount → ℝ) (i : Fin G.withdrawCount) :
    (injProjMat G *ᵥ β + withdrawProjMat G *ᵥ η) (G.withdrawNonSlackNode i) =
      η (G.withdrawNonSlackNode i) := by
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum]
  have h1 : (∑ i' : Fin G.injCount, injProjMat G (G.withdrawNonSlackNode i) i' * β i') = 0 :=
    Finset.sum_eq_zero fun i' _ ↦ by
      change (if G.withdrawNonSlackNode i = G.injNonSlackNode i' then (1 : ℝ) else 0) * _ = 0
      simp [(G.injNonSlackNode_ne_withdrawNonSlackNode i' i).symm]
  have hge : G.injCount ≤ (G.withdrawNonSlackNode i).val := by
    rw [GasNetwork.withdrawNonSlackNode_val]; omega
  have h2 : (∑ j' : Fin G.nonSlackCount,
      withdrawProjMat G (G.withdrawNonSlackNode i) j' * η j') = η (G.withdrawNonSlackNode i) := by
    rw [Finset.sum_eq_single (G.withdrawNonSlackNode i)]
    · change (if G.withdrawNonSlackNode i = G.withdrawNonSlackNode i ∧
        G.injCount ≤ (G.withdrawNonSlackNode i).val then (1 : ℝ) else 0) * _ = _; simp
    · intro j' _ hj'
      change (if G.withdrawNonSlackNode i = j' ∧ G.injCount ≤ j'.val then (1 : ℝ) else 0) * _ = 0
      simp [hj'.symm]
    · simp
  rw [h1, h2, zero_add]

/-- Partition-of-unity identity $(|\underline{Q}_s| \mathbf{1} + |\underline{Q}_d| \mathbf{1})_k
= 1$ on every edge. -/
theorem inletVec_ones (G : GasNetwork) (k : Fin G.edgeCount) :
    (absMat (signedSlackNeg G) *ᵥ (fun _ ↦ (1 : ℝ)) +
      absMat (signedNonSlackNeg G) *ᵥ (fun _ ↦ (1 : ℝ))) k = 1 := by
  rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact inletVec_apply_slack G _ _ hi.symm
  · exact inletVec_apply_nonSlack G _ _ hj.symm

/-- Partition-of-unity identity $(I_q \mathbf{1} + I_w \mathbf{1})_j = 1$ at every non-slack
node. -/
theorem demandCoeff_ones (G : GasNetwork) (j : Fin G.nonSlackCount) :
    (injProjMat G *ᵥ (fun _ ↦ (1 : ℝ)) + withdrawProjMat G *ᵥ (fun _ ↦ (1 : ℝ))) j = 1 := by
  rcases G.eq_injNonSlackNode_or_withdrawNonSlackNode j with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [← hi]; exact demandCoeff_apply_inj G _ _ i
  · rw [← hi]; exact demandCoeff_apply_withdraw G _ _ i

/-- Reduced finite-volume matrix system `(12)-(14)` on $[0, T]$. -/
def IsReducedFV (G : GasNetwork) (T : ℝ) (ctrl : ℝ → NetworkControls G.edgeCount)
    (s : ℝ → Fin 2 → Fin G.slackCount → ℝ) (d : ℝ → Fin G.nonSlackCount → ℝ)
    (ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ) (ηUnder ηOver : ℝ → Fin 2 → Fin G.edgeCount → ℝ)
    (γ : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ) (φOver F : ℝ → Fin G.edgeCount → ℝ) : Prop :=
  0 < T ∧ ∀ t ∈ Icc 0 T, F t = partialDensityFlux G (ctrl t) (s t) (ρNode t) ∧
    ∀ m : Fin 2, ∃ ρDeriv : Fin G.nonSlackCount → ℝ,
      (∀ j, HasDerivAt (fun τ ↦ ρNode τ m j) (ρDeriv j) t) ∧
      (lengthDiag G * weightedNonSlackPos G (ctrl t)) *ᵥ ρDeriv =
        (fun k ↦ ηUnder t m k * F t k - ηOver t m k * φOver t k) ∧
      (fun j ↦ γ t m j * d t j) =
        ((signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηOver t m k * φOver t k) +
          ((signedNonSlackNeg G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηUnder t m k * F t k)

/-- Partial-density ODE system `(15)` on $[0, T]$. -/
def IsPartialDensityODE (G : GasNetwork) (T : ℝ) (ctrl : ℝ → NetworkControls G.edgeCount)
    (s : ℝ → Fin 2 → Fin G.slackCount → ℝ) (β : ℝ → Fin 2 → Fin G.injCount → ℝ)
    (d : ℝ → Fin G.nonSlackCount → ℝ) (ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, ∀ i : Fin G.slackCount, 0 < s t 0 i + s t 1 i) ∧
    (∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount, 0 < ρNode t 0 j + ρNode t 1 j) ∧
    (∀ t ∈ Icc 0 T, ∀ i : Fin G.injCount, β t 0 i + β t 1 i = 1) ∧
    ∀ t ∈ Icc 0 T, ∀ m : Fin 2, ∃ ρDeriv : Fin G.nonSlackCount → ℝ,
      (∀ j, HasDerivAt (fun τ ↦ ρNode τ m j) (ρDeriv j) t) ∧
      massMatrix G (ctrl t) *ᵥ ρDeriv = ((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          (fun k ↦ (absMat (signedSlackNeg G) *ᵥ vecMassFraction (s t) m +
              absMat (signedNonSlackNeg G) *ᵥ vecMassFraction (ρNode t) m) k *
            partialDensityFlux G (ctrl t) (s t) (ρNode t) k) -
        fun j ↦ (injProjMat G *ᵥ β t m +
            withdrawProjMat G *ᵥ vecMassFraction (ρNode t) m) j * d t j

/-- Derivation of `IsPartialDensityODE` from `IsReducedFV` and boundary concentration laws. -/
theorem isPartialDensityODE_of_isReducedFV {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    {d : ℝ → Fin G.nonSlackCount → ℝ} {ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    {ηUnder ηOver : ℝ → Fin 2 → Fin G.edgeCount → ℝ}
    {γ : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ} {φOver F : ℝ → Fin G.edgeCount → ℝ}
    (hfv : IsReducedFV G T ctrl s d ρNode ηUnder ηOver γ φOver F)
    (hsPos : ∀ t ∈ Icc 0 T, ∀ i : Fin G.slackCount, 0 < s t 0 i + s t 1 i)
    (hρPos : ∀ t ∈ Icc 0 T, ∀ j : Fin G.nonSlackCount, 0 < ρNode t 0 j + ρNode t 1 j)
    (hβSum : ∀ t ∈ Icc 0 T, ∀ i : Fin G.injCount, β t 0 i + β t 1 i = 1)
    (hηUnder : ∀ t ∈ Icc 0 T, ∀ m : Fin 2,
      ηUnder t m = absMat (signedSlackNeg G) *ᵥ vecMassFraction (s t) m +
        absMat (signedNonSlackNeg G) *ᵥ vecMassFraction (ρNode t) m)
    (hγ : ∀ t ∈ Icc 0 T, ∀ m : Fin 2,
      γ t m = injProjMat G *ᵥ β t m + withdrawProjMat G *ᵥ vecMassFraction (ρNode t) m) :
    IsPartialDensityODE G T ctrl s β d ρNode := by
  refine ⟨hfv.1, hsPos, hρPos, hβSum, fun t ht m ↦ ?_⟩
  obtain ⟨hF, hfv_m⟩ := hfv.2 t ht; obtain ⟨ρDeriv, hderiv, h12, h13⟩ := hfv_m m
  refine ⟨ρDeriv, hderiv, ?_⟩
  have hQadd : (signedNonSlackPos G)ᵀ * areaDiag G + (signedNonSlackNeg G)ᵀ * areaDiag G =
      (signedNonSlackIncidence G)ᵀ * areaDiag G := by
    rw [← Matrix.add_mul, ← Matrix.transpose_add, ← signedNonSlackIncidence_eq_pos_add_neg]
  have hmul := congrArg (((signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ ·) h12
  rw [Matrix.mulVec_mulVec] at hmul
  have hmass_eq : ((signedNonSlackPos G)ᵀ * areaDiag G) *
      (lengthDiag G * weightedNonSlackPos G (ctrl t)) = massMatrix G (ctrl t) := by
    change _ = (signedNonSlackPos G)ᵀ * areaDiag G * lengthDiag G * weightedNonSlackPos G (ctrl t)
    simp only [Matrix.mul_assoc]
  rw [hmass_eq] at hmul
  change _ *ᵥ _ = ((signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ
    ((fun k ↦ ηUnder t m k * F t k) - (fun k ↦ ηOver t m k * φOver t k)) at hmul
  rw [Matrix.mulVec_sub] at hmul
  have h13' : ((signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηOver t m k * φOver t k) =
      (fun j ↦ γ t m j * d t j) -
        ((signedNonSlackNeg G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηUnder t m k * F t k) :=
    eq_sub_of_add_eq h13.symm
  rw [hmul, h13']
  have hrhs : ((signedNonSlackPos G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηUnder t m k * F t k) -
      ((fun j ↦ γ t m j * d t j) -
        ((signedNonSlackNeg G)ᵀ * areaDiag G) *ᵥ (fun k ↦ ηUnder t m k * F t k)) =
      ((signedNonSlackPos G)ᵀ * areaDiag G + (signedNonSlackNeg G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ ηUnder t m k * F t k) - (fun j ↦ γ t m j * d t j) := by
    rw [Matrix.add_mulVec]; ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hrhs, hQadd, hF, hηUnder t ht m, hγ t ht m]

/-- Expansion of $((Q_d^T X) v)_j$ into incoming minus outgoing cross-section-weighted edge
values at non-slack node $j$. -/
theorem signedNonSlackIncidence_transpose_area_mulVec (G : GasNetwork)
    (v : Fin G.edgeCount → ℝ) (j : Fin G.nonSlackCount) :
    (((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ v) j =
      (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea * v k) -
        (∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea * v k) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  have hdiag : ∀ k, (areaDiag G *ᵥ v) k = (G.pipe k).crossSectionArea * v k := fun k ↦ by
    change (Matrix.diagonal _ *ᵥ v) k = _; rw [Matrix.mulVec_diagonal]
  simp_rw [Matrix.transpose_apply, hdiag]
  have hterm : ∀ k : Fin G.edgeCount,
      signedNonSlackIncidence G k j * ((G.pipe k).crossSectionArea * v k) =
      (if G.tgt k = G.nonSlackNode j then (G.pipe k).crossSectionArea * v k else 0) -
        (if G.src k = G.nonSlackNode j then (G.pipe k).crossSectionArea * v k else 0) := fun k ↦ by
    change (if G.tgt k = G.nonSlackNode j then (1 : ℝ)
      else if G.src k = G.nonSlackNode j then -1 else 0) * _ = _
    split_ifs with ht hs <;> [exact (G.noSelfLoop k (hs.trans ht.symm)).elim; ring; ring; ring]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, GasNetwork.inEdges_def, GasNetwork.outEdges_def, Finset.sum_filter,
    Finset.sum_filter]

/-- Node-by-node expansion of `IsPartialDensityODE`. -/
theorem isPartialDensityODE_apply {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {s : ℝ → Fin 2 → Fin G.slackCount → ℝ} {β : ℝ → Fin 2 → Fin G.injCount → ℝ}
    {d : ℝ → Fin G.nonSlackCount → ℝ} {ρNode : ℝ → Fin 2 → Fin G.nonSlackCount → ℝ}
    (hode : IsPartialDensityODE G T ctrl s β d ρNode)
    {t : ℝ} (ht : t ∈ Icc 0 T) (m : Fin 2) (j : Fin G.nonSlackCount) :
    let F := partialDensityFlux G (ctrl t) (s t) (ρNode t)
    let ηUnder := fun k ↦ (absMat (signedSlackNeg G) *ᵥ vecMassFraction (s t) m +
      absMat (signedNonSlackNeg G) *ᵥ vecMassFraction (ρNode t) m) k
    ∃ ρDeriv_j : ℝ, HasDerivAt (fun τ ↦ ρNode τ m j) ρDeriv_j t ∧
      (∑ k ∈ G.inEdges (G.nonSlackNode j),
          (G.pipe k).crossSectionArea * (G.pipe k).length * (ctrl t).muOver k) * ρDeriv_j =
        (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea * (ηUnder k * F k)) -
          (∑ k ∈ G.outEdges (G.nonSlackNode j),
            (G.pipe k).crossSectionArea * (vecMassFraction (ρNode t) m j * F k)) -
          (injProjMat G *ᵥ β t m + withdrawProjMat G *ᵥ vecMassFraction (ρNode t) m) j *
            d t j := by
  obtain ⟨_, _, _, _, hsys⟩ := hode; obtain ⟨ρDeriv, hderiv, heq⟩ := hsys t ht m
  refine ⟨ρDeriv j, hderiv j, ?_⟩
  have hj := congrFun heq j
  rw [massMatrix_mulVec_apply, massMatrix_diag_eq, Pi.sub_apply,
    signedNonSlackIncidence_transpose_area_mulVec] at hj
  rw [hj]
  have hsum_out :
      (∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
          ((absMat (signedSlackNeg G) *ᵥ vecMassFraction (s t) m +
            absMat (signedNonSlackNeg G) *ᵥ vecMassFraction (ρNode t) m) k *
            partialDensityFlux G (ctrl t) (s t) (ρNode t) k)) =
      ∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
          (vecMassFraction (ρNode t) m j * partialDensityFlux G (ctrl t) (s t) (ρNode t) k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [inletVec_apply_nonSlack G _ _ (GasNetwork.mem_outEdges.mp hk)]
  rw [hsum_out]

end PartialDensityODE

end Papers.arxiv_2303_17692
