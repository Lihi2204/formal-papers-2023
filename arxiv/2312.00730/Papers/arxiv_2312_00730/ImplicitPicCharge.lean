module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.ImplicitPicEnergy

/-!
# Local Charge Conservation for Implicit PIC and Explicit Gyro-Averaging

Substep shape-function detailed balance, cell-centered particle and gyro-averaged charge
densities, gyrosample-advected current deposition, and exact discrete continuity theorems under
standard Lean axioms from Sections 2.2 and 3.2 of Ricketson and Chacón
(`arXiv:2312.00730v1`), together with a positive finite-gyroradius 4-cell periodic staggered-grid
non-vacuity witness.

## Main declarations

- `Papers.arxiv_2312_00730.IsSubstepChargeBalanced`,
  `Papers.arxiv_2312_00730.isSubstepChargeBalanced_def`: single-substep shape-function detailed
  balance condition.
- `Papers.arxiv_2312_00730.picChargeDensity`,
  `Papers.arxiv_2312_00730.picFlrChargeDensity`,
  `Papers.arxiv_2312_00730.picFlrChargeDensity_ng_one`,
  `Papers.arxiv_2312_00730.picFlrGyrosampleCurrentDensity`: staggered-grid charge densities and
  gyrosample-advected current deposition (repaired with particle charge $q_p$).
- `pic_local_charge_conservation`: exact discrete continuity for midpoint implicit PIC.
- `Papers.arxiv_2312_00730.picFlr_local_charge_conservation`: exact discrete continuity for
  gyro-averaged FLR charge density and `picFlrGyrosampleCurrentDensity` when $n_g$ and the
  gyrosample directions $\mathbf{n}_{p,k}$ are shared across the step.
- `Papers.arxiv_2312_00730.picFlrCurrentDensity_local_charge_conservation`: specialization to
  `picFlrCurrentDensity` when every gyrosample point advances with
  particle velocity $\mathbf{v}_p^{n+1/2}$.
- `Papers.arxiv_2312_00730.exists_picFlr_local_charge_conservation_witness`: concrete
  2-particle, 4-cell periodic finite-difference, 4-gyrosample positive witness with evolving
  positive gyroradii and nontrivial charge evolution.

## Source correspondence

- `paperdraftFLR.tex` (`arXiv:2312.00730v1`):
  - Section 2.2: `\label{eq:discrete_continuity}`, Eq. (13).
  - Section 3.2: `\label{eq:gk-current}` and Eq. (30) for gyro-averaged
    charge and current deposition.

## Formalization Notes

1. Printed Eq. (13) and Eq. (30) omit the particle charge $q_p$ in the particle and gyro-averaged
   charge densities $\rho_{i+1/2}^n$, just as printed Eq. (8) and Eq. (29) omit $q_p$ from the
   current density. Restoring $q_p$ matches the discrete continuity identity
   `\label{eq:discrete_continuity}`.
2. In Section 3.2, applying `\label{eq:charge_detailed_balance}` to the
   gyrosample endpoints $\mathbf{x}_{c,p}^n + \rho_p^n \mathbf{n}_{p,k}$ and
   $\mathbf{x}_{c,p}^{n+1} + \rho_p^{n+1} \mathbf{n}_{p,k}$ (with shared $n_g$ and
   $\mathbf{n}_{p,k}$) yields exact discrete continuity for `picFlrGyrosampleCurrentDensity`
   (depositing each sample $k$ with velocity $(\mathbf{y}_{p,k}^{n+1} -
   \mathbf{y}_{p,k}^n)/\Delta t$), whereas `picFlrCurrentDensity`
   deposits $\mathbf{v}_p^{n+1/2}$ and satisfies exact continuity when every gyrosample point
   advances with velocity $\mathbf{v}_p^{n+1/2}$ (such as when $\rho_p^n = \rho_p^{n+1} = 0$).
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Substep Detailed Balance and Staggered-Grid Densities -/

/-- Single-substep shape-function detailed balance condition between endpoints `y₀` and `y₁`:
$\tilde{S}(\mathbf{x}_{i+1/2} - \mathbf{y}_1) - \tilde{S}(\mathbf{x}_{i+1/2} - \mathbf{y}_0) +
\left(\nabla_h \cdot \left[ k \mapsto S(\mathbf{x}_k - \mathbf{y}_{1/2}) (\mathbf{y}_1 -
\mathbf{y}_0) \right]\right)_i = 0$. -/
def IsSubstepChargeBalanced {ι : Type*} [Fintype ι] (ops : DiscreteDiffOps ι)
    (S STilde : E3 → ℝ) (xGrid xHalfGrid : ι → E3) (y₀ y₁ : E3) : Prop :=
  ∀ i : ι,
    STilde (xHalfGrid i - y₁) - STilde (xHalfGrid i - y₀) +
      ops.div (fun k ↦ S (xGrid k - halfStepVec y₀ y₁) • (y₁ - y₀)) i = 0

/-- Definitional unfolding of `IsSubstepChargeBalanced`. -/
lemma isSubstepChargeBalanced_def {ι : Type*} [Fintype ι] (ops : DiscreteDiffOps ι)
    (S STilde : E3 → ℝ) (xGrid xHalfGrid : ι → E3) (y₀ y₁ : E3) :
    IsSubstepChargeBalanced ops S STilde xGrid xHalfGrid y₀ y₁ ↔ ∀ i : ι,
      STilde (xHalfGrid i - y₁) - STilde (xHalfGrid i - y₀) +
        ops.div (fun k ↦ S (xGrid k - halfStepVec y₀ y₁) • (y₁ - y₀)) i = 0 :=
  Iff.rfl

/-- Cell-centered particle charge density (Sec 2.2 Eq. (13), repaired with particle charge `q p`)
$\rho_{i+1/2}^n = \frac{1}{|\mathbf{h}|} \sum_p q_p \tilde{S}(\mathbf{x}_{i+1/2} -
\mathbf{x}_p^n)$ at staggered site `i`. -/
noncomputable def picChargeDensity {P ι : Type*} [Fintype P]
    (STilde : E3 → ℝ) (cellVol : ℝ) (q : P → ℝ) (x : P → E3)
    (xHalfGrid : ι → E3) (i : ι) : ℝ :=
  (1 / cellVol) * ∑ p, q p * STilde (xHalfGrid i - x p)

/-- Definitional unfolding of `picChargeDensity`. -/
lemma picChargeDensity_def {P ι : Type*} [Fintype P] (STilde : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (x : P → E3) (xHalfGrid : ι → E3) (i : ι) :
    picChargeDensity STilde cellVol q x xHalfGrid i =
      (1 / cellVol) * ∑ p, q p * STilde (xHalfGrid i - x p) := by
  rfl

/-- Gyro-averaged cell-centered charge density (Sec 3.2 Eq. (30), repaired with `q p`)
$\rho_{i+1/2}^n = \frac{1}{|\mathbf{h}|} \sum_p \frac{q_p}{n_g} \sum_{k=0}^{n_g - 1}
\tilde{S}(\mathbf{x}_{c,p}^n + \rho_p^n \mathbf{n}_{p,k+1} - \mathbf{x}_{i+1/2})$ at staggered
site `i`. -/
noncomputable def picFlrChargeDensity {P ι : Type*} [Fintype P] (STilde : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (xc : P → E3) (ρ : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xHalfGrid : ι → E3) (i : ι) : ℝ :=
  (1 / cellVol) * ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng,
    STilde (xc p + ρ p • gyroSampleDir (b p) (n₁ p) ng k - xHalfGrid i)

/-- Definitional unfolding of `picFlrChargeDensity`. -/
lemma picFlrChargeDensity_def {P ι : Type*} [Fintype P] (STilde : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (xc : P → E3) (ρ : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xHalfGrid : ι → E3) (i : ι) :
    picFlrChargeDensity STilde cellVol q xc ρ b n₁ ng xHalfGrid i =
      (1 / cellVol) * ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng,
        STilde (xc p + ρ p • gyroSampleDir (b p) (n₁ p) ng k - xHalfGrid i) := by
  rfl

/-- Specialization of `picFlrChargeDensity` to `ng = 1` and zero gyroradius `ρ = 0` recovers
`picChargeDensity` for any symmetric shape function `STilde`. -/
lemma picFlrChargeDensity_ng_one {P ι : Type*} [Fintype P]
    {STilde : E3 → ℝ} (hSTilde : ∀ x y, STilde (x - y) = STilde (y - x))
    (cellVol : ℝ) (q : P → ℝ) (x b n₁ : P → E3) (xHalfGrid : ι → E3) (i : ι) :
    picFlrChargeDensity STilde cellVol q x (fun _ ↦ 0) b n₁ 1 xHalfGrid i =
      picChargeDensity STilde cellVol q x xHalfGrid i := by
  rw [picFlrChargeDensity_def, picChargeDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton, zero_smul, add_zero]
  rw [hSTilde (x p) (xHalfGrid i)]

/-- Gyrosample-advected current density at grid site `i`, depositing each gyrosample `k`'s charge
fraction `q p / ng` with its own half-step gyrosample velocity `vSampleHalf p k`:
$\mathbf{j}_{\mathrm{sample}, i}^{n+1/2} = \frac{1}{|\mathbf{h}|} \sum_p \frac{q_p}{n_g}
\sum_{k=0}^{n_g - 1} S(\mathbf{x}_{c,p}^{n+1/2} + \rho_p^{n+1/2} \mathbf{n}_{p,k+1} -
\mathbf{x}_i) \mathbf{v}_{p,k}^{n+1/2}$. -/
noncomputable def picFlrGyrosampleCurrentDensity {P ι : Type*} [Fintype P]
    (S : E3 → ℝ) (cellVol : ℝ) (q : P → ℝ) (vSampleHalf : P → ℕ → E3)
    (xcHalf : P → E3) (ρHalf : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xGrid : ι → E3) (i : ι) : E3 :=
  (1 / cellVol) • ∑ p, (q p / (ng : ℝ)) • ∑ k ∈ Finset.range ng,
    S (xcHalf p + ρHalf p • gyroSampleDir (b p) (n₁ p) ng k - xGrid i) • vSampleHalf p k

/-- Definitional unfolding of `picFlrGyrosampleCurrentDensity`. -/
lemma picFlrGyrosampleCurrentDensity_def {P ι : Type*} [Fintype P]
    (S : E3 → ℝ) (cellVol : ℝ) (q : P → ℝ) (vSampleHalf : P → ℕ → E3)
    (xcHalf : P → E3) (ρHalf : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xGrid : ι → E3) (i : ι) :
    picFlrGyrosampleCurrentDensity S cellVol q vSampleHalf xcHalf ρHalf b n₁ ng xGrid i =
      (1 / cellVol) • ∑ p, (q p / (ng : ℝ)) • ∑ k ∈ Finset.range ng,
        S (xcHalf p + ρHalf p • gyroSampleDir (b p) (n₁ p) ng k - xGrid i) •
          vSampleHalf p k := by
  rfl

/-! ### Discrete Local Charge Conservation Theorems -/

/-- Discrete local charge conservation $\rho_{i+1/2}^{n+1} = \rho_{i+1/2}^n - \Delta t \,
(\nabla_h \cdot \mathbf{j}^{n+1/2})_i$ for standard midpoint
PIC when each particle's step satisfies `IsSubstepChargeBalanced`. -/
theorem pic_local_charge_conservation {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) (S STilde : E3 → ℝ) (cellVol dt : ℝ) (q : P → ℝ)
    (x₀ x₁ vHalf : P → E3) (hx : ∀ p, x₁ p = x₀ p + dt • vHalf p)
    (xGrid xHalfGrid : ι → E3)
    (hbal : ∀ p, IsSubstepChargeBalanced ops S STilde xGrid xHalfGrid (x₀ p) (x₁ p)) (i : ι) :
    picChargeDensity STilde cellVol q x₁ xHalfGrid i =
      picChargeDensity STilde cellVol q x₀ xHalfGrid i -
        dt * ops.div (picCbfvCurrentDensity S cellVol q vHalf
          (fun p ↦ halfStepVec (x₀ p) (x₁ p)) xGrid) i := by
  have hcur_eq : picCbfvCurrentDensity S cellVol q vHalf
      (fun p ↦ halfStepVec (x₀ p) (x₁ p)) xGrid =
      fun m ↦ (1 / cellVol) • ∑ p,
        q p • (S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • vHalf p) := by
    funext m
    rw [picCbfvCurrentDensity_def]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ (smul_smul _ _ _).symm
  have hdiv_cur : ops.div (picCbfvCurrentDensity S cellVol q vHalf
      (fun p ↦ halfStepVec (x₀ p) (x₁ p)) xGrid) i =
      (1 / cellVol) * ∑ p,
        q p * ops.div (fun m ↦ S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • vHalf p) i := by
    rw [hcur_eq, ops.div_smul, div_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ ops.div_smul _ _ _
  have hterm : ∀ p : P, STilde (xHalfGrid i - x₁ p) = STilde (xHalfGrid i - x₀ p) -
      dt * ops.div (fun m ↦ S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • vHalf p) i := fun p ↦ by
    have hb := (isSubstepChargeBalanced_def ops S STilde xGrid xHalfGrid (x₀ p) (x₁ p)).mp
      (hbal p) i
    have hdisp : (fun m ↦ S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • (x₁ p - x₀ p)) =
        fun m ↦ dt • (S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • vHalf p) :=
      funext fun m ↦ by rw [hx p, add_sub_cancel_left, smul_comm]
    rw [hdisp, ops.div_smul] at hb
    linarith
  have hsum : ∑ p, q p * STilde (xHalfGrid i - x₁ p) =
      (∑ p, q p * STilde (xHalfGrid i - x₀ p)) -
        dt * ∑ p,
          q p * ops.div (fun m ↦ S (xGrid m - halfStepVec (x₀ p) (x₁ p)) • vHalf p) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hterm p]; ring
  rw [picChargeDensity_def, picChargeDensity_def, hdiv_cur, hsum]
  ring

private lemma halfStepVec_gyroSample_eq (xc₀ xc₁ b n₁ : E3) (ρ₀ ρ₁ : ℝ) (ng k : ℕ) :
    halfStepVec (xc₀ + ρ₀ • gyroSampleDir b n₁ ng k) (xc₁ + ρ₁ • gyroSampleDir b n₁ ng k) =
      halfStepVec xc₀ xc₁ + ((ρ₀ + ρ₁) / 2) • gyroSampleDir b n₁ ng k := by
  simp only [halfStepVec_def]; module

/-- Discrete local charge conservation $\rho_{i+1/2}^{n+1} = \rho_{i+1/2}^n - \Delta t \,
(\nabla_h \cdot \mathbf{j}_{\mathrm{sample}}^{n+1/2})_i$ for FLR gyro-averaged charge and
gyrosample-advected current deposition when $n_g$ and the gyrosample directions $\mathbf{n}_{p,k}$
are shared between steps $n$ and $n+1$ and each sample trajectory satisfies
`IsSubstepChargeBalanced`. -/
theorem picFlr_local_charge_conservation {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) {S STilde : E3 → ℝ}
    (hS : ∀ x y, S (x - y) = S (y - x)) (hSTilde : ∀ x y, STilde (x - y) = STilde (y - x))
    (cellVol dt : ℝ) (q : P → ℝ) (ng : ℕ) (b n₁ : P → E3)
    (xc₀ xc₁ : P → E3) (ρ₀ ρ₁ : P → ℝ) (vSampleHalf : P → ℕ → E3)
    (hvSample : ∀ p, ∀ k ∈ Finset.range ng,
      xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) ng k =
        (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) ng k) + dt • vSampleHalf p k)
    (xGrid xHalfGrid : ι → E3)
    (hbal : ∀ p, ∀ k ∈ Finset.range ng,
      IsSubstepChargeBalanced ops S STilde xGrid xHalfGrid
        (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) ng k)
        (xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) ng k))
    (i : ι) :
    picFlrChargeDensity STilde cellVol q xc₁ ρ₁ b n₁ ng xHalfGrid i =
      picFlrChargeDensity STilde cellVol q xc₀ ρ₀ b n₁ ng xHalfGrid i -
        dt * ops.div (picFlrGyrosampleCurrentDensity S cellVol q vSampleHalf
          (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2)
          b n₁ ng xGrid) i := by
  let y₀ : P → ℕ → E3 := fun p k ↦ xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) ng k
  let y₁ : P → ℕ → E3 := fun p k ↦ xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) ng k
  let yHalf : P → ℕ → E3 := fun p k ↦
    halfStepVec (xc₀ p) (xc₁ p) + ((ρ₀ p + ρ₁ p) / 2) • gyroSampleDir (b p) (n₁ p) ng k
  have hcur_eq : picFlrGyrosampleCurrentDensity S cellVol q vSampleHalf
      (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2) b n₁ ng xGrid =
      fun m ↦ (1 / cellVol) • ∑ p, (q p / (ng : ℝ)) • ∑ k ∈ Finset.range ng,
        S (xGrid m - yHalf p k) • vSampleHalf p k := by
    funext m
    rw [picFlrGyrosampleCurrentDensity_def]
    exact congrArg ((1 / cellVol) • ·) (Finset.sum_congr rfl fun p _ ↦
      congrArg ((q p / (ng : ℝ)) • ·) (Finset.sum_congr rfl fun k _ ↦
        by rw [hS (yHalf p k) (xGrid m)]))
  have hdiv_cur : ops.div (picFlrGyrosampleCurrentDensity S cellVol q vSampleHalf
      (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2) b n₁ ng xGrid) i =
      (1 / cellVol) * ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng,
        ops.div (fun m ↦ S (xGrid m - yHalf p k) • vSampleHalf p k) i := by
    rw [hcur_eq, ops.div_smul, div_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by rw [ops.div_smul, div_finset_sum]
  have hterm : ∀ p : P, ∀ k ∈ Finset.range ng,
      STilde (y₁ p k - xHalfGrid i) = STilde (y₀ p k - xHalfGrid i) -
        dt * ops.div (fun m ↦ S (xGrid m - yHalf p k) • vSampleHalf p k) i := fun p k hk ↦ by
    have hb := (isSubstepChargeBalanced_def ops S STilde xGrid xHalfGrid (y₀ p k) (y₁ p k)).mp
      (hbal p k hk) i
    have hdisp : (fun m ↦ S (xGrid m - halfStepVec (y₀ p k) (y₁ p k)) • (y₁ p k - y₀ p k)) =
        fun m ↦ dt • (S (xGrid m - yHalf p k) • vSampleHalf p k) := funext fun m ↦ by
      rw [halfStepVec_gyroSample_eq]; dsimp only [y₀, y₁]
      rw [hvSample p k hk, add_sub_cancel_left, smul_comm]
    dsimp only [y₀, y₁] at hb hdisp ⊢
    rw [hSTilde (xHalfGrid i) _, hSTilde (xHalfGrid i) _, hdisp, ops.div_smul] at hb
    linarith
  have hsum : ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng, STilde (y₁ p k - xHalfGrid i) =
      (∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng, STilde (y₀ p k - xHalfGrid i)) -
        dt * ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng,
          ops.div (fun m ↦ S (xGrid m - yHalf p k) • vSampleHalf p k) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hterm p k hk]; ring
  rw [picFlrChargeDensity_def, picFlrChargeDensity_def, hdiv_cur]
  change (1 / cellVol) * ∑ p, (q p / (ng : ℝ)) * ∑ k ∈ Finset.range ng,
      STilde (y₁ p k - xHalfGrid i) = _
  rw [hsum]
  ring

/-- Specialization of `picFlr_local_charge_conservation` to `picFlrCurrentDensity` when every
gyrosample point advances with the particle velocity
`vHalf p` (such as in the zero-gyroradius drift limit $\rho^0 = \rho^1 = 0$). -/
theorem picFlrCurrentDensity_local_charge_conservation {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) {S STilde : E3 → ℝ}
    (hS : ∀ x y, S (x - y) = S (y - x)) (hSTilde : ∀ x y, STilde (x - y) = STilde (y - x))
    (cellVol dt : ℝ) (q : P → ℝ) (ng : ℕ) (b n₁ : P → E3)
    (xc₀ xc₁ : P → E3) (ρ₀ ρ₁ : P → ℝ) (vHalf : P → E3)
    (hvSample : ∀ p, ∀ k ∈ Finset.range ng,
      xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) ng k =
        (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) ng k) + dt • vHalf p)
    (xGrid xHalfGrid : ι → E3)
    (hbal : ∀ p, ∀ k ∈ Finset.range ng,
      IsSubstepChargeBalanced ops S STilde xGrid xHalfGrid
        (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) ng k)
        (xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) ng k))
    (i : ι) :
    picFlrChargeDensity STilde cellVol q xc₁ ρ₁ b n₁ ng xHalfGrid i =
      picFlrChargeDensity STilde cellVol q xc₀ ρ₀ b n₁ ng xHalfGrid i -
        dt * ops.div (picFlrCurrentDensity S cellVol q vHalf
          (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2)
          b n₁ ng xGrid) i := by
  have hcur : picFlrGyrosampleCurrentDensity S cellVol q (fun p _ ↦ vHalf p)
      (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2) b n₁ ng xGrid =
      picFlrCurrentDensity S cellVol q vHalf
        (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2) b n₁ ng xGrid := by
    funext m
    rw [picFlrGyrosampleCurrentDensity_def, picFlrCurrentDensity_def]
  rw [← hcur]
  exact picFlr_local_charge_conservation ops hS hSTilde cellVol dt q ng b n₁ xc₀ xc₁ ρ₀ ρ₁
    (fun p _ ↦ vHalf p) hvSample xGrid xHalfGrid hbal i

/-! ### Positive Finite-Gyroradius Non-Vacuity Witness -/

private lemma isSubstepChargeBalanced_unitCell {y₀ y₁ : E3}
    (hy₀_lo : 0 < ⟪y₀, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫)
    (hy₀_hi : ⟪y₀, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ < 1)
    (hy₁_lo : 0 < ⟪y₁, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫)
    (hy₁_hi : ⟪y₁, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ < 1) :
    IsSubstepChargeBalanced (periodicFinDiffOps 4 1)
      (fun x ↦ if |⟪x, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫| ≤ 1 / 2 then 1 else 0)
      (fun x ↦ max 0 (1 - |⟪x, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫|))
      (fun i : Fin 4 ↦ ((i : ℝ) + 1 / 2) • EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (fun i : Fin 4 ↦ (i : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0)
      y₀ y₁ := by
  let e₀ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let S : E3 → ℝ := fun x ↦ if |⟪x, e₀⟫| ≤ 1 / 2 then 1 else 0
  let STilde : E3 → ℝ := fun x ↦ max 0 (1 - |⟪x, e₀⟫|)
  let xGrid : Fin 4 → E3 := fun i ↦ ((i : ℝ) + 1 / 2) • e₀
  let xHalfGrid : Fin 4 → E3 := fun i ↦ (i : ℝ) • e₀
  let yHalf : E3 := halfStepVec y₀ y₁
  have hyHalf : ⟪yHalf, e₀⟫ = (⟪y₀, e₀⟫ + ⟪y₁, e₀⟫) / 2 := by
    simp only [yHalf, halfStepVec_def, real_inner_smul_left, inner_add_left]; ring
  have hS_eval : ∀ k : Fin 4, S (xGrid k - yHalf) = if k = 0 then 1 else 0 := by
    intro k
    have hdot : ⟪xGrid k - yHalf, e₀⟫ = ((k : ℝ) + 1 / 2) - (⟪y₀, e₀⟫ + ⟪y₁, e₀⟫) / 2 := by
      rw [inner_sub_left, hyHalf]; simp [xGrid, real_inner_smul_left, e₀]
    by_cases hk : k = 0
    · subst hk
      have habs : |⟪xGrid 0 - yHalf, e₀⟫| ≤ 1 / 2 := by
        rw [hdot, abs_le]; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add]
        constructor <;> linarith
      dsimp only [S]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd habs h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
      have hgt : 1 / 2 < |⟪xGrid k - yHalf, e₀⟫| := by
        rw [hdot]; exact lt_abs.mpr (Or.inl (by linarith))
      dsimp only [S]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt),
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hST_eval : ∀ (i : Fin 4) (y : E3), 0 < ⟪y, e₀⟫ → ⟪y, e₀⟫ < 1 →
      STilde (xHalfGrid i - y) =
        if i = 0 then 1 - ⟪y, e₀⟫ else if i = 1 then ⟪y, e₀⟫ else 0 := by
    intro i y hlo hhi
    have hdot : ⟪xHalfGrid i - y, e₀⟫ = (i : ℝ) - ⟪y, e₀⟫ := by
      rw [inner_sub_left]; simp [xHalfGrid, real_inner_smul_left, e₀]
    by_cases hi0 : i = 0
    · subst hi0; dsimp only [STilde]
      rw [hdot]; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub, abs_neg,
        abs_of_pos hlo, ↓reduceIte]
      exact max_eq_right (by linarith)
    · by_cases hi1 : i = 1
      · subst hi1; dsimp only [STilde]
        rw [hdot, Fin.val_one, Nat.cast_one, abs_of_pos (sub_pos.mpr hhi),
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          max_eq_right (by linarith)]
        ring
      · have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
        have hi1' : i.val ≠ 1 := Fin.val_ne_of_ne hi1
        have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i.val)
        dsimp only [STilde]
        rw [hdot, abs_of_pos (by linarith), ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
        exact max_eq_left (by linarith)
  intro i
  change STilde (xHalfGrid i - y₁) - STilde (xHalfGrid i - y₀) +
    (periodicFinDiffOps 4 1).div (fun k ↦ S (xGrid k - yHalf) • (y₁ - y₀)) i = 0
  rw [periodicFinDiffOps_div, hST_eval i y₁ hy₁_lo hy₁_hi, hST_eval i y₀ hy₀_lo hy₀_hi,
    hS_eval i, hS_eval (i - 1)]
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp [inner_sub_left, e₀]

/-- Positive finite-gyroradius non-vacuity witness for `picFlr_local_charge_conservation` on
`periodicFinDiffOps 4 1` with `ng = 4`, 2 charged particles, positive evolving gyroradii
(`0 < ρ₀`, `0 < ρ₁`, `ρ₀ ≠ ρ₁`), and nontrivial FLR charge-density evolution. -/
theorem exists_picFlr_local_charge_conservation_witness :
    ∃ (S STilde : E3 → ℝ) (cellVol dt : ℝ) (b n₁ : Fin 2 → E3)
      (xc₀ xc₁ : Fin 2 → E3) (ρ₀ ρ₁ : Fin 2 → ℝ) (vSampleHalf : Fin 2 → ℕ → E3)
      (xGrid xHalfGrid : Fin 4 → E3),
      (∀ x y, S (x - y) = S (y - x)) ∧
      (∀ x y, STilde (x - y) = STilde (y - x)) ∧
      0 < cellVol ∧ 0 < dt ∧
      (∀ p, ‖b p‖ = 1) ∧ (∀ p, ‖n₁ p‖ = 1) ∧ (∀ p, ⟪n₁ p, b p⟫ = 0) ∧
      (∀ p, 0 < ρ₀ p) ∧ (∀ p, 0 < ρ₁ p) ∧ ρ₀ ≠ ρ₁ ∧
      (∀ p, ∀ k ∈ Finset.range 4,
        xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) 4 k =
          (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) 4 k) + dt • vSampleHalf p k) ∧
      (∀ p, ∀ k ∈ Finset.range 4,
        IsSubstepChargeBalanced (periodicFinDiffOps 4 1) S STilde xGrid xHalfGrid
          (xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) 4 k)
          (xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) 4 k)) ∧
      picFlrChargeDensity STilde cellVol ![1, -2] xc₁ ρ₁ b n₁ 4 xHalfGrid ≠
        picFlrChargeDensity STilde cellVol ![1, -2] xc₀ ρ₀ b n₁ 4 xHalfGrid ∧
      ∀ i : Fin 4,
        picFlrChargeDensity STilde cellVol ![1, -2] xc₁ ρ₁ b n₁ 4 xHalfGrid i =
          picFlrChargeDensity STilde cellVol ![1, -2] xc₀ ρ₀ b n₁ 4 xHalfGrid i -
            dt * (periodicFinDiffOps 4 1).div (picFlrGyrosampleCurrentDensity S cellVol ![1, -2]
              vSampleHalf (fun p ↦ halfStepVec (xc₀ p) (xc₁ p)) (fun p ↦ (ρ₀ p + ρ₁ p) / 2)
              b n₁ 4 xGrid) i := by
  let e₀ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₂ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let S : E3 → ℝ := fun x ↦ if |⟪x, e₀⟫| ≤ 1 / 2 then 1 else 0
  let STilde : E3 → ℝ := fun x ↦ max 0 (1 - |⟪x, e₀⟫|)
  let xGrid : Fin 4 → E3 := fun i ↦ ((i : ℝ) + 1 / 2) • e₀
  let xHalfGrid : Fin 4 → E3 := fun i ↦ (i : ℝ) • e₀
  let q : Fin 2 → ℝ := ![1, -2]
  let b : Fin 2 → E3 := fun _ ↦ e₂
  let n₁ : Fin 2 → E3 := fun _ ↦ e₀
  let xc₀ : Fin 2 → E3 := ![(1 / 4 : ℝ) • e₀, (3 / 4 : ℝ) • e₀]
  let xc₁ : Fin 2 → E3 := ![(3 / 4 : ℝ) • e₀, (1 / 4 : ℝ) • e₀]
  let ρ₀ : Fin 2 → ℝ := ![1 / 8, 1 / 8]
  let ρ₁ : Fin 2 → ℝ := ![1 / 6, 1 / 6]
  let y₀ : Fin 2 → ℕ → E3 := fun p k ↦ xc₀ p + ρ₀ p • gyroSampleDir (b p) (n₁ p) 4 k
  let y₁ : Fin 2 → ℕ → E3 := fun p k ↦ xc₁ p + ρ₁ p • gyroSampleDir (b p) (n₁ p) 4 k
  let vSampleHalf : Fin 2 → ℕ → E3 := fun p k ↦ y₁ p k - y₀ p k
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₂_inner : ⟪e₀, e₂⟫ = 0 := by simp [e₀, e₂, PiLp.inner_apply]
  have hS : ∀ x y : E3, S (x - y) = S (y - x) := fun x y ↦ by
    have hneg : ⟪x - y, e₀⟫ = -⟪y - x, e₀⟫ := by rw [← neg_sub y x, inner_neg_left]
    simp only [S, hneg, abs_neg]
  have hSTilde : ∀ x y : E3, STilde (x - y) = STilde (y - x) := fun x y ↦ by
    have hneg : ⟪x - y, e₀⟫ = -⟪y - x, e₀⟫ := by rw [← neg_sub y x, inner_neg_left]
    simp only [STilde, hneg, abs_neg]
  have hnk_bound : ∀ (p : Fin 2) (k : ℕ), |⟪gyroSampleDir (b p) (n₁ p) 4 k, e₀⟫| ≤ 1 := by
    intro p k
    calc
      |⟪gyroSampleDir (b p) (n₁ p) 4 k, e₀⟫|
          ≤ ‖gyroSampleDir (b p) (n₁ p) 4 k‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_gyroSampleDir he₂_norm he₀_norm, he₀_norm, mul_one]
  have hy₀_0 : ∀ k : ℕ, (1 / 8 : ℝ) ≤ ⟪y₀ 0 k, e₀⟫ ∧ ⟪y₀ 0 k, e₀⟫ ≤ 3 / 8 := fun k ↦ by
    have ⟨hlo, hhi⟩ := abs_le.mp (hnk_bound 0 k)
    have hdot : ⟪y₀ 0 k, e₀⟫ = 1 / 4 + (1 / 8 : ℝ) * ⟪gyroSampleDir (b 0) (n₁ 0) 4 k, e₀⟫ := by
      simp [y₀, xc₀, ρ₀, inner_add_left, real_inner_smul_left, he₀_norm]
    rw [hdot]; constructor <;> linarith
  have hy₀_1 : ∀ k : ℕ, (5 / 8 : ℝ) ≤ ⟪y₀ 1 k, e₀⟫ ∧ ⟪y₀ 1 k, e₀⟫ ≤ 7 / 8 := fun k ↦ by
    have ⟨hlo, hhi⟩ := abs_le.mp (hnk_bound 1 k)
    have hdot : ⟪y₀ 1 k, e₀⟫ = 3 / 4 + (1 / 8 : ℝ) * ⟪gyroSampleDir (b 1) (n₁ 1) 4 k, e₀⟫ := by
      simp [y₀, xc₀, ρ₀, inner_add_left, real_inner_smul_left, he₀_norm]
    rw [hdot]; constructor <;> linarith
  have hy₁_0 : ∀ k : ℕ, (7 / 12 : ℝ) ≤ ⟪y₁ 0 k, e₀⟫ ∧ ⟪y₁ 0 k, e₀⟫ ≤ 11 / 12 := fun k ↦ by
    have ⟨hlo, hhi⟩ := abs_le.mp (hnk_bound 0 k)
    have hdot : ⟪y₁ 0 k, e₀⟫ = 3 / 4 + (1 / 6 : ℝ) * ⟪gyroSampleDir (b 0) (n₁ 0) 4 k, e₀⟫ := by
      simp [y₁, xc₁, ρ₁, inner_add_left, real_inner_smul_left, he₀_norm]
    rw [hdot]; constructor <;> linarith
  have hy₁_1 : ∀ k : ℕ, (1 / 12 : ℝ) ≤ ⟪y₁ 1 k, e₀⟫ ∧ ⟪y₁ 1 k, e₀⟫ ≤ 5 / 12 := fun k ↦ by
    have ⟨hlo, hhi⟩ := abs_le.mp (hnk_bound 1 k)
    have hdot : ⟪y₁ 1 k, e₀⟫ = 1 / 4 + (1 / 6 : ℝ) * ⟪gyroSampleDir (b 1) (n₁ 1) 4 k, e₀⟫ := by
      simp [y₁, xc₁, ρ₁, inner_add_left, real_inner_smul_left, he₀_norm]
    rw [hdot]; constructor <;> linarith
  have hy₀_unit : ∀ (p : Fin 2) (k : ℕ), 0 < ⟪y₀ p k, e₀⟫ ∧ ⟪y₀ p k, e₀⟫ < 1 := fun p k ↦ by
    fin_cases p
    · change 0 < ⟪y₀ 0 k, e₀⟫ ∧ ⟪y₀ 0 k, e₀⟫ < 1
      have ⟨hlo, hhi⟩ := hy₀_0 k; constructor <;> linarith
    · change 0 < ⟪y₀ 1 k, e₀⟫ ∧ ⟪y₀ 1 k, e₀⟫ < 1
      have ⟨hlo, hhi⟩ := hy₀_1 k; constructor <;> linarith
  have hy₁_unit : ∀ (p : Fin 2) (k : ℕ), 0 < ⟪y₁ p k, e₀⟫ ∧ ⟪y₁ p k, e₀⟫ < 1 := fun p k ↦ by
    fin_cases p
    · change 0 < ⟪y₁ 0 k, e₀⟫ ∧ ⟪y₁ 0 k, e₀⟫ < 1
      have ⟨hlo, hhi⟩ := hy₁_0 k; constructor <;> linarith
    · change 0 < ⟪y₁ 1 k, e₀⟫ ∧ ⟪y₁ 1 k, e₀⟫ < 1
      have ⟨hlo, hhi⟩ := hy₁_1 k; constructor <;> linarith
  have hbal : ∀ (p : Fin 2), ∀ k ∈ Finset.range 4,
      IsSubstepChargeBalanced (periodicFinDiffOps 4 1) S STilde xGrid xHalfGrid
        (y₀ p k) (y₁ p k) := fun p k _ ↦
    isSubstepChargeBalanced_unitCell (hy₀_unit p k).1 (hy₀_unit p k).2
      (hy₁_unit p k).1 (hy₁_unit p k).2
  have hvSample : ∀ (p : Fin 2), ∀ k ∈ Finset.range 4,
      y₁ p k = y₀ p k + (1 : ℝ) • vSampleHalf p k := fun p k _ ↦ by
    simp [vSampleHalf]
  have hST_at_zero : ∀ y : E3, 0 < ⟪y, e₀⟫ → ⟪y, e₀⟫ < 1 →
      STilde (y - xHalfGrid 0) = 1 - ⟪y, e₀⟫ := fun y hlo _ ↦ by
    have hx0 : xHalfGrid 0 = 0 := by simp [xHalfGrid]
    simp only [STilde, hx0, sub_zero, abs_of_pos hlo]
    exact max_eq_right (by linarith)
  have havg_ge : ∀ (y : ℕ → E3) (c : ℝ),
      (∀ k, 0 < ⟪y k, e₀⟫ ∧ ⟪y k, e₀⟫ < 1) → (∀ k, ⟪y k, e₀⟫ ≤ 1 - c) →
      c ≤ (1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y k - xHalfGrid 0) := by
    intro y c hu hle
    have hterm : ∀ k ∈ Finset.range 4, c ≤ STilde (y k - xHalfGrid 0) := fun k _ ↦ by
      rw [hST_at_zero _ (hu k).1 (hu k).2]; linarith [hle k]
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  have havg_le : ∀ (y : ℕ → E3) (c : ℝ),
      (∀ k, 0 < ⟪y k, e₀⟫ ∧ ⟪y k, e₀⟫ < 1) → (∀ k, 1 - c ≤ ⟪y k, e₀⟫) →
      (1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y k - xHalfGrid 0) ≤ c := by
    intro y c hu hge
    have hterm : ∀ k ∈ Finset.range 4, STilde (y k - xHalfGrid 0) ≤ c := fun k _ ↦ by
      rw [hST_at_zero _ (hu k).1 (hu k).2]; linarith [hge k]
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  have hrho₀_ge : (-1 / 8 : ℝ) ≤
      picFlrChargeDensity STilde 1 q xc₀ ρ₀ b n₁ 4 xHalfGrid 0 := by
    have h0 := havg_ge (y₀ 0) (5 / 8) (hy₀_unit 0) fun k ↦ by linarith [(hy₀_0 k).2]
    have h1 := havg_le (y₀ 1) (3 / 8) (hy₀_unit 1) fun k ↦ by linarith [(hy₀_1 k).1]
    rw [picFlrChargeDensity_def, one_div, inv_one, one_mul, Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    change (-1 / 8 : ℝ) ≤
      (1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y₀ 0 k - xHalfGrid 0) +
        (-2 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y₀ 1 k - xHalfGrid 0)
    linarith
  have hrho₁_le :
      picFlrChargeDensity STilde 1 q xc₁ ρ₁ b n₁ 4 xHalfGrid 0 ≤ (-3 / 4 : ℝ) := by
    have h0 := havg_le (y₁ 0) (5 / 12) (hy₁_unit 0) fun k ↦ by linarith [(hy₁_0 k).1]
    have h1 := havg_ge (y₁ 1) (7 / 12) (hy₁_unit 1) fun k ↦ by linarith [(hy₁_1 k).2]
    rw [picFlrChargeDensity_def, one_div, inv_one, one_mul, Fin.sum_univ_two]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    change (1 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y₁ 0 k - xHalfGrid 0) +
        (-2 / (4 : ℝ)) * ∑ k ∈ Finset.range 4, STilde (y₁ 1 k - xHalfGrid 0) ≤ (-3 / 4 : ℝ)
    linarith
  have hrho_ne :
      picFlrChargeDensity STilde 1 q xc₁ ρ₁ b n₁ 4 xHalfGrid ≠
        picFlrChargeDensity STilde 1 q xc₀ ρ₀ b n₁ 4 xHalfGrid := fun h ↦ by
    have h0 := congrArg (fun f : Fin 4 → ℝ ↦ f 0) h; linarith
  have hrho_vec_ne : ρ₀ ≠ ρ₁ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h; norm_num [ρ₀, ρ₁] at h0
  exact ⟨S, STilde, 1, 1, b, n₁, xc₀, xc₁, ρ₀, ρ₁, vSampleHalf, xGrid, xHalfGrid,
    hS, hSTilde, zero_lt_one, zero_lt_one, fun _ ↦ he₂_norm, fun _ ↦ he₀_norm,
    fun _ ↦ he₀₂_inner, fun p ↦ by fin_cases p <;> norm_num [ρ₀],
    fun p ↦ by fin_cases p <;> norm_num [ρ₁], hrho_vec_ne, hvSample, hbal, hrho_ne,
    fun i ↦ picFlr_local_charge_conservation (periodicFinDiffOps 4 1) hS hSTilde 1 1 q 4 b n₁
      xc₀ xc₁ ρ₀ ρ₁ vSampleHalf hvSample xGrid xHalfGrid hbal i⟩

end Papers.arxiv_2312_00730
