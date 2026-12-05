module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v1),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.SingleVortexHamiltonian
public import Papers.arxiv_2303_05908.CoveringFockSpace
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Binary Vortex-Splitting Operator $\Omega_1$, Number Operator $\Omega_0$, and Normal Ordering

Formalization of $\Omega_0$, $:\Omega_0^r:$, the energy-conserving spherical-shell kinematics and
mollified Dirac-delta surface limit of $\Omega_1$, the bosonic $1 \to 2$ sector-lifting operator
$\Omega_1 : \boldsymbol{H}_m \to \boldsymbol{H}_{m+1}$, and $:\Omega_1 \Omega_0^{n-1}:$ from
Section 4 of S. V. Talalov, *The turbulence development at its initial stage: a scenario based on
the idea of vortices decay* (`arXiv:2303.05908v1`, https://arxiv.org/abs/2303.05908), verified
under standard Lean axioms.

## Main declarations

* `omegaZeroOp`, `normalOrderedOmegaZeroPow`, `iterCreateSector_iterAnnihilSector_symPow`.
* `omegaOneEnergyArg`, `singleVortexDispersion_add_sub_parent`, `splittingShellRadiusSq`,
  `omegaOneEnergyArg_cm`, `omegaOneModeShellPairing`, `tendsto_mollified_shell_integral`.
* `tensorPowTwoConcat`, `omegaOneSector`, `omegaOneSector_rankOne_eq`,
  `normalOrderedOmegaOneZeroSector`, `normalOrderedOmegaOneZeroOp`, `canonicalShellSplitting`.

## Source correspondence & errata

`Talalov_2023_revised2.tex` (`arXiv:2303.05908v1`), Section 4
(`\label{Omega_0}`, and $:\Omega_1 \Omega_0^{n-1}:$). Errata: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_05908

open Complex Filter MeasureTheory PaperLib PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

/-! ### 1. Operator $\Omega_0$ and Normal-Ordered Powers $:\Omega_0^r:$ -/

section OmegaZero

/-- Many-vortex number operator $\Omega_0$ on `VortexFockSpace`. -/
def omegaZeroOp : VortexFockSpace →ₗ.[ℂ] VortexFockSpace := numberOp (H := SingleVortexHilbert)
/-- Unfolding lemma for `omegaZeroOp`. -/
theorem omegaZeroOp_def : omegaZeroOp = numberOp (H := SingleVortexHilbert) := by rfl
/-- Sector-wise evaluation of `omegaZeroOp`. -/
@[simp] theorem omegaZeroOp_apply (Ψ : omegaZeroOp.domain) (m : ℕ) :
    omegaZeroOp Ψ m = (m : ℂ) • (Ψ : VortexFockSpace) m := by rfl
/-- Self-adjointness of $\Omega_0$. -/
theorem isSelfAdjoint_omegaZeroOp : IsSelfAdjoint omegaZeroOp :=
  isSelfAdjoint_numberOp (H := SingleVortexHilbert)
/-- Non-negativity of $\Omega_0$. -/
theorem isNonnegative_omegaZeroOp : omegaZeroOp.IsNonnegative :=
  isNonnegative_numberOp (H := SingleVortexHilbert)
/-- Every $m$-vortex sector vector lies in `omegaZeroOp.domain`. -/
theorem sectorIncl_mem_omegaZeroOp_domain (m : ℕ) (ψ : VortexSector m) :
    sectorIncl m ψ ∈ omegaZeroOp.domain := sectorIncl_mem_fockWeightDomain _ m ψ
/-- Eigenvalue action $\Omega_0 |\Psi_m\rangle = m |\Psi_m\rangle$ on the $m$-vortex sector. -/
@[simp] theorem omegaZeroOp_sectorIncl (m : ℕ) (ψ : VortexSector m) :
    omegaZeroOp ⟨sectorIncl m ψ, sectorIncl_mem_omegaZeroOp_domain m ψ⟩ =
      (m : ℂ) • sectorIncl m ψ := fockWeightOp_sectorIncl _ m ψ

/-- Normal-ordered $r$-th power $:\Omega_0^r:$ multiplying sector $m$ by $m^{\underline{r}}$. -/
def normalOrderedOmegaZeroPow (r : ℕ) : VortexFockSpace →ₗ.[ℂ] VortexFockSpace :=
  fockWeightOp (fun m : ℕ ↦ (m.descFactorial r : ℂ))
/-- Unfolding lemma for `normalOrderedOmegaZeroPow`. -/
theorem normalOrderedOmegaZeroPow_def (r : ℕ) :
    normalOrderedOmegaZeroPow r = fockWeightOp (fun m : ℕ ↦ (m.descFactorial r : ℂ)) := by rfl
/-- Sector-wise evaluation of `normalOrderedOmegaZeroPow r`. -/
@[simp] theorem normalOrderedOmegaZeroPow_apply (r : ℕ)
    (Ψ : (normalOrderedOmegaZeroPow r).domain) (m : ℕ) :
    normalOrderedOmegaZeroPow r Ψ m = (m.descFactorial r : ℂ) • (Ψ : VortexFockSpace) m := by rfl
/-- Self-adjointness of $:\Omega_0^r:$ for every $r \in \mathbb{N}$. -/
theorem isSelfAdjoint_normalOrderedOmegaZeroPow (r : ℕ) :
    IsSelfAdjoint (normalOrderedOmegaZeroPow r) := by
  rw [normalOrderedOmegaZeroPow_def, show (fun m : ℕ ↦ (m.descFactorial r : ℂ)) =
    fun m : ℕ ↦ ((m.descFactorial r : ℝ) : ℂ) from funext fun _ ↦ (ofReal_natCast _).symm]
  exact isSelfAdjoint_fockWeightOp_ofReal _
/-- Non-negativity of $:\Omega_0^r:$ for every $r \in \mathbb{N}$. -/
theorem isNonnegative_normalOrderedOmegaZeroPow (r : ℕ) :
    (normalOrderedOmegaZeroPow r).IsNonnegative := by
  rw [normalOrderedOmegaZeroPow_def, show (fun m : ℕ ↦ (m.descFactorial r : ℂ)) =
    fun m : ℕ ↦ ((m.descFactorial r : ℝ) : ℂ) from funext fun _ ↦ (ofReal_natCast _).symm]
  exact isNonnegative_fockWeightOp_ofReal fun _ ↦ Nat.cast_nonneg _
/-- Every $m$-vortex sector vector lies in `(normalOrderedOmegaZeroPow r).domain`. -/
theorem sectorIncl_mem_normalOrderedOmegaZeroPow_domain (r m : ℕ) (ψ : VortexSector m) :
    sectorIncl m ψ ∈ (normalOrderedOmegaZeroPow r).domain := sectorIncl_mem_fockWeightDomain _ m ψ
/-- Action of $:\Omega_0^r:$ on an $m$-vortex sector vector. -/
@[simp] theorem normalOrderedOmegaZeroPow_sectorIncl (r m : ℕ) (ψ : VortexSector m) :
    normalOrderedOmegaZeroPow r
      ⟨sectorIncl m ψ, sectorIncl_mem_normalOrderedOmegaZeroPow_domain r m ψ⟩ =
      (m.descFactorial r : ℂ) • sectorIncl m ψ := fockWeightOp_sectorIncl _ m ψ
/-- At $r = 1$, $:\Omega_0^1:$ coincides with $\Omega_0$. -/
theorem normalOrderedOmegaZeroPow_one_eq_omegaZeroOp :
    normalOrderedOmegaZeroPow 1 = omegaZeroOp := by
  rw [normalOrderedOmegaZeroPow_def, omegaZeroOp_def, numberOp_def]; congr 1; ext m; simp
/-- Vanishing of $:\Omega_0^r:$ on any $m$-vortex state with $m < r$. -/
theorem normalOrderedOmegaZeroPow_sectorIncl_of_lt {r m : ℕ} (hm : m < r) (ψ : VortexSector m) :
    normalOrderedOmegaZeroPow r
      ⟨sectorIncl m ψ, sectorIncl_mem_normalOrderedOmegaZeroPow_domain r m ψ⟩ = 0 := by
  rw [normalOrderedOmegaZeroPow_sectorIncl, Nat.descFactorial_of_lt hm, Nat.cast_zero, zero_smul]

private def genIterAnnihil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (d : ℕ) : ∀ r : ℕ, SymSector H (d + r) →L[ℂ] SymSector H d
  | 0 => ContinuousLinearMap.id ℂ (SymSector H d)
  | r + 1 => genIterAnnihil u d r ∘L annihilSector (d + r) u
private def genIterCreate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) (d : ℕ) : ∀ r : ℕ, SymSector H d →L[ℂ] SymSector H (d + r)
  | 0 => ContinuousLinearMap.id ℂ (SymSector H d)
  | r + 1 => createSector (d + r) u ∘L genIterCreate u d r
private lemma genIterCreate_genIterAnnihil_symPow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u : H} (hu : ‖u‖ = 1) (d r : ℕ) :
    genIterCreate u d r (genIterAnnihil u d r (symPow (d + r) u)) =
      (((d + r).descFactorial r : ℕ) : ℂ) • symPow (d + r) u := by
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  induction r with
  | zero => simp [genIterCreate, genIterAnnihil]
  | succ r ih =>
    change createSector (d + r) u (genIterCreate u d r (genIterAnnihil u d r
      (annihilSector (d + r) u (symPow ((d + r) + 1) u)))) = _
    rw [annihilSector_symPow, huu, mul_one, map_smul, map_smul, map_smul, ih, map_smul,
      createSector_symPow_self, smul_smul, smul_smul]; congr 1
    have hsq : ((Real.sqrt ((d + r : ℕ) + 1 : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((d + r : ℕ) + 1 : ℝ) : ℝ) : ℂ) = (((d + r) + 1 : ℕ) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    rw [show (d + (r + 1)).descFactorial (r + 1) = ((d + r) + 1) * (d + r).descFactorial r from
      Nat.succ_descFactorial_succ (d + r) r, Nat.cast_mul, ← hsq]; ring

/-- Iterated $r$-fold single-mode annihilation $(\hat{a}(u))^r$. -/
def iterAnnihilSector (u : SingleVortexHilbert) (d r : ℕ) :
    VortexSector (d + r) →L[ℂ] VortexSector d := genIterAnnihil u d r
/-- Iterated $r$-fold single-mode creation $(\hat{a}^+(u))^r$. -/
def iterCreateSector (u : SingleVortexHilbert) (d r : ℕ) :
    VortexSector d →L[ℂ] VortexSector (d + r) := genIterCreate u d r
/-- Explicit Wick normal-ordering identity on single-mode kets for normalized `u` (`‖u‖ = 1`). -/
theorem iterCreateSector_iterAnnihilSector_symPow {u : SingleVortexHilbert} (hu : ‖u‖ = 1)
    (d r : ℕ) : iterCreateSector u d r (iterAnnihilSector u d r (symPow (d + r) u)) =
      (((d + r).descFactorial r : ℕ) : ℂ) • symPow (d + r) u :=
  genIterCreate_genIterAnnihil_symPow hu d r

end OmegaZero

/-! ### 2. Energy-Shell Kinematics & Dirac-Delta Surface Limit of $\Omega_1$ -/

section OmegaOneKinematics

/-- Energy-conservation argument inside the Dirac delta of $\Omega_1$. -/
def omegaOneEnergyArg (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)) - inner ℝ p₁ p₂ / μ₀
/-- Unfolding lemma for `omegaOneEnergyArg`. -/
theorem omegaOneEnergyArg_def (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p₁ p₂ =
      (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)) - inner ℝ p₁ p₂ / μ₀ := by rfl
/-- Exact dispersion identity connecting `omegaOneEnergyArg` to parent-daughter energy defect. -/
theorem singleVortexDispersion_add_sub_parent {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (β₂ t₀ ℏ : ℝ)
    (n m k : ℕ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    singleVortexDispersion μ₀ β₂ t₀ ℏ p₁ n + singleVortexDispersion μ₀ β₂ t₀ ℏ p₂ m -
        singleVortexDispersion μ₀ β₂ t₀ ℏ (p₁ + p₂) k =
      omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k p₁ p₂ + (β₂ * ℏ) / (2 * t₀) := by
  simp only [singleVortexDispersion_def, omegaOneEnergyArg_def, norm_add_sq_real]
  have ht : (β₂ * ℏ / t₀) * ((n : ℝ) + 1 / 2) + (β₂ * ℏ / t₀) * ((m : ℝ) + 1 / 2) -
      (β₂ * ℏ / t₀) * ((k : ℝ) + 1 / 2) =
      (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)) + (β₂ * ℏ) / (2 * t₀) := by ring
  have hkin : ‖p₁‖ ^ 2 / (2 * μ₀) + ‖p₂‖ ^ 2 / (2 * μ₀) -
      (‖p₁‖ ^ 2 + 2 * inner ℝ p₁ p₂ + ‖p₂‖ ^ 2) / (2 * μ₀) = -(inner ℝ p₁ p₂ / μ₀) := by
    field_simp; ring
  linarith

/-- Squared radius $r_0^2(\boldsymbol{P})$ of the relative-momentum energy shell. -/
def splittingShellRadiusSq (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖P‖ ^ 2 / 4 - μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ))
/-- Unfolding lemma for `splittingShellRadiusSq`. -/
theorem splittingShellRadiusSq_def (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (P : EuclideanSpace ℝ (Fin 3)) :
    splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P =
      ‖P‖ ^ 2 / 4 - μ₀ * (ℏ * β₂ / t₀) * ((n : ℝ) + (m : ℝ) - (k : ℝ)) := by rfl
/-- Relative-momentum spherical-shell radius $r_0(\boldsymbol{P})$. -/
def splittingShellRadius (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P)
/-- Unfolding lemma for `splittingShellRadius`. -/
theorem splittingShellRadius_def (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ) (P : EuclideanSpace ℝ (Fin 3)) :
    splittingShellRadius μ₀ β₂ t₀ ℏ n m k P =
      Real.sqrt (splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P) := by rfl
/-- Center-of-mass / relative-momentum reduction of `omegaOneEnergyArg` for $\mu_0 \neq 0$. -/
theorem omegaOneEnergyArg_cm {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (β₂ t₀ ℏ : ℝ) (n m k : ℕ)
    (P q : EuclideanSpace ℝ (Fin 3)) :
    omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q) =
      (‖q‖ ^ 2 - splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P) / μ₀ := by
  rw [omegaOneEnergyArg_def, splittingShellRadiusSq_def]
  have hinner : inner ℝ ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q) = ‖P‖ ^ 2 / 4 - ‖q‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm q P]; ring
  rw [hinner]; field_simp; ring
/-- Rest-frame decay threshold: at $\boldsymbol{P} = 0$, $k > n + m$ yields $0 < r_0^2(0)$. -/
theorem splittingShellRadiusSq_zero_momentum {μ₀ β₂ t₀ ℏ : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) {n m k : ℕ} (hk : n + m < k) :
    0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k 0 := by
  rw [splittingShellRadiusSq_def, norm_zero]
  have hneg : 0 < (k : ℝ) - ((n : ℝ) + (m : ℝ)) := sub_pos.mpr (by exact_mod_cast hk)
  have hprod : 0 < μ₀ * (ℏ * β₂ / t₀) * ((k : ℝ) - ((n : ℝ) + (m : ℝ))) := by positivity
  linarith

/-- Spherical-shell surface integral in relative momentum $\boldsymbol{q}$ at radius $r_0$. -/
def relativeMomentumShellIntegral (μ₀ r₀ : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ) : ℂ :=
  ((μ₀ * r₀ / 2 : ℝ) : ℂ) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    g (r₀ • (u : EuclideanSpace ℝ (Fin 3))) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
/-- Unfolding lemma for `relativeMomentumShellIntegral`. -/
theorem relativeMomentumShellIntegral_def (μ₀ r₀ : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ) :
    relativeMomentumShellIntegral μ₀ r₀ g =
      ((μ₀ * r₀ / 2 : ℝ) : ℂ) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (r₀ • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by rfl
/-- Mode-$(n, m, k)$ distributional energy-shell pairing of $\Omega_1$. -/
def omegaOneModeShellPairing (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ) : ℂ :=
  ∫ P in {P : EuclideanSpace ℝ (Fin 3) | 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P},
    relativeMomentumShellIntegral μ₀ (splittingShellRadius μ₀ β₂ t₀ ℏ n m k P)
      (fun q ↦ G ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q))
/-- Unfolding lemma for `omegaOneModeShellPairing`. -/
theorem omegaOneModeShellPairing_def (μ₀ β₂ t₀ ℏ : ℝ) (n m k : ℕ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ) :
    omegaOneModeShellPairing μ₀ β₂ t₀ ℏ n m k G =
      ∫ P in {P : EuclideanSpace ℝ (Fin 3) | 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P},
        relativeMomentumShellIntegral μ₀ (splittingShellRadius μ₀ β₂ t₀ ℏ n m k P)
          (fun q ↦ G ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)) := by rfl

private lemma continuous_radialSphereAvg {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Continuous g) :
    Continuous (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ) •
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (|s| • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  refine (continuous_ofReal.comp (continuous_pow 2)).smul
    (continuous_iff_continuousAt.mpr fun s₀ ↦ ?_)
  let R : ℝ := |s₀| + 1
  have hH := (hg.continuousOn (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    |>.integral_toSphere_smul (μ := volume))
  exact (hH.comp continuous_abs.continuousOn fun s hs ↦ ⟨abs_nonneg s, (abs_lt.mpr hs).le⟩)
    |>.continuousAt (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le s₀])
      (by dsimp [R]; linarith [le_abs_self s₀]))
private lemma ball_integral_eq_radial_intervalIntegral {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : Continuous g) {R : ℝ} (hR : 0 ≤ R) :
    ∫ q in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, g q =
      ∫ s in (0 : ℝ)..R, ((s ^ 2 : ℝ) : ℂ) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        g (|s| • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  have hint : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint,
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3), intervalIntegral.integral_of_le hR,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [abs_of_pos hs.1, Complex.coe_smul]

/-- Mollified Dirac-delta shell convergence theorem for the relative-momentum kernel of $\Omega_1$.
-/
theorem tendsto_mollified_shell_integral {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (β₂ t₀ ℏ : ℝ) (n m k : ℕ)
    (P : EuclideanSpace ℝ (Fin 3)) (hr₀_sq : 0 < splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P)
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Continuous g) :
    Tendsto
      (fun ε : ℝ ↦ ((1 / (2 * ε) : ℝ) : ℂ) • ∫ q in {q : EuclideanSpace ℝ (Fin 3) |
        |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)| < ε}, g q)
      (𝓝[>] 0)
      (𝓝 (relativeMomentumShellIntegral μ₀ (splittingShellRadius μ₀ β₂ t₀ ℏ n m k P) g)) := by
  set S := splittingShellRadiusSq μ₀ β₂ t₀ ℏ n m k P
  set r₀ := splittingShellRadius μ₀ β₂ t₀ ℏ n m k P
  have hr₀_def : r₀ = Real.sqrt S := rfl; have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr₀_sq
  let K₀ : ℝ → ℂ := fun s ↦ ((s ^ 2 : ℝ) : ℂ) •
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      g (|s| • (u : EuclideanSpace ℝ (Fin 3)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  let Φ : ℝ → ℂ := fun u ↦ ∫ s in (0 : ℝ)..Real.sqrt u, K₀ s
  have hΦ_deriv : HasDerivAt Φ (((1 / (2 * r₀) : ℝ) : ℂ) • K₀ r₀) S := by
    have hftc : HasDerivAt (fun b : ℝ ↦ ∫ s in (0 : ℝ)..b, K₀ s) (K₀ r₀) (Real.sqrt S) :=
      hr₀_def ▸ ((continuous_radialSphereAvg hg).integral_hasStrictDerivAt 0 r₀).hasDerivAt
    rw [Complex.coe_smul]; exact hftc.scomp S (hr₀_def ▸ Real.hasDerivAt_sqrt hr₀_sq.ne')
  have hplus : HasDerivAt (fun ε : ℝ ↦ Φ (S + μ₀ * ε))
      (((μ₀ * (1 / (2 * r₀)) : ℝ) : ℂ) • K₀ r₀) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ S + μ₀ * ε) μ₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul μ₀).const_add S
    have h0 : S + μ₀ * (0 : ℝ) = S := by ring
    have hc := (h0.symm ▸ hΦ_deriv).scomp (0 : ℝ) hlin; dsimp only [Function.comp_def] at hc
    rw [← Complex.coe_smul, smul_smul, ← ofReal_mul] at hc; exact hc
  have hminus : HasDerivAt (fun ε : ℝ ↦ Φ (S - μ₀ * ε))
      (-(((μ₀ * (1 / (2 * r₀)) : ℝ) : ℂ) • K₀ r₀)) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ S - μ₀ * ε) (-μ₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul μ₀).const_sub S
    have h0 : S - μ₀ * (0 : ℝ) = S := by ring
    have hc := (h0.symm ▸ hΦ_deriv).scomp (0 : ℝ) hlin; dsimp only [Function.comp_def] at hc
    rw [neg_smul, ← Complex.coe_smul, smul_smul, ← ofReal_mul] at hc; exact hc
  have hdiff : HasDerivAt (fun ε : ℝ ↦ Φ (S + μ₀ * ε) - Φ (S - μ₀ * ε))
      ((2 : ℝ) • (((μ₀ * (1 / (2 * r₀)) : ℝ) : ℂ) • K₀ r₀)) 0 := by
    have h := hplus.sub hminus; rw [sub_neg_eq_add, ← two_smul ℝ] at h; exact h
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
    (nhdsWithin_mono 0 fun x hx ↦ (mem_Ioi.mp hx).ne')
  have hlim_half : Tendsto
      (fun ε : ℝ ↦ ((1 / (2 * ε) : ℝ) : ℂ) • (Φ (S + μ₀ * ε) - Φ (S - μ₀ * ε)))
      (𝓝[>] 0) (𝓝 (relativeMomentumShellIntegral μ₀ r₀ g)) := by
    have h1 := hslope.const_smul (1 / 2 : ℝ)
    have htarget : (1 / 2 : ℝ) • ((2 : ℝ) • (((μ₀ * (1 / (2 * r₀)) : ℝ) : ℂ) • K₀ r₀)) =
        relativeMomentumShellIntegral μ₀ r₀ g := by
      dsimp only [K₀, relativeMomentumShellIntegral_def]
      rw [abs_of_pos hr₀_pos, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul,
        smul_smul]; congr 1; push_cast; field_simp [hr₀_pos.ne']
    rw [htarget] at h1; refine h1.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    simp only [zero_add, mul_zero, add_zero, sub_zero, sub_self, ← Complex.coe_smul, smul_smul]
    congr 1; push_cast; ring
  refine hlim_half.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀_sq hμ₀)] with ε ⟨hε_pos, hε_lt⟩
  have hμε_pos : 0 < μ₀ * ε := mul_pos hμ₀ hε_pos
  have hμε_lt : μ₀ * ε < S := (lt_div_iff₀' hμ₀).mp hε_lt
  let rPlus := Real.sqrt (S + μ₀ * ε); let rMinus := Real.sqrt (S - μ₀ * ε)
  have hS_minus_pos : 0 < S - μ₀ * ε := sub_pos.mpr hμε_lt
  have hS_plus_pos : 0 < S + μ₀ * ε := by positivity
  have hset : {q : EuclideanSpace ℝ (Fin 3) |
      |omegaOneEnergyArg μ₀ β₂ t₀ ℏ n m k ((1 / 2 : ℝ) • P + q) ((1 / 2 : ℝ) • P - q)| < ε} =
      Metric.ball 0 rPlus \ Metric.closedBall 0 rMinus := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      not_le, omegaOneEnergyArg_cm hμ₀.ne', abs_div, abs_of_pos hμ₀, div_lt_iff₀ hμ₀, abs_lt]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg q)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    · rw [← Real.sqrt_sq (norm_nonneg q)]; exact Real.sqrt_lt_sqrt hS_minus_pos.le (by linarith)
    · have hsq1 := (sq_lt_sq₀ (norm_nonneg q) (Real.sqrt_nonneg _)).mpr h1
      have hsq2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg q)).mpr h2
      rw [Real.sq_sqrt hS_plus_pos.le] at hsq1; rw [Real.sq_sqrt hS_minus_pos.le] at hsq2
      exact ⟨by linarith, by linarith⟩
  have hint_plus : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) rPlus) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 rPlus)).mono_set
      Metric.ball_subset_closedBall
  rw [hset, MeasureTheory.setIntegral_sdiff measurableSet_closedBall hint_plus
      (Metric.closedBall_subset_ball (Real.sqrt_lt_sqrt hS_minus_pos.le (by linarith))),
    MeasureTheory.setIntegral_congr_set
      (MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball volume (0 : EuclideanSpace ℝ (Fin 3))
        rMinus),
    ball_integral_eq_radial_intervalIntegral hg (Real.sqrt_nonneg _),
    ball_integral_eq_radial_intervalIntegral hg (Real.sqrt_nonneg _)]

end OmegaOneKinematics

/-! ### 3. Bosonic Binary Vortex-Splitting Operator $\Omega_1$ and $:\Omega_1 \Omega_0^{n-1}:$ -/

section GenericSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def genTensorPowOneToH : TensorPow H 1 →L[ℂ] H :=
  TensorPow.liftSucc 0 ((((TensorPow.zeroEquiv (H := H)).lTensor H).trans
    (TensorProduct.ridIsometry ℂ H)).toContinuousLinearEquiv.toContinuousLinearMap)
private lemma genTensorPowOneToH_succIncl (u : H) (c : TensorPow H 0) :
    genTensorPowOneToH (TensorPow.succIncl 0 (u ⊗ₜ[ℂ] c)) = TensorPow.zeroEquiv c • u := by
  simp [genTensorPowOneToH]
private def genTensorPowOneConcat (k : ℕ) : TensorPow H 1 ⊗[ℂ] TensorPow H k →L[ℂ]
    TensorPow H (k + 1) :=
  (TensorPow.succIncl k).toContinuousLinearMap ∘L
    (genTensorPowOneToH (H := H)).rTensor (TensorPow H k)
private def genTensorPowTwoConcatPre (k : ℕ) : (H ⊗[ℂ] TensorPow H 1) ⊗[ℂ] TensorPow H k →L[ℂ]
    TensorPow H (k + 2) :=
  (TensorPow.succIncl (k + 1)).toContinuousLinearMap ∘L
    (genTensorPowOneConcat (H := H) k).lTensor H ∘L
      ((TensorProduct.assocIsometry ℂ H (TensorPow H 1)
        (TensorPow H k)).toContinuousLinearEquiv.toContinuousLinearMap)
omit [CompleteSpace H] in
private lemma genDenseRange_succIncl_one_rTensor (k : ℕ) :
    DenseRange (((TensorPow.succIncl (H := H) 1).rTensor
      (TensorPow H k)).toContinuousLinearMap) := by
  let ι := (TensorPow.succIncl (H := H) 1).rTensor (TensorPow H k)
  change Dense (Set.range ι.toContinuousLinearMap)
  have hrange : Set.range ι.toContinuousLinearMap = LinearMap.range ι.toLinearMap := rfl
  rw [hrange, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro z hz; clear hz; induction z using TensorProduct.inductionOn with
  | tmul w ψ =>
    have hw := TensorPow.denseRange_succIncl (H := H) 1 w
    have hcont := ((TensorProduct.mkL ℂ (TensorPow H 2) (TensorPow H k)).flip ψ).continuous
    rw [mem_closure_iff_seq_limit] at hw; obtain ⟨x, hx_mem, hx_lim⟩ := hw
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      ((hcont.tendsto w).comp hx_lim) (Filter.Eventually.of_forall fun n ↦ ?_)
    obtain ⟨y, hy⟩ := hx_mem n; rw [Function.comp_apply, ← hy]
    exact Submodule.le_topologicalClosure _ ⟨y ⊗ₜ[ℂ] ψ, rfl⟩
  | add _ _ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂
private def genTensorPowTwoConcat (k : ℕ) : TensorPow H 2 ⊗[ℂ] TensorPow H k →L[ℂ]
    TensorPow H (k + 2) :=
  (genTensorPowTwoConcatPre (H := H) k).extend
    (((TensorPow.succIncl (H := H) 1).rTensor (TensorPow H k)).toContinuousLinearMap)
private lemma genTensorPowTwoConcat_succIncl_tmul (k : ℕ) (x : H ⊗[ℂ] TensorPow H 1)
    (ψ : TensorPow H k) : genTensorPowTwoConcat k (TensorPow.succIncl 1 x ⊗ₜ[ℂ] ψ) =
      genTensorPowTwoConcatPre k (x ⊗ₜ[ℂ] ψ) := by
  let ι := (TensorPow.succIncl (H := H) 1).rTensor (TensorPow H k)
  exact ContinuousLinearMap.extend_eq (genTensorPowTwoConcatPre k)
    (genDenseRange_succIncl_one_rTensor k) ι.isometry.isUniformInducing (x ⊗ₜ[ℂ] ψ)
private lemma genTensorPowTwoConcat_purePow_tmul (k : ℕ) (u : H) (ψ : TensorPow H k) :
    genTensorPowTwoConcat k (TensorPow.purePow 2 u ⊗ₜ[ℂ] ψ) =
      TensorPow.succIncl (k + 1) (u ⊗ₜ[ℂ] TensorPow.succIncl k (u ⊗ₜ[ℂ] ψ)) := by
  rw [TensorPow.purePow_succ, TensorPow.purePow_succ, TensorPow.purePow_zero,
    genTensorPowTwoConcat_succIncl_tmul]
  simp [genTensorPowTwoConcatPre, genTensorPowOneConcat, genTensorPowOneToH_succIncl]
private lemma genInner_purePow_tensorPowTwoConcat (k : ℕ) (h : H) (w : TensorPow H 2)
    (ψ : TensorPow H k) : ⟪TensorPow.purePow (k + 2) h, genTensorPowTwoConcat k (w ⊗ₜ[ℂ] ψ)⟫_ℂ =
      ⟪TensorPow.purePow 2 h, w⟫_ℂ * ⟪TensorPow.purePow k h, ψ⟫_ℂ := by
  have hc1 := (genTensorPowTwoConcat k).continuous.comp
    (((TensorProduct.mkL ℂ _ _).flip ψ).continuous)
  refine (TensorPow.denseRange_succIncl 1).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul u₁ y =>
    have hc_in := (TensorPow.succIncl 1).continuous.comp ((TensorProduct.mkL ℂ _ _ u₁).continuous)
    have hc_lhs := hc1.comp hc_in
    refine (TensorPow.denseRange_succIncl 0).induction_on y
      (isClosed_eq (by fun_prop) (by fun_prop)) fun z₀ ↦ ?_
    induction z₀ using TensorProduct.inductionOn with
    | tmul u₂ c =>
      change ⟪TensorPow.purePow (k + 2) h, genTensorPowTwoConcat k
        (TensorPow.succIncl 1 (u₁ ⊗ₜ[ℂ] TensorPow.succIncl 0 (u₂ ⊗ₜ[ℂ] c)) ⊗ₜ[ℂ] ψ)⟫_ℂ = _
      rw [genTensorPowTwoConcat_succIncl_tmul]
      have heval : genTensorPowTwoConcatPre k
          ((u₁ ⊗ₜ[ℂ] TensorPow.succIncl 0 (u₂ ⊗ₜ[ℂ] c)) ⊗ₜ[ℂ] ψ) =
          TensorPow.succIncl (k + 1) (u₁ ⊗ₜ[ℂ] TensorPow.succIncl k
            ((TensorPow.zeroEquiv c • u₂) ⊗ₜ[ℂ] ψ)) := by
        simp [genTensorPowTwoConcatPre, genTensorPowOneConcat, genTensorPowOneToH_succIncl]
      rw [heval, TensorPow.purePow_succ (k + 1) h, TensorPow.purePow_succ k h,
        TensorPow.purePow_succ 1 h, TensorPow.purePow_succ 0 h, TensorPow.purePow_zero h]
      simp only [LinearIsometry.inner_map_map, TensorProduct.inner_tmul, TensorProduct.smul_tmul,
        inner_smul_right]
      have hc_eq : ⟪TensorPow.zeroEquiv.symm (1 : ℂ), c⟫_ℂ = TensorPow.zeroEquiv c := by
        simpa using (TensorPow.zeroEquiv.inner_map_map (TensorPow.zeroEquiv.symm (1 : ℂ)) c).symm
      rw [hc_eq]; ring
    | add _ _ ha hb =>
      change _ = _ at ha hb ⊢
      simp only [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul, inner_add_right, ha, hb]
      ring
  | add _ _ hx₁ hx₂ =>
    change _ = _ at hx₁ hx₂ ⊢
    simp only [map_add, TensorProduct.add_tmul, inner_add_right, hx₁, hx₂]; ring

private def genOmegaOneSector (S : H →L[ℂ] SymSector H 2) :
    ∀ m : ℕ, SymSector H m →L[ℂ] SymSector H (m + 1)
  | 0 => 0
  | k + 1 => (((k + 1 : ℝ) * Real.sqrt ((k + 2 : ℝ) / 2) : ℝ) : ℂ) •
      ((symSubmodule H (k + 2)).orthogonalProjectionOnto ∘L
        TensorPow.liftSucc k (genTensorPowTwoConcat k ∘L
          ((symSubmodule H 2).subtypeL ∘L S).rTensor (TensorPow H k)) ∘L
        (symSubmodule H (k + 1)).subtypeL)
private lemma genInner_symPow_omegaOneSector_symPow (S : H →L[ℂ] SymSector H 2) (k : ℕ) (h g : H) :
    ⟪symPow (k + 2) h, genOmegaOneSector S (k + 1) (symPow (k + 1) g)⟫_ℂ =
      (((k + 1 : ℝ) * Real.sqrt ((k + 2 : ℝ) / 2) : ℝ) : ℂ) *
        ⟪symPow 2 h, S g⟫_ℂ * ⟪h, g⟫_ℂ ^ k := by
  let K₂ := symSubmodule H (k + 2)
  let v := genTensorPowTwoConcat k ((S g : TensorPow H 2) ⊗ₜ[ℂ] TensorPow.purePow k g)
  have hproj : ⟪symPow (k + 2) h, K₂.orthogonalProjectionOnto v⟫_ℂ =
      ⟪TensorPow.purePow (k + 2) h, v⟫_ℂ := by
    change ⟪TensorPow.purePow (k + 2) h,
      (K₂.orthogonalProjectionOnto v : TensorPow H (k + 2))⟫_ℂ = _
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have horth := K₂.starProjection_inner_eq_zero v (TensorPow.purePow (k + 2) h)
      (purePow_mem_symSubmodule (k + 2) h)
    rw [inner_sub_left, sub_eq_zero] at horth
    exact (inner_conj_symm _ _).symm.trans ((congrArg conj horth.symm).trans (inner_conj_symm _ _))
  simp only [genOmegaOneSector, smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, coe_symPow, TensorPow.purePow_succ k g, TensorPow.liftSucc_succIncl,
    ContinuousLinearMap.rTensor_apply, LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe,
    inner_smul_right]
  rw [hproj, genInner_purePow_tensorPowTwoConcat, TensorPow.inner_purePow]
  change _ * (⟪symPow 2 h, S g⟫_ℂ * _) = _; ring
private lemma genOmegaOneSector_rankOne_eq (v₁ v₂ u : H) (k : ℕ) (ψ : SymSector H (k + 1)) :
    genOmegaOneSector (InnerProductSpace.rankOne ℂ
      (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u) (k + 1) ψ =
      createSector (k + 1) v₁ (createSector k v₂ (annihilSector k u ψ)) := by
  let S₀ := InnerProductSpace.rankOne ℂ (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u
  have hclm : genOmegaOneSector S₀ (k + 1) =
      createSector (k + 1) v₁ ∘L createSector k v₂ ∘L annihilSector k u := by
    refine ext_symSector_clm fun g ↦ eq_of_inner_symPow_right fun h ↦ (starRingEnd ℂ).injective ?_
    rw [inner_conj_symm, inner_conj_symm, genInner_symPow_omegaOneSector_symPow]
    dsimp only [S₀, ContinuousLinearMap.comp_apply]
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_createSector_right,
      annihilSector_symPow, inner_smul_left, inner_createSector_right, annihilSector_symPow,
      inner_smul_left, symPow_zero_eq_const h (0 : H), inner_symPow, pow_zero,
      annihilSector_symPow, map_smul, map_smul, inner_smul_right, inner_createSector_right,
      annihilSector_symPow, inner_smul_left, inner_createSector_right, annihilSector_symPow,
      inner_smul_left, inner_symPow]
    simp only [map_mul, conj_ofReal, inner_conj_symm, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
      zero_add, Real.sqrt_one, ofReal_one, one_mul, mul_one]
    have hrad : (((k + 1 : ℝ) * Real.sqrt ((k + 2 : ℝ) / 2) : ℝ) : ℂ) *
        ((Real.sqrt (1 + 1 : ℝ) : ℝ) : ℂ) = ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (k + 1 + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← ofReal_mul, ← ofReal_mul]; congr 1
      have hdiv : Real.sqrt ((k + 2 : ℝ) / 2) * Real.sqrt (1 + 1 : ℝ) = Real.sqrt (k + 2 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hsq : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) =
          (k + 1 : ℝ) * Real.sqrt (k + 2 : ℝ) := by
        rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]; congr 2; ring
      rw [mul_assoc, hdiv, hsq]
    linear_combination (⟪u, g⟫_ℂ * ⟪h, v₁⟫_ℂ * ⟪h, v₂⟫_ℂ * ⟪h, g⟫_ℂ ^ k) * hrad
  exact DFunLike.congr_fun hclm ψ
private lemma genOmegaOneSector_one_symPow (S : H →L[ℂ] SymSector H 2) (f : H) :
    genOmegaOneSector S 1 (symPow 1 f) = S f := by
  refine eq_of_inner_symPow_right fun h ↦ (starRingEnd ℂ).injective ?_
  rw [inner_conj_symm, inner_conj_symm, genInner_symPow_omegaOneSector_symPow S 0 h f]; norm_num

private def genNormalOrderedSector (S : H →L[ℂ] SymSector H 2) (n m : ℕ) :
    SymSector H m →L[ℂ] SymSector H (m + 1) :=
  if m = 0 then 0 else (((m - 1).descFactorial (n - 1) : ℕ) : ℂ) • genOmegaOneSector S m
private lemma genNormalOrderedSector_one_eq (S : H →L[ℂ] SymSector H 2) (m : ℕ) :
    genNormalOrderedSector S 1 m = genOmegaOneSector S m := by
  cases m <;> simp [genNormalOrderedSector, genOmegaOneSector]
private lemma genNormalOrderedSector_rankOne_eq (v₁ v₂ u : H) (n k : ℕ)
    (ψ : SymSector H (k + 1)) :
    genNormalOrderedSector (InnerProductSpace.rankOne ℂ
      (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u) n (k + 1) ψ =
      createSector (k + 1) v₁ (createSector k v₂
        (fockWeightOp (fun m : ℕ ↦ (m.descFactorial (n - 1) : ℂ))
          ⟨sectorIncl k (annihilSector k u ψ),
            sectorIncl_mem_fockWeightDomain _ k (annihilSector k u ψ)⟩ k)) := by
  unfold genNormalOrderedSector
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), Nat.add_sub_cancel, smul_apply,
    genOmegaOneSector_rankOne_eq, fockWeightOp_sectorIncl, lp.coeFn_smul, Pi.smul_apply,
    sectorIncl_apply_same, map_smul, map_smul]
private lemma genNormalOrderedSector_eq_zero_of_lt (S : H →L[ℂ] SymSector H 2)
    {n m : ℕ} (hm : m < n) : genNormalOrderedSector S n m = 0 := by
  unfold genNormalOrderedSector; split_ifs with hm0
  · rfl
  · rw [Nat.descFactorial_of_lt (by omega : m - 1 < n - 1), Nat.cast_zero, zero_smul]
private lemma genNormalOrderedSector_self (S : H →L[ℂ] SymSector H 2) {n : ℕ} (hn : 1 ≤ n) :
    genNormalOrderedSector S n n = (((n - 1).factorial : ℕ) : ℂ) • genOmegaOneSector S n := by
  unfold genNormalOrderedSector
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.descFactorial_self]

private def genNormalOrderedSeq (S : H →L[ℂ] SymSector H 2) (n : ℕ) (Ψ : SymFock H) :
    ∀ k : ℕ, SymSector H k
  | 0 => 0
  | m + 1 => genNormalOrderedSector S n m (Ψ m)
private lemma genMemℓp_normalOrderedSeq (S : H →L[ℂ] SymSector H 2) (n : ℕ) {Ψ : SymFock H}
    (hΨ : Summable fun m : ℕ ↦ ‖genNormalOrderedSector S n m (Ψ m)‖ ^ 2) :
    Memℓp (genNormalOrderedSeq S n Ψ) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; exact (summable_nat_add_iff 1).mp hΨ
private def genNormalOrderedDomain (S : H →L[ℂ] SymSector H 2) (n : ℕ) :
    Submodule ℂ (SymFock H) where
  carrier := {Ψ | Summable fun m : ℕ ↦ ‖genNormalOrderedSector S n m (Ψ m)‖ ^ 2}
  zero_mem' := by
    change Summable fun m ↦ ‖genNormalOrderedSector S n m ((0 : SymFock H) m)‖ ^ 2
    simp only [lp.coeFn_zero, Pi.zero_apply, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; exact summable_zero
  add_mem' {Ψ Φ} hΨ hΦ := by
    change Summable _ at hΨ hΦ ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      ((hΨ.mul_left 2).add (hΦ.mul_left 2))
    rw [lp.coeFn_add, Pi.add_apply, map_add]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (genNormalOrderedSector S n m (Ψ m)) (genNormalOrderedSector S n m (Φ m))) 2
    nlinarith [hsq, sq_nonneg (‖genNormalOrderedSector S n m (Ψ m)‖ -
      ‖genNormalOrderedSector S n m (Φ m)‖)]
  smul_mem' c {Ψ} hΨ := by
    change Summable _ at hΨ ⊢
    exact (hΨ.mul_left (‖c‖ ^ 2)).congr fun m ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, map_smul, norm_smul, mul_pow]
private def genNormalOrderedOp (S : H →L[ℂ] SymSector H 2) (n : ℕ) :
    SymFock H →ₗ.[ℂ] SymFock H where
  domain := genNormalOrderedDomain S n
  toFun :=
    { toFun := fun Ψ ↦ ⟨genNormalOrderedSeq S n Ψ.1, genMemℓp_normalOrderedSeq S n Ψ.2⟩
      map_add' := fun Ψ Φ ↦ lp.ext (funext fun k ↦ by
        cases k with
        | zero => change (0 : SymSector H 0) = 0 + 0; simp
        | succ m =>
          change genNormalOrderedSector S n m ((Ψ.1 + Φ.1) m) =
            genNormalOrderedSector S n m (Ψ.1 m) + genNormalOrderedSector S n m (Φ.1 m)
          rw [lp.coeFn_add, Pi.add_apply, map_add])
      map_smul' := fun c Ψ ↦ lp.ext (funext fun k ↦ by
        cases k with
        | zero => change (0 : SymSector H 0) = c • (0 : SymSector H 0); simp
        | succ m =>
          change genNormalOrderedSector S n m ((c • Ψ.1) m) =
            c • genNormalOrderedSector S n m (Ψ.1 m)
          rw [lp.coeFn_smul, Pi.smul_apply, map_smul]) }
private lemma genFiniteParticle_le_domain (S : H →L[ℂ] SymSector H 2) (n : ℕ) :
    FiniteParticleSubmodule H ≤ (genNormalOrderedOp S n).domain := by
  intro Ψ hΨ; rw [mem_finiteParticleSubmodule_iff] at hΨ
  refine summable_of_ne_finset_zero (s := hΨ.toFinset) fun m hm ↦ ?_
  have h0 : Ψ m = 0 := by by_contra hne; exact hm (hΨ.mem_toFinset.mpr hne)
  simp [h0]
private lemma genNormalOrderedOp_mem_finiteParticle (S : H →L[ℂ] SymSector H 2) (n : ℕ)
    {Ψ : SymFock H} (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    genNormalOrderedOp S n ⟨Ψ, genFiniteParticle_le_domain S n hΨ⟩ ∈ FiniteParticleSubmodule H := by
  rw [mem_finiteParticleSubmodule_iff] at hΨ ⊢
  refine (hΨ.image (· + 1)).subset fun k hk ↦ ?_
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ m =>
    refine ⟨m, fun hm0 ↦ hk ?_, rfl⟩
    change genNormalOrderedSector S n m (Ψ m) = 0; rw [hm0, map_zero]
private lemma genNormalOrderedOp_sectorIncl (S : H →L[ℂ] SymSector H 2) (n m : ℕ)
    (ψ : SymSector H m) : genNormalOrderedOp S n ⟨sectorIncl m ψ,
      genFiniteParticle_le_domain S n (sectorIncl_mem_finiteParticleSubmodule m ψ)⟩ =
      sectorIncl (m + 1) (genNormalOrderedSector S n m ψ) := by
  refine lp.ext (funext fun k ↦ ?_); cases k with
  | zero =>
    change (0 : SymSector H 0) = sectorIncl (m + 1) (genNormalOrderedSector S n m ψ) 0
    rw [sectorIncl_apply_of_ne (Nat.succ_ne_zero m).symm]
  | succ j =>
    change genNormalOrderedSector S n j (sectorIncl m ψ j) =
      sectorIncl (m + 1) (genNormalOrderedSector S n m ψ) (j + 1)
    rcases eq_or_ne j m with rfl | hne
    · simp
    · rw [sectorIncl_apply_of_ne hne, map_zero,
        sectorIncl_apply_of_ne (fun h ↦ hne (Nat.succ.inj h))]
private lemma genNormalOrderedOp_sectorIncl_of_lt (S : H →L[ℂ] SymSector H 2)
    {n m : ℕ} (hm : m < n) (ψ : SymSector H m) : genNormalOrderedOp S n ⟨sectorIncl m ψ,
      genFiniteParticle_le_domain S n (sectorIncl_mem_finiteParticleSubmodule m ψ)⟩ = 0 := by
  rw [genNormalOrderedOp_sectorIncl, genNormalOrderedSector_eq_zero_of_lt S hm, zero_apply,
    map_zero]
omit [CompleteSpace H] in
private lemma genRankOne_createPair_ne_zero {v₁ v₂ u : H} (hu : ⟪u, u⟫_ℂ ≠ 0)
    (hp : ⟪v₁ + v₂, v₁⟫_ℂ ≠ 0) (hm : ⟪v₁ + v₂, v₂⟫_ℂ ≠ 0) :
    InnerProductSpace.rankOne ℂ (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u ≠ 0 := by
  let Φ₂ := createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))
  have hΦ₂_ne : Φ₂ ≠ 0 := fun h0 ↦ by
    have htest : ⟪symPow 2 (v₁ + v₂), Φ₂⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    dsimp only [Φ₂] at htest
    rw [inner_createSector_right, annihilSector_symPow, inner_smul_left, inner_createSector_right,
      annihilSector_symPow, inner_smul_left, symPow_zero_eq_const (v₁ + v₂) 0, inner_symPow,
      pow_zero] at htest
    simp only [map_mul, conj_ofReal, inner_conj_symm, Nat.cast_zero, Nat.cast_one, zero_add,
      Real.sqrt_one, ofReal_one, one_mul, mul_one] at htest
    have hsqrt2 : ((Real.sqrt (1 + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    exact mul_ne_zero (mul_ne_zero hsqrt2 hp) hm htest
  intro hzero; have heval : InnerProductSpace.rankOne ℂ Φ₂ u u = 0 := by rw [hzero]; simp
  rw [InnerProductSpace.rankOne_apply] at heval; exact (smul_eq_zero.mp heval).elim hu hΦ₂_ne

end GenericSplitting

section OmegaOneOperator

/-- Associative tensor-power concatenation into `TensorPow SingleVortexHilbert (k + 2)`. -/
def tensorPowTwoConcat (k : ℕ) : TensorPow SingleVortexHilbert 2 ⊗[ℂ]
    TensorPow SingleVortexHilbert k →L[ℂ] TensorPow SingleVortexHilbert (k + 2) :=
  genTensorPowTwoConcat (H := SingleVortexHilbert) k
/-- Action of `tensorPowTwoConcat` on `purePow 2 u ⊗ₜ ψ`. -/
@[simp] theorem tensorPowTwoConcat_purePow_tmul (k : ℕ) (u : SingleVortexHilbert)
    (ψ : TensorPow SingleVortexHilbert k) :
    tensorPowTwoConcat k (TensorPow.purePow 2 u ⊗ₜ[ℂ] ψ) =
      TensorPow.succIncl (k + 1) (u ⊗ₜ[ℂ] TensorPow.succIncl k (u ⊗ₜ[ℂ] ψ)) :=
  genTensorPowTwoConcat_purePow_tmul k u ψ

/-- Bosonic sector-lifting binary vortex-splitting maps $\Omega_1 : \boldsymbol{H}_m \to
\boldsymbol{H}_{m+1}$. -/
def omegaOneSector (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (m : ℕ) :
    VortexSector m →L[ℂ] VortexSector (m + 1) := genOmegaOneSector S m
/-- Vanishing of `omegaOneSector` on the vacuum sector $\boldsymbol{H}_0$. -/
@[simp] theorem omegaOneSector_zero (S : SingleVortexHilbert →L[ℂ] VortexSector 2) :
    omegaOneSector S 0 = 0 := by rfl
/-- Explicit tensor-concatenation and symmetrization formula for `omegaOneSector S (k + 1)`. -/
theorem omegaOneSector_succ_def (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (k : ℕ) :
    omegaOneSector S (k + 1) = (((k + 1 : ℝ) * Real.sqrt ((k + 2 : ℝ) / 2) : ℝ) : ℂ) •
      ((symSubmodule SingleVortexHilbert (k + 2)).orthogonalProjectionOnto ∘L
        TensorPow.liftSucc k (tensorPowTwoConcat k ∘L
          ((symSubmodule SingleVortexHilbert 2).subtypeL ∘L S).rTensor
            (TensorPow SingleVortexHilbert k)) ∘L
        (symSubmodule SingleVortexHilbert (k + 1)).subtypeL) := by rfl
/-- Exact matrix element of `omegaOneSector` between `symPow (k + 2) h` and `symPow (k + 1) g`. -/
theorem inner_symPow_omegaOneSector_symPow (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (k : ℕ) (h g : SingleVortexHilbert) :
    ⟪symPow (k + 2) h, omegaOneSector S (k + 1) (symPow (k + 1) g)⟫_ℂ =
      (((k + 1 : ℝ) * Real.sqrt ((k + 2 : ℝ) / 2) : ℝ) : ℂ) *
        ⟪symPow 2 h, S g⟫_ℂ * ⟪h, g⟫_ℂ ^ k := genInner_symPow_omegaOneSector_symPow S k h g
/-- On $\boldsymbol{H}_1$, `omegaOneSector S 1` acts directly as $S$ on `symPow 1 f`. -/
@[simp] theorem omegaOneSector_one_symPow (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (f : SingleVortexHilbert) : omegaOneSector S 1 (symPow 1 f) = S f :=
  genOmegaOneSector_one_symPow S f
/-- Second-quantized creation/annihilation consistency on rank-one splitting operators. -/
theorem omegaOneSector_rankOne_eq (v₁ v₂ u : SingleVortexHilbert) (k : ℕ)
    (ψ : VortexSector (k + 1)) :
    omegaOneSector (InnerProductSpace.rankOne ℂ
      (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u) (k + 1) ψ =
      createSector (k + 1) v₁ (createSector k v₂ (annihilSector k u ψ)) :=
  genOmegaOneSector_rankOne_eq v₁ v₂ u k ψ

/-- Normal-ordered sector operators $:\Omega_1 \Omega_0^{n-1}:$. -/
def normalOrderedOmegaOneZeroSector (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (n m : ℕ) : VortexSector m →L[ℂ] VortexSector (m + 1) := genNormalOrderedSector S n m
/-- Unfolding lemma for `normalOrderedOmegaOneZeroSector`. -/
theorem normalOrderedOmegaOneZeroSector_def (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (n m : ℕ) : normalOrderedOmegaOneZeroSector S n m =
      if m = 0 then 0 else (((m - 1).descFactorial (n - 1) : ℕ) : ℂ) • omegaOneSector S m := by rfl
/-- At $n = 1$, $:\Omega_1 \Omega_0^0:$ coincides with $\Omega_1$ on every $\boldsymbol{H}_m$. -/
@[simp] theorem normalOrderedOmegaOneZeroSector_one_eq
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (m : ℕ) :
    normalOrderedOmegaOneZeroSector S 1 m = omegaOneSector S m := genNormalOrderedSector_one_eq S m
/-- Wick normal-ordering identity for $:\Omega_1 \Omega_0^{n-1}:$ on a rank-one splitting kernel. -/
theorem normalOrderedOmegaOneZeroSector_rankOne_eq (v₁ v₂ u : SingleVortexHilbert) (n k : ℕ)
    (ψ : VortexSector (k + 1)) :
    normalOrderedOmegaOneZeroSector (InnerProductSpace.rankOne ℂ
      (createSector 1 v₁ (createSector 0 v₂ (symPow 0 0))) u) n (k + 1) ψ =
      createSector (k + 1) v₁ (createSector k v₂ (normalOrderedOmegaZeroPow (n - 1)
        ⟨sectorIncl k (annihilSector k u ψ),
          sectorIncl_mem_normalOrderedOmegaZeroPow_domain (n - 1) k (annihilSector k u ψ)⟩ k)) :=
  genNormalOrderedSector_rankOne_eq v₁ v₂ u n k ψ
/-- Vanishing property $:\Omega_1 \Omega_0^{n-1}: = 0$ on $\boldsymbol{H}_m$ whenever $m < n$. -/
theorem normalOrderedOmegaOneZeroSector_eq_zero_of_lt
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {n m : ℕ} (hm : m < n) :
    normalOrderedOmegaOneZeroSector S n m = 0 := genNormalOrderedSector_eq_zero_of_lt S hm
/-- Diagonal-sector action $:\Omega_1 \Omega_0^{n-1}: = (n - 1)!\, \Omega_1$ on sector $n$. -/
theorem normalOrderedOmegaOneZeroSector_self (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {n : ℕ} (hn : 1 ≤ n) : normalOrderedOmegaOneZeroSector S n n =
      (((n - 1).factorial : ℕ) : ℂ) • omegaOneSector S n := genNormalOrderedSector_self S hn

/-- Unbounded Fock-space operator $:\Omega_1 \Omega_0^{n-1}:$ on `VortexFockSpace`. -/
def normalOrderedOmegaOneZeroOp (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n : ℕ) :
    VortexFockSpace →ₗ.[ℂ] VortexFockSpace := genNormalOrderedOp S n
/-- Domain characterization for `normalOrderedOmegaOneZeroOp`. -/
@[simp] theorem mem_normalOrderedOmegaOneZeroOp_domain_iff
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n : ℕ) (Ψ : VortexFockSpace) :
    Ψ ∈ (normalOrderedOmegaOneZeroOp S n).domain ↔
      Summable fun m : ℕ ↦ ‖normalOrderedOmegaOneZeroSector S n m (Ψ m)‖ ^ 2 := Iff.rfl
/-- Vacuum-sector component of `normalOrderedOmegaOneZeroOp S n Ψ` is zero. -/
@[simp] theorem normalOrderedOmegaOneZeroOp_apply_zero
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n : ℕ)
    (Ψ : (normalOrderedOmegaOneZeroOp S n).domain) :
    normalOrderedOmegaOneZeroOp S n Ψ 0 = 0 := by rfl
/-- $(m + 1)$-sector component of `normalOrderedOmegaOneZeroOp S n Ψ`. -/
@[simp] theorem normalOrderedOmegaOneZeroOp_apply_succ
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n m : ℕ)
    (Ψ : (normalOrderedOmegaOneZeroOp S n).domain) : normalOrderedOmegaOneZeroOp S n Ψ (m + 1) =
      normalOrderedOmegaOneZeroSector S n m ((Ψ : VortexFockSpace) m) := by rfl
/-- Inclusion of `FiniteParticleSubmodule` inside `(normalOrderedOmegaOneZeroOp S n).domain`. -/
theorem finiteParticleSubmodule_le_normalOrderedOmegaOneZeroOp_domain
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n : ℕ) :
    FiniteParticleSubmodule SingleVortexHilbert ≤ (normalOrderedOmegaOneZeroOp S n).domain :=
  genFiniteParticle_le_domain S n
/-- Invariance of `FiniteParticleSubmodule` under `normalOrderedOmegaOneZeroOp S n`. -/
theorem normalOrderedOmegaOneZeroOp_mem_finiteParticleSubmodule
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n : ℕ) {Ψ : VortexFockSpace}
    (hΨ : Ψ ∈ FiniteParticleSubmodule SingleVortexHilbert) :
    normalOrderedOmegaOneZeroOp S n
      ⟨Ψ, finiteParticleSubmodule_le_normalOrderedOmegaOneZeroOp_domain S n hΨ⟩ ∈
      FiniteParticleSubmodule SingleVortexHilbert := genNormalOrderedOp_mem_finiteParticle S n hΨ
/-- Every single-sector vector lies in `(normalOrderedOmegaOneZeroOp S n).domain`. -/
theorem sectorIncl_mem_normalOrderedOmegaOneZeroOp_domain
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n m : ℕ) (ψ : VortexSector m) :
    sectorIncl m ψ ∈ (normalOrderedOmegaOneZeroOp S n).domain :=
  finiteParticleSubmodule_le_normalOrderedOmegaOneZeroOp_domain S n
    (sectorIncl_mem_finiteParticleSubmodule m ψ)
/-- Sector-shifting action of `normalOrderedOmegaOneZeroOp S n` on `sectorIncl m ψ`. -/
@[simp] theorem normalOrderedOmegaOneZeroOp_sectorIncl
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n m : ℕ) (ψ : VortexSector m) :
    normalOrderedOmegaOneZeroOp S n
      ⟨sectorIncl m ψ, sectorIncl_mem_normalOrderedOmegaOneZeroOp_domain S n m ψ⟩ =
      sectorIncl (m + 1) (normalOrderedOmegaOneZeroSector S n m ψ) :=
  genNormalOrderedOp_sectorIncl S n m ψ
/-- Vanishing of $:\Omega_1 \Omega_0^{n-1}: |\Psi_m\rangle = 0$ in `VortexFockSpace` for $m < n$. -/
theorem normalOrderedOmegaOneZeroOp_sectorIncl_of_lt
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {n m : ℕ} (hm : m < n) (ψ : VortexSector m) :
    normalOrderedOmegaOneZeroOp S n
      ⟨sectorIncl m ψ, sectorIncl_mem_normalOrderedOmegaOneZeroOp_domain S n m ψ⟩ = 0 :=
  genNormalOrderedOp_sectorIncl_of_lt S hm ψ

/-- Rest-frame energy-shell momentum center $\boldsymbol{q}_0 = (r_0, 0, 0) \in \mathbb{R}^3$. -/
def canonicalShellMomentum (μ₀ β₂ t₀ ℏ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (0 : Fin 3) (splittingShellRadius μ₀ β₂ t₀ ℏ 0 0 1 0)
/-- Unfolding lemma for `canonicalShellMomentum`. -/
theorem canonicalShellMomentum_def (μ₀ β₂ t₀ ℏ : ℝ) : canonicalShellMomentum μ₀ β₂ t₀ ℏ =
    EuclideanSpace.single (0 : Fin 3) (splittingShellRadius μ₀ β₂ t₀ ℏ 0 0 1 0) := by rfl
/-- Exact energy conservation `omegaOneEnergyArg μ₀ β₂ t₀ ℏ 0 0 1 q₀ (-q₀) = 0` on the shell. -/
theorem omegaOneEnergyArg_canonicalShellMomentum {μ₀ β₂ t₀ ℏ : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) :
    omegaOneEnergyArg μ₀ β₂ t₀ ℏ 0 0 1 (canonicalShellMomentum μ₀ β₂ t₀ ℏ)
      (-canonicalShellMomentum μ₀ β₂ t₀ ℏ) = 0 := by
  have hpos := splittingShellRadiusSq_zero_momentum hμ₀ hβ₂ ht₀ hℏ (by omega : 0 + 0 < 1)
  have hcm := omegaOneEnergyArg_cm hμ₀.ne' β₂ t₀ ℏ 0 0 1 0 (canonicalShellMomentum μ₀ β₂ t₀ ℏ)
  simp only [smul_zero, zero_add, zero_sub] at hcm
  have hnorm : ‖canonicalShellMomentum μ₀ β₂ t₀ ℏ‖ ^ 2 =
      splittingShellRadiusSq μ₀ β₂ t₀ ℏ 0 0 1 0 := by
    rw [canonicalShellMomentum_def, PiLp.norm_single, splittingShellRadius_def,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  rw [hcm, hnorm, sub_self, zero_div]

/-- Indicator $L^2(\mathbb{R}^3)$ momentum wavepacket on `Metric.ball c ρ`. -/
def momentumBallWavepacket (c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) : MomentumHilbert :=
  MeasureTheory.indicatorConstLp 2 (measurableSet_ball (x := c) (ε := ρ))
    measure_ball_lt_top.ne (1 : ℂ)
/-- Unfolding lemma for `momentumBallWavepacket`. -/
theorem momentumBallWavepacket_def (c : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) :
    momentumBallWavepacket c ρ = MeasureTheory.indicatorConstLp 2
      (measurableSet_ball (x := c) (ε := ρ)) measure_ball_lt_top.ne (1 : ℂ) := by rfl

/-- Concrete $L^2$ energy-shell-supported splitting operator realizing $1 \to (0, 0)$ decay. -/
def canonicalShellSplitting (μ₀ β₂ t₀ ℏ : ℝ) : SingleVortexHilbert →L[ℂ] VortexSector 2 :=
  let r₀ := splittingShellRadius μ₀ β₂ t₀ ℏ 0 0 1 0; let q₀ := canonicalShellMomentum μ₀ β₂ t₀ ℏ
  let u₀ := singleVortexKet (momentumBallWavepacket 0 (r₀ / 2)) (oscKet 1)
  let vPlus := singleVortexKet (momentumBallWavepacket q₀ (r₀ / 2)) (oscKet 0)
  let vMinus := singleVortexKet (momentumBallWavepacket (-q₀) (r₀ / 2)) (oscKet 0)
  InnerProductSpace.rankOne ℂ (createSector 1 vPlus (createSector 0 vMinus (symPow 0 0))) u₀
/-- Unfolding lemma for `canonicalShellSplitting`. -/
theorem canonicalShellSplitting_def (μ₀ β₂ t₀ ℏ : ℝ) : canonicalShellSplitting μ₀ β₂ t₀ ℏ =
    let r₀ := splittingShellRadius μ₀ β₂ t₀ ℏ 0 0 1 0; let q₀ := canonicalShellMomentum μ₀ β₂ t₀ ℏ
    let u₀ := singleVortexKet (momentumBallWavepacket 0 (r₀ / 2)) (oscKet 1)
    let vPlus := singleVortexKet (momentumBallWavepacket q₀ (r₀ / 2)) (oscKet 0)
    let vMinus := singleVortexKet (momentumBallWavepacket (-q₀) (r₀ / 2)) (oscKet 0)
    InnerProductSpace.rankOne ℂ (createSector 1 vPlus (createSector 0 vMinus (symPow 0 0))) u₀ := by
  rfl
/-- Non-triviality (`canonicalShellSplitting μ₀ β₂ t₀ ℏ ≠ 0`) when $\mu_0, \beta_2, t_0, \hbar > 0$.
-/
theorem canonicalShellSplitting_ne_zero {μ₀ β₂ t₀ ℏ : ℝ}
    (hμ₀ : 0 < μ₀) (hβ₂ : 0 < β₂) (ht₀ : 0 < t₀) (hℏ : 0 < ℏ) :
    canonicalShellSplitting μ₀ β₂ t₀ ℏ ≠ 0 := by
  let r₀ := splittingShellRadius μ₀ β₂ t₀ ℏ 0 0 1 0; let q₀ := canonicalShellMomentum μ₀ β₂ t₀ ℏ
  have hr₀_pos : 0 < r₀ :=
    Real.sqrt_pos.mpr (splittingShellRadiusSq_zero_momentum hμ₀ hβ₂ ht₀ hℏ (by omega))
  have hvol_pos : ∀ c : EuclideanSpace ℝ (Fin 3), 0 < volume.real (Metric.ball c (r₀ / 2)) :=
    fun c ↦ ENNReal.toReal_pos (Metric.measure_ball_pos volume c (half_pos hr₀_pos)).ne'
      measure_ball_lt_top.ne
  have hinner_ball : ∀ c₁ c₂ : EuclideanSpace ℝ (Fin 3),
      ⟪momentumBallWavepacket c₁ (r₀ / 2), momentumBallWavepacket c₂ (r₀ / 2)⟫_ℂ =
        ((volume.real (Metric.ball c₁ (r₀ / 2) ∩ Metric.ball c₂ (r₀ / 2)) : ℝ) : ℂ) := fun _ _ ↦ by
    simp [momentumBallWavepacket_def, MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp]
  refine genRankOne_createPair_ne_zero ?_ ?_ ?_
  · rw [inner_singleVortexKet, inner_oscKet]; simp only [↓reduceIte, mul_one]
    rw [hinner_ball, Set.inter_self]; exact_mod_cast (hvol_pos 0).ne'
  · rw [inner_add_left, inner_singleVortexKet, inner_singleVortexKet, inner_oscKet]
    simp only [↓reduceIte, mul_one]; rw [hinner_ball, hinner_ball, Set.inter_self, ← ofReal_add]
    exact_mod_cast (add_pos_of_pos_of_nonneg (hvol_pos q₀) measureReal_nonneg).ne'
  · rw [inner_add_left, inner_singleVortexKet, inner_singleVortexKet, inner_oscKet]
    simp only [↓reduceIte, mul_one]; rw [hinner_ball, hinner_ball, Set.inter_self, ← ofReal_add]
    exact_mod_cast (add_pos_of_nonneg_of_pos measureReal_nonneg (hvol_pos (-q₀))).ne'

end OmegaOneOperator

end Papers.arxiv_2303_05908

end
