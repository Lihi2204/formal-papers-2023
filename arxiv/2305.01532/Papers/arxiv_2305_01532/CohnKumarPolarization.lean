module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.Defs
public import PaperLib.Analysis.Fourier.UniversalOptimality

/-!
# Maximal Polarization via Cohn–Kumar Universal Optimality (`arXiv:2305.01532`)

Formalization of Proposition 1.1 (`polarization_final_arxiv.tex:114-122`) and its proof in Section 4
(`polarization_final_arxiv.tex:341-394`) of Faulhuber and Steinerberger (*Maximal polarization for
periodic configurations on the real line*, IMRN 2024, `arXiv:2305.01532v2`).

The argument combines three ingredients:
1. **Universal optimality of equispaced points**: rewriting the periodic Gaussian interaction
   energy `realGaussEnergy` via Poisson summation as `AddCircle.periodicThetaEnergy`, the
   equispaced configuration uniquely minimizes energy.
2. **Average-by-maximum bound**: the periodic theta energy of any `n`-point configuration is
   bounded above by `maxCircleThetaSum α x`.
3. **Sharpness on equispaced configurations**: for equispaced `x`, the maximum of
   `circleThetaSum α x` is attained at the points `x j` themselves, so
   `maxCircleThetaSum α x = AddCircle.periodicThetaEnergy α x = n * Real.jacobiTheta₃ (n² * α)`.

Scaling and Poisson duality then transfer the torus statement to periodic configurations
`periodicConfig (n / δ) x` of fixed density `δ > 0` on `ℝ`.

Note on axioms: All results in this module — including Proposition 1.1
(`periodicThetaEnergy_equispaced_le`, `realGaussEnergy_equispaced_le`,
`circleThetaSum_max_minimized_iff_isEquispaced`, `realGaussSum_max_minimized_iff_isEquispaced`,
and `periodicConfig_max_minimized_iff_isEquispaced`) as well as the direct `n = 1` and `n = 2`
cases (`circleThetaSum_max_minimized_fin_one`, `circleThetaSum_max_minimized_fin_two`, and
`periodicConfig_max_minimized_fin_two`) — are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), via `AddCircle.cohnKumar_periodicThetaEnergy_le`
in `PaperLib.Analysis.Fourier.UniversalOptimality`.

## Main declarations

* `Papers.arxiv_2305_01532.realGaussEnergy`,
  `Papers.arxiv_2305_01532.realGaussEnergy_eq_periodicThetaEnergy`:
  periodic Gaussian interaction energy and its Poisson-dual identification with
  `AddCircle.periodicThetaEnergy`.
* `Papers.arxiv_2305_01532.periodicThetaEnergy_equispaced_le`,
  `Papers.arxiv_2305_01532.realGaussEnergy_equispaced_le`:
  Cohn–Kumar energy lower bound and unique equispaced equality characterization.
* `Papers.arxiv_2305_01532.periodicThetaEnergy_le_maxCircleThetaSum`:
  average-by-maximum inequality on `UnitAddCircle`.
* `Papers.arxiv_2305_01532.maxCircleThetaSum_equispaced_eq_energy`:
  sharpness of the energy-by-maximum bound on equispaced configurations.
* `Papers.arxiv_2305_01532.circleThetaSum_max_minimized_iff_isEquispaced`:
  torus polarization minimization theorem.
* `Papers.arxiv_2305_01532.realGaussSum_max_minimized_iff_isEquispaced`,
  `Papers.arxiv_2305_01532.periodicConfig_max_minimized_iff_isEquispaced`:
  real-line fixed-density polarization minimization theorems.
* `Papers.arxiv_2305_01532.circleThetaSum_max_minimized_fin_one`,
  `Papers.arxiv_2305_01532.circleThetaSum_max_minimized_fin_two`,
  `Papers.arxiv_2305_01532.periodicConfig_max_minimized_fin_two`:
  unconditional `n = 1` and `n = 2` theorems under standard Lean axioms.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 1, Proposition 1.1 (`polarization_final_arxiv.tex:114-122`):
    `periodicConfig_max_minimized_iff_isEquispaced`,
    `realGaussSum_max_minimized_iff_isEquispaced`,
    `circleThetaSum_max_minimized_iff_isEquispaced`.
  * Section 4 (`polarization_final_arxiv.tex:341-394`):
    * Eq. (4.2) (`polarization_final_arxiv.tex:356`): `realGaussEnergy`,
      `realGaussEnergy_eq_periodicThetaEnergy`.
    * Eq. (4.4) (`polarization_final_arxiv.tex:365`): `realGaussEnergy_equispaced_le`,
      `periodicThetaEnergy_equispaced_le`.
    * Eq. (4.1) (`polarization_final_arxiv.tex:347`): `periodicThetaEnergy_le_maxCircleThetaSum`.
    * Eq. (4.5) (`polarization_final_arxiv.tex:375`): `maxCircleThetaSum_equispaced_eq_energy`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_01532

open Complex MeasureTheory Real

/-! ### Ingredient 1: Periodic Gaussian Interaction Energy and Universal Optimality -/

/-- Periodic Gaussian interaction energy of an `n`-point configuration on `ℝ` with dual
Gaussian potential `α⁻¹/² * φ_{1/α}`. -/
def realGaussEnergy (α : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, ∑' ℓ : ℤ,
    (1 / Real.sqrt α) * phiGauss (1 / α) ((ℓ : ℝ) + x j - x k)

/-- Definitional expansion of `realGaussEnergy`. -/
theorem realGaussEnergy_def (α : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    realGaussEnergy α x = (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, ∑' ℓ : ℤ,
      (1 / Real.sqrt α) * phiGauss (1 / α) ((ℓ : ℝ) + x j - x k) := by
  rfl

/-- Identification of the periodic Gaussian interaction energy with `AddCircle.periodicThetaEnergy`
via Poisson summation (`0 < α`). -/
theorem realGaussEnergy_eq_periodicThetaEnergy {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    realGaussEnergy α x =
      AddCircle.periodicThetaEnergy α (fun j ↦ (x j : UnitAddCircle)) := by
  rw [realGaussEnergy_def, AddCircle.periodicThetaEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tsum_mul_left]
  have htsum :
      (∑' ℓ : ℤ, phiGauss (1 / α) ((ℓ : ℝ) + x j - x k)) =
        Real.periodicGaussian (1 / α) (x j - x k) := by
    rw [Real.periodicGaussian_def, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun ℓ ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, phiGauss_def]
    congr 1
    ring
  rw [htsum, ← Real.periodicTheta_eq_periodicGaussian_inv hα, ← AddCircle.periodicTheta_coe]
  simp only [QuotientAddGroup.mk_sub]

/-- Exact energy value of an equispaced configuration in `realGaussEnergy` (`0 < α`, `0 < n`). -/
theorem realGaussEnergy_equispaced_eq {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) :
    realGaussEnergy α x = (n : ℝ) * Real.jacobiTheta₃ ((n : ℝ) ^ 2 * α) := by
  rw [realGaussEnergy_eq_periodicThetaEnergy hα,
    AddCircle.periodicThetaEnergy_eq_of_isEquispaced α hn hx,
    AddCircle.sum_periodicTheta_equispaced_zero hα hn]

private theorem realGrid_coe_eq (n : ℕ) :
    (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) =
      (fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle)) := by
  ext j
  rw [realGrid_def]

/-- Cohn–Kumar universal optimality on `UnitAddCircle` formulated with `realGrid n`: for `0 < α`
and `0 < n`, the equispaced grid minimizes `AddCircle.periodicThetaEnergy α`, with equality if
and only if the configuration is equispaced. -/
theorem periodicThetaEnergy_equispaced_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    AddCircle.periodicThetaEnergy α (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
      AddCircle.periodicThetaEnergy α x ∧
    (AddCircle.periodicThetaEnergy α x =
      AddCircle.periodicThetaEnergy α (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) := by
  rw [realGrid_coe_eq]
  exact AddCircle.cohnKumar_periodicThetaEnergy_le hα hn x

/-- Cohn–Kumar universal optimality for `realGaussEnergy`: for `0 < α` and `0 < n`, `realGrid n`
minimizes `realGaussEnergy α`, with equality if and only if the projected configuration on
`UnitAddCircle` is equispaced. -/
theorem realGaussEnergy_equispaced_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) :
    realGaussEnergy α (realGrid n) ≤ realGaussEnergy α x ∧
    (realGaussEnergy α x = realGaussEnergy α (realGrid n) ↔
      AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  rw [realGaussEnergy_eq_periodicThetaEnergy hα (realGrid n),
    realGaussEnergy_eq_periodicThetaEnergy hα x]
  exact periodicThetaEnergy_equispaced_le hα hn (fun j ↦ (x j : UnitAddCircle))

/-! ### Ingredient 2: Average-by-Maximum Inequality on `UnitAddCircle` -/

/-- The periodic theta energy of an `n`-point configuration (`0 < n`, `0 < α`) is bounded above
by the maximum of `circleThetaSum α x`. -/
theorem periodicThetaEnergy_le_maxCircleThetaSum {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddCircle) :
    AddCircle.periodicThetaEnergy α x ≤ maxCircleThetaSum α x := by
  rw [AddCircle.periodicThetaEnergy_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum :
      ∑ j : Fin n, ∑ k : Fin n, AddCircle.periodicTheta α (x j - x k) ≤
        ∑ _j : Fin n, maxCircleThetaSum α x := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← circleThetaSum_def]
    exact le_maxCircleThetaSum hα x (x j)
  calc
    (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, AddCircle.periodicTheta α (x j - x k)
        ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, maxCircleThetaSum α x :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * maxCircleThetaSum α x) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = maxCircleThetaSum α x := inv_mul_cancel_left₀ hn_pos.ne' _

/-! ### Ingredient 3: Sharpness on Equispaced Configurations -/

/-- On an equispaced configuration `x` (`0 < α`, `0 < n`), the maximum of `circleThetaSum α x`
equals the periodic theta energy `AddCircle.periodicThetaEnergy α x`. -/
theorem maxCircleThetaSum_equispaced_eq_energy {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {x : Fin n → UnitAddCircle} (hx : AddCircle.IsEquispaced x) :
    maxCircleThetaSum α x = AddCircle.periodicThetaEnergy α x := by
  rw [maxCircleThetaSum_equispaced_eq hα hn hx,
    AddCircle.periodicThetaEnergy_eq_of_isEquispaced α hn hx,
    AddCircle.sum_periodicTheta_equispaced_zero hα hn]

/-! ### Torus and Real-Line Maximal Polarization Theorems -/

private theorem circleThetaSum_max_minimized_of_energy {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 0 < n) (x : Fin n → UnitAddCircle)
    (hEnergy :
      AddCircle.periodicThetaEnergy α (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
        AddCircle.periodicThetaEnergy α x ∧
      (AddCircle.periodicThetaEnergy α x =
        AddCircle.periodicThetaEnergy α (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
          AddCircle.IsEquispaced x)) :
    maxCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ≤ maxCircleThetaSum α x ∧
    (maxCircleThetaSum α x = maxCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
      AddCircle.IsEquispaced x) := by
  let x₀ : Fin n → UnitAddCircle := fun j ↦ (realGrid n j : UnitAddCircle)
  have hx₀ : AddCircle.IsEquispaced x₀ := by
    rw [show x₀ = fun j : Fin n ↦ (((j : ℝ) / n : ℝ) : UnitAddCircle) from realGrid_coe_eq n]
    exact AddCircle.isEquispaced_grid n
  have hsharp : maxCircleThetaSum α x₀ = AddCircle.periodicThetaEnergy α x₀ :=
    maxCircleThetaSum_equispaced_eq_energy hα hn hx₀
  have hle : maxCircleThetaSum α x₀ ≤ maxCircleThetaSum α x :=
    calc
      maxCircleThetaSum α x₀ = AddCircle.periodicThetaEnergy α x₀ := hsharp
      _ ≤ AddCircle.periodicThetaEnergy α x := hEnergy.1
      _ ≤ maxCircleThetaSum α x := periodicThetaEnergy_le_maxCircleThetaSum hα hn x
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hE_eq : AddCircle.periodicThetaEnergy α x = AddCircle.periodicThetaEnergy α x₀ := by
      refine le_antisymm ?_ hEnergy.1
      calc
        AddCircle.periodicThetaEnergy α x ≤ maxCircleThetaSum α x :=
          periodicThetaEnergy_le_maxCircleThetaSum hα hn x
        _ = maxCircleThetaSum α x₀ := heq
        _ = AddCircle.periodicThetaEnergy α x₀ := hsharp
    exact hEnergy.2.mp hE_eq
  · rw [maxCircleThetaSum_equispaced_eq hα hn hx, maxCircleThetaSum_equispaced_eq hα hn hx₀]

/-- Minimization of maximal polarization on `UnitAddCircle`: for `0 < α` and `0 < n`,
`maxCircleThetaSum α x` is minimized by the equispaced configuration `realGrid n`, with
equality if and only if `x` is equispaced. -/
theorem circleThetaSum_max_minimized_iff_isEquispaced {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 0 < n) (x : Fin n → UnitAddCircle) :
    maxCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ≤ maxCircleThetaSum α x ∧
    (maxCircleThetaSum α x = maxCircleThetaSum α (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
      AddCircle.IsEquispaced x) :=
  circleThetaSum_max_minimized_of_energy hα hn x (periodicThetaEnergy_equispaced_le hα hn x)

private theorem maxRealGaussSum_minimized_of_circle {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hcircle :
      maxCircleThetaSum (1 / (α * ((n : ℝ) / δ) ^ 2))
        (fun j ↦ (realGrid n j : UnitAddCircle)) ≤
      maxCircleThetaSum (1 / (α * ((n : ℝ) / δ) ^ 2))
        (fun j ↦ (x j : UnitAddCircle)) ∧
      (maxCircleThetaSum (1 / (α * ((n : ℝ) / δ) ^ 2))
        (fun j ↦ (x j : UnitAddCircle)) =
      maxCircleThetaSum (1 / (α * ((n : ℝ) / δ) ^ 2))
        (fun j ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle)))) :
    maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * realGrid n j) ≤
      maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * x j) ∧
    (maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * x j) =
      maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * realGrid n j) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hP : 0 < (n : ℝ) / δ := div_pos (Nat.cast_pos.mpr hn) hδ
  have hc : 0 < 1 / (((n : ℝ) / δ) * Real.sqrt α) := by positivity
  have hcancel (z : Fin n → ℝ) :
      (fun j ↦ ((((n : ℝ) / δ) * z j) / ((n : ℝ) / δ) : UnitAddCircle)) =
        fun j ↦ (z j : UnitAddCircle) := by
    ext j
    rw [mul_div_cancel_left₀ _ hP.ne']
  rw [maxRealGaussSum_eq_mul_maxCircleThetaSum hP hα,
    maxRealGaussSum_eq_mul_maxCircleThetaSum hP hα,
    hcancel (realGrid n), hcancel x]
  refine ⟨mul_le_mul_of_nonneg_left hcircle.1 hc.le, ?_⟩
  rw [mul_right_inj' hc.ne']
  exact hcircle.2

private theorem sSup_periodicConfig_eq_maxRealGaussSum {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx_mem : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1)
    (hx_inj : Function.Injective x) :
    sSup (Set.range fun y ↦ ∑' γ : periodicConfig ((n : ℝ) / δ) x, phiGauss α (y - γ)) =
      maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * x j) := by
  have hP : 0 < (n : ℝ) / δ := div_pos (Nat.cast_pos.mpr hn) hδ
  rw [maxRealGaussSum_def]
  simp_rw [tsum_periodicConfig_eq_realGaussSum hP hα hx_mem hx_inj]

/-- Minimization of maximal polarization for indexed periodic Gaussian sums `maxRealGaussSum`
of fixed density `δ > 0` (`0 < α`, `0 < n`). -/
theorem realGaussSum_max_minimized_iff_isEquispaced {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * realGrid n j) ≤
      maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * x j) ∧
    (maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * x j) =
      maxRealGaussSum ((n : ℝ) / δ) α (fun j ↦ ((n : ℝ) / δ) * realGrid n j) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hP : 0 < (n : ℝ) / δ := div_pos (Nat.cast_pos.mpr hn) hδ
  have hα' : 0 < 1 / (α * ((n : ℝ) / δ) ^ 2) := by positivity
  exact maxRealGaussSum_minimized_of_circle hδ hα hn x
    (circleThetaSum_max_minimized_iff_isEquispaced hα' hn (fun j ↦ (x j : UnitAddCircle)))

/-- Minimization of maximal polarization over periodic configurations `periodicConfig (n / δ) x`
of fixed density `δ > 0` (`0 < α`, `0 < n`), for distinct base points `x j ∈ [0, 1)`. -/
theorem periodicConfig_max_minimized_iff_isEquispaced {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx_mem : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1)
    (hx_inj : Function.Injective x) :
    sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((n : ℝ) / δ) (realGrid n), phiGauss α (y - γ)) ≤
      sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((n : ℝ) / δ) x, phiGauss α (y - γ)) ∧
    (sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((n : ℝ) / δ) x, phiGauss α (y - γ)) =
      sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((n : ℝ) / δ) (realGrid n), phiGauss α (y - γ)) ↔
      AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  rw [sSup_periodicConfig_eq_maxRealGaussSum hδ hα hn (realGrid_mem_Ico hn)
      (realGrid_injective n),
    sSup_periodicConfig_eq_maxRealGaussSum hδ hα hn hx_mem hx_inj]
  exact realGaussSum_max_minimized_iff_isEquispaced hδ hα hn x

/-! ### Unconditional `n = 1` and `n = 2` Base Cases Under Standard Lean Axioms -/

/-- Unconditional `n = 1` torus maximal polarization bound proved under standard Lean axioms
from `AddCircle.periodicThetaEnergy_fin_one_eq`. -/
theorem circleThetaSum_max_minimized_fin_one {α : ℝ} (hα : 0 < α)
    (x : Fin 1 → UnitAddCircle) :
    maxCircleThetaSum α (fun j ↦ (realGrid 1 j : UnitAddCircle)) ≤ maxCircleThetaSum α x ∧
    (maxCircleThetaSum α x = maxCircleThetaSum α (fun j ↦ (realGrid 1 j : UnitAddCircle)) ↔
      AddCircle.IsEquispaced x) := by
  refine circleThetaSum_max_minimized_of_energy hα one_pos x ?_
  rw [AddCircle.periodicThetaEnergy_fin_one_eq α x,
    AddCircle.periodicThetaEnergy_fin_one_eq α (fun j ↦ (realGrid 1 j : UnitAddCircle))]
  exact ⟨le_rfl, ⟨fun _ ↦ AddCircle.isEquispaced_fin_one x, fun _ ↦ rfl⟩⟩

/-- Unconditional `n = 2` torus maximal polarization theorem proved under standard Lean axioms
from `AddCircle.periodicThetaEnergy_fin_two_le`. -/
theorem circleThetaSum_max_minimized_fin_two {α : ℝ} (hα : 0 < α)
    (x : Fin 2 → UnitAddCircle) :
    maxCircleThetaSum α (fun j ↦ (realGrid 2 j : UnitAddCircle)) ≤ maxCircleThetaSum α x ∧
    (maxCircleThetaSum α x = maxCircleThetaSum α (fun j ↦ (realGrid 2 j : UnitAddCircle)) ↔
      AddCircle.IsEquispaced x) := by
  refine circleThetaSum_max_minimized_of_energy hα (by omega) x ?_
  rw [realGrid_coe_eq 2]
  exact AddCircle.periodicThetaEnergy_fin_two_le hα x

/-- Unconditional `n = 2` fixed-density real-line maximal polarization theorem proved under
standard Lean axioms from `AddCircle.periodicThetaEnergy_fin_two_le`. -/
theorem periodicConfig_max_minimized_fin_two {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {x : Fin 2 → ℝ} (hx_mem : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1) (hx_inj : Function.Injective x) :
    sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) (realGrid 2), phiGauss α (y - γ)) ≤
      sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) x, phiGauss α (y - γ)) ∧
    (sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) x, phiGauss α (y - γ)) =
      sSup (Set.range fun y ↦
        ∑' γ : periodicConfig ((2 : ℝ) / δ) (realGrid 2), phiGauss α (y - γ)) ↔
      AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hn : (0 : ℕ) < 2 := by omega
  have hα' : 0 < 1 / (α * (((2 : ℕ) : ℝ) / δ) ^ 2) := by positivity
  have h2 : (((2 : ℕ) : ℝ) / δ) = (2 : ℝ) / δ := by norm_num
  rw [← h2,
    sSup_periodicConfig_eq_maxRealGaussSum hδ hα hn (realGrid_mem_Ico hn)
      (realGrid_injective 2),
    sSup_periodicConfig_eq_maxRealGaussSum hδ hα hn hx_mem hx_inj]
  exact maxRealGaussSum_minimized_of_circle hδ hα hn x
    (circleThetaSum_max_minimized_fin_two hα' (fun j ↦ (x j : UnitAddCircle)))

end Papers.arxiv_2305_01532

end
end
