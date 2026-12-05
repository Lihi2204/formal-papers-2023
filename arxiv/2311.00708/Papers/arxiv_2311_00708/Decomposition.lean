module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLine
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Two-Step Minimization Decomposition for 1D Sobolev Embeddings with Bounded Potential

Formalizes Sections 1 and 2 of Vina Apriliani, Masato Kimura, and Hiroshi Ohtsuka,
*Two-step minimization approach to Sobolev-type inequality with bounded potential in 1D*
(`arXiv:2311.00708`), on the canonical Hilbert Sobolev space
`TauCeti.W1p (volume : Measure ℝ) (⊤ : Opens ℝ) 2`.

## Main declarations

* **Bounded positive potentials (`\eqref{bddV}`)**:
  `Papers.arxiv_2311_00708.IsBoundedPotential`,
  `Papers.arxiv_2311_00708.isBoundedPotential_def`,
  `Papers.arxiv_2311_00708.isBoundedPotential_iff`,
  `Papers.arxiv_2311_00708.IsBoundedPotential.const`,
  `Papers.arxiv_2311_00708.IsBoundedPotential.comp_neg`.
* **Potential inner product, energy, norm, and coercive bilinear form**:
  `Papers.arxiv_2311_00708.potentialInner`, `Papers.arxiv_2311_00708.potentialEnergy`,
  `Papers.arxiv_2311_00708.potentialNorm`, `Papers.arxiv_2311_00708.potentialBilin`,
  `Papers.arxiv_2311_00708.isCoercive_potentialBilin`,
  `Papers.arxiv_2311_00708.min_one_mul_norm_sq_le_potentialEnergy`,
  `Papers.arxiv_2311_00708.potentialEnergy_le_max_one_mul_norm_sq`.
* **Rayleigh quotient, Sobolev minimum constant, and best constant (`\eqref{rq}`–`\eqref{MV}`)**:
  `Papers.arxiv_2311_00708.rayleighQuotient`, `Papers.arxiv_2311_00708.sobolevMinConst`,
  `Papers.arxiv_2311_00708.two_mul_sqrt_v₀_le_sobolevMinConst`,
  `Papers.arxiv_2311_00708.realLineSupNorm_le_inv_sqrt_sobolevMinConst_mul_potentialNorm`,
  `Papers.arxiv_2311_00708.sobolevMinConst_best_constant_iff`,
  `Papers.arxiv_2311_00708.sobolevMinimizers`.
* **Admissible sets and decomposition principle (`\eqref{infF}`)**:
  `Papers.arxiv_2311_00708.admissibleAt`, `Papers.arxiv_2311_00708.firstMinValue`,
  `Papers.arxiv_2311_00708.sobolevMinConst_eq_sInf_range_firstMinValue`.
* **Constant-potential benchmark**:
  `Papers.arxiv_2311_00708.sobolevMinConst_const_one`,
  `Papers.arxiv_2311_00708.realLineExp_zero_one_mem_sobolevMinimizers_const_one`.

## Source correspondence

* `arXiv:2311.00708`, Section 1 (Introduction) and Section 2:
  `\eqref{bddV}`, `\eqref{rq}`, `\eqref{mV}`, `\eqref{MV}`, `\eqref{So-ineq-inhom}`,
  and Proposition `\label{decomposition}` (`\eqref{infF}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.W1p
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2311_00708

/-! ### Bounded positive potentials `\eqref{bddV}` -/

/-- Bounded positive potential hypothesis `\eqref{bddV}`: `V ∈ L^∞(ℝ)` with `0 < v₀ ≤ V(x) ≤ v₁`
almost everywhere on `ℝ`. -/
def IsBoundedPotential (V : ℝ → ℝ) (v₀ v₁ : ℝ) : Prop :=
  MemLp V ⊤ (volume : Measure ℝ) ∧ 0 < v₀ ∧ ∀ᵐ x ∂(volume : Measure ℝ), v₀ ≤ V x ∧ V x ≤ v₁

/-- Definitional formula for `IsBoundedPotential`. -/
theorem isBoundedPotential_def (V : ℝ → ℝ) (v₀ v₁ : ℝ) :
    IsBoundedPotential V v₀ v₁ =
      (MemLp V ⊤ (volume : Measure ℝ) ∧ 0 < v₀ ∧
        ∀ᵐ x ∂(volume : Measure ℝ), v₀ ≤ V x ∧ V x ≤ v₁) := by rfl

/-- Characterization of `IsBoundedPotential`. -/
@[simp, grind =]
theorem isBoundedPotential_iff (V : ℝ → ℝ) (v₀ v₁ : ℝ) :
    IsBoundedPotential V v₀ v₁ ↔
      MemLp V ⊤ (volume : Measure ℝ) ∧ 0 < v₀ ∧
        ∀ᵐ x ∂(volume : Measure ℝ), v₀ ≤ V x ∧ V x ≤ v₁ := by rfl

namespace IsBoundedPotential

variable {V : ℝ → ℝ} {v₀ v₁ : ℝ}

/-- The `L^∞(ℝ)` membership component of `IsBoundedPotential`. -/
theorem memLp (hV : IsBoundedPotential V v₀ v₁) : MemLp V ⊤ (volume : Measure ℝ) := hV.1

/-- The `a.e.` strong measurability of a bounded potential. -/
theorem aestronglyMeasurable (hV : IsBoundedPotential V v₀ v₁) :
    AEStronglyMeasurable V (volume : Measure ℝ) :=
  hV.1.aestronglyMeasurable

/-- Positivity of the lower bound `v₀` in `IsBoundedPotential`. -/
theorem v₀_pos (hV : IsBoundedPotential V v₀ v₁) : 0 < v₀ := hV.2.1

/-- Almost everywhere pointwise two-sided bounds `v₀ ≤ V x ≤ v₁`. -/
theorem ae_le (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂(volume : Measure ℝ), v₀ ≤ V x ∧ V x ≤ v₁ := hV.2.2

/-- Almost everywhere lower bound `v₀ ≤ V x`. -/
theorem ae_v₀_le (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂(volume : Measure ℝ), v₀ ≤ V x :=
  hV.ae_le.mono fun _ hx ↦ hx.1

/-- Almost everywhere upper bound `V x ≤ v₁`. -/
theorem ae_le_v₁ (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂(volume : Measure ℝ), V x ≤ v₁ :=
  hV.ae_le.mono fun _ hx ↦ hx.2

/-- Almost everywhere strict positivity `0 < V x`. -/
theorem ae_pos (hV : IsBoundedPotential V v₀ v₁) : ∀ᵐ x ∂(volume : Measure ℝ), 0 < V x :=
  hV.ae_v₀_le.mono fun _ hx ↦ hV.v₀_pos.trans_le hx

/-- Almost everywhere nonnegativity `0 ≤ V x`. -/
theorem ae_nonneg (hV : IsBoundedPotential V v₀ v₁) : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ V x :=
  hV.ae_pos.mono fun _ hx ↦ hx.le

/-- Order comparison `v₀ ≤ v₁` between the lower and upper potential bounds. -/
theorem v₀_le_v₁ (hV : IsBoundedPotential V v₀ v₁) : v₀ ≤ v₁ := by
  obtain ⟨_, hx₀, hx₁⟩ := hV.ae_le.exists
  exact hx₀.trans hx₁

/-- Positivity of the upper bound `v₁`. -/
theorem v₁_pos (hV : IsBoundedPotential V v₀ v₁) : 0 < v₁ :=
  hV.v₀_pos.trans_le hV.v₀_le_v₁

/-- A positive constant function `fun _ ↦ c` satisfies `IsBoundedPotential (fun _ ↦ c) c c`. -/
theorem const {c : ℝ} (hc : 0 < c) : IsBoundedPotential (fun _ ↦ c) c c :=
  ⟨memLp_top_const c, hc, Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Reflection `x ↦ V (-x)` preserves `IsBoundedPotential`. -/
theorem comp_neg (hV : IsBoundedPotential V v₀ v₁) :
    IsBoundedPotential (fun x ↦ V (-x)) v₀ v₁ := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  refine ⟨hV.memLp.comp_measurePreserving hmp, hV.v₀_pos, ?_⟩
  exact hmp.quasiMeasurePreserving.ae hV.ae_le

end IsBoundedPotential

/-! ### Potential inner product, energy, norm, and coercivity -/

/-- Weighted `H¹(ℝ)` inner product `(u, v)_V := ∫ (u' v' + V u v) dx`. -/
def potentialInner (V : ℝ → ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) : ℝ :=
  ∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
    V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x

/-- Definitional formula for `potentialInner`. -/
theorem potentialInner_def (V : ℝ → ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u v =
      ∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
        V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x := by rfl

/-- Weighted quadratic energy functional `I(u; V) := (u, u)_V`. -/
def potentialEnergy (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) : ℝ :=
  potentialInner V u u

/-- Definitional formula for `potentialEnergy`. -/
theorem potentialEnergy_def (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V u = potentialInner V u u := by rfl

/-- Weighted Sobolev norm `‖u‖_V := √(I(u; V))`. -/
def potentialNorm (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) : ℝ :=
  Real.sqrt (potentialEnergy V u)

/-- Definitional formula for `potentialNorm`. -/
theorem potentialNorm_def (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialNorm V u = Real.sqrt (potentialEnergy V u) := by rfl

/-- The product of weak derivatives of two `H¹(ℝ)` functions is integrable on `ℝ`. -/
theorem integrable_h1DerivL_mul (u v : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x) volume :=
  (Lp.memLp (h1DerivL u)).integrable_mul (Lp.memLp (h1DerivL v))

/-- Under `IsBoundedPotential`, `V u v` is integrable on `ℝ` for all `u, v ∈ H¹(ℝ)`. -/
theorem integrable_potential_mul_h1ValueL {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) volume := by
  have huv : Integrable (fun x : ℝ ↦ (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) volume :=
    (Lp.memLp (h1ValueL u)).integrable_mul (Lp.memLp (h1ValueL v))
  have hbd : ∀ᵐ x ∂(volume : Measure ℝ), ‖V x‖ ≤ v₁ := by
    filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
    rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
    exact hx₁
  simpa only [mul_assoc] using huv.bdd_mul hV.aestronglyMeasurable hbd

/-- Under `IsBoundedPotential`, the integrand `u' v' + V u v` is integrable on `ℝ`. -/
theorem integrable_potentialInner {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) volume :=
  (integrable_h1DerivL_mul u v).add (integrable_potential_mul_h1ValueL hV u v)

/-- Split formula for `potentialInner` into derivative and potential integrals. -/
theorem potentialInner_eq_add {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u v =
      (∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x) +
        ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x := by
  rw [potentialInner_def, integral_add (integrable_h1DerivL_mul u v)
    (integrable_potential_mul_h1ValueL hV u v)]

/-- Split formula for `potentialEnergy` into squared derivative and weighted value integrals. -/
theorem potentialEnergy_eq_add {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V u =
      ‖h1DerivL u‖ ^ 2 + ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x ^ 2 := by
  rw [potentialEnergy_def, potentialInner_eq_add hV u u]
  congr 1
  · rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, sq]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring

/-- Symmetry of `potentialInner`. -/
theorem potentialInner_comm (V : ℝ → ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u v = potentialInner V v u := by
  rw [potentialInner_def, potentialInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

@[simp, grind =]
theorem potentialInner_zero_left (V : ℝ → ℝ) (v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V 0 v = 0 := by
  rw [potentialInner_def]
  have h0 : ∫ x : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
  refine (integral_congr_ae ?_).trans h0
  filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
  have hd : (h1DerivL (0 : W1p volume (⊤ : Opens ℝ) 2) : ℝ → ℝ) x = 0 := by
    rw [map_zero, hx, Pi.zero_apply]
  have hv : (h1ValueL (0 : W1p volume (⊤ : Opens ℝ) 2) : ℝ → ℝ) x = 0 := by
    rw [map_zero, hx, Pi.zero_apply]
  rw [hd, hv]
  ring

@[simp, grind =]
theorem potentialInner_zero_right (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u 0 = 0 := by
  rw [potentialInner_comm, potentialInner_zero_left]

@[simp, grind =]
theorem potentialEnergy_zero (V : ℝ → ℝ) : potentialEnergy V 0 = 0 :=
  potentialInner_zero_left V 0

@[simp, grind =]
theorem potentialNorm_zero (V : ℝ → ℝ) : potentialNorm V 0 = 0 := by
  rw [potentialNorm_def, potentialEnergy_zero, Real.sqrt_zero]

/-- Additivity in the first argument of `potentialInner`. -/
theorem potentialInner_add_left {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u₁ u₂ v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V (u₁ + u₂) v = potentialInner V u₁ v + potentialInner V u₂ v := by
  rw [potentialInner_def, potentialInner_def, potentialInner_def,
    ← integral_add (integrable_potentialInner hV u₁ v) (integrable_potentialInner hV u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (h1DerivL u₁) (h1DerivL u₂),
    Lp.coeFn_add (h1ValueL u₁) (h1ValueL u₂)] with x hdx hvx
  simp only [map_add, hdx, hvx, Pi.add_apply]
  ring

/-- Additivity in the second argument of `potentialInner`. -/
theorem potentialInner_add_right {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u v₁' v₂' : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u (v₁' + v₂') = potentialInner V u v₁' + potentialInner V u v₂' := by
  rw [potentialInner_comm, potentialInner_add_left hV, potentialInner_comm V u v₁',
    potentialInner_comm V u v₂']

/-- Scalar homogeneity in the first argument of `potentialInner`. -/
theorem potentialInner_smul_left (V : ℝ → ℝ) (c : ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V (c • u) v = c * potentialInner V u v := by
  rw [potentialInner_def, potentialInner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (h1DerivL u), Lp.coeFn_smul c (h1ValueL u)] with x hdx hvx
  simp only [map_smul, hdx, hvx, Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity in the second argument of `potentialInner`. -/
theorem potentialInner_smul_right (V : ℝ → ℝ) (c : ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u (c • v) = c * potentialInner V u v := by
  rw [potentialInner_comm, potentialInner_smul_left, potentialInner_comm]

@[simp, grind =]
theorem potentialInner_neg_left (V : ℝ → ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V (-u) v = -potentialInner V u v := by
  rw [← neg_one_smul ℝ u, potentialInner_smul_left, neg_one_mul]

@[simp, grind =]
theorem potentialInner_neg_right (V : ℝ → ℝ) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V u (-v) = -potentialInner V u v := by
  rw [potentialInner_comm, potentialInner_neg_left, potentialInner_comm]

@[simp, grind =]
theorem potentialEnergy_smul (V : ℝ → ℝ) (c : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V (c • u) = c ^ 2 * potentialEnergy V u := by
  rw [potentialEnergy_def, potentialInner_smul_left, potentialInner_smul_right,
    ← potentialEnergy_def, sq]
  ring

@[simp, grind =]
theorem potentialEnergy_neg (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V (-u) = potentialEnergy V u := by
  rw [← neg_one_smul ℝ u, potentialEnergy_smul]
  norm_num

@[simp, grind =]
theorem potentialNorm_smul (V : ℝ → ℝ) (c : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialNorm V (c • u) = |c| * potentialNorm V u := by
  rw [potentialNorm_def, potentialEnergy_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← potentialNorm_def]

@[simp, grind =]
theorem potentialNorm_neg (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialNorm V (-u) = potentialNorm V u := by
  rw [potentialNorm_def, potentialEnergy_neg, ← potentialNorm_def]

/-- Lower bound `v₀ * ‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2 ≤ potentialEnergy V u`. -/
theorem v₀_mul_norm_value_sq_add_norm_deriv_sq_le {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u : W1p volume (⊤ : Opens ℝ) 2) :
    v₀ * ‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2 ≤ potentialEnergy V u := by
  rw [potentialEnergy_eq_add hV u]
  have hv_int : Integrable (fun x : ℝ ↦ v₀ * ‖(h1ValueL u : ℝ → ℝ) x‖ ^ 2) volume :=
    (Lp.memLp (h1ValueL u)).norm.integrable_sq.const_mul v₀
  have hV_int : Integrable (fun x : ℝ ↦ V x * (h1ValueL u : ℝ → ℝ) x ^ 2) volume := by
    refine (integrable_potential_mul_h1ValueL hV u u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hle : v₀ * ‖h1ValueL u‖ ^ 2 ≤ ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u), ← integral_const_mul]
    refine integral_mono_ae hv_int hV_int ?_
    filter_upwards [hV.ae_v₀_le] with x hx
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  linarith

/-- Nonnegativity of `potentialEnergy V u` under `IsBoundedPotential`. -/
theorem potentialEnergy_nonneg {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : 0 ≤ potentialEnergy V u := by
  have h0 : 0 ≤ v₀ * ‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2 := by
    have hv := hV.v₀_pos.le
    positivity
  exact h0.trans (v₀_mul_norm_value_sq_add_norm_deriv_sq_le hV u)

/-- Nonnegativity of `potentialNorm V u`. -/
theorem potentialNorm_nonneg (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    0 ≤ potentialNorm V u :=
  Real.sqrt_nonneg _

/-- Identity `(potentialNorm V u) ^ 2 = potentialEnergy V u` under `IsBoundedPotential`. -/
theorem potentialNorm_sq {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    (potentialNorm V u) ^ 2 = potentialEnergy V u :=
  Real.sq_sqrt (potentialEnergy_nonneg hV u)

/-- Identity `potentialEnergy V u = (potentialNorm V u) ^ 2` under `IsBoundedPotential`. -/
theorem potentialEnergy_eq_potentialNorm_sq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V u = (potentialNorm V u) ^ 2 :=
  (potentialNorm_sq hV u).symm

/-- Lower norm-equivalence bound `min 1 v₀ * ‖u‖ ^ 2 ≤ potentialEnergy V u`. -/
theorem min_one_mul_norm_sq_le_potentialEnergy {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u : W1p volume (⊤ : Opens ℝ) 2) :
    min 1 v₀ * ‖u‖ ^ 2 ≤ potentialEnergy V u := by
  rw [norm_sq_h1_eq u, mul_add]
  have h1 : min 1 v₀ * ‖h1ValueL u‖ ^ 2 ≤ v₀ * ‖h1ValueL u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right 1 v₀) (sq_nonneg _)
  have h2 : min 1 v₀ * ‖h1DerivL u‖ ^ 2 ≤ 1 * ‖h1DerivL u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left 1 v₀) (sq_nonneg _)
  linarith [v₀_mul_norm_value_sq_add_norm_deriv_sq_le hV u]

/-- Upper norm-equivalence bound `potentialEnergy V u ≤ max 1 v₁ * ‖u‖ ^ 2`. -/
theorem potentialEnergy_le_max_one_mul_norm_sq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u : W1p volume (⊤ : Opens ℝ) 2) :
    potentialEnergy V u ≤ max 1 v₁ * ‖u‖ ^ 2 := by
  rw [potentialEnergy_eq_add hV u, norm_sq_h1_eq u, mul_add]
  have hV_int : Integrable (fun x : ℝ ↦ V x * (h1ValueL u : ℝ → ℝ) x ^ 2) volume := by
    refine (integrable_potential_mul_h1ValueL hV u u).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hv₁_int : Integrable (fun x : ℝ ↦ v₁ * ‖(h1ValueL u : ℝ → ℝ) x‖ ^ 2) volume :=
    (Lp.memLp (h1ValueL u)).norm.integrable_sq.const_mul v₁
  have hle : ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x ^ 2 ≤ v₁ * ‖h1ValueL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u), ← integral_const_mul]
    refine integral_mono_ae hV_int hv₁_int ?_
    filter_upwards [hV.ae_le_v₁] with x hx
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have h1 : v₁ * ‖h1ValueL u‖ ^ 2 ≤ max 1 v₁ * ‖h1ValueL u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right 1 v₁) (sq_nonneg _)
  have h2 : ‖h1DerivL u‖ ^ 2 ≤ max 1 v₁ * ‖h1DerivL u‖ ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 v₁) (sq_nonneg _)
  linarith

/-- Definiteness of `potentialEnergy`: `potentialEnergy V u = 0 ↔ u = 0`. -/
theorem potentialEnergy_eq_zero_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : potentialEnergy V u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hmin_pos : 0 < min 1 v₀ := lt_min zero_lt_one hV.v₀_pos
  have hle : min 1 v₀ * ‖u‖ ^ 2 ≤ 0 := h ▸ min_one_mul_norm_sq_le_potentialEnergy hV u
  have hsq : ‖u‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Strict positivity characterization `0 < potentialEnergy V u ↔ u ≠ 0`. -/
theorem potentialEnergy_pos_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : 0 < potentialEnergy V u ↔ u ≠ 0 := by
  rw [← not_iff_not, not_lt, not_ne_iff]
  exact ⟨fun h ↦ (potentialEnergy_eq_zero_iff hV u).mp
    (le_antisymm h (potentialEnergy_nonneg hV u)), fun h ↦ by simp [h]⟩

/-- Definiteness of `potentialNorm`: `potentialNorm V u = 0 ↔ u = 0`. -/
theorem potentialNorm_eq_zero_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : potentialNorm V u = 0 ↔ u = 0 := by
  rw [potentialNorm_def, Real.sqrt_eq_zero (potentialEnergy_nonneg hV u),
    potentialEnergy_eq_zero_iff hV u]

/-- Strict positivity characterization `0 < potentialNorm V u ↔ u ≠ 0`. -/
theorem potentialNorm_pos_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : 0 < potentialNorm V u ↔ u ≠ 0 := by
  rw [potentialNorm_def, Real.sqrt_pos, potentialEnergy_pos_iff hV u]

private theorem abs_potentialInner_le {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u v : W1p volume (⊤ : Opens ℝ) 2) :
    |potentialInner V u v| ≤ max 1 v₁ * ‖u‖ * ‖v‖ := by
  rw [potentialInner_eq_add hV u v]
  have hd_le : |∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x| ≤
      ‖h1DerivL u‖ * ‖h1DerivL v‖ := by
    have hinner : ∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x =
        ⟪h1DerivL u, h1DerivL v⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    exact abs_real_inner_le_norm (h1DerivL u) (h1DerivL v)
  have hv_le : |∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x| ≤
      v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) := by
    calc |∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x|
        ≤ ∫ x : ℝ, |V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (fun x ↦ V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x)
      _ ≤ ∫ x : ℝ, v₁ * |(h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x| := by
          refine integral_mono_ae (integrable_potential_mul_h1ValueL hV u v).abs
            (((Lp.memLp (h1ValueL u)).integrable_mul (Lp.memLp (h1ValueL v))).abs.const_mul v₁)
            ?_
          filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
          have hV0 : 0 ≤ V x := hV.v₀_pos.le.trans hx₀
          rw [mul_assoc, abs_mul, abs_of_nonneg hV0]
          exact mul_le_mul_of_nonneg_right hx₁ (abs_nonneg _)
      _ = v₁ * ∫ x : ℝ, |(h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x| :=
          integral_const_mul _ _
      _ ≤ v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hV.v₁_pos.le
          have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq
            (Lp.memLp (h1ValueL u)).norm (Lp.memLp (h1ValueL v)).norm
          have hsq_int : (∫ x : ℝ, |(h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x|) ^ 2 ≤
              (‖h1ValueL u‖ * ‖h1ValueL v‖) ^ 2 := by
            rw [Lp.integral_norm_sq_eq_norm_sq (h1ValueL u),
              Lp.integral_norm_sq_eq_norm_sq (h1ValueL v)] at hcs
            rw [mul_pow]
            simpa only [Real.norm_eq_abs, abs_mul] using hcs
          exact (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).mp hsq_int
  have hcs2 : ‖h1DerivL u‖ * ‖h1DerivL v‖ + ‖h1ValueL u‖ * ‖h1ValueL v‖ ≤ ‖u‖ * ‖v‖ := by
    have hsq : (‖h1DerivL u‖ * ‖h1DerivL v‖ + ‖h1ValueL u‖ * ‖h1ValueL v‖) ^ 2 ≤
        (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, norm_sq_h1_eq u, norm_sq_h1_eq v]
      nlinarith [sq_nonneg (‖h1DerivL u‖ * ‖h1ValueL v‖ - ‖h1ValueL u‖ * ‖h1DerivL v‖)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hd_mul : ‖h1DerivL u‖ * ‖h1DerivL v‖ ≤ max 1 v₁ * (‖h1DerivL u‖ * ‖h1DerivL v‖) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 v₁)
      (by positivity : 0 ≤ ‖h1DerivL u‖ * ‖h1DerivL v‖)
  have hv_mul : v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) ≤
      max 1 v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) :=
    mul_le_mul_of_nonneg_right (le_max_right 1 v₁) (by positivity)
  calc |((∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x) +
          ∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x)|
      ≤ |∫ x : ℝ, (h1DerivL u : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x| +
          |∫ x : ℝ, V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x| := abs_add_le _ _
    _ ≤ ‖h1DerivL u‖ * ‖h1DerivL v‖ + v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) := add_le_add hd_le hv_le
    _ ≤ max 1 v₁ * (‖h1DerivL u‖ * ‖h1DerivL v‖) +
          max 1 v₁ * (‖h1ValueL u‖ * ‖h1ValueL v‖) := add_le_add hd_mul hv_mul
    _ = max 1 v₁ * (‖h1DerivL u‖ * ‖h1DerivL v‖ + ‖h1ValueL u‖ * ‖h1ValueL v‖) := by ring
    _ ≤ max 1 v₁ * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs2 (by positivity)
    _ = max 1 v₁ * ‖u‖ * ‖v‖ := by ring

/-- The weighted `H¹(ℝ)` inner product as a continuous bilinear form on `H¹(ℝ)`. -/
def potentialBilin (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    W1p volume (⊤ : Opens ℝ) 2 →L[ℝ] W1p volume (⊤ : Opens ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ potentialInner V u v
          map_add' := potentialInner_add_right hV u
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, potentialInner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext v; exact potentialInner_add_left hV u₁ u₂ v
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, potentialInner_smul_left] }
    (max 1 v₁) fun u v ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs] using
        abs_potentialInner_le hV u v

/-- Definitional formula for `potentialBilin`. -/
theorem potentialBilin_def (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialBilin V hV u v = potentialInner V u v := by rfl

/-- Evaluation formula for `potentialBilin`. -/
@[grind =]
theorem potentialBilin_apply (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialBilin V hV u v = potentialInner V u v := by rfl

/-- Coercivity of `potentialBilin V hV` with coercivity constant `min 1 v₀`. -/
theorem isCoercive_potentialBilin (V : ℝ → ℝ) {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    IsCoercive (potentialBilin V hV) :=
  ⟨min 1 v₀, lt_min zero_lt_one hV.v₀_pos, fun u ↦ by
    rw [potentialBilin_apply, ← potentialEnergy_def, mul_assoc, ← sq]
    exact min_one_mul_norm_sq_le_potentialEnergy hV u⟩

/-! ### Rayleigh quotient, Sobolev minimum constant, and best constant -/

/-- The Rayleigh-type quotient `\eqref{rq}`: `R(u; V) := I(u; V) / ‖u‖_∞^2`. -/
def rayleighQuotient (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) : ℝ :=
  potentialEnergy V u / (realLineSupNorm u) ^ 2

/-- Definitional formula for `rayleighQuotient`. -/
theorem rayleighQuotient_def (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    rayleighQuotient V u = potentialEnergy V u / (realLineSupNorm u) ^ 2 := by rfl

/-- Scaling invariance of `rayleighQuotient` for `c ≠ 0`. -/
theorem rayleighQuotient_smul (V : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    rayleighQuotient V (c • u) = rayleighQuotient V u := by
  rw [rayleighQuotient_def, rayleighQuotient_def, potentialEnergy_smul, realLineSupNorm_smul,
    mul_pow, sq_abs]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

@[simp, grind =]
theorem rayleighQuotient_neg (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    rayleighQuotient V (-u) = rayleighQuotient V u := by
  rw [rayleighQuotient_def, potentialEnergy_neg, realLineSupNorm_neg, ← rayleighQuotient_def]

/-- Nonnegativity of `rayleighQuotient V u` under `IsBoundedPotential`. -/
theorem rayleighQuotient_nonneg {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁)
    (u : W1p volume (⊤ : Opens ℝ) 2) : 0 ≤ rayleighQuotient V u :=
  div_nonneg (potentialEnergy_nonneg hV u) (sq_nonneg _)

/-- The Sobolev minimum constant `\eqref{mV}`: `m(V) := inf_{u ∈ H¹(ℝ), u ≠ 0} R(u; V)`. -/
def sobolevMinConst (V : ℝ → ℝ) : ℝ :=
  sInf (rayleighQuotient V '' {u : W1p volume (⊤ : Opens ℝ) 2 | u ≠ 0})

/-- Definitional formula for `sobolevMinConst`. -/
theorem sobolevMinConst_def (V : ℝ → ℝ) :
    sobolevMinConst V =
      sInf (rayleighQuotient V '' {u : W1p volume (⊤ : Opens ℝ) 2 | u ≠ 0}) := by rfl

private theorem realLineSupNorm_sq_le_norm_value_mul_norm_deriv
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    (realLineSupNorm u) ^ 2 ≤ ‖h1ValueL u‖ * ‖h1DerivL u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  obtain ⟨a, ha⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
  rw [← ha, sq_abs]
  exact realLineEval_sq_le_norm_mul_deriv u a

/-- Explicit Agmon-type lower bound `2 * √v₀ ≤ R(u; V)` for every nonzero `u ∈ H¹(ℝ)`. -/
theorem two_mul_sqrt_v₀_le_rayleighQuotient {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {u : W1p volume (⊤ : Opens ℝ) 2} (hu : u ≠ 0) :
    2 * Real.sqrt v₀ ≤ rayleighQuotient V u := by
  have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
  have hsup_sq_pos : 0 < (realLineSupNorm u) ^ 2 := sq_pos_of_pos hsup_pos
  rw [rayleighQuotient_def, le_div_iff₀ hsup_sq_pos]
  have hagmon : 2 * Real.sqrt v₀ * (realLineSupNorm u) ^ 2 ≤
      2 * (Real.sqrt v₀ * ‖h1ValueL u‖) * ‖h1DerivL u‖ := by
    calc 2 * Real.sqrt v₀ * (realLineSupNorm u) ^ 2
        ≤ 2 * Real.sqrt v₀ * (‖h1ValueL u‖ * ‖h1DerivL u‖) :=
          mul_le_mul_of_nonneg_left (realLineSupNorm_sq_le_norm_value_mul_norm_deriv u)
            (by positivity)
      _ = 2 * (Real.sqrt v₀ * ‖h1ValueL u‖) * ‖h1DerivL u‖ := by ring
  have hamgm : 2 * (Real.sqrt v₀ * ‖h1ValueL u‖) * ‖h1DerivL u‖ ≤
      v₀ * ‖h1ValueL u‖ ^ 2 + ‖h1DerivL u‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt v₀ * ‖h1ValueL u‖ - ‖h1DerivL u‖) ^ 2 := sq_nonneg _
    have hv₀ : (Real.sqrt v₀) ^ 2 = v₀ := Real.sq_sqrt hV.v₀_pos.le
    nlinarith
  exact hagmon.trans (hamgm.trans (v₀_mul_norm_value_sq_add_norm_deriv_sq_le hV u))

/-- Under `IsBoundedPotential`, the image of `rayleighQuotient V` on nonzero `H¹(ℝ)` is bounded
below. -/
theorem bddBelow_rayleighQuotient_image {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    BddBelow (rayleighQuotient V '' {u : W1p volume (⊤ : Opens ℝ) 2 | u ≠ 0}) :=
  ⟨2 * Real.sqrt v₀, fun _ ⟨_, hu, h⟩ ↦ h ▸ two_mul_sqrt_v₀_le_rayleighQuotient hV hu⟩

private theorem rayleighQuotient_image_nonempty (V : ℝ → ℝ) :
    (rayleighQuotient V '' {u : W1p volume (⊤ : Opens ℝ) 2 | u ≠ 0}).Nonempty :=
  ⟨_, ⟨realLineExp 0 1 zero_lt_one, realLineExp_ne_zero 0 1 zero_lt_one, rfl⟩⟩

/-- Explicit positive lower bound `2 * √v₀ ≤ m(V)` under `IsBoundedPotential`. -/
theorem two_mul_sqrt_v₀_le_sobolevMinConst {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    2 * Real.sqrt v₀ ≤ sobolevMinConst V :=
  le_csInf (rayleighQuotient_image_nonempty V) fun _ ⟨_, hu, h⟩ ↦
    h ▸ two_mul_sqrt_v₀_le_rayleighQuotient hV hu

/-- Strict positivity `0 < m(V)` under `IsBoundedPotential`. -/
theorem sobolevMinConst_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ} (hV : IsBoundedPotential V v₀ v₁) :
    0 < sobolevMinConst V := by
  have hpos : 0 < 2 * Real.sqrt v₀ := mul_pos two_pos (Real.sqrt_pos.mpr hV.v₀_pos)
  exact hpos.trans_le (two_mul_sqrt_v₀_le_sobolevMinConst hV)

/-- Variational upper bound `m(V) ≤ R(u; V)` for every nonzero `u ∈ H¹(ℝ)`. -/
theorem sobolevMinConst_le_rayleighQuotient {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {u : W1p volume (⊤ : Opens ℝ) 2} (hu : u ≠ 0) :
    sobolevMinConst V ≤ rayleighQuotient V u :=
  csInf_le (bddBelow_rayleighQuotient_image hV) ⟨u, hu, rfl⟩

/-- **Inhomogeneous 1D Sobolev inequality `\eqref{So-ineq-inhom}`**:
`‖u‖_∞ ≤ m(V)^{-1/2} * ‖u‖_V` for all `u ∈ H¹(ℝ)`. -/
theorem realLineSupNorm_le_inv_sqrt_sobolevMinConst_mul_potentialNorm {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (u : W1p volume (⊤ : Opens ℝ) 2) :
    realLineSupNorm u ≤ (Real.sqrt (sobolevMinConst V))⁻¹ * potentialNorm V u := by
  by_cases hu : u = 0
  · subst hu; simp
  have hm_pos : 0 < sobolevMinConst V := sobolevMinConst_pos hV
  have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
  have hle : sobolevMinConst V * (realLineSupNorm u) ^ 2 ≤ potentialEnergy V u :=
    (le_div_iff₀ (sq_pos_of_pos hsup_pos)).mp (sobolevMinConst_le_rayleighQuotient hV hu)
  have hsq : (realLineSupNorm u) ^ 2 ≤
      ((Real.sqrt (sobolevMinConst V))⁻¹ * potentialNorm V u) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hm_pos.le, potentialNorm_sq hV u, inv_mul_eq_div,
      le_div_iff₀ hm_pos]
    linarith
  have hrhs : 0 ≤ (Real.sqrt (sobolevMinConst V))⁻¹ * potentialNorm V u :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (potentialNorm_nonneg V u)
  exact (sq_le_sq₀ hsup_pos.le hrhs).mp hsq

/-- **Optimality of the Sobolev best constant `m(V)^{-1/2}`** for `\eqref{So-ineq-inhom}`. -/
theorem sobolevMinConst_best_constant_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (C : ℝ) :
    (∀ u : W1p volume (⊤ : Opens ℝ) 2, realLineSupNorm u ≤ C * potentialNorm V u) ↔
      (Real.sqrt (sobolevMinConst V))⁻¹ ≤ C := by
  have hm_pos : 0 < sobolevMinConst V := sobolevMinConst_pos hV
  constructor
  · intro hC
    have hC_pos : 0 < C := by
      let e := realLineExp 0 1 zero_lt_one
      have he : e ≠ 0 := realLineExp_ne_zero 0 1 zero_lt_one
      have h1 : 0 < realLineSupNorm e := (realLineSupNorm_pos_iff e).mpr he
      have h2 : 0 < potentialNorm V e := (potentialNorm_pos_iff hV e).mpr he
      exact pos_of_mul_pos_left (h1.trans_le (hC e)) h2.le
    have hC_sq_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
    have hm_ge : (C ^ 2)⁻¹ ≤ sobolevMinConst V := by
      refine le_csInf (rayleighQuotient_image_nonempty V) fun _ ⟨u, hu, h⟩ ↦ ?_
      have hsup_sq_pos : 0 < (realLineSupNorm u) ^ 2 :=
        sq_pos_of_pos ((realLineSupNorm_pos_iff u).mpr hu)
      rw [← h, rayleighQuotient_def, le_div_iff₀ hsup_sq_pos]
      have hsq : (realLineSupNorm u) ^ 2 ≤ C ^ 2 * potentialEnergy V u := by
        calc (realLineSupNorm u) ^ 2
            ≤ (C * potentialNorm V u) ^ 2 :=
              pow_le_pow_left₀ (realLineSupNorm_nonneg u) (hC u) 2
          _ = C ^ 2 * potentialEnergy V u := by rw [mul_pow, potentialNorm_sq hV u]
      have hinv := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hC_sq_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC_sq_pos.ne', one_mul] at hinv
    have hinv_le : (sobolevMinConst V)⁻¹ ≤ C ^ 2 := by
      rw [← inv_inv (C ^ 2)]
      exact inv_anti₀ (inv_pos.mpr hC_sq_pos) hm_ge
    have hsq_le : ((Real.sqrt (sobolevMinConst V))⁻¹) ^ 2 ≤ C ^ 2 := by
      rwa [inv_pow, Real.sq_sqrt hm_pos.le]
    exact (sq_le_sq₀ (by positivity) hC_pos.le).mp hsq_le
  · intro hC u
    calc realLineSupNorm u
        ≤ (Real.sqrt (sobolevMinConst V))⁻¹ * potentialNorm V u :=
          realLineSupNorm_le_inv_sqrt_sobolevMinConst_mul_potentialNorm hV u
      _ ≤ C * potentialNorm V u :=
          mul_le_mul_of_nonneg_right hC (potentialNorm_nonneg V u)

/-! ### Minimizer set `sobolevMinimizers` `\eqref{MV}` -/

/-- The set of Sobolev minimizers `\eqref{MV}`: `M(V) := {u ∈ H¹(ℝ) | u ≠ 0 ∧ R(u; V) = m(V)}`. -/
def sobolevMinimizers (V : ℝ → ℝ) : Set (W1p volume (⊤ : Opens ℝ) 2) :=
  {u | u ≠ 0 ∧ rayleighQuotient V u = sobolevMinConst V}

/-- Membership characterization for `sobolevMinimizers`. -/
@[simp, grind =]
theorem mem_sobolevMinimizers_iff (V : ℝ → ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    u ∈ sobolevMinimizers V ↔ u ≠ 0 ∧ rayleighQuotient V u = sobolevMinConst V := by rfl

/-- Scalar invariance of `sobolevMinimizers` for `c ≠ 0`. -/
theorem smul_mem_sobolevMinimizers {V : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    {u : W1p volume (⊤ : Opens ℝ) 2} (hu : u ∈ sobolevMinimizers V) :
    c • u ∈ sobolevMinimizers V :=
  ⟨smul_ne_zero hc hu.1, by rw [rayleighQuotient_smul V hc, hu.2]⟩

/-- Equivalence characterization of scalar invariance for `sobolevMinimizers` when `c ≠ 0`. -/
theorem smul_mem_sobolevMinimizers_iff (V : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : W1p volume (⊤ : Opens ℝ) 2) :
    c • u ∈ sobolevMinimizers V ↔ u ∈ sobolevMinimizers V := by
  refine ⟨fun h ↦ ?_, smul_mem_sobolevMinimizers hc⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    smul_mem_sobolevMinimizers (inv_ne_zero hc) h

/-! ### Admissible sets `K_a`, first minimum value `F(a)`, and decomposition `\eqref{infF}` -/

/-- The first-step admissible set `K_a := {u ∈ H¹(ℝ) | u(a) = 1 ∧ ‖u‖_∞ = 1}`. -/
def admissibleAt (a : ℝ) : Set (W1p volume (⊤ : Opens ℝ) 2) :=
  {u | realLineEval u a = 1 ∧ realLineSupNorm u = 1}

/-- Membership characterization for `admissibleAt`. -/
@[simp, grind =]
theorem mem_admissibleAt_iff (a : ℝ) (u : W1p volume (⊤ : Opens ℝ) 2) :
    u ∈ admissibleAt a ↔ realLineEval u a = 1 ∧ realLineSupNorm u = 1 := by rfl

/-- Every exponential function `realLineExp a c hc` (`c > 0`) belongs to `admissibleAt a`. -/
theorem realLineExp_mem_admissibleAt (a c : ℝ) (hc : 0 < c) :
    realLineExp a c hc ∈ admissibleAt a :=
  ⟨by simp [realLineEval_realLineExp], realLineSupNorm_realLineExp a c hc⟩

/-- Nonemptiness of `admissibleAt a` for every `a : ℝ`. -/
theorem admissibleAt_nonempty (a : ℝ) : (admissibleAt a).Nonempty :=
  ⟨realLineExp a 1 zero_lt_one, realLineExp_mem_admissibleAt a 1 zero_lt_one⟩

/-- Every element of `admissibleAt a` is nonzero in `H¹(ℝ)`. -/
theorem ne_zero_of_mem_admissibleAt {a : ℝ} {u : W1p volume (⊤ : Opens ℝ) 2}
    (hu : u ∈ admissibleAt a) : u ≠ 0 := by
  rw [← realLineSupNorm_pos_iff, hu.2]
  exact zero_lt_one

/-- On `admissibleAt a`, `rayleighQuotient V u` equals `potentialEnergy V u`. -/
theorem rayleighQuotient_eq_potentialEnergy_of_mem_admissibleAt {V : ℝ → ℝ} {a : ℝ}
    {u : W1p volume (⊤ : Opens ℝ) 2} (hu : u ∈ admissibleAt a) :
    rayleighQuotient V u = potentialEnergy V u := by
  rw [rayleighQuotient_def, hu.2, one_pow, div_one]

/-- The first-step minimum value `F(a) := inf_{u ∈ K_a} I(u; V)`. -/
def firstMinValue (V : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf (potentialEnergy V '' admissibleAt a)

/-- Definitional formula for `firstMinValue`. -/
theorem firstMinValue_def (V : ℝ → ℝ) (a : ℝ) :
    firstMinValue V a = sInf (potentialEnergy V '' admissibleAt a) := by rfl

/-- Under `IsBoundedPotential`, `potentialEnergy V '' admissibleAt a` is bounded below. -/
theorem bddBelow_potentialEnergy_admissibleAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    BddBelow (potentialEnergy V '' admissibleAt a) := by
  refine ⟨2 * Real.sqrt v₀, fun _ ⟨u, hu, h⟩ ↦ ?_⟩
  rw [← h, ← rayleighQuotient_eq_potentialEnergy_of_mem_admissibleAt (V := V) hu]
  exact two_mul_sqrt_v₀_le_rayleighQuotient hV (ne_zero_of_mem_admissibleAt hu)

/-- Explicit positive lower bound `2 * √v₀ ≤ F(a)` for every `a : ℝ`. -/
theorem two_mul_sqrt_v₀_le_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    2 * Real.sqrt v₀ ≤ firstMinValue V a :=
  le_csInf ((admissibleAt_nonempty a).image _) fun _ ⟨u, hu, h⟩ ↦ by
    rw [← h, ← rayleighQuotient_eq_potentialEnergy_of_mem_admissibleAt (V := V) hu]
    exact two_mul_sqrt_v₀_le_rayleighQuotient hV (ne_zero_of_mem_admissibleAt hu)

/-- Upper bound `F(a) ≤ I(u; V)` for every `u ∈ admissibleAt a`. -/
theorem firstMinValue_le_potentialEnergy {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a : ℝ} {u : W1p volume (⊤ : Opens ℝ) 2}
    (hu : u ∈ admissibleAt a) :
    firstMinValue V a ≤ potentialEnergy V u :=
  csInf_le (bddBelow_potentialEnergy_admissibleAt hV a) ⟨u, hu, rfl⟩

/-- Comparison `m(V) ≤ F(a)` for every `a : ℝ`. -/
theorem sobolevMinConst_le_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    sobolevMinConst V ≤ firstMinValue V a :=
  le_csInf ((admissibleAt_nonempty a).image _) fun _ ⟨u, hu, h⟩ ↦ by
    rw [← h, ← rayleighQuotient_eq_potentialEnergy_of_mem_admissibleAt (V := V) hu]
    exact sobolevMinConst_le_rayleighQuotient hV (ne_zero_of_mem_admissibleAt hu)

/-- Under `IsBoundedPotential`, the range of `firstMinValue V` is bounded below. -/
theorem bddBelow_range_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    BddBelow (Set.range (firstMinValue V)) :=
  ⟨2 * Real.sqrt v₀, fun _ ⟨a, ha⟩ ↦ ha ▸ two_mul_sqrt_v₀_le_firstMinValue hV a⟩

/-- **Decomposition principle `\eqref{infF}`**: `m(V) = inf_{a ∈ ℝ} F(a)`. -/
theorem sobolevMinConst_eq_sInf_range_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    sobolevMinConst V = sInf (Set.range (firstMinValue V)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    exact sobolevMinConst_le_firstMinValue hV a
  · refine le_csInf (rayleighQuotient_image_nonempty V) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu
    have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
    have heval_ne : realLineEval u a ≠ 0 := by
      intro h0
      rw [h0, _root_.abs_zero] at ha
      linarith
    let c : ℝ := (realLineEval u a)⁻¹
    have hc : c ≠ 0 := inv_ne_zero heval_ne
    let w : W1p volume (⊤ : Opens ℝ) 2 := c • u
    have hw_eval : realLineEval w a = 1 := by
      dsimp only [w, c]
      rw [realLineEval_smul, inv_mul_cancel₀ heval_ne]
    have hw_sup : realLineSupNorm w = 1 := by
      dsimp only [w, c]
      rw [realLineSupNorm_smul, abs_inv, ha, inv_mul_cancel₀ hsup_pos.ne']
    have hw_mem : w ∈ admissibleAt a := ⟨hw_eval, hw_sup⟩
    calc sInf (Set.range (firstMinValue V))
        ≤ firstMinValue V a := csInf_le (bddBelow_range_firstMinValue hV) ⟨a, rfl⟩
      _ ≤ potentialEnergy V w := firstMinValue_le_potentialEnergy hV hw_mem
      _ = rayleighQuotient V w :=
          (rayleighQuotient_eq_potentialEnergy_of_mem_admissibleAt hw_mem).symm
      _ = rayleighQuotient V u := rayleighQuotient_smul V hc u

/-! ### Non-vacuity benchmark: constant potential `V ≡ 1` -/

private theorem potentialEnergy_const_one_realLineExp :
    potentialEnergy (fun _ : ℝ ↦ (1 : ℝ)) (realLineExp 0 1 zero_lt_one) = 2 := by
  have hV : IsBoundedPotential (fun _ : ℝ ↦ (1 : ℝ)) 1 1 := IsBoundedPotential.const zero_lt_one
  let e := realLineExp 0 1 zero_lt_one
  have he_val : ‖h1ValueL e‖ ^ 2 = 1 := by
    simpa only [inv_one] using norm_h1ValueL_realLineExp_sq 0 1 zero_lt_one
  have he_deriv : ‖h1DerivL e‖ ^ 2 = 1 := norm_h1DerivL_realLineExp_sq 0 1 zero_lt_one
  rw [potentialEnergy_eq_add hV e, he_deriv]
  have hval_int : ∫ x : ℝ, (1 : ℝ) * (h1ValueL e : ℝ → ℝ) x ^ 2 = ‖h1ValueL e‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL e)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [one_mul, Real.norm_eq_abs, sq_abs]
  rw [hval_int, he_val]
  norm_num

/-- Exact Sobolev minimum constant `m(1) = 2` for the constant unit potential `V ≡ 1`. -/
theorem sobolevMinConst_const_one : sobolevMinConst (fun _ : ℝ ↦ (1 : ℝ)) = 2 := by
  have hV : IsBoundedPotential (fun _ : ℝ ↦ (1 : ℝ)) 1 1 := IsBoundedPotential.const zero_lt_one
  let e := realLineExp 0 1 zero_lt_one
  have he_ne : e ≠ 0 := realLineExp_ne_zero 0 1 zero_lt_one
  have he_rq : rayleighQuotient (fun _ : ℝ ↦ (1 : ℝ)) e = 2 := by
    rw [rayleighQuotient_def, potentialEnergy_const_one_realLineExp,
      realLineSupNorm_realLineExp, one_pow, div_one]
  refine le_antisymm ?_ ?_
  · exact (sobolevMinConst_le_rayleighQuotient hV he_ne).trans he_rq.le
  · simpa only [Real.sqrt_one, mul_one] using two_mul_sqrt_v₀_le_sobolevMinConst hV

/-- The unit exponential `realLineExp 0 1 zero_lt_one` is a minimizer for `V ≡ 1`. -/
theorem realLineExp_zero_one_mem_sobolevMinimizers_const_one :
    realLineExp 0 1 zero_lt_one ∈ sobolevMinimizers (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨realLineExp_ne_zero 0 1 zero_lt_one, ?_⟩
  rw [sobolevMinConst_const_one, rayleighQuotient_def, potentialEnergy_const_one_realLineExp,
    realLineSupNorm_realLineExp, one_pow, div_one]

end Papers.arxiv_2311_00708
