module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Minkowski Spacetime and Differential Calculus

Mostly-plus $(1+3)$ Minkowski spacetime $\mathbb{R}^{1,3}$ (`Fin 4 → ℝ`), anchored on
`PseudoEuclidean.minkowskiInner`, `PseudoEuclidean.minkowski13Sign`, and
`PseudoEuclidean.pseudoHyperbolicHypersphere` from
`PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace`, with differential and tensor calculus
supporting Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg Fluids*
(`arXiv:2308.12135v1`, `main.tex`, Sections 2–5). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_12135.minkowskiMetric`: mostly-plus metric tensor
  $g^{\alpha\beta} = g_{\alpha\beta} = \mathrm{diag}(-1, 1, 1, 1)$ via `minkowski13Sign`.
* `Papers.arxiv_2308_12135.minkowskiOrthoProj`: orthogonal projection
  $\Pi^{\alpha\beta} = g^{\alpha\beta} + U^\alpha U^\beta$ and orthogonality/idempotence APIs.
* `Papers.arxiv_2308_12135.IsUnitTimelike`, `Papers.arxiv_2308_12135.IsFutureTimelike`:
  unit timelike and future-directed 4-velocity predicates, bridged to
  `PseudoEuclidean.pseudoHyperbolicHypersphere 0 1`, with 1D parametrization lemmas.
* `Papers.arxiv_2308_12135.partialDeriv`, `Papers.arxiv_2308_12135.gradContravariant`,
  `Papers.arxiv_2308_12135.vecDiv`, `Papers.arxiv_2308_12135.tensorDiv`,
  `Papers.arxiv_2308_12135.dalembertian`: coordinate partial derivatives, contravariant
  gradients, divergences, d'Alembertian, Schwarz symmetry, regularity, and 1D reductions.

## Source correspondence

* `main.tex`, Sections 2–5: $(-,+,+,+)$ metric, orthogonal
  projection $\Pi^{\alpha\beta}$, index raising $f^{,\alpha}$, divergences
  $T^{\alpha\beta}_{,\beta}$ and $(\nu U^\beta)_{,\beta}$, and 1D reductions
  $U^2 = U^3 = 0$, $U^0 = (1 + (U^1)^2)^{1/2}$, and $\partial_\alpha(g(x^1))$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12135

open Filter PseudoEuclidean Set Topology
open scoped BigOperators ContDiff

section MetricAndVectors

/-- Mostly-plus $(-,+,+,+)$ Minkowski metric $g^{\alpha\beta} = g_{\alpha\beta}$ on `Fin 4`. -/
def minkowskiMetric (α β : Fin 4) : ℝ := Matrix.diagonal minkowski13Sign α β
/-- Defining formula for `minkowskiMetric`. -/
theorem minkowskiMetric_def (α β : Fin 4) :
    minkowskiMetric α β = Matrix.diagonal minkowski13Sign α β := rfl
/-- Diagonal entries of `minkowskiMetric` agree with `PseudoEuclidean.minkowski13Sign`. -/
theorem minkowskiMetric_self_eq_sign (α : Fin 4) :
    minkowskiMetric α α = minkowski13Sign α := by simp [minkowskiMetric_def]
/-- Symmetry of the Minkowski metric tensor. -/
theorem minkowskiMetric_symm (α β : Fin 4) : minkowskiMetric α β = minkowskiMetric β α := by
  by_cases h : α = β
  · subst h; rfl
  · simp [minkowskiMetric_def, h, Ne.symm h]
@[simp, grind =] theorem minkowskiMetric_self_zero : minkowskiMetric 0 0 = -1 := by
  simp [minkowskiMetric_self_eq_sign]
@[simp, grind =] theorem minkowskiMetric_self_ne_zero {α : Fin 4} (hα : α ≠ 0) :
    minkowskiMetric α α = 1 := by rw [minkowskiMetric_self_eq_sign]; fin_cases α <;> simp_all
@[simp, grind =] theorem minkowskiMetric_of_ne {α β : Fin 4} (h : α ≠ β) :
    minkowskiMetric α β = 0 := by simp [minkowskiMetric_def, Matrix.diagonal_apply_ne _ h]
@[simp, grind =] theorem minkowskiMetric_mul_self (α : Fin 4) :
    minkowskiMetric α α * minkowskiMetric α α = 1 := by
  rw [minkowskiMetric_self_eq_sign]; exact isCausalSignVec_minkowski13Sign.mul_self α

/-- Contracting a 4-vector with the Minkowski metric scales by $g_{\alpha\alpha}$. -/
theorem sum_minkowskiMetric_mul (α : Fin 4) (v : Fin 4 → ℝ) :
    ∑ β : Fin 4, minkowskiMetric α β * v β = minkowskiMetric α α * v α :=
  (Finset.sum_eq_single α (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h.symm, zero_mul])
    fun h ↦ (h (Finset.mem_univ α)).elim)

/-- Expression of `PseudoEuclidean.minkowskiInner` as a single diagonal sum over `Fin 4`. -/
theorem minkowskiInner_eq_sum (u v : Fin 4 → ℝ) :
    minkowskiInner u v = ∑ α : Fin 4, minkowskiMetric α α * u α * v α := by
  rw [minkowskiInner_def, signedInner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [minkowskiMetric_self_eq_sign]
/-- Left zero vanishing of `minkowskiInner`. -/
theorem minkowskiInner_zero_left (v : Fin 4 → ℝ) : minkowskiInner 0 v = 0 :=
  signedInner_zero_left minkowski13Sign v
/-- Right zero vanishing of `minkowskiInner`. -/
theorem minkowskiInner_zero_right (u : Fin 4 → ℝ) : minkowskiInner u 0 = 0 :=
  signedInner_zero_right minkowski13Sign u
/-- Left additivity of `minkowskiInner`. -/
theorem minkowskiInner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v :=
  signedInner_add_left minkowski13Sign u₁ u₂ v
/-- Right additivity of `minkowskiInner`. -/
theorem minkowskiInner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiInner u (v₁ + v₂) = minkowskiInner u v₁ + minkowskiInner u v₂ :=
  signedInner_add_right minkowski13Sign u v₁ v₂
/-- Left scalar homogeneity of `minkowskiInner`. -/
theorem minkowskiInner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v :=
  signedInner_smul_left minkowski13Sign c u v
/-- Right scalar homogeneity of `minkowskiInner`. -/
theorem minkowskiInner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v :=
  signedInner_smul_right minkowski13Sign c u v
/-- Left standard-basis pairing under `minkowskiInner`. -/
theorem minkowskiInner_single_left (α : Fin 4) (c : ℝ) (v : Fin 4 → ℝ) :
    minkowskiInner (Pi.single α c) v = minkowskiMetric α α * c * v α := by
  rw [minkowskiInner_eq_sum]
  exact (Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα])
    (fun h ↦ (h (Finset.mem_univ α)).elim)).trans (by simp)
/-- Right standard-basis pairing under `minkowskiInner`. -/
theorem minkowskiInner_single_right (u : Fin 4 → ℝ) (α : Fin 4) (c : ℝ) :
    minkowskiInner u (Pi.single α c) = minkowskiMetric α α * u α * c := by
  rw [minkowskiInner_comm, minkowskiInner_single_left, mul_right_comm]

/-- Spatial projection $\Pi^{\alpha\beta} = g^{\alpha\beta} + U^\alpha U^\beta$. -/
def minkowskiOrthoProj (U : Fin 4 → ℝ) (α β : Fin 4) : ℝ := minkowskiMetric α β + U α * U β
/-- Defining formula for `minkowskiOrthoProj`. -/
theorem minkowskiOrthoProj_def (U : Fin 4 → ℝ) (α β : Fin 4) :
    minkowskiOrthoProj U α β = minkowskiMetric α β + U α * U β := rfl
/-- Symmetry of the orthogonal projection tensor $\Pi^{\alpha\beta}$. -/
theorem minkowskiOrthoProj_symm (U : Fin 4 → ℝ) (α β : Fin 4) :
    minkowskiOrthoProj U α β = minkowskiOrthoProj U β α := by
  simp only [minkowskiOrthoProj_def, minkowskiMetric_symm, mul_comm]

/-- Right contraction of $\Pi^{\alpha\beta}$ with $U_\beta = g_{\beta\beta} U^\beta$ vanishes
when `minkowskiInner U U = -1`. -/
theorem sum_minkowskiOrthoProj_mul_right {U : Fin 4 → ℝ} (hU : minkowskiInner U U = -1)
    (α : Fin 4) :
    ∑ β : Fin 4, minkowskiOrthoProj U α β * (minkowskiMetric β β * U β) = 0 := by
  simp only [minkowskiOrthoProj_def, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ β : Fin 4, minkowskiMetric α β * (minkowskiMetric β β * U β) = U α :=
    (Finset.sum_eq_single α (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ α)).elim)).trans
      (by rw [← mul_assoc, minkowskiMetric_mul_self, one_mul])
  have h2 : ∑ β : Fin 4, U α * U β * (minkowskiMetric β β * U β) = -U α := by
    have hrew : (∑ β : Fin 4, U α * U β * (minkowskiMetric β β * U β)) =
        U α * ∑ β : Fin 4, minkowskiMetric β β * U β * U β := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hrew, ← minkowskiInner_eq_sum, hU]; ring
  rw [h1, h2, add_neg_cancel]

/-- Left contraction of $\Pi^{\alpha\beta}$ with $U_\alpha = g_{\alpha\alpha} U^\alpha$ vanishes
when `minkowskiInner U U = -1`. -/
theorem sum_minkowskiOrthoProj_mul_left {U : Fin 4 → ℝ} (hU : minkowskiInner U U = -1)
    (β : Fin 4) :
    ∑ α : Fin 4, (minkowskiMetric α α * U α) * minkowskiOrthoProj U α β = 0 := by
  refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans (sum_minkowskiOrthoProj_mul_right hU β)
  rw [minkowskiOrthoProj_symm, mul_comm]

/-- Action of $\Pi^{\alpha\beta}$ on an arbitrary 4-vector via `minkowskiInner`. -/
theorem minkowskiInner_minkowskiOrthoProj_apply (U : Fin 4 → ℝ) (α : Fin 4) (v : Fin 4 → ℝ) :
    minkowskiInner (minkowskiOrthoProj U α) v = v α + U α * minkowskiInner U v := by
  rw [minkowskiInner_eq_sum]
  simp only [minkowskiOrthoProj_def, mul_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ β : Fin 4, minkowskiMetric β β * minkowskiMetric α β * v β = v α :=
    (Finset.sum_eq_single α (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h.symm, mul_zero, zero_mul])
      (fun h ↦ (h (Finset.mem_univ α)).elim)).trans (by rw [minkowskiMetric_mul_self, one_mul])
  have h2 : ∑ β : Fin 4, minkowskiMetric β β * (U α * U β) * v β = U α * minkowskiInner U v := by
    calc ∑ β : Fin 4, minkowskiMetric β β * (U α * U β) * v β
        = U α * ∑ β : Fin 4, minkowskiMetric β β * U β * v β := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      _ = U α * minkowskiInner U v := by rw [← minkowskiInner_eq_sum]
  rw [h1, h2]

/-- Orthogonality of each row of $\Pi^{\alpha\beta}$ to $U$ under `minkowskiInner`. -/
theorem minkowskiInner_minkowskiOrthoProj_right {U : Fin 4 → ℝ} (hU : minkowskiInner U U = -1)
    (α : Fin 4) : minkowskiInner (minkowskiOrthoProj U α) U = 0 := by
  rw [minkowskiInner_minkowskiOrthoProj_apply, hU]; ring

/-- Idempotence of $\Pi^{\alpha\beta}$ under Minkowski index contraction when
`minkowskiInner U U = -1`. -/
theorem sum_minkowskiOrthoProj_idempotent {U : Fin 4 → ℝ} (hU : minkowskiInner U U = -1)
    (α β : Fin 4) :
    ∑ γ : Fin 4, minkowskiOrthoProj U α γ * minkowskiMetric γ γ * minkowskiOrthoProj U γ β =
      minkowskiOrthoProj U α β := by
  have hsimp :
      ∑ γ : Fin 4, minkowskiOrthoProj U α γ * minkowskiMetric γ γ * minkowskiOrthoProj U γ β =
        ∑ γ : Fin 4, (minkowskiMetric α γ * minkowskiMetric γ γ * minkowskiMetric γ β +
          minkowskiMetric α γ * minkowskiMetric γ γ * (U γ * U β) +
          U α * U γ * minkowskiMetric γ γ * minkowskiMetric γ β +
          U α * U β * (minkowskiMetric γ γ * U γ * U γ)) :=
    Finset.sum_congr rfl fun γ _ ↦ by simp only [minkowskiOrthoProj_def]; ring
  rw [hsimp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s1 : ∑ γ : Fin 4, minkowskiMetric α γ * minkowskiMetric γ γ * minkowskiMetric γ β =
      minkowskiMetric α β :=
    (Finset.sum_eq_single α (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h.symm, zero_mul, zero_mul])
      (fun h ↦ (h (Finset.mem_univ α)).elim)).trans (by rw [minkowskiMetric_mul_self, one_mul])
  have s2 : ∑ γ : Fin 4, minkowskiMetric α γ * minkowskiMetric γ γ * (U γ * U β) = U α * U β :=
    (Finset.sum_eq_single α (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h.symm, zero_mul, zero_mul])
      (fun h ↦ (h (Finset.mem_univ α)).elim)).trans (by rw [minkowskiMetric_mul_self, one_mul])
  have s3 : ∑ γ : Fin 4, U α * U γ * minkowskiMetric γ γ * minkowskiMetric γ β = U α * U β :=
    (Finset.sum_eq_single β (fun _ _ h ↦ by rw [minkowskiMetric_of_ne h, mul_zero])
      (fun h ↦ (h (Finset.mem_univ β)).elim)).trans
      (by rw [mul_assoc (U α * U β), minkowskiMetric_mul_self, mul_one])
  have s4 : ∑ γ : Fin 4, U α * U β * (minkowskiMetric γ γ * U γ * U γ) = -(U α * U β) := by
    rw [← Finset.mul_sum, ← minkowskiInner_eq_sum, hU]; ring
  rw [s1, s2, s3, s4, minkowskiOrthoProj_def]; ring

/-- Predicate asserting that `U : Fin 4 → ℝ` is unit timelike ($g_{\alpha\beta} U^\alpha U^\beta
= -1$). -/
def IsUnitTimelike (U : Fin 4 → ℝ) : Prop := minkowskiInner U U = -1
/-- Defining characterization of `IsUnitTimelike`. -/
theorem isUnitTimelike_def (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ minkowskiInner U U = -1 := Iff.rfl
@[simp, grind =] theorem isUnitTimelike_iff (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ minkowskiInner U U = -1 := Iff.rfl
/-- Bridge identifying `IsUnitTimelike` with membership in `pseudoHyperbolicHypersphere 0 1`. -/
theorem isUnitTimelike_iff_mem_pseudoHyperbolicHypersphere (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ U ∈ pseudoHyperbolicHypersphere 0 1 := by
  rw [isUnitTimelike_def, mem_pseudoHyperbolicHypersphere_iff, sub_zero, one_pow]
/-- Squared time-component identity for a unit timelike vector. -/
theorem isUnitTimelike_iff_sq (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ (U 0) ^ 2 = 1 + (U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2 := by
  rw [isUnitTimelike_def, minkowskiInner_apply]; constructor <;> intro h <;> linarith
/-- Time component of any unit timelike vector is nonzero. -/
theorem IsUnitTimelike.zero_ne_zero {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) : U 0 ≠ 0 := by
  rw [isUnitTimelike_iff_sq] at hU; intro h0; rw [h0] at hU
  nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]

/-- Predicate asserting that `U : Fin 4 → ℝ` is future-directed unit timelike
($g_{\alpha\beta} U^\alpha U^\beta = -1$ and $U^0 > 0$). -/
def IsFutureTimelike (U : Fin 4 → ℝ) : Prop := minkowskiInner U U = -1 ∧ 0 < U 0
/-- Defining characterization of `IsFutureTimelike`. -/
theorem isFutureTimelike_def (U : Fin 4 → ℝ) :
    IsFutureTimelike U ↔ minkowskiInner U U = -1 ∧ 0 < U 0 := Iff.rfl
@[simp, grind =] theorem isFutureTimelike_iff (U : Fin 4 → ℝ) :
    IsFutureTimelike U ↔ minkowskiInner U U = -1 ∧ 0 < U 0 := Iff.rfl
/-- Every future-directed unit timelike vector is unit timelike. -/
theorem IsFutureTimelike.isUnitTimelike {U : Fin 4 → ℝ} (hU : IsFutureTimelike U) :
    IsUnitTimelike U := hU.1
/-- Time component of a future-directed unit timelike vector is positive. -/
theorem IsFutureTimelike.zero_pos {U : Fin 4 → ℝ} (hU : IsFutureTimelike U) : 0 < U 0 := hU.2
/-- Time component of a future-directed unit timelike vector is at least `1`. -/
theorem IsFutureTimelike.one_le_zero {U : Fin 4 → ℝ} (hU : IsFutureTimelike U) : 1 ≤ U 0 := by
  have hsq := (isUnitTimelike_iff_sq U).mp hU.isUnitTimelike
  have h1 : (1 : ℝ) ≤ (U 0) ^ 2 := by nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  nlinarith [hU.zero_pos]

/-- Explicit future-directed unit timelike 4-velocity for 1D flow along $x^1$. -/
theorem isFutureTimelike_mk1D (u1 : ℝ) :
    IsFutureTimelike ![Real.sqrt (1 + u1 ^ 2), u1, 0, 0] := by
  have hpos : 0 < 1 + u1 ^ 2 := by positivity
  rw [isFutureTimelike_def, minkowskiInner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by nlinarith [Real.mul_self_sqrt hpos.le], Real.sqrt_pos.mpr hpos⟩

/-- Characterization of `IsFutureTimelike U` when $U^2 = 0$ and $U^3 = 0$. -/
theorem isFutureTimelike_iff_u0_eq {U : Fin 4 → ℝ} (h2 : U 2 = 0) (h3 : U 3 = 0) :
    IsFutureTimelike U ↔ U 0 = Real.sqrt (1 + U 1 ^ 2) := by
  have hpos : 0 < 1 + U 1 ^ 2 := by positivity
  constructor
  · intro hU; have hsq := (isUnitTimelike_iff_sq U).mp hU.isUnitTimelike; rw [h2, h3] at hsq
    rw [← show U 0 ^ 2 = 1 + U 1 ^ 2 by linarith, Real.sqrt_sq hU.zero_pos.le]
  · intro h0; rw [isFutureTimelike_def, minkowskiInner_apply, h0, h2, h3]
    exact ⟨by nlinarith [Real.mul_self_sqrt hpos.le], Real.sqrt_pos.mpr hpos⟩

end MetricAndVectors

section DifferentialCalculus

/-- Coordinate partial derivative $\partial_\alpha \varphi(x) = D\varphi(x)(e_\alpha)$
on $\mathbb{R}^{1,3}$. -/
def partialDeriv (α : Fin 4) (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single α 1)
/-- Defining formula for `partialDeriv`. -/
theorem partialDeriv_def (α : Fin 4) (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv α φ x = fderiv ℝ φ x (Pi.single α 1) := rfl
/-- Local equality of scalar functions implies equality of partial derivatives. -/
theorem partialDeriv_congr_of_eventuallyEq {α : Fin 4} {φ ψ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (h : φ =ᶠ[𝓝 x] ψ) : partialDeriv α φ x = partialDeriv α ψ x := by
  simp only [partialDeriv_def, h.fderiv_eq]
@[simp, grind =] theorem partialDeriv_zero (α : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv α 0 x = 0 := by simp [partialDeriv_def]
@[simp] theorem partialDeriv_const (α : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    partialDeriv α (fun _ ↦ c) x = 0 := by simp [partialDeriv_def]
@[simp] theorem partialDeriv_neg (α : Fin 4) (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv α (fun y ↦ -φ y) x = -partialDeriv α φ x := by simp [partialDeriv_def]
/-- Sum rule for `partialDeriv`. -/
theorem partialDeriv_add {α : Fin 4} {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv α (fun y ↦ φ y + ψ y) x = partialDeriv α φ x + partialDeriv α ψ x := by
  simpa [partialDeriv_def] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α 1)) (fderiv_fun_add hφ hψ)
/-- Difference rule for `partialDeriv`. -/
theorem partialDeriv_sub {α : Fin 4} {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv α (fun y ↦ φ y - ψ y) x = partialDeriv α φ x - partialDeriv α ψ x := by
  simpa [partialDeriv_def] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α 1)) (fderiv_fun_sub hφ hψ)
/-- Constant scalar-multiple rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {α : Fin 4} (c : ℝ) {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv α (fun y ↦ c * φ y) x = c * partialDeriv α φ x := by
  simpa [partialDeriv_def] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α 1)) (fderiv_const_mul hφ c)
/-- Product rule for `partialDeriv`. -/
theorem partialDeriv_mul {α : Fin 4} {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv α (fun y ↦ φ y * ψ y) x =
      partialDeriv α φ x * ψ x + φ x * partialDeriv α ψ x := by
  simpa [partialDeriv_def, mul_comm, add_comm] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α 1))
      (hφ.hasFDerivAt.fun_mul hψ.hasFDerivAt).fderiv
/-- Square rule for `partialDeriv`. -/
theorem partialDeriv_sq {α : Fin 4} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv α (fun y ↦ φ y ^ 2) x = 2 * φ x * partialDeriv α φ x := by
  rw [show (fun y ↦ φ y ^ 2) = fun y ↦ φ y * φ y from funext fun _ ↦ sq _,
    partialDeriv_mul hφ hφ]; ring

/-- Quotient rule for `partialDeriv`. -/
theorem partialDeriv_div {α : Fin 4} {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (hψ_ne : ψ x ≠ 0) :
    partialDeriv α (fun y ↦ φ y / ψ y) x =
      (partialDeriv α φ x * ψ x - φ x * partialDeriv α ψ x) / ψ x ^ 2 := by
  have hinv_fd : HasFDerivAt (fun y ↦ (ψ y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (ψ x)⁻¹ (ψ x)⁻¹).comp (fderiv ℝ ψ x)) x :=
    (hasFDerivAt_inv' hψ_ne).comp x hψ.hasFDerivAt
  have hinv_pd : partialDeriv α (fun y ↦ (ψ y)⁻¹) x =
      -((ψ x)⁻¹ * partialDeriv α ψ x * (ψ x)⁻¹) := by
    simp [partialDeriv_def, hinv_fd.fderiv, ContinuousLinearMap.mulLeftRight_apply]
  rw [show (fun y ↦ φ y / ψ y) = fun y ↦ φ y * (ψ y)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    partialDeriv_mul hφ hinv_fd.differentiableAt, hinv_pd]
  field_simp; ring

/-- Finite-sum linearity for `partialDeriv`. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {α : Fin 4}
    {F : ι → (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    partialDeriv α (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, partialDeriv α (F i) x := by
  simp only [partialDeriv_def, fderiv_fun_sum (𝕜 := ℝ) (u := s) (A := F) (x := x) hF, sum_apply]

/-- Single-variable chain rule for `partialDeriv`. -/
theorem partialDeriv_comp {α : Fin 4} {F : ℝ → ℝ} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    partialDeriv α (fun y ↦ F (φ y)) x = deriv F (φ x) * partialDeriv α φ x := by
  change fderiv ℝ (F ∘ φ) x (Pi.single α 1) = deriv F (φ x) * fderiv ℝ φ x (Pi.single α 1)
  rw [(hF.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

/-- Two-variable chain rule for `partialDeriv`. -/
theorem partialDeriv_comp_two {α : Fin 4} {F : ℝ × ℝ → ℝ}
    {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hF : DifferentiableAt ℝ F (φ x, ψ x))
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    partialDeriv α (fun y ↦ F (φ y, ψ y)) x =
      deriv (fun t ↦ F (t, ψ x)) (φ x) * partialDeriv α φ x +
        deriv (fun s ↦ F (φ x, s)) (ψ x) * partialDeriv α ψ x := by
  have hcomp : HasFDerivAt (fun y ↦ F (φ y, ψ y))
      ((fderiv ℝ F (φ x, ψ x)).comp ((fderiv ℝ φ x).prod (fderiv ℝ ψ x))) x :=
    hF.hasFDerivAt.comp x (hφ.hasFDerivAt.prodMk hψ.hasFDerivAt)
  have hd1 : deriv (fun t ↦ F (t, ψ x)) (φ x) = fderiv ℝ F (φ x, ψ x) (1, 0) := by
    have ht : HasDerivAt (fun t : ℝ ↦ (t, ψ x)) (1, 0) (φ x) :=
      (hasDerivAt_id (φ x)).prodMk (hasDerivAt_const (φ x) (ψ x))
    exact (hF.hasFDerivAt.comp_hasDerivAt (φ x) ht).deriv
  have hd2 : deriv (fun s ↦ F (φ x, s)) (ψ x) = fderiv ℝ F (φ x, ψ x) (0, 1) := by
    have hs : HasDerivAt (fun s : ℝ ↦ (φ x, s)) (0, 1) (ψ x) :=
      (hasDerivAt_const (ψ x) (φ x)).prodMk (hasDerivAt_id (ψ x))
    exact (hF.hasFDerivAt.comp_hasDerivAt (ψ x) hs).deriv
  have hvec : (partialDeriv α φ x, partialDeriv α ψ x) =
      partialDeriv α φ x • ((1 : ℝ), (0 : ℝ)) + partialDeriv α ψ x • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [partialDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  change fderiv ℝ F (φ x, ψ x) (partialDeriv α φ x, partialDeriv α ψ x) = _
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hd1, hd2]; ring

/-- Expansion of `fderiv ℝ φ x v` in terms of `partialDeriv`. -/
theorem fderiv_apply_eq_sum_partialDeriv (φ : (Fin 4 → ℝ) → ℝ) (x v : Fin 4 → ℝ) :
    fderiv ℝ φ x v = ∑ α : Fin 4, v α * partialDeriv α φ x := by
  conv_lhs =>
    rw [show v = ∑ α : Fin 4, v α • Pi.single α (1 : ℝ) by
      ext β; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul, partialDeriv_def]

private theorem partialDeriv_partialDeriv_eq_fderiv_fderiv {α β : Fin 4}
    {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    partialDeriv α (partialDeriv β φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single α 1) (Pi.single β 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y (Pi.single β 1)) x (Pi.single α 1) =
    fderiv ℝ (fderiv ℝ φ) x (Pi.single α 1) (Pi.single β 1)
  simpa [Function.comp_def] using
    congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α 1))
      (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single β (1 : ℝ)) x)).fderiv

/-- Schwarz symmetry of mixed second partial derivatives for $C^2$ scalar fields. -/
theorem partialDeriv_comm {α β : Fin 4} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    partialDeriv α (partialDeriv β φ) x = partialDeriv β (partialDeriv α φ) x := by
  rw [partialDeriv_partialDeriv_eq_fderiv_fderiv hφ,
    partialDeriv_partialDeriv_eq_fderiv_fderiv hφ]
  exact hφ.isSymmSndFDerivAt (by norm_num) (Pi.single α 1) (Pi.single β 1)

/-- Continuous differentiability of `partialDeriv α φ` at a point. -/
theorem contDiffAt_partialDeriv {α : Fin 4} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    {m n : ℕ∞ω} (hφ : ContDiffAt ℝ n φ x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (partialDeriv α φ) x := (hφ.fderiv_right hmn).clm_apply contDiffAt_const
/-- Continuous differentiability of `partialDeriv α φ` on an open set. -/
theorem contDiffOn_partialDeriv {α : Fin 4} {φ : (Fin 4 → ℝ) → ℝ}
    {Ω : Set (Fin 4 → ℝ)} {m n : ℕ∞ω} (hφ : ContDiffOn ℝ n φ Ω) (hΩ : IsOpen Ω)
    (hmn : m + 1 ≤ n) : ContDiffOn ℝ m (partialDeriv α φ) Ω :=
  (hφ.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const
/-- Global continuous differentiability of `partialDeriv α φ`. -/
theorem contDiff_partialDeriv {α : Fin 4} {φ : (Fin 4 → ℝ) → ℝ}
    {m n : ℕ∞ω} (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (partialDeriv α φ) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_partialDeriv (x := x) hφ.contDiffAt hmn
/-- Differentiability of `partialDeriv α φ` at a $C^2$ point. -/
theorem differentiableAt_partialDeriv {α : Fin 4} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (partialDeriv α φ) x :=
  (contDiffAt_partialDeriv hφ (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Contravariant gradient $\varphi^{,\alpha} = g^{\alpha\alpha} \partial_\alpha \varphi$. -/
def gradContravariant (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  minkowskiMetric α α * partialDeriv α φ x
/-- Defining formula for `gradContravariant`. -/
theorem gradContravariant_def (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    gradContravariant φ x α = minkowskiMetric α α * partialDeriv α φ x := rfl
@[simp, grind =] theorem gradContravariant_zero (x : Fin 4 → ℝ) (α : Fin 4) :
    gradContravariant 0 x α = 0 := by simp [gradContravariant_def]
@[simp] theorem gradContravariant_const (c : ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    gradContravariant (fun _ ↦ c) x α = 0 := by simp [gradContravariant_def]
@[simp] theorem gradContravariant_neg (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    gradContravariant (fun y ↦ -φ y) x α = -gradContravariant φ x α := by
  simp [gradContravariant_def]
/-- Sum rule for `gradContravariant`. -/
theorem gradContravariant_add {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (α : Fin 4) :
    gradContravariant (fun y ↦ φ y + ψ y) x α =
      gradContravariant φ x α + gradContravariant ψ x α := by
  simp only [gradContravariant_def, partialDeriv_add hφ hψ]; ring
/-- Difference rule for `gradContravariant`. -/
theorem gradContravariant_sub {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (α : Fin 4) :
    gradContravariant (fun y ↦ φ y - ψ y) x α =
      gradContravariant φ x α - gradContravariant ψ x α := by
  simp only [gradContravariant_def, partialDeriv_sub hφ hψ]; ring
/-- Constant scalar-multiple rule for `gradContravariant`. -/
theorem gradContravariant_const_mul (c : ℝ) {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (α : Fin 4) :
    gradContravariant (fun y ↦ c * φ y) x α = c * gradContravariant φ x α := by
  simp only [gradContravariant_def, partialDeriv_const_mul c hφ]; ring
/-- Product rule for `gradContravariant`. -/
theorem gradContravariant_mul {φ ψ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (α : Fin 4) :
    gradContravariant (fun y ↦ φ y * ψ y) x α =
      gradContravariant φ x α * ψ x + φ x * gradContravariant ψ x α := by
  simp only [gradContravariant_def, partialDeriv_mul hφ hψ]; ring
/-- Single-variable chain rule for `gradContravariant`. -/
theorem gradContravariant_comp {F : ℝ → ℝ} {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F (φ x)) (hφ : DifferentiableAt ℝ φ x) (α : Fin 4) :
    gradContravariant (fun y ↦ F (φ y)) x α = deriv F (φ x) * gradContravariant φ x α := by
  simp only [gradContravariant_def, partialDeriv_comp hF hφ]; ring

/-- Minkowski pairing of a vector with a contravariant gradient equals
$\sum_\alpha u^\alpha \partial_\alpha \varphi$. -/
theorem minkowskiInner_gradContravariant (u : Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) :
    minkowskiInner u (gradContravariant φ x) = ∑ α : Fin 4, u α * partialDeriv α φ x := by
  rw [minkowskiInner_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [gradContravariant_def, show minkowskiMetric α α * u α *
    (minkowskiMetric α α * partialDeriv α φ x) =
      (minkowskiMetric α α * minkowskiMetric α α) * (u α * partialDeriv α φ x) by ring,
    minkowskiMetric_mul_self, one_mul]
/-- Minkowski pairing of a contravariant gradient on the left with a vector. -/
theorem minkowskiInner_gradContravariant_left (φ : (Fin 4 → ℝ) → ℝ) (x v : Fin 4 → ℝ) :
    minkowskiInner (gradContravariant φ x) v = ∑ α : Fin 4, partialDeriv α φ x * v α := by
  rw [minkowskiInner_comm, minkowskiInner_gradContravariant]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
/-- Squared Minkowski norm $\varphi_{,\gamma} \varphi^{,\gamma}$ of the gradient. -/
theorem minkowskiInner_gradContravariant_self (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    minkowskiInner (gradContravariant φ x) (gradContravariant φ x) =
      ∑ α : Fin 4, minkowskiMetric α α * (partialDeriv α φ x) ^ 2 := by
  rw [minkowskiInner_gradContravariant]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [gradContravariant_def]; ring
/-- Commutation of coordinate partial derivative and contravariant gradient for $C^2$ fields. -/
theorem partialDeriv_gradContravariant_comm (α γ : Fin 4) {φ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    partialDeriv α (fun y ↦ gradContravariant φ y γ) x =
      minkowskiMetric γ γ * partialDeriv γ (partialDeriv α φ) x := by
  simp only [gradContravariant_def]
  rw [partialDeriv_const_mul (minkowskiMetric γ γ) (differentiableAt_partialDeriv hφ),
    partialDeriv_comm hφ]
/-- Continuous differentiability of `gradContravariant φ` at a point. -/
theorem contDiffAt_gradContravariant {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    {m n : ℕ∞ω} (hφ : ContDiffAt ℝ n φ x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (gradContravariant φ) x :=
  contDiffAt_pi.mpr fun _ ↦ by
    simpa only [gradContravariant_def] using contDiffAt_const.mul (contDiffAt_partialDeriv hφ hmn)
/-- Continuous differentiability of one coordinate of `gradContravariant φ` at a point. -/
theorem contDiffAt_gradContravariant_apply (α : Fin 4) {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    {m n : ℕ∞ω} (hφ : ContDiffAt ℝ n φ x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y ↦ gradContravariant φ y α) x :=
  (contDiffAt_pi.mp (contDiffAt_gradContravariant hφ hmn)) α
/-- Continuous differentiability of `gradContravariant φ` on an open set. -/
theorem contDiffOn_gradContravariant {φ : (Fin 4 → ℝ) → ℝ} {Ω : Set (Fin 4 → ℝ)}
    {m n : ℕ∞ω} (hφ : ContDiffOn ℝ n φ Ω) (hΩ : IsOpen Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (gradContravariant φ) Ω :=
  contDiffOn_pi.mpr fun _ ↦ by
    simpa only [gradContravariant_def] using
      contDiffOn_const.mul (contDiffOn_partialDeriv hφ hΩ hmn)

/-- Spacetime divergence $V^\beta_{,\beta} = \sum_\beta \partial_\beta V^\beta$ of a 4-vector
field. -/
def vecDiv (V : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ β : Fin 4, partialDeriv β (fun y ↦ V y β) x
/-- Defining formula for `vecDiv`. -/
theorem vecDiv_def (V : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    vecDiv V x = ∑ β : Fin 4, partialDeriv β (fun y ↦ V y β) x := rfl
/-- Local equality of vector fields implies equality of divergences. -/
theorem vecDiv_congr_of_eventuallyEq {V W : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (h : V =ᶠ[𝓝 x] W) : vecDiv V x = vecDiv W x :=
  Finset.sum_congr rfl fun β _ ↦
    partialDeriv_congr_of_eventuallyEq (h.mono fun _ hy ↦ congrFun hy β)
@[simp, grind =] theorem vecDiv_zero (x : Fin 4 → ℝ) : vecDiv 0 x = 0 := by simp [vecDiv_def]
@[simp] theorem vecDiv_const (c : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    vecDiv (fun _ ↦ c) x = 0 := by simp [vecDiv_def]
@[simp] theorem vecDiv_neg (V : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    vecDiv (fun y ↦ -V y) x = -vecDiv V x := by simp [vecDiv_def, Finset.sum_neg_distrib]
/-- Sum rule for `vecDiv`. -/
theorem vecDiv_add {V W : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hV : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ V y β) x)
    (hW : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ W y β) x) :
    vecDiv (fun y ↦ V y + W y) x = vecDiv V x + vecDiv W x := by
  simp only [vecDiv_def, Pi.add_apply]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ partialDeriv_add (hV β) (hW β)
/-- Difference rule for `vecDiv`. -/
theorem vecDiv_sub {V W : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hV : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ V y β) x)
    (hW : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ W y β) x) :
    vecDiv (fun y ↦ V y - W y) x = vecDiv V x - vecDiv W x := by
  simp only [vecDiv_def, Pi.sub_apply]; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ partialDeriv_sub (hV β) (hW β)
/-- Product rule $(\nu U^\beta)_{,\beta} = \nu U^\beta_{,\beta} + \nu_{,\beta} U^\beta$
for `vecDiv`. -/
theorem vecDiv_smul {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hν : DifferentiableAt ℝ ν x) (hU : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ U y β) x) :
    vecDiv (fun y ↦ ν y • U y) x =
      ν x * vecDiv U x + ∑ β : Fin 4, partialDeriv β ν x * U x β := by
  simp only [vecDiv_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [partialDeriv_mul hν (hU β)]; ring
/-- Product rule for `vecDiv` written with pointwise multiplication. -/
theorem vecDiv_mul {ν : (Fin 4 → ℝ) → ℝ} {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hν : DifferentiableAt ℝ ν x) (hU : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ U y β) x) :
    vecDiv (fun y β ↦ ν y * U y β) x =
      ν x * vecDiv U x + ∑ β : Fin 4, partialDeriv β ν x * U x β := vecDiv_smul hν hU

/-- Spacetime divergence $T^{\alpha\beta}_{,\beta} = \sum_\beta \partial_\beta T^{\alpha\beta}$
of a 2-tensor field. -/
def tensorDiv (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) : ℝ :=
  ∑ β : Fin 4, partialDeriv β (fun y ↦ T y α β) x
/-- Defining formula for `tensorDiv`. -/
theorem tensorDiv_def (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    tensorDiv T x α = ∑ β : Fin 4, partialDeriv β (fun y ↦ T y α β) x := rfl
/-- Local equality of 2-tensor fields implies equality of tensor divergences. -/
theorem tensorDiv_congr_of_eventuallyEq {T S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {x : Fin 4 → ℝ} (h : T =ᶠ[𝓝 x] S) (α : Fin 4) : tensorDiv T x α = tensorDiv S x α :=
  Finset.sum_congr rfl fun β _ ↦
    partialDeriv_congr_of_eventuallyEq (h.mono fun _ hy ↦ congrFun (congrFun hy α) β)
@[simp, grind =] theorem tensorDiv_zero (x : Fin 4 → ℝ) (α : Fin 4) :
    tensorDiv 0 x α = 0 := by simp [tensorDiv_def]
@[simp] theorem tensorDiv_const (C : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    tensorDiv (fun _ ↦ C) x α = 0 := by simp [tensorDiv_def]
@[simp] theorem tensorDiv_neg (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (α : Fin 4) : tensorDiv (fun y ↦ -T y) x α = -tensorDiv T x α := by
  simp [tensorDiv_def, Finset.sum_neg_distrib]
/-- Sum rule for `tensorDiv`. -/
theorem tensorDiv_add {T S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hT : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ T y α β) x)
    (hS : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ S y α β) x) (α : Fin 4) :
    tensorDiv (fun y ↦ T y + S y) x α = tensorDiv T x α + tensorDiv S x α := by
  simp only [tensorDiv_def, Pi.add_apply]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ partialDeriv_add (hT α β) (hS α β)
/-- Difference rule for `tensorDiv`. -/
theorem tensorDiv_sub {T S : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hT : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ T y α β) x)
    (hS : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y ↦ S y α β) x) (α : Fin 4) :
    tensorDiv (fun y ↦ T y - S y) x α = tensorDiv T x α - tensorDiv S x α := by
  simp only [tensorDiv_def, Pi.sub_apply]; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ partialDeriv_sub (hT α β) (hS α β)
/-- Divergence of a scalar multiple of the Minkowski metric equals its contravariant gradient. -/
theorem tensorDiv_mul_minkowskiMetric {p : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hp : DifferentiableAt ℝ p x) (α : Fin 4) :
    tensorDiv (fun y γ β ↦ p y * minkowskiMetric γ β) x α = gradContravariant p x α := by
  rw [tensorDiv_def, gradContravariant_def]
  refine (Finset.sum_eq_single α (fun β _ hβα ↦ by simp [minkowskiMetric_of_ne hβα.symm])
    (fun h ↦ (h (Finset.mem_univ α)).elim)).trans ?_
  simp_rw [mul_comm (p _) (minkowskiMetric α α)]
  exact partialDeriv_const_mul (minkowskiMetric α α) hp
/-- Divergence of an outer product $V^\alpha W^\beta$ of two 4-vector fields. -/
theorem tensorDiv_mul_vec {V W : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ} {α : Fin 4}
    (hV : DifferentiableAt ℝ (fun y ↦ V y α) x)
    (hW : ∀ β : Fin 4, DifferentiableAt ℝ (fun y ↦ W y β) x) :
    tensorDiv (fun y γ β ↦ V y γ * W y β) x α =
      (∑ β : Fin 4, W x β * partialDeriv β (fun y ↦ V y α) x) + V x α * vecDiv W x := by
  simp only [tensorDiv_def, vecDiv_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [partialDeriv_mul hV (hW β)]; ring

/-- Spacetime d'Alembertian $\Box \varphi = (\varphi^{,\gamma})_{,\gamma}$. -/
def dalembertian (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ γ : Fin 4, partialDeriv γ (fun y ↦ gradContravariant φ y γ) x
/-- Defining formula for `dalembertian`. -/
theorem dalembertian_def (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    dalembertian φ x = ∑ γ : Fin 4, partialDeriv γ (fun y ↦ gradContravariant φ y γ) x := rfl
/-- Expression of the d'Alembertian as the divergence of `gradContravariant`. -/
theorem dalembertian_eq_vecDiv_gradContravariant (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    dalembertian φ x = vecDiv (gradContravariant φ) x := rfl
@[simp, grind =] theorem dalembertian_zero (x : Fin 4 → ℝ) : dalembertian 0 x = 0 := by
  simp [dalembertian_def]
@[simp] theorem dalembertian_const (c : ℝ) (x : Fin 4 → ℝ) :
    dalembertian (fun _ ↦ c) x = 0 := by simp [dalembertian_def]
@[simp] theorem dalembertian_neg (φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    dalembertian (fun y ↦ -φ y) x = -dalembertian φ x := by
  simp [dalembertian_def, Finset.sum_neg_distrib]

/-- Orthogonality of $U_\alpha = g_{\alpha\alpha} U^\alpha$ and $\partial_\beta U^\alpha$
along any unit timelike velocity field on an open set. -/
theorem minkowskiInner_partialDeriv_self_eq_zero {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} (hU : ∀ y ∈ Ω, IsUnitTimelike (U y))
    {x : Fin 4 → ℝ} (hx : x ∈ Ω)
    (hdiff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ U y α) x) (β : Fin 4) :
    ∑ α : Fin 4, minkowskiMetric α α * U x α * partialDeriv β (fun y ↦ U y α) x = 0 := by
  have hev : (fun y ↦ minkowskiInner (U y) (U y)) =ᶠ[𝓝 x] (fun _ ↦ (-1 : ℝ)) :=
    Eventually.mono (hΩ.mem_nhds hx) fun y hy ↦ (isUnitTimelike_def (U y)).mp (hU y hy)
  have hzero : partialDeriv β (fun y ↦ minkowskiInner (U y) (U y)) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv_const]
  have hfun : (fun y ↦ minkowskiInner (U y) (U y)) =
      fun y ↦ ∑ α : Fin 4, minkowskiMetric α α * U y α * U y α :=
    funext fun y ↦ minkowskiInner_eq_sum (U y) (U y)
  have hsum_deriv := partialDeriv_sum (α := β) Finset.univ
    (F := fun α y ↦ minkowskiMetric α α * U y α * U y α) (x := x) fun α _ ↦
      ((hdiff α).const_mul (minkowskiMetric α α)).mul (hdiff α)
  have hsum : partialDeriv β (fun y ↦ minkowskiInner (U y) (U y)) x =
      2 * ∑ α : Fin 4, minkowskiMetric α α * U x α * partialDeriv β (fun y ↦ U y α) x := by
    rw [hfun, hsum_deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_mul ((hdiff α).const_mul (minkowskiMetric α α)) (hdiff α),
      partialDeriv_const_mul (minkowskiMetric α α) (hdiff α)]; ring
  linarith

end DifferentialCalculus

section OneDimensionalReduction

private theorem partialDeriv_comp_one_aux (α : Fin 4) (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv α (fun y ↦ g (y 1)) x = if α = 1 then deriv g (x 1) else 0 := by
  by_cases hg : DifferentiableAt ℝ g (x 1)
  · let proj1 : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
    have hcomp : HasFDerivAt (fun y ↦ g (y 1)) (deriv g (x 1) • proj1) x :=
      hg.hasDerivAt.comp_hasFDerivAt x proj1.hasFDerivAt
    rw [partialDeriv_def, hcomp.fderiv, smul_apply, smul_eq_mul]
    by_cases hα : α = 1
    · subst hα; simp [proj1]
    · simp [proj1, hα]
  · have hnd : ¬ DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ g (y 1)) x := by
      intro hd
      let embed : ℝ → Fin 4 → ℝ := fun t ↦ x + (t - x 1) • Pi.single 1 1
      have hemb : DifferentiableAt ℝ embed (x 1) := (differentiableAt_const x).add
        (((differentiableAt_id).sub (differentiableAt_const (x 1))).smul_const _)
      have h0 : embed (x 1) = x := by simp [embed]
      have hcomp := (show DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ g (y 1)) (embed (x 1)) by
        rwa [h0]).comp (x 1) hemb
      rw [show ((fun y : Fin 4 → ℝ ↦ g (y 1)) ∘ embed) = g by ext t; simp [embed]] at hcomp
      exact hg hcomp
    rw [partialDeriv_def, fderiv_zero_of_not_differentiableAt hnd,
      deriv_zero_of_not_differentiableAt hg]; simp

/-- Time partial derivative of a 1D profile $x \mapsto g(x^1)$ vanishes. -/
theorem partialDeriv_comp_one_zero (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 0 (fun y ↦ g (y 1)) x = 0 := by simp [partialDeriv_comp_one_aux]
/-- Spatial $x^1$-partial derivative of a 1D profile $x \mapsto g(x^1)$ equals $g'(x^1)$. -/
theorem partialDeriv_comp_one_one (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 1 (fun y ↦ g (y 1)) x = deriv g (x 1) := by simp [partialDeriv_comp_one_aux]
/-- Transverse $x^2$-partial derivative of a 1D profile $x \mapsto g(x^1)$ vanishes. -/
theorem partialDeriv_comp_one_two (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 2 (fun y ↦ g (y 1)) x = 0 := by simp [partialDeriv_comp_one_aux]
/-- Transverse $x^3$-partial derivative of a 1D profile $x \mapsto g(x^1)$ vanishes. -/
theorem partialDeriv_comp_one_three (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    partialDeriv 3 (fun y ↦ g (y 1)) x = 0 := by simp [partialDeriv_comp_one_aux]

/-- Contravariant gradient of a 1D profile $x \mapsto g(x^1)$. -/
theorem gradContravariant_comp_one (g : ℝ → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    gradContravariant (fun y ↦ g (y 1)) x α = if α = 1 then deriv g (x 1) else 0 := by
  rw [gradContravariant_def, partialDeriv_comp_one_aux]
  split_ifs with hα
  · subst hα; rw [minkowskiMetric_self_ne_zero (by decide), one_mul]
  · rw [mul_zero]

/-- Squared Minkowski norm of the gradient of a 1D profile $x \mapsto g(x^1)$. -/
theorem minkowskiInner_gradContravariant_comp_one (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    minkowskiInner (gradContravariant (fun y ↦ g (y 1)) x)
        (gradContravariant (fun y ↦ g (y 1)) x) = deriv g (x 1) ^ 2 := by
  rw [minkowskiInner_gradContravariant_self, Fin.sum_univ_four]
  simp [partialDeriv_comp_one_zero, partialDeriv_comp_one_one,
    partialDeriv_comp_one_two, partialDeriv_comp_one_three, (by decide : (1 : Fin 4) ≠ 0)]

/-- D'Alembertian of a 1D profile $x \mapsto g(x^1)$ reduces to $g''(x^1)$. -/
theorem dalembertian_comp_one (g : ℝ → ℝ) (x : Fin 4 → ℝ) :
    dalembertian (fun y ↦ g (y 1)) x = deriv (deriv g) (x 1) := by
  rw [dalembertian_def, Fin.sum_univ_four]
  have hfun : ∀ γ : Fin 4,
      (fun y ↦ gradContravariant (fun z ↦ g (z 1)) y γ) =
        if γ = 1 then (fun y ↦ deriv g (y 1)) else (fun _ ↦ 0) := fun γ ↦ by
    ext y; rw [gradContravariant_comp_one]; split_ifs <;> rfl
  simp only [hfun]
  simp [(by decide : (0 : Fin 4) ≠ 1), (by decide : (2 : Fin 4) ≠ 1),
    (by decide : (3 : Fin 4) ≠ 1), partialDeriv_comp_one_one]

/-- Divergence of a 1D vector field $x \mapsto V(x^1)$ reduces to $(V^1)'(x^1)$. -/
theorem vecDiv_comp_one (V : ℝ → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    vecDiv (fun y ↦ V (y 1)) x = deriv (fun t ↦ V t 1) (x 1) := by
  rw [vecDiv_def, Fin.sum_univ_four, partialDeriv_comp_one_zero (fun t ↦ V t 0) x,
    partialDeriv_comp_one_one (fun t ↦ V t 1) x, partialDeriv_comp_one_two (fun t ↦ V t 2) x,
    partialDeriv_comp_one_three (fun t ↦ V t 3) x]; ring

/-- Divergence of a 1D 2-tensor field $x \mapsto T(x^1)$ reduces to $(T^{\alpha 1})'(x^1)$. -/
theorem tensorDiv_comp_one (T : ℝ → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    tensorDiv (fun y ↦ T (y 1)) x α = deriv (fun t ↦ T t α 1) (x 1) := by
  rw [tensorDiv_def, Fin.sum_univ_four, partialDeriv_comp_one_zero (fun t ↦ T t α 0) x,
    partialDeriv_comp_one_one (fun t ↦ T t α 1) x, partialDeriv_comp_one_two (fun t ↦ T t α 2) x,
    partialDeriv_comp_one_three (fun t ↦ T t α 3) x]; ring

/-- Regularity preservation under composition with the $x^1$ coordinate projection. -/
theorem contDiff_comp_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {n : ℕ∞ω} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : Fin 4 → ℝ ↦ g (y 1)) :=
  hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff

end OneDimensionalReduction

end Papers.arxiv_2308_12135

end
