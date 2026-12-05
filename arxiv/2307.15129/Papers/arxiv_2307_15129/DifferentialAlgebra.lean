module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Caleb, Gianmario Merisio, Pierluigi
   Di Lizia, Francesco Topputo, "Stable sets mapping with Taylor differential algebra with
   application to ballistic capture orbits around Mars", arXiv:2307.15129,
   https://arxiv.org/abs/2307.15129v1, DOI: https://doi.org/10.1007/s10569-022-10090-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_15129.Defs

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Taylor Differential Algebra and Automatic Domain Splitting

Algebraic and analytic theory of Berz's truncated Taylor differential algebra `TaylorDA v k`,
multivariate $C^{k+1}$ Taylor remainder bounds and dyadic contraction on `BoxDomain v`, and
recursive automatic domain splitting (`ADSTree`, `buildADSTree`, `runADS`) for ballistic capture
set mapping around Mars.

## Main declarations

* **Truncated Taylor differential algebra (`TaylorDA v k`)**: `toTaylorDA`, `constPart`,
  `sub_constPart_pow_eq_zero`, `toTaylorDA_X_pow_succ`, `toTaylorDA_X_zero_pow_ne_zero`,
  `marsTaylorDA_X_zero_pow_daOrder_ne_zero`, `taylorDAInv`, `mul_taylorDAInv`, `taylorDAInv_mul`,
  `isUnit_taylorDA_iff`, `taylorDATrunc`, `taylorDAPDeriv`, `taylorDAPDeriv_mul`,
  `taylorDAPDeriv_pow`, `taylorDAPDeriv_taylorDAInv`, `taylorDAPDeriv_comm`.
* **Multivariate $C^{k+1}$ Taylor bounds and dyadic box contraction**: `BoxDomain.convex_closedSet`,
  `BoxDomain.norm_sub_center_le`, `BoxDomain.abs_sub_highOrderTaylorPoly_le_of_contDiffAt`,
  `BoxDomain.abs_sub_highOrderTaylorPoly_le`,
  `BoxDomain.abs_sub_highOrderTaylorPoly_le_of_lipschitz`, `BoxDomain.uniformScale`,
  `BoxDomain.norm_uniformScale_halfWidth`, `BoxDomain.uniformScale_taylorErrorBound`,
  `BoxDomain.abs_sub_highOrderTaylorPoly_uniformScale_le`,
  `BoxDomain.exists_uniformScale_taylorError_lt`,
  `exists_uniformScale_marsSearchBox_taylorError_lt`.
* **Automatic domain splitting (`ADSTree`, `buildADSTree`, `runADS`)**: `BoxDomain.bisectLeft`,
  `BoxDomain.bisectRight`, `BoxDomain.disjoint_bisectLeft_bisectRight_iocSet`,
  `BoxDomain.bisectLeft_union_bisectRight_iocSet`,
  `BoxDomain.bisectLeft_union_bisectRight_closedSet`, `BoxDomain.volume_iocSet`,
  `BoxDomain.volume_closedSet`, `BoxDomain.volume_bisectLeft_eq_bisectRight`,
  `volume_marsSearchBox_iocSet`, `ADSTree.leaves`, `ADSTree.leafCount`, `buildADSTree`, `runADS`,
  `runADS_leaves_pairwise_disjoint_iocSet`, `biUnion_runADS_leaves_iocSet`,
  `biUnion_runADS_leaves_closedSet`, `sum_volume_runADS_leaves_iocSet`, `one_le_runADS_leafCount`,
  `runADS_leafCount_le_two_pow`, `ADSResolutionConfig.maxSubdomains`,
  `marsLowResConfig_empirical_le_maxSubdomains`, `marsHighResConfig_empirical_le_maxSubdomains`,
  `mem_runADS_leaves_consistent_iff`, `mem_runADS_leaves_splits_le`,
  `mem_runADS_leaves_inconsistent_iff`, `sum_pixelDensity_eq_hundred`,
  `sum_runADS_pixelDensity_eq_hundred`.

## Source correspondence

Formalizes the differential-algebra and automatic-domain-splitting foundations of T. Caleb,
G. Merisio, P. Di Lizia, and F. Topputo, *Stable sets mapping with Taylor differential algebra
with application to ballistic capture orbits around Mars*, `arXiv:2307.15129v1`: ,
, , , ,
, .

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics.BallisticCapture

/-! ### Section 1: Algebraic Berz Differential Algebra `TaylorDA v k` -/

section BerzAlgebra

private noncomputable def maxIdeal (v : ℕ) : Ideal (MvPolynomial (Fin v) ℝ) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin v → MvPolynomial (Fin v) ℝ))
private lemma truncIdeal_eq_maxIdeal_pow (v k : ℕ) : truncIdeal v k = (maxIdeal v) ^ (k + 1) :=
  truncIdeal_def v k
private lemma X_mem_maxIdeal {v : ℕ} (j : Fin v) :
    (MvPolynomial.X j : MvPolynomial (Fin v) ℝ) ∈ maxIdeal v := Ideal.subset_span ⟨j, rfl⟩
private lemma maxIdeal_le_ker_eval_zero (v : ℕ) :
    maxIdeal v ≤ RingHom.ker (MvPolynomial.eval (0 : Fin v → ℝ)) := by
  rw [maxIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker]

/-- Every polynomial in the truncation ideal `truncIdeal v k` vanishes at the origin. -/
theorem eval_zero_of_mem_truncIdeal {v k : ℕ} {p : MvPolynomial (Fin v) ℝ}
    (hp : p ∈ truncIdeal v k) : MvPolynomial.eval (0 : Fin v → ℝ) p = 0 := by
  rw [truncIdeal_eq_maxIdeal_pow] at hp
  exact maxIdeal_le_ker_eval_zero v (Ideal.pow_le_self (Nat.succ_ne_zero k) hp)

private lemma sub_C_eval_zero_mem_maxIdeal {v : ℕ} (p : MvPolynomial (Fin v) ℝ) :
    p - MvPolynomial.C (MvPolynomial.eval (0 : Fin v → ℝ) p) ∈ maxIdeal v := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (MvPolynomial.C ((MvPolynomial.eval 0) p) +
        MvPolynomial.C ((MvPolynomial.eval 0) q)) =
        (p - MvPolynomial.C ((MvPolynomial.eval 0) p)) +
          (q - MvPolynomial.C ((MvPolynomial.eval 0) q)) by ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p j _ =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ p (X_mem_maxIdeal j)

/-- Canonical $\mathbb{R}$-algebra quotient map onto `TaylorDA v k`. -/
noncomputable def toTaylorDA {v k : ℕ} : MvPolynomial (Fin v) ℝ →ₐ[ℝ] TaylorDA v k :=
  Ideal.Quotient.mkₐ ℝ (truncIdeal v k)
theorem toTaylorDA_def {v k : ℕ} :
    (toTaylorDA : MvPolynomial (Fin v) ℝ →ₐ[ℝ] TaylorDA v k) =
      Ideal.Quotient.mkₐ ℝ (truncIdeal v k) := rfl
/-- Surjectivity of the canonical projection `toTaylorDA` onto `TaylorDA v k`. -/
theorem toTaylorDA_surjective (v k : ℕ) :
    Function.Surjective (toTaylorDA : MvPolynomial (Fin v) ℝ →ₐ[ℝ] TaylorDA v k) :=
  Ideal.Quotient.mkₐ_surjective ℝ (truncIdeal v k)
/-- A polynomial maps to zero in `TaylorDA v k` if and only if it lies in `truncIdeal v k`. -/
theorem toTaylorDA_eq_zero_iff {v k : ℕ} {p : MvPolynomial (Fin v) ℝ} :
    (toTaylorDA p : TaylorDA v k) = 0 ↔ p ∈ truncIdeal v k := Ideal.Quotient.eq_zero_iff_mem
/-- `toTaylorDA` sends constant polynomials `MvPolynomial.C c` to scalar multiples of `1`. -/
theorem toTaylorDA_C {v k : ℕ} (c : ℝ) :
    (toTaylorDA (MvPolynomial.C c) : TaylorDA v k) = algebraMap ℝ (TaylorDA v k) c :=
  toTaylorDA.commutes c

/-- Constant-part ring homomorphism extracting the zeroth-order value in `TaylorDA v k`. -/
noncomputable def constPart {v k : ℕ} : TaylorDA v k →+* ℝ :=
  Ideal.Quotient.lift (truncIdeal v k) (MvPolynomial.eval (0 : Fin v → ℝ))
    (fun _ hp ↦ eval_zero_of_mem_truncIdeal hp)
theorem constPart_def {v k : ℕ} :
    (constPart : TaylorDA v k →+* ℝ) = Ideal.Quotient.lift (truncIdeal v k)
      (MvPolynomial.eval (0 : Fin v → ℝ)) (fun _ hp ↦ eval_zero_of_mem_truncIdeal hp) := rfl
/-- Evaluating `constPart` on `toTaylorDA p` evaluates `p` at `0`. -/
theorem constPart_toTaylorDA {v k : ℕ} (p : MvPolynomial (Fin v) ℝ) :
    constPart (toTaylorDA p : TaylorDA v k) = MvPolynomial.eval (0 : Fin v → ℝ) p := rfl
/-- Constant polynomials evaluate under `constPart` to their scalar value. -/
@[grind =] theorem constPart_toTaylorDA_C {v k : ℕ} (c : ℝ) :
    constPart (toTaylorDA (MvPolynomial.C c) : TaylorDA v k) = c := by
  rw [constPart_toTaylorDA, MvPolynomial.eval_C]
@[simp, grind =] theorem constPart_algebraMap {v k : ℕ} (c : ℝ) :
    constPart (algebraMap ℝ (TaylorDA v k) c) = c := by rw [← toTaylorDA_C, constPart_toTaylorDA_C]
@[simp, grind =] theorem constPart_toTaylorDA_X {v k : ℕ} (j : Fin v) :
    constPart (toTaylorDA (MvPolynomial.X j) : TaylorDA v k) = 0 := by
  rw [constPart_toTaylorDA, MvPolynomial.eval_X, Pi.zero_apply]
@[simp, grind =] theorem constPart_smul {v k : ℕ} (c : ℝ) (z : TaylorDA v k) :
    constPart (c • z) = c * constPart z := by rw [Algebra.smul_def, map_mul, constPart_algebraMap]

/-- **Nilpotency of the purely differential part**: `(z - constPart z) ^ (k + 1) = 0`. -/
theorem sub_constPart_pow_eq_zero {v k : ℕ} (z : TaylorDA v k) :
    (z - algebraMap ℝ (TaylorDA v k) (constPart z)) ^ (k + 1) = 0 := by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v k z
  rw [constPart_toTaylorDA, ← toTaylorDA_C, ← map_sub, ← map_pow, toTaylorDA_eq_zero_iff,
    truncIdeal_eq_maxIdeal_pow]
  exact Ideal.pow_mem_pow (sub_C_eval_zero_mem_maxIdeal p) (k + 1)

/-- Every jet in `TaylorDA v k` with zero constant part is nilpotent of index at most `k + 1`. -/
theorem pow_eq_zero_of_constPart_eq_zero {v k : ℕ} {z : TaylorDA v k} (hz : constPart z = 0) :
    z ^ (k + 1) = 0 := by simpa [hz] using sub_constPart_pow_eq_zero z
/-- Coordinate perturbation generators in `TaylorDA v k` vanish at the $(k + 1)$-st power. -/
@[simp, grind =] theorem toTaylorDA_X_pow_succ {v k : ℕ} (j : Fin v) :
    (toTaylorDA (MvPolynomial.X j) : TaylorDA v k) ^ (k + 1) = 0 :=
  pow_eq_zero_of_constPart_eq_zero (constPart_toTaylorDA_X j)

/-- **Order-$k$ nilpotency sharpness**: in `TaylorDA (v + 1) k`, the $k$-th power of the first
coordinate generator `X 0` is nonzero. -/
theorem toTaylorDA_X_zero_pow_ne_zero (v k : ℕ) :
    (toTaylorDA (MvPolynomial.X (0 : Fin (v + 1))) : TaylorDA (v + 1) k) ^ k ≠ 0 := by
  rw [← map_pow, ne_eq, toTaylorDA_eq_zero_iff, truncIdeal_eq_maxIdeal_pow]; intro hmem
  let φ : MvPolynomial (Fin (v + 1)) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  have hle : maxIdeal (v + 1) ≤ Ideal.comap φ (Ideal.span {Polynomial.X}) := by
    rw [maxIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp [φ]
  have hmap : Ideal.map φ ((maxIdeal (v + 1)) ^ (k + 1)) ≤
      Ideal.span {Polynomial.X ^ (k + 1)} := by
    rw [Ideal.map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono ((Ideal.map_mono hle).trans Ideal.map_comap_le) (k + 1)
  have hdvd : (Polynomial.X : Polynomial ℝ) ^ (k + 1) ∣ φ (MvPolynomial.X 0 ^ k) :=
    Ideal.mem_span_singleton.mp (hmap (Ideal.mem_map_of_mem φ hmem))
  rw [show φ (MvPolynomial.X 0 ^ k) = (Polynomial.X : Polynomial ℝ) ^ k by simp [φ]] at hdvd
  obtain ⟨r, hr⟩ := hdvd
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff k) hr
  rw [Polynomial.coeff_X_pow_self, pow_succ, mul_assoc, Polynomial.coeff_X_pow_mul'] at hcoeff
  simp at hcoeff

/-- Concrete non-vanishing of `X 0 ^ 20` in `TaylorDA 2 marsLowResConfig.daOrder`. -/
theorem marsTaylorDA_X_zero_pow_daOrder_ne_zero :
    (toTaylorDA (MvPolynomial.X (0 : Fin 2)) : TaylorDA 2 marsLowResConfig.daOrder) ^
      marsLowResConfig.daOrder ≠ 0 :=
  toTaylorDA_X_zero_pow_ne_zero 1 marsLowResConfig.daOrder
/-- Finite geometric-series multiplicative inverse in `TaylorDA v k`. -/
noncomputable def taylorDAInv {v k : ℕ} (z : TaylorDA v k) : TaylorDA v k :=
  (constPart z)⁻¹ • ∑ m ∈ Finset.range (k + 1),
    (-(constPart z)⁻¹ • (z - algebraMap ℝ (TaylorDA v k) (constPart z))) ^ m
theorem taylorDAInv_def {v k : ℕ} (z : TaylorDA v k) :
    taylorDAInv z = (constPart z)⁻¹ • ∑ m ∈ Finset.range (k + 1),
      (-(constPart z)⁻¹ • (z - algebraMap ℝ (TaylorDA v k) (constPart z))) ^ m := rfl

private lemma one_sub_mul_geom_sum_range {R : Type*} [CommRing R] (w : R) (n : ℕ) :
    (1 - w) * ∑ m ∈ Finset.range n, w ^ m = 1 - w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Right inverse identity `z * taylorDAInv z = 1` for every jet with nonzero constant part. -/
theorem mul_taylorDAInv {v k : ℕ} {z : TaylorDA v k} (hz : constPart z ≠ 0) :
    z * taylorDAInv z = 1 := by
  rw [taylorDAInv_def]
  let c : ℝ := constPart z
  let d : TaylorDA v k := z - algebraMap ℝ (TaylorDA v k) c
  let w : TaylorDA v k := -c⁻¹ • d
  change z * (c⁻¹ • ∑ m ∈ Finset.range (k + 1), w ^ m) = 1
  have hw_nilp : w ^ (k + 1) = 0 := by
    rw [show w = (-c⁻¹) • d by simp [w, neg_smul], smul_pow, sub_constPart_pow_eq_zero z, smul_zero]
  have hz_scale : c⁻¹ • z = 1 - w := by
    rw [show z = algebraMap ℝ (TaylorDA v k) c + d by simp [d], smul_add,
      Algebra.smul_def c⁻¹ (algebraMap ℝ (TaylorDA v k) c), ← map_mul, inv_mul_cancel₀ hz, map_one]
    simp [w, sub_neg_eq_add]
  calc z * (c⁻¹ • ∑ m ∈ Finset.range (k + 1), w ^ m)
      = (c⁻¹ • z) * ∑ m ∈ Finset.range (k + 1), w ^ m := by rw [mul_smul_comm, smul_mul_assoc]
    _ = (1 - w) * ∑ m ∈ Finset.range (k + 1), w ^ m := by rw [hz_scale]
    _ = 1 - w ^ (k + 1) := one_sub_mul_geom_sum_range w (k + 1)
    _ = 1 := by rw [hw_nilp, sub_zero]

/-- Left inverse identity `taylorDAInv z * z = 1` for every jet with nonzero constant part. -/
theorem taylorDAInv_mul {v k : ℕ} {z : TaylorDA v k} (hz : constPart z ≠ 0) :
    taylorDAInv z * z = 1 := by rw [mul_comm, mul_taylorDAInv hz]
/-- **Unit characterization in `TaylorDA v k`**: `IsUnit z ↔ constPart z ≠ 0`. -/
theorem isUnit_taylorDA_iff {v k : ℕ} {z : TaylorDA v k} : IsUnit z ↔ constPart z ≠ 0 :=
  ⟨fun hu ↦ isUnit_iff_ne_zero.mp (hu.map constPart),
   fun hz ↦ IsUnit.of_mul_eq_one (taylorDAInv z) (mul_taylorDAInv hz)⟩
@[simp, grind =] theorem constPart_taylorDAInv {v k : ℕ} (z : TaylorDA v k) :
    constPart (taylorDAInv z) = (constPart z)⁻¹ := by
  by_cases hz : constPart z = 0
  · simp [taylorDAInv_def, hz]
  · have h1 := congrArg constPart (mul_taylorDAInv hz); rw [map_mul, map_one] at h1
    exact mul_left_cancel₀ hz (h1.trans (mul_inv_cancel₀ hz).symm)

/-- Antitone inclusion `truncIdeal v (k + 1) ≤ truncIdeal v k` of successive truncation ideals. -/
theorem truncIdeal_succ_le (v k : ℕ) : truncIdeal v (k + 1) ≤ truncIdeal v k := by
  rw [truncIdeal_def, truncIdeal_def]; exact Ideal.pow_le_pow_right (Nat.le_succ (k + 1))

/-- Order-lowering $\mathbb{R}$-algebra homomorphism from `TaylorDA v (k + 1)` to `TaylorDA v k`. -/
noncomputable def taylorDATrunc {v k : ℕ} : TaylorDA v (k + 1) →ₐ[ℝ] TaylorDA v k :=
  Ideal.Quotient.factorₐ ℝ (truncIdeal_succ_le v k)
theorem taylorDATrunc_def {v k : ℕ} :
    (taylorDATrunc : TaylorDA v (k + 1) →ₐ[ℝ] TaylorDA v k) =
      Ideal.Quotient.factorₐ ℝ (truncIdeal_succ_le v k) := rfl
@[simp, grind =] theorem taylorDATrunc_toTaylorDA {v k : ℕ} (p : MvPolynomial (Fin v) ℝ) :
    taylorDATrunc (toTaylorDA p : TaylorDA v (k + 1)) = (toTaylorDA p : TaylorDA v k) := rfl
@[simp, grind =] theorem constPart_taylorDATrunc {v k : ℕ} (z : TaylorDA v (k + 1)) :
    constPart (taylorDATrunc z) = constPart z := by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v (k + 1) z; rfl
/-- Surjectivity of `taylorDATrunc`. -/
theorem taylorDATrunc_surjective (v k : ℕ) :
    Function.Surjective (taylorDATrunc : TaylorDA v (k + 1) →ₐ[ℝ] TaylorDA v k) := fun z ↦ by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v k z; exact ⟨toTaylorDA p, rfl⟩

private lemma pderiv_mem_maxIdeal_pow {v : ℕ} (j : Fin v) :
    ∀ (m : ℕ) {p : MvPolynomial (Fin v) ℝ},
      p ∈ (maxIdeal v) ^ (m + 1) → MvPolynomial.pderiv j p ∈ (maxIdeal v) ^ m
  | 0, _, _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | m + 1, _, hp => by
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [MvPolynomial.pderiv_mul, pow_succ]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul (pderiv_mem_maxIdeal_pow j m ha) hb)
        (Ideal.mul_mem_right _ _ ha)
    · rw [map_add]; exact Submodule.add_mem _ hx hy

/-- `MvPolynomial.pderiv j` maps `truncIdeal v (k + 1)` into `truncIdeal v k`. -/
theorem pderiv_mem_truncIdeal {v k : ℕ} (j : Fin v) {p : MvPolynomial (Fin v) ℝ}
    (hp : p ∈ truncIdeal v (k + 1)) : MvPolynomial.pderiv j p ∈ truncIdeal v k := by
  rw [truncIdeal_eq_maxIdeal_pow] at hp ⊢; exact pderiv_mem_maxIdeal_pow j (k + 1) hp

/-- Differential-algebra partial derivative $\partial / \partial X_j$ from order `k + 1` to `k`. -/
noncomputable def taylorDAPDeriv {v k : ℕ} (j : Fin v) : TaylorDA v (k + 1) →ₗ[ℝ] TaylorDA v k :=
  Submodule.liftQ ((truncIdeal v (k + 1)).restrictScalars ℝ)
    ((toTaylorDA : MvPolynomial (Fin v) ℝ →ₐ[ℝ] TaylorDA v k).toLinearMap.comp
      (MvPolynomial.pderiv j).toLinearMap)
    (fun _ hp ↦ LinearMap.mem_ker.mpr (toTaylorDA_eq_zero_iff.mpr (pderiv_mem_truncIdeal j hp)))
theorem taylorDAPDeriv_def {v k : ℕ} (j : Fin v) :
    (taylorDAPDeriv j : TaylorDA v (k + 1) →ₗ[ℝ] TaylorDA v k) =
      Submodule.liftQ ((truncIdeal v (k + 1)).restrictScalars ℝ)
        ((toTaylorDA : MvPolynomial (Fin v) ℝ →ₐ[ℝ] TaylorDA v k).toLinearMap.comp
          (MvPolynomial.pderiv j).toLinearMap)
        (fun _ hp ↦ LinearMap.mem_ker.mpr
          (toTaylorDA_eq_zero_iff.mpr (pderiv_mem_truncIdeal j hp))) := rfl
@[simp, grind =] theorem taylorDAPDeriv_toTaylorDA {v k : ℕ} (j : Fin v)
    (p : MvPolynomial (Fin v) ℝ) :
    taylorDAPDeriv j (toTaylorDA p : TaylorDA v (k + 1)) =
      (toTaylorDA (MvPolynomial.pderiv j p) : TaylorDA v k) := rfl
@[simp, grind =] theorem taylorDAPDeriv_algebraMap {v k : ℕ} (j : Fin v) (c : ℝ) :
    taylorDAPDeriv j (algebraMap ℝ (TaylorDA v (k + 1)) c) = 0 := by
  rw [← toTaylorDA_C, taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_C, map_zero]
@[simp, grind =] theorem taylorDAPDeriv_one {v k : ℕ} (j : Fin v) :
    taylorDAPDeriv j (1 : TaylorDA v (k + 1)) = 0 := by
  simpa using taylorDAPDeriv_algebraMap (k := k) j 1
/-- Partial derivative of a coordinate generator `X j` with respect to itself in `TaylorDA`. -/
@[grind =] theorem taylorDAPDeriv_X_self {v k : ℕ} (j : Fin v) :
    taylorDAPDeriv j (toTaylorDA (MvPolynomial.X j) : TaylorDA v (k + 1)) = 1 := by
  rw [taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_X_self, map_one]
/-- Partial derivative of `X l` with respect to a distinct coordinate `j ≠ l` in `TaylorDA`. -/
@[grind =] theorem taylorDAPDeriv_X_of_ne {v k : ℕ} {j l : Fin v} (h : l ≠ j) :
    taylorDAPDeriv j (toTaylorDA (MvPolynomial.X l) : TaylorDA v (k + 1)) = 0 := by
  rw [taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_X_of_ne h, map_zero]

/-- **Leibniz product rule** for `taylorDAPDeriv` intertwining with `taylorDATrunc`. -/
theorem taylorDAPDeriv_mul {v k : ℕ} (j : Fin v) (a b : TaylorDA v (k + 1)) :
    taylorDAPDeriv j (a * b) =
      taylorDATrunc a * taylorDAPDeriv j b + taylorDAPDeriv j a * taylorDATrunc b := by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v (k + 1) a
  obtain ⟨q, rfl⟩ := toTaylorDA_surjective v (k + 1) b
  rw [← map_mul, taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
    taylorDATrunc_toTaylorDA, taylorDATrunc_toTaylorDA, taylorDAPDeriv_toTaylorDA,
    taylorDAPDeriv_toTaylorDA]; ring

/-- Power rule for `taylorDAPDeriv` on natural powers in `TaylorDA v (k + 1)`. -/
theorem taylorDAPDeriv_pow {v k : ℕ} (j : Fin v) (a : TaylorDA v (k + 1)) (n : ℕ) :
    taylorDAPDeriv j (a ^ n) = (n : ℝ) • (taylorDATrunc a ^ (n - 1) * taylorDAPDeriv j a) := by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v (k + 1) a
  rw [← map_pow, taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_pow, map_mul, map_mul, map_pow,
    taylorDATrunc_toTaylorDA, taylorDAPDeriv_toTaylorDA, Algebra.smul_def]; simp [mul_assoc]

/-- Reciprocal differentiation rule for `taylorDAInv` in `TaylorDA v (k + 1)`. -/
theorem taylorDAPDeriv_taylorDAInv {v k : ℕ} (j : Fin v) {a : TaylorDA v (k + 1)}
    (ha : constPart a ≠ 0) :
    taylorDAPDeriv j (taylorDAInv a) =
      -(taylorDAInv (taylorDATrunc a) ^ 2 * taylorDAPDeriv j a) := by
  have ha' : constPart (taylorDATrunc a) ≠ 0 := by rwa [constPart_taylorDATrunc]
  have htrunc_inv : taylorDATrunc (taylorDAInv a) = taylorDAInv (taylorDATrunc a) := by
    have h1 : taylorDATrunc a * taylorDATrunc (taylorDAInv a) = 1 := by
      rw [← map_mul, mul_taylorDAInv ha, map_one]
    calc taylorDATrunc (taylorDAInv a)
        = (taylorDAInv (taylorDATrunc a) * taylorDATrunc a) * taylorDATrunc (taylorDAInv a) := by
          rw [taylorDAInv_mul ha', one_mul]
      _ = taylorDAInv (taylorDATrunc a) * (taylorDATrunc a * taylorDATrunc (taylorDAInv a)) :=
          mul_assoc _ _ _
      _ = taylorDAInv (taylorDATrunc a) := by rw [h1, mul_one]
  have hprod : taylorDAPDeriv j (a * taylorDAInv a) = 0 := by
    rw [mul_taylorDAInv ha, taylorDAPDeriv_one]
  rw [taylorDAPDeriv_mul, htrunc_inv] at hprod
  calc taylorDAPDeriv j (taylorDAInv a)
      = taylorDAInv (taylorDATrunc a) * (taylorDATrunc a * taylorDAPDeriv j (taylorDAInv a)) := by
        rw [← mul_assoc, taylorDAInv_mul ha', one_mul]
    _ = taylorDAInv (taylorDATrunc a) *
          (-(taylorDAPDeriv j a * taylorDAInv (taylorDATrunc a))) := by
        rw [eq_neg_of_add_eq_zero_left hprod]
    _ = -(taylorDAInv (taylorDATrunc a) ^ 2 * taylorDAPDeriv j a) := by ring

/-- Symmetry of mixed differential-algebra partial derivatives. -/
theorem taylorDAPDeriv_comm {v k : ℕ} (i j : Fin v) (a : TaylorDA v (k + 2)) :
    taylorDAPDeriv i (taylorDAPDeriv j a) = taylorDAPDeriv j (taylorDAPDeriv i a) := by
  obtain ⟨p, rfl⟩ := toTaylorDA_surjective v (k + 2) a
  rw [taylorDAPDeriv_toTaylorDA, taylorDAPDeriv_toTaylorDA, taylorDAPDeriv_toTaylorDA,
    taylorDAPDeriv_toTaylorDA, MvPolynomial.pderiv_comm]

end BerzAlgebra

/-! ### Section 2: Multivariate $C^{k+1}$ Taylor Expansion and Box Remainder Contraction -/

section BoxTaylor

/-- Every half-open coordinate box `B.iocSet` is contained in its closed box `B.closedSet`. -/
theorem BoxDomain.iocSet_subset_closedSet {v : ℕ} (B : BoxDomain v) :
    B.iocSet ⊆ B.closedSet := fun _ hx j ↦ ⟨(hx j).1.le, (hx j).2⟩

/-- Convexity of the closed coordinate hyperrectangle `B.closedSet` in `Fin v → ℝ`. -/
theorem BoxDomain.convex_closedSet {v : ℕ} (B : BoxDomain v) : Convex ℝ B.closedSet := by
  intro x hx y hy a b ha hb hab j
  rw [BoxDomain.mem_closedSet_iff] at hx hy
  simp only [Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl : a * (B.center j - B.halfWidth j) + b * (B.center j - B.halfWidth j) =
      B.center j - B.halfWidth j := by linear_combination (B.center j - B.halfWidth j) * hab
  have hu : a * (B.center j + B.halfWidth j) + b * (B.center j + B.halfWidth j) =
      B.center j + B.halfWidth j := by linear_combination (B.center j + B.halfWidth j) * hab
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (hx j).1 ha, mul_le_mul_of_nonneg_left (hy j).1 hb],
    by linarith [mul_le_mul_of_nonneg_left (hx j).2 ha, mul_le_mul_of_nonneg_left (hy j).2 hb]⟩

/-- Sup-norm bound `‖x - B.center‖ ≤ ‖B.halfWidth‖` for every point `x ∈ B.closedSet`. -/
theorem BoxDomain.norm_sub_center_le {v : ℕ} {B : BoxDomain v} {x : Fin v → ℝ}
    (hx : x ∈ B.closedSet) : ‖x - B.center‖ ≤ ‖B.halfWidth‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B.halfWidth)).mpr fun j ↦ ?_
  rw [BoxDomain.mem_closedSet_iff] at hx
  have hj : |x j - B.center j| ≤ B.halfWidth j :=
    abs_sub_le_iff.mpr ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
  calc ‖(x - B.center) j‖ = |x j - B.center j| := Real.norm_eq_abs _
    _ ≤ B.halfWidth j := hj
    _ ≤ ‖B.halfWidth j‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖B.halfWidth‖ := norm_le_pi_norm B.halfWidth j

private lemma integral_one_sub_pow_eq (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = 1 / ((k : ℝ) + 1) := by
  have hcomp :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp; rw [hcomp, integral_pow]; simp

/-- **Coordinate-box $C^{k+1}$ Taylor remainder bound (local `ContDiffAt` form)**: if `f` is
$C^{k+1}$ at every point of `B.closedSet` with `‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M` on
`B.closedSet`, then for all `x ∈ B.closedSet`,
`|f x - highOrderTaylorPoly f k B.center x| ≤ M * ‖B.halfWidth‖ ^ (k + 1) / (k + 1)!`. -/
theorem BoxDomain.abs_sub_highOrderTaylorPoly_le_of_contDiffAt {v k : ℕ} {B : BoxDomain v}
    {f : (Fin v → ℝ) → ℝ} {M : ℝ} (hf : ∀ z ∈ B.closedSet, ContDiffAt ℝ (k + 1) f z)
    (hM : ∀ z ∈ B.closedSet, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M)
    {x : Fin v → ℝ} (hx : x ∈ B.closedSet) :
    |f x - Optimization.highOrderTaylorPoly f k B.center x| ≤
      M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, B.center + t • (x - B.center) ∈ B.closedSet := fun t ht ↦ by
    rw [show B.center + t • (x - B.center) = (1 - t) • B.center + t • x by
      ext j; simp [smul_eq_mul]; ring]
    exact B.convex_closedSet B.center_mem_closedSet hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (n := k) (x := B.center)
    (y := x - B.center) (fun t ht ↦ hf _ (hseg t ht))
  rw [add_sub_cancel] at htay
  have hpoly : Optimization.highOrderTaylorPoly f k B.center x =
      ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f B.center (fun _ ↦ x - B.center) := by
    rw [Optimization.highOrderTaylorPoly_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Optimization.iteratedDirectionalDeriv_def]
  have hdiff : f x - Optimization.highOrderTaylorPoly f k B.center x =
      (k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ k * iteratedFDeriv ℝ (k + 1) f (B.center + t • (x - B.center))
          (fun _ ↦ x - B.center) := by
    rw [htay, hpoly, add_sub_cancel_left]; simp [smul_eq_mul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM B.center B.center_mem_closedSet)
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hbound :
      |∫ t in (0 : ℝ)..1, (1 - t) ^ k *
          iteratedFDeriv ℝ (k + 1) f (B.center + t • (x - B.center)) (fun _ ↦ x - B.center)| ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ k * (M * ‖B.halfWidth‖ ^ (k + 1)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) k)
    rw [← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ (k + 1) f (B.center + t • (x - B.center)) (fun _ ↦ x - B.center)‖
        ≤ ‖iteratedFDeriv ℝ (k + 1) f (B.center + t • (x - B.center))‖ *
            ∏ _ : Fin (k + 1), ‖x - B.center‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ M * ‖B.halfWidth‖ ^ (k + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul (hM _ (hseg t ⟨ht.1.le, ht.2⟩))
          (pow_le_pow_left₀ (norm_nonneg _) (B.norm_sub_center_le hx) (k + 1))
          (pow_nonneg (norm_nonneg _) _) hM0
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_eq, Nat.factorial_succ]
  push_cast
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk0, hk1]

/-- **Coordinate-box $C^{k+1}$ Taylor approximation theorem**. -/
theorem BoxDomain.abs_sub_highOrderTaylorPoly_le {v k : ℕ} {B : BoxDomain v}
    {f : (Fin v → ℝ) → ℝ} {M : ℝ} (hf : ContDiff ℝ (k + 1) f)
    (hM : ∀ z ∈ B.closedSet, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M) {x : Fin v → ℝ}
    (hx : x ∈ B.closedSet) : |f x - Optimization.highOrderTaylorPoly f k B.center x| ≤
      M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
  B.abs_sub_highOrderTaylorPoly_le_of_contDiffAt (fun _ _ ↦ hf.contDiffAt) hM hx
/-- Coordinate-box Taylor remainder bound from `HasLipschitzIteratedDeriv` (`k ≥ 1`). -/
theorem BoxDomain.abs_sub_highOrderTaylorPoly_le_of_lipschitz {v k : ℕ} (hk : 1 ≤ k)
    {B : BoxDomain v} {f : (Fin v → ℝ) → ℝ} {M : ℝ} (hf : ContDiff ℝ k f)
    (hlip : Optimization.HasLipschitzIteratedDeriv f k M) {x : Fin v → ℝ} (hx : x ∈ B.closedSet) :
    |f x - Optimization.highOrderTaylorPoly f k B.center x| ≤
      M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hM0 : 0 ≤ M := ((Optimization.hasLipschitzIteratedDeriv_iff f k M).mp hlip).1
  refine (hlip.abs_sub_highOrderTaylorPoly_le hk hf B.center x).trans ?_; rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (B.norm_sub_center_le hx) (k + 1)) hM0) (Nat.cast_nonneg _)
/-- Dyadic uniform scaling of `B : BoxDomain v` by $(1 / 2)^s$ around its fixed center. -/
noncomputable def BoxDomain.uniformScale {v : ℕ} (s : ℕ) (B : BoxDomain v) : BoxDomain v where
  center := B.center
  halfWidth j := (1 / 2 : ℝ) ^ s * B.halfWidth j
  halfWidth_pos j := mul_pos (by positivity) (B.halfWidth_pos j)
theorem BoxDomain.uniformScale_def {v : ℕ} (s : ℕ) (B : BoxDomain v) :
    B.uniformScale s = ⟨B.center, fun j ↦ (1 / 2 : ℝ) ^ s * B.halfWidth j,
      fun j ↦ mul_pos (by positivity) (B.halfWidth_pos j)⟩ := rfl
@[simp, grind =] theorem BoxDomain.uniformScale_center {v : ℕ} (s : ℕ) (B : BoxDomain v) :
    (B.uniformScale s).center = B.center := rfl
@[simp, grind =] theorem BoxDomain.uniformScale_halfWidth {v : ℕ} (s : ℕ) (B : BoxDomain v)
    (j : Fin v) : (B.uniformScale s).halfWidth j = (1 / 2 : ℝ) ^ s * B.halfWidth j := rfl
@[simp, grind =] theorem BoxDomain.uniformScale_zero {v : ℕ} (B : BoxDomain v) :
    B.uniformScale 0 = B := by ext j <;> simp
/-- Composition of dyadic uniform scalings adds scaling depths. -/
theorem BoxDomain.uniformScale_add {v : ℕ} (s₁ s₂ : ℕ) (B : BoxDomain v) :
    (B.uniformScale s₁).uniformScale s₂ = B.uniformScale (s₁ + s₂) := by
  ext j; · simp
  · simp only [BoxDomain.uniformScale_halfWidth, pow_add]; ring
/-- Uniformly scaled sub-boxes remain inside `B.closedSet`. -/
theorem BoxDomain.uniformScale_closedSet_subset {v : ℕ} (s : ℕ) (B : BoxDomain v) :
    (B.uniformScale s).closedSet ⊆ B.closedSet := by
  intro x hx j; have hj := (BoxDomain.mem_closedSet_iff.mp hx) j
  simp only [BoxDomain.uniformScale_center, BoxDomain.uniformScale_halfWidth] at hj
  have hle : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hhw : (1 / 2 : ℝ) ^ s * B.halfWidth j ≤ B.halfWidth j :=
    (mul_le_mul_of_nonneg_right hle (B.halfWidth_pos j).le).trans_eq (one_mul _)
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
/-- Scaling `B` uniformly by $2^{-s}$ scales `‖B.halfWidth‖` by $2^{-s}$. -/
@[simp, grind =] theorem BoxDomain.norm_uniformScale_halfWidth {v : ℕ} (s : ℕ) (B : BoxDomain v) :
    ‖(B.uniformScale s).halfWidth‖ = (1 / 2 : ℝ) ^ s * ‖B.halfWidth‖ := by
  have heq : (B.uniformScale s).halfWidth = ((1 / 2 : ℝ) ^ s) • B.halfWidth := by ext j; simp
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
/-- **Exact $(k + 1)$-st order dyadic contraction identity**. -/
theorem BoxDomain.uniformScale_taylorErrorBound {v : ℕ} (M : ℝ) (k s : ℕ) (B : BoxDomain v) :
    M * ‖(B.uniformScale s).halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ) =
      ((1 / 2 : ℝ) ^ (k + 1)) ^ s * (M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  rw [B.norm_uniformScale_halfWidth, mul_pow, ← pow_mul, mul_comm s (k + 1), pow_mul]; ring
/-- Taylor approximation error bound on `B.uniformScale s` inheriting `M` from `B`. -/
theorem BoxDomain.abs_sub_highOrderTaylorPoly_uniformScale_le {v k : ℕ} {B : BoxDomain v}
    {f : (Fin v → ℝ) → ℝ} {M : ℝ} (hf : ContDiff ℝ (k + 1) f)
    (hM : ∀ z ∈ B.closedSet, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M) (s : ℕ)
    {x : Fin v → ℝ} (hx : x ∈ (B.uniformScale s).closedSet) :
    |f x - Optimization.highOrderTaylorPoly f k B.center x| ≤
      ((1 / 2 : ℝ) ^ (k + 1)) ^ s * (M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
  ((B.uniformScale s).abs_sub_highOrderTaylorPoly_le hf
    (fun z hz ↦ hM z (B.uniformScale_closedSet_subset s hz)) hx).trans_eq
    (B.uniformScale_taylorErrorBound M k s)
/-- **Asymptotic ADS error convergence**: finitely many halvings push error below `tol > 0`. -/
theorem BoxDomain.exists_uniformScale_taylorError_lt {v : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (B : BoxDomain v) {tol : ℝ} (htol : 0 < tol) :
    ∃ s : ℕ, M * ‖(B.uniformScale s).halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ) < tol := by
  let E₀ := M * ‖B.halfWidth‖ ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hE₀ : 0 ≤ E₀ := div_nonneg (mul_nonneg hM (pow_nonneg (norm_nonneg _) _)) (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hE₀ with hzero | hpos
  · refine ⟨0, ?_⟩; rw [B.uniformScale_zero]; change E₀ < tol; rwa [← hzero]
  · obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos htol hpos)
      (pow_lt_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (Nat.succ_ne_zero k))
    exact ⟨s, (B.uniformScale_taylorErrorBound M k s).trans_lt
      ((mul_lt_mul_of_pos_right hs hpos).trans_eq (div_mul_cancel₀ tol hpos.ne'))⟩
/-- Concrete dyadic Taylor remainder convergence on `marsSearchBox` at order `20`. -/
theorem exists_uniformScale_marsSearchBox_taylorError_lt {M : ℝ} (hM : 0 ≤ M) {tol : ℝ}
    (htol : 0 < tol) :
    ∃ s : ℕ, M * ‖(marsSearchBox.uniformScale s).halfWidth‖ ^ (marsLowResConfig.daOrder + 1) /
      ((marsLowResConfig.daOrder + 1).factorial : ℝ) < tol :=
  marsSearchBox.exists_uniformScale_taylorError_lt hM marsLowResConfig.daOrder htol

end BoxTaylor

/-! ### Section 3: Automatic Domain Splitting, Measure Conservation, and Pixel Density -/

section AutomaticDomainSplitting

/-- Left child sub-domain obtained by bisecting `B` along `axis` at `B.center axis`. -/
noncomputable def BoxDomain.bisectLeft {v : ℕ} (B : BoxDomain v) (axis : Fin v) : BoxDomain v where
  center j := if j = axis then B.center axis - B.halfWidth axis / 2 else B.center j
  halfWidth j := if j = axis then B.halfWidth axis / 2 else B.halfWidth j
  halfWidth_pos j := by split_ifs; exacts [half_pos (B.halfWidth_pos axis), B.halfWidth_pos j]
theorem BoxDomain.bisectLeft_def {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    B.bisectLeft axis =
      ⟨fun j ↦ if j = axis then B.center axis - B.halfWidth axis / 2 else B.center j,
       fun j ↦ if j = axis then B.halfWidth axis / 2 else B.halfWidth j,
       fun j ↦ by split_ifs; exacts [half_pos (B.halfWidth_pos axis), B.halfWidth_pos j]⟩ := rfl

/-- Right child sub-domain obtained by bisecting `B` along `axis` at `B.center axis`. -/
noncomputable def BoxDomain.bisectRight {v : ℕ} (B : BoxDomain v) (axis : Fin v) : BoxDomain v where
  center j := if j = axis then B.center axis + B.halfWidth axis / 2 else B.center j
  halfWidth j := if j = axis then B.halfWidth axis / 2 else B.halfWidth j
  halfWidth_pos j := by split_ifs; exacts [half_pos (B.halfWidth_pos axis), B.halfWidth_pos j]
theorem BoxDomain.bisectRight_def {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    B.bisectRight axis =
      ⟨fun j ↦ if j = axis then B.center axis + B.halfWidth axis / 2 else B.center j,
       fun j ↦ if j = axis then B.halfWidth axis / 2 else B.halfWidth j,
       fun j ↦ by split_ifs; exacts [half_pos (B.halfWidth_pos axis), B.halfWidth_pos j]⟩ := rfl
@[simp, grind =] theorem BoxDomain.bisectLeft_center_self {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    (B.bisectLeft axis).center axis = B.center axis - B.halfWidth axis / 2 := by
  simp [BoxDomain.bisectLeft_def]
@[simp, grind =] theorem BoxDomain.bisectLeft_center_of_ne {v : ℕ} (B : BoxDomain v)
    {j axis : Fin v} (h : j ≠ axis) : (B.bisectLeft axis).center j = B.center j := by
  simp [BoxDomain.bisectLeft_def, h]
@[simp, grind =] theorem BoxDomain.bisectLeft_halfWidth_self {v : ℕ} (B : BoxDomain v)
    (axis : Fin v) : (B.bisectLeft axis).halfWidth axis = B.halfWidth axis / 2 := by
  simp [BoxDomain.bisectLeft_def]
@[simp, grind =] theorem BoxDomain.bisectLeft_halfWidth_of_ne {v : ℕ} (B : BoxDomain v)
    {j axis : Fin v} (h : j ≠ axis) : (B.bisectLeft axis).halfWidth j = B.halfWidth j := by
  simp [BoxDomain.bisectLeft_def, h]
@[simp, grind =] theorem BoxDomain.bisectRight_center_self {v : ℕ} (B : BoxDomain v)
    (axis : Fin v) : (B.bisectRight axis).center axis = B.center axis + B.halfWidth axis / 2 := by
  simp [BoxDomain.bisectRight_def]
@[simp, grind =] theorem BoxDomain.bisectRight_center_of_ne {v : ℕ} (B : BoxDomain v)
    {j axis : Fin v} (h : j ≠ axis) : (B.bisectRight axis).center j = B.center j := by
  simp [BoxDomain.bisectRight_def, h]
@[simp, grind =] theorem BoxDomain.bisectRight_halfWidth_self {v : ℕ} (B : BoxDomain v)
    (axis : Fin v) : (B.bisectRight axis).halfWidth axis = B.halfWidth axis / 2 := by
  simp [BoxDomain.bisectRight_def]
@[simp, grind =] theorem BoxDomain.bisectRight_halfWidth_of_ne {v : ℕ} (B : BoxDomain v)
    {j axis : Fin v} (h : j ≠ axis) : (B.bisectRight axis).halfWidth j = B.halfWidth j := by
  simp [BoxDomain.bisectRight_def, h]

/-- Disjointness of `(B.bisectLeft axis).iocSet` and `(B.bisectRight axis).iocSet`. -/
theorem BoxDomain.disjoint_bisectLeft_bisectRight_iocSet {v : ℕ} (B : BoxDomain v)
    (axis : Fin v) : Disjoint (B.bisectLeft axis).iocSet (B.bisectRight axis).iocSet := by
  rw [Set.disjoint_left]; intro x hL hR
  have hL_ax := (BoxDomain.mem_iocSet_iff.mp hL) axis
  have hR_ax := (BoxDomain.mem_iocSet_iff.mp hR) axis
  simp only [BoxDomain.bisectLeft_center_self, BoxDomain.bisectLeft_halfWidth_self,
    BoxDomain.bisectRight_center_self, BoxDomain.bisectRight_halfWidth_self] at hL_ax hR_ax
  linarith

private lemma BoxDomain.bisect_interval_union {v : ℕ} (B : BoxDomain v) (axis : Fin v)
    (I : ℝ → ℝ → Set ℝ) (hI : ∀ c h : ℝ, 0 < h → I (c - h / 2 - h / 2) (c - h / 2 + h / 2) ∪
      I (c + h / 2 - h / 2) (c + h / 2 + h / 2) = I (c - h) (c + h)) :
    {x : Fin v → ℝ | ∀ j, x j ∈ I ((B.bisectLeft axis).center j - (B.bisectLeft axis).halfWidth j)
        ((B.bisectLeft axis).center j + (B.bisectLeft axis).halfWidth j)} ∪
      {x | ∀ j, x j ∈ I ((B.bisectRight axis).center j - (B.bisectRight axis).halfWidth j)
        ((B.bisectRight axis).center j + (B.bisectRight axis).halfWidth j)} =
      {x | ∀ j, x j ∈ I (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)} := by
  ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
  have hax := Set.ext_iff.mp (hI (B.center axis) (B.halfWidth axis) (B.halfWidth_pos axis)) (x axis)
  rw [Set.mem_union] at hax
  refine ⟨fun hx j ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with hL | hR <;> by_cases hj : j = axis
    · subst hj; have hl := hL j
      simp only [bisectLeft_center_self, bisectLeft_halfWidth_self] at hl
      exact hax.mp (Or.inl hl)
    · simpa [hj] using hL j
    · subst hj; have hr := hR j
      simp only [bisectRight_center_self, bisectRight_halfWidth_self] at hr
      exact hax.mp (Or.inr hr)
    · simpa [hj] using hR j
  · rcases hax.mpr (hx axis) with hL | hR
    · refine Or.inl fun j ↦ ?_; by_cases hj : j = axis
      · subst hj; simpa [bisectLeft_center_self, bisectLeft_halfWidth_self] using hL
      · simpa [hj] using hx j
    · refine Or.inr fun j ↦ ?_; by_cases hj : j = axis
      · subst hj; simpa [bisectRight_center_self, bisectRight_halfWidth_self] using hR
      · simpa [hj] using hx j

/-- Exact partition union `(B.bisectLeft axis).iocSet ∪ (B.bisectRight axis).iocSet = B.iocSet`. -/
theorem BoxDomain.bisectLeft_union_bisectRight_iocSet {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    (B.bisectLeft axis).iocSet ∪ (B.bisectRight axis).iocSet = B.iocSet := by
  rw [iocSet_def, iocSet_def, iocSet_def]
  exact B.bisect_interval_union axis Set.Ioc fun c h hh ↦ by
    rw [show c - h / 2 - h / 2 = c - h by ring, show c - h / 2 + h / 2 = c by ring,
      show c + h / 2 - h / 2 = c by ring, show c + h / 2 + h / 2 = c + h by ring]
    exact Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)

/-- Closed-box bisection union `(B.bisectLeft axis).closedSet ∪ ... = B.closedSet`. -/
theorem BoxDomain.bisectLeft_union_bisectRight_closedSet {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    (B.bisectLeft axis).closedSet ∪ (B.bisectRight axis).closedSet = B.closedSet := by
  rw [closedSet_def, closedSet_def, closedSet_def]
  exact B.bisect_interval_union axis Set.Icc fun c h hh ↦ by
    rw [show c - h / 2 - h / 2 = c - h by ring, show c - h / 2 + h / 2 = c by ring,
      show c + h / 2 - h / 2 = c by ring, show c + h / 2 + h / 2 = c + h by ring]
    exact Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)

private lemma BoxDomain.iocSet_eq_univ_pi {v : ℕ} (B : BoxDomain v) :
    B.iocSet = Set.pi Set.univ (fun j : Fin v ↦
      Set.Ioc (B.center j - B.halfWidth j) (B.center j + B.halfWidth j)) := by ext x; simp
private lemma BoxDomain.closedSet_eq_Icc {v : ℕ} (B : BoxDomain v) :
    B.closedSet = Set.Icc (B.center - B.halfWidth) (B.center + B.halfWidth) := by
  ext x; simp [Pi.le_def, forall_and]

/-- Measurability of the half-open box `B.iocSet` in `Fin v → ℝ`. -/
theorem BoxDomain.measurableSet_iocSet {v : ℕ} (B : BoxDomain v) : MeasurableSet B.iocSet := by
  rw [B.iocSet_eq_univ_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Exact $v$-dimensional Lebesgue volume `∏ j, (2 * B.halfWidth j)` of `B.iocSet`. -/
theorem BoxDomain.volume_iocSet {v : ℕ} (B : BoxDomain v) :
    MeasureTheory.volume B.iocSet = ENNReal.ofReal (∏ j : Fin v, (2 * B.halfWidth j)) := by
  rw [B.iocSet_eq_univ_pi, Real.volume_pi_Ioc]
  have hprod : (∏ j : Fin v, ENNReal.ofReal (B.center j + B.halfWidth j -
      (B.center j - B.halfWidth j))) = ∏ j : Fin v, ENNReal.ofReal (2 * B.halfWidth j) :=
    Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal (by ring)
  rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by linarith [B.halfWidth_pos j])]
/-- Exact $v$-dimensional Lebesgue volume `∏ j, (2 * B.halfWidth j)` of `B.closedSet`. -/
theorem BoxDomain.volume_closedSet {v : ℕ} (B : BoxDomain v) :
    MeasureTheory.volume B.closedSet = ENNReal.ofReal (∏ j : Fin v, (2 * B.halfWidth j)) := by
  rw [B.closedSet_eq_Icc, Real.volume_Icc_pi]
  have hprod : (∏ j : Fin v, ENNReal.ofReal ((B.center + B.halfWidth) j -
      (B.center - B.halfWidth) j)) = ∏ j : Fin v, ENNReal.ofReal (2 * B.halfWidth j) :=
    Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal (by simp [Pi.add_apply]; ring)
  rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by linarith [B.halfWidth_pos j])]
/-- Every `BoxDomain v` has strictly positive Lebesgue measure. -/
theorem BoxDomain.volume_iocSet_pos {v : ℕ} (B : BoxDomain v) :
    0 < MeasureTheory.volume B.iocSet := by
  rw [B.volume_iocSet, ENNReal.ofReal_pos]
  exact Finset.prod_pos fun j _ ↦ mul_pos zero_lt_two (B.halfWidth_pos j)
/-- Every `BoxDomain v` has finite Lebesgue measure (`volume B.iocSet < ⊤`). -/
theorem BoxDomain.volume_iocSet_lt_top {v : ℕ} (B : BoxDomain v) :
    MeasureTheory.volume B.iocSet < ⊤ := by rw [B.volume_iocSet]; exact ENNReal.ofReal_lt_top
/-- Symmetry of Lebesgue volume across left and right bisected sub-domains. -/
theorem BoxDomain.volume_bisectLeft_eq_bisectRight {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    MeasureTheory.volume (B.bisectLeft axis).iocSet =
      MeasureTheory.volume (B.bisectRight axis).iocSet := by
  rw [(B.bisectLeft axis).volume_iocSet, (B.bisectRight axis).volume_iocSet]; rfl
/-- Each bisected half has exactly half the Lebesgue volume of its parent box. -/
theorem BoxDomain.volume_bisectLeft_iocSet {v : ℕ} (B : BoxDomain v) (axis : Fin v) :
    2 * MeasureTheory.volume (B.bisectLeft axis).iocSet = MeasureTheory.volume B.iocSet := by
  rw [← B.bisectLeft_union_bisectRight_iocSet axis,
    MeasureTheory.measure_union (B.disjoint_bisectLeft_bisectRight_iocSet axis)
      (B.bisectRight axis).measurableSet_iocSet,
    ← B.volume_bisectLeft_eq_bisectRight axis, two_mul]
/-- Exact two-dimensional Lebesgue measure `26968 * π` of `marsSearchBox`. -/
theorem volume_marsSearchBox_iocSet :
    MeasureTheory.volume marsSearchBox.iocSet = ENNReal.ofReal (26968 * Real.pi) := by
  rw [marsSearchBox.volume_iocSet, Fin.prod_univ_two]
  simp only [Fin.isValue, marsSearchBox_halfWidth_zero, marsSearchBox_halfWidth_one]
  exact congrArg ENNReal.ofReal (by ring)
/-- Strict positivity of the Lebesgue measure of `marsSearchBox`. -/
theorem volume_marsSearchBox_iocSet_pos : 0 < MeasureTheory.volume marsSearchBox.iocSet :=
  marsSearchBox.volume_iocSet_pos
/-- Left-to-right list of leaf sub-domain records `(box, consistent, splits)` of an `ADSTree`. -/
def ADSTree.leaves {v : ℕ} : ADSTree v → List (BoxDomain v × Bool × ℕ)
  | .leaf B cons sp => [(B, cons, sp)] | .branch _ left right => left.leaves ++ right.leaves
@[simp, grind =] theorem ADSTree.leaves_leaf {v : ℕ} (B : BoxDomain v) (cons : Bool) (sp : ℕ) :
    (ADSTree.leaf B cons sp).leaves = [(B, cons, sp)] := rfl
@[simp, grind =] theorem ADSTree.leaves_branch {v : ℕ} (axis : Fin v) (left right : ADSTree v) :
    (ADSTree.branch axis left right).leaves = left.leaves ++ right.leaves := rfl
/-- Total number of leaf sub-domains produced by an `ADSTree`. -/
def ADSTree.leafCount {v : ℕ} (T : ADSTree v) : ℕ := T.leaves.length
theorem ADSTree.leafCount_def {v : ℕ} (T : ADSTree v) : T.leafCount = T.leaves.length := rfl
@[simp, grind =] theorem ADSTree.leafCount_leaf {v : ℕ} (B : BoxDomain v) (cons : Bool) (sp : ℕ) :
    (ADSTree.leaf B cons sp).leafCount = 1 := rfl
@[simp, grind =] theorem ADSTree.leafCount_branch {v : ℕ} (axis : Fin v) (left right : ADSTree v) :
    (ADSTree.branch axis left right).leafCount = left.leafCount + right.leafCount :=
  List.length_append
/-- Every `ADSTree` contains at least one leaf (`1 ≤ T.leafCount`). -/
theorem ADSTree.one_le_leafCount {v : ℕ} (T : ADSTree v) : 1 ≤ T.leafCount := by
  induction T with
  | leaf _ _ _ => exact le_rfl | branch _ _ _ ihL _ => rw [ADSTree.leafCount_branch]; omega
/-- Every `ADSTree` has a nonempty leaf list. -/
theorem ADSTree.leaves_ne_nil {v : ℕ} (T : ADSTree v) : T.leaves ≠ [] :=
  List.length_pos_iff.mp T.one_le_leafCount

/-- Recursive automatic-domain-splitting tree builder with remaining split budget `budget` and
current split depth `startDepth`. -/
noncomputable def buildADSTree {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) : ℕ → ℕ → BoxDomain v → ADSTree v
  | 0, startDepth, B => .leaf B (@decide (errEst B ≤ tol) (Classical.propDecidable _)) startDepth
  | b + 1, startDepth, B =>
    @ite _ (errEst B ≤ tol) (Classical.propDecidable _) (.leaf B true startDepth)
      (let ax := axisChoice B
       .branch ax (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectLeft ax))
         (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectRight ax)))
/-- Terminal step of `buildADSTree` when `errEst B ≤ tol`. -/
theorem buildADSTree_of_le {v : ℕ} (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v)
    {tol : ℝ} {B : BoxDomain v} (h : errEst B ≤ tol) (budget startDepth : ℕ) :
    buildADSTree errEst axisChoice tol budget startDepth B = .leaf B true startDepth := by
  cases budget with
  | zero =>
    simp only [buildADSTree]
    exact congrArg (ADSTree.leaf B · startDepth) (decide_eq_true h)
  | succ _ => simp [buildADSTree, h]
/-- Exhausted-budget step of `buildADSTree` when `tol < errEst B`. -/
theorem buildADSTree_zero_of_lt {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) {tol : ℝ} {B : BoxDomain v} (h : tol < errEst B)
    (startDepth : ℕ) :
    buildADSTree errEst axisChoice tol 0 startDepth B = .leaf B false startDepth := by
  simp only [buildADSTree]
  exact congrArg (ADSTree.leaf B · startDepth) (decide_eq_false (not_le_of_gt h))
/-- Recursive branching step of `buildADSTree` when `tol < errEst B` and `budget = b + 1`. -/
theorem buildADSTree_succ_of_lt {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) {tol : ℝ} {B : BoxDomain v} (h : tol < errEst B)
    (b startDepth : ℕ) :
    buildADSTree errEst axisChoice tol (b + 1) startDepth B =
      .branch (axisChoice B)
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectLeft (axisChoice B)))
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectRight (axisChoice B))) := by
  simp [buildADSTree, not_le_of_gt h]
/-- Top-level Automatic Domain Splitting routine starting from initial split depth `0`. -/
noncomputable def runADS {v : ℕ} (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v)
    (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) : ADSTree v :=
  buildADSTree errEst axisChoice tol maxSplits 0 B
theorem runADS_def {v : ℕ} (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v)
    (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    runADS errEst axisChoice tol maxSplits B = buildADSTree errEst axisChoice tol maxSplits 0 B :=
  rfl

private lemma biUnion_list_append {α γ : Type*} (L₁ L₂ : List α) (f : α → Set γ) :
    (⋃ x ∈ L₁ ++ L₂, f x) = (⋃ x ∈ L₁, f x) ∪ (⋃ x ∈ L₂, f x) := by
  ext z; simp [or_and_right, exists_or]
private lemma subset_biUnion_of_mem_list {α γ : Type*} {L : List α} {f : α → Set γ} {a : α}
    (ha : a ∈ L) : f a ⊆ ⋃ x ∈ L, f x := fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩

private lemma buildADSTree_induction {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ)
    {P : ℕ → ℕ → BoxDomain v → ADSTree v → Prop}
    (h_le : ∀ budget startDepth B, errEst B ≤ tol → P budget startDepth B (.leaf B true startDepth))
    (h_zero_lt : ∀ startDepth B, tol < errEst B → P 0 startDepth B (.leaf B false startDepth))
    (h_branch : ∀ b startDepth B, tol < errEst B →
      P b (startDepth + 1) (B.bisectLeft (axisChoice B))
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectLeft (axisChoice B))) →
      P b (startDepth + 1) (B.bisectRight (axisChoice B))
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectRight (axisChoice B))) →
      P (b + 1) startDepth B (.branch (axisChoice B)
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectLeft (axisChoice B)))
        (buildADSTree errEst axisChoice tol b (startDepth + 1) (B.bisectRight (axisChoice B)))))
    (budget startDepth : ℕ) (B : BoxDomain v) :
    P budget startDepth B (buildADSTree errEst axisChoice tol budget startDepth B) := by
  induction budget generalizing startDepth B with
  | zero =>
    rcases le_or_gt (errEst B) tol with h | h
    · rw [buildADSTree_of_le errEst axisChoice h]; exact h_le 0 startDepth B h
    · rw [buildADSTree_zero_of_lt errEst axisChoice h]; exact h_zero_lt startDepth B h
  | succ b ih =>
    rcases le_or_gt (errEst B) tol with h | h
    · rw [buildADSTree_of_le errEst axisChoice h]; exact h_le (b + 1) startDepth B h
    · rw [buildADSTree_succ_of_lt errEst axisChoice h]
      exact h_branch b startDepth B h (ih (startDepth + 1) _) (ih (startDepth + 1) _)

private lemma biUnion_buildADSTree_leaves {v : ℕ} (S : BoxDomain v → Set (Fin v → ℝ))
    (hS : ∀ (B : BoxDomain v) (ax : Fin v), S (B.bisectLeft ax) ∪ S (B.bisectRight ax) = S B)
    (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v) (tol : ℝ)
    (budget startDepth : ℕ) (B : BoxDomain v) :
    (⋃ l ∈ (buildADSTree errEst axisChoice tol budget startDepth B).leaves, S l.1) = S B :=
  buildADSTree_induction errEst axisChoice tol (P := fun _ _ B T ↦ (⋃ l ∈ T.leaves, S l.1) = S B)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ B _ ihL ihR ↦ by
      rw [ADSTree.leaves_branch, biUnion_list_append, ihL, ihR, hS])
    budget startDepth B

private lemma buildADSTree_leaves_pairwise_disjoint_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (budget startDepth : ℕ) (B : BoxDomain v) :
    (buildADSTree errEst axisChoice tol budget startDepth B).leaves.Pairwise
      (fun p q ↦ Disjoint p.1.iocSet q.1.iocSet) :=
  buildADSTree_induction errEst axisChoice tol
    (P := fun _ _ _ T ↦ T.leaves.Pairwise (fun p q ↦ Disjoint p.1.iocSet q.1.iocSet))
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun b startDepth B _ ihL ihR ↦ by
      rw [ADSTree.leaves_branch, List.pairwise_append]
      refine ⟨ihL, ihR, fun p hp q hq ↦ ?_⟩
      have hp_sub : p.1.iocSet ⊆ (B.bisectLeft (axisChoice B)).iocSet := by
        rw [← biUnion_buildADSTree_leaves BoxDomain.iocSet
          BoxDomain.bisectLeft_union_bisectRight_iocSet errEst axisChoice tol b (startDepth + 1)
          (B.bisectLeft (axisChoice B))]
        exact subset_biUnion_of_mem_list (f := fun l ↦ l.1.iocSet) hp
      have hq_sub : q.1.iocSet ⊆ (B.bisectRight (axisChoice B)).iocSet := by
        rw [← biUnion_buildADSTree_leaves BoxDomain.iocSet
          BoxDomain.bisectLeft_union_bisectRight_iocSet errEst axisChoice tol b (startDepth + 1)
          (B.bisectRight (axisChoice B))]
        exact subset_biUnion_of_mem_list (f := fun l ↦ l.1.iocSet) hq
      exact (B.disjoint_bisectLeft_bisectRight_iocSet (axisChoice B)).mono hp_sub hq_sub)
    budget startDepth B

private lemma sum_volume_buildADSTree_leaves_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (budget startDepth : ℕ) (B : BoxDomain v) :
    ((buildADSTree errEst axisChoice tol budget startDepth B).leaves.map
        (fun l ↦ MeasureTheory.volume l.1.iocSet)).sum = MeasureTheory.volume B.iocSet :=
  buildADSTree_induction errEst axisChoice tol
    (P := fun _ _ B T ↦ (T.leaves.map (fun l ↦ MeasureTheory.volume l.1.iocSet)).sum =
      MeasureTheory.volume B.iocSet)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ B _ ihL ihR ↦ by
      rw [ADSTree.leaves_branch, List.map_append, List.sum_append, ihL, ihR,
        ← MeasureTheory.measure_union (B.disjoint_bisectLeft_bisectRight_iocSet (axisChoice B))
          (B.bisectRight (axisChoice B)).measurableSet_iocSet,
        B.bisectLeft_union_bisectRight_iocSet])
    budget startDepth B

/-- **ADS leaf pairwise disjointness**: leaf half-open sub-domains of `runADS` are disjoint. -/
theorem runADS_leaves_pairwise_disjoint_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    (runADS errEst axisChoice tol maxSplits B).leaves.Pairwise
      (fun p q ↦ Disjoint p.1.iocSet q.1.iocSet) :=
  buildADSTree_leaves_pairwise_disjoint_iocSet errEst axisChoice tol maxSplits 0 B
/-- **ADS exact partition union**: leaf half-open sub-domains of `runADS` cover `B.iocSet`. -/
theorem biUnion_runADS_leaves_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    (⋃ l ∈ (runADS errEst axisChoice tol maxSplits B).leaves, l.1.iocSet) = B.iocSet :=
  biUnion_buildADSTree_leaves BoxDomain.iocSet BoxDomain.bisectLeft_union_bisectRight_iocSet
    errEst axisChoice tol maxSplits 0 B
/-- **ADS closed-box cover**: leaf closed sub-domains of `runADS` cover `B.closedSet`. -/
theorem biUnion_runADS_leaves_closedSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    (⋃ l ∈ (runADS errEst axisChoice tol maxSplits B).leaves, l.1.closedSet) = B.closedSet :=
  biUnion_buildADSTree_leaves BoxDomain.closedSet BoxDomain.bisectLeft_union_bisectRight_closedSet
    errEst axisChoice tol maxSplits 0 B
/-- **ADS Lebesgue volume conservation**: leaf Lebesgue measures sum to `volume B.iocSet`. -/
theorem sum_volume_runADS_leaves_iocSet {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    ((runADS errEst axisChoice tol maxSplits B).leaves.map
        (fun l ↦ MeasureTheory.volume l.1.iocSet)).sum = MeasureTheory.volume B.iocSet :=
  sum_volume_buildADSTree_leaves_iocSet errEst axisChoice tol maxSplits 0 B

private lemma buildADSTree_leafCount_le_two_pow {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (budget startDepth : ℕ) (B : BoxDomain v) :
    (buildADSTree errEst axisChoice tol budget startDepth B).leafCount ≤ 2 ^ budget :=
  buildADSTree_induction errEst axisChoice tol (P := fun budget _ _ T ↦ T.leafCount ≤ 2 ^ budget)
    (fun _ _ _ _ ↦ Nat.one_le_two_pow) (fun _ _ _ ↦ le_rfl)
    (fun b _ _ _ ihL ihR ↦ by
      rw [ADSTree.leafCount_branch, pow_succ', two_mul]; exact Nat.add_le_add ihL ihR)
    budget startDepth B
/-- Every execution of `runADS` produces at least one leaf sub-domain. -/
theorem one_le_runADS_leafCount {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    1 ≤ (runADS errEst axisChoice tol maxSplits B).leafCount :=
  (runADS errEst axisChoice tol maxSplits B).one_le_leafCount
/-- **Binary split-budget leaf bound**: `runADS` produces at most `2 ^ maxSplits` leaves. -/
theorem runADS_leafCount_le_two_pow {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (maxSplits : ℕ) (B : BoxDomain v) :
    (runADS errEst axisChoice tol maxSplits B).leafCount ≤ 2 ^ maxSplits :=
  buildADSTree_leafCount_le_two_pow errEst axisChoice tol maxSplits 0 B
/-- Worst-case sub-domain capacity `cfg.gridSide ^ 2 * 2 ^ cfg.maxSplits` of an initial grid. -/
def ADSResolutionConfig.maxSubdomains (cfg : ADSResolutionConfig) : ℕ :=
  cfg.gridSide ^ 2 * 2 ^ cfg.maxSplits
theorem ADSResolutionConfig.maxSubdomains_def (cfg : ADSResolutionConfig) :
    cfg.maxSubdomains = cfg.gridSide ^ 2 * 2 ^ cfg.maxSplits := rfl

private lemma sum_map_le_length_mul {α : Type*} (L : List α) (f : α → ℕ) (K : ℕ)
    (hf : ∀ a ∈ L, f a ≤ K) : (L.map f).sum ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc f a + (tl.map f).sum
        ≤ K + tl.length * K := Nat.add_le_add (hf a List.mem_cons_self)
          (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      _ = (tl.length + 1) * K := by ring

/-- Total leaf sub-domains across an initial grid of at most `cfg.gridSide ^ 2` boxes is at most
`cfg.maxSubdomains`. -/
theorem ADSResolutionConfig.sum_runADS_leafCount_le {v : ℕ} (cfg : ADSResolutionConfig)
    (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v) (tol : ℝ)
    (grid : List (BoxDomain v)) (hgrid : grid.length ≤ cfg.gridSide ^ 2) :
    (grid.map (fun B ↦ (runADS errEst axisChoice tol cfg.maxSplits B).leafCount)).sum ≤
      cfg.maxSubdomains := by
  rw [ADSResolutionConfig.maxSubdomains_def]
  exact (sum_map_le_length_mul grid _ (2 ^ cfg.maxSplits)
    fun B _ ↦ runADS_leafCount_le_two_pow errEst axisChoice tol cfg.maxSplits B).trans
    (Nat.mul_le_mul_right (2 ^ cfg.maxSplits) hgrid)
/-- Worst-case sub-domain capacity `524288` of `marsLowResConfig`, dominating `72000`. -/
theorem marsLowResConfig_empirical_le_maxSubdomains :
    marsLowResConfig.maxSubdomains = 524288 ∧ 72000 ≤ marsLowResConfig.maxSubdomains := by
  rw [ADSResolutionConfig.maxSubdomains_def]
  simp only [marsLowResConfig_gridSide, marsLowResConfig_maxSplits]; norm_num
/-- Worst-case sub-domain capacity `16777216` of `marsHighResConfig`, dominating `1200000`. -/
theorem marsHighResConfig_empirical_le_maxSubdomains :
    marsHighResConfig.maxSubdomains = 16777216 ∧ 1200000 ≤ marsHighResConfig.maxSubdomains := by
  rw [ADSResolutionConfig.maxSubdomains_def]
  simp only [marsHighResConfig_gridSide, marsHighResConfig_maxSplits]; norm_num
private lemma mem_buildADSTree_leaves_spec {v : ℕ} (errEst : BoxDomain v → ℝ)
    (axisChoice : BoxDomain v → Fin v) (tol : ℝ) (budget startDepth : ℕ) (B : BoxDomain v) :
    ∀ {subB : BoxDomain v} {cons : Bool} {sp : ℕ},
      (subB, cons, sp) ∈ (buildADSTree errEst axisChoice tol budget startDepth B).leaves →
      (cons = true ↔ errEst subB ≤ tol) ∧ (startDepth ≤ sp ∧ sp ≤ startDepth + budget) ∧
        (cons = false ↔ sp = startDepth + budget ∧ tol < errEst subB) :=
  buildADSTree_induction errEst axisChoice tol
    (P := fun budget startDepth _ T ↦ ∀ {subB cons sp}, (subB, cons, sp) ∈ T.leaves →
      (cons = true ↔ errEst subB ≤ tol) ∧ (startDepth ≤ sp ∧ sp ≤ startDepth + budget) ∧
        (cons = false ↔ sp = startDepth + budget ∧ tol < errEst subB))
    (fun _ _ _ h _ _ _ hmem ↦ by
      rcases List.mem_singleton.mp hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [h], ⟨le_rfl, by omega⟩, by simp [not_lt_of_ge h]⟩)
    (fun _ _ h _ _ _ hmem ↦ by
      rcases List.mem_singleton.mp hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp [not_le_of_gt h], ⟨le_rfl, by omega⟩, by simp [h]⟩)
    (fun b startDepth _ _ ihL ihR _ _ _ hmem ↦ by
      rcases List.mem_append.mp hmem with hchild | hchild
      · obtain ⟨hcons, ⟨_, hsp2⟩, hinc⟩ := ihL hchild
        rw [show startDepth + 1 + b = startDepth + (b + 1) by omega] at hsp2 hinc
        exact ⟨hcons, ⟨by omega, hsp2⟩, hinc⟩
      · obtain ⟨hcons, ⟨_, hsp2⟩, hinc⟩ := ihR hchild
        rw [show startDepth + 1 + b = startDepth + (b + 1) by omega] at hsp2 hinc
        exact ⟨hcons, ⟨by omega, hsp2⟩, hinc⟩)
    budget startDepth B

/-- **ADS consistency characterization**: `cons = true ↔ errEst subB ≤ tol` on leaves. -/
theorem mem_runADS_leaves_consistent_iff {v : ℕ} {errEst : BoxDomain v → ℝ}
    {axisChoice : BoxDomain v → Fin v} {tol : ℝ} {maxSplits : ℕ} {B subB : BoxDomain v}
    {cons : Bool} {sp : ℕ}
    (hmem : (subB, cons, sp) ∈ (runADS errEst axisChoice tol maxSplits B).leaves) :
    cons = true ↔ errEst subB ≤ tol :=
  (mem_buildADSTree_leaves_spec errEst axisChoice tol maxSplits 0 B hmem).1
/-- Every leaf `(subB, cons, sp)` of `runADS` satisfies `sp ≤ maxSplits`. -/
theorem mem_runADS_leaves_splits_le {v : ℕ} {errEst : BoxDomain v → ℝ}
    {axisChoice : BoxDomain v → Fin v} {tol : ℝ} {maxSplits : ℕ} {B subB : BoxDomain v}
    {cons : Bool} {sp : ℕ}
    (hmem : (subB, cons, sp) ∈ (runADS errEst axisChoice tol maxSplits B).leaves) :
    sp ≤ maxSplits := by
  have h := (mem_buildADSTree_leaves_spec errEst axisChoice tol maxSplits 0 B hmem).2.1.2; omega
/-- **ADS inconsistency characterization**: `cons = false ↔ sp = maxSplits ∧ tol < errEst subB`. -/
theorem mem_runADS_leaves_inconsistent_iff {v : ℕ} {errEst : BoxDomain v → ℝ}
    {axisChoice : BoxDomain v → Fin v} {tol : ℝ} {maxSplits : ℕ} {B subB : BoxDomain v}
    {cons : Bool} {sp : ℕ}
    (hmem : (subB, cons, sp) ∈ (runADS errEst axisChoice tol maxSplits B).leaves) :
    cons = false ↔ sp = maxSplits ∧ tol < errEst subB := by
  simpa using (mem_buildADSTree_leaves_spec errEst axisChoice tol maxSplits 0 B hmem).2.2
/-- Exact partition of leaf counts across display pixels `pixels : Finset β` covering `L`. -/
theorem sum_countP_pixelOf_eq_length {v : ℕ} {β : Type*} [DecidableEq β]
    (pixelOf : BoxDomain v → β) (pixels : Finset β) (L : List (BoxDomain v × Bool × ℕ))
    (hcov : ∀ l ∈ L, pixelOf l.1 ∈ pixels) :
    ∑ p ∈ pixels, L.countP (fun l ↦ decide (pixelOf l.1 = p)) = L.length := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, List.length_cons]
    have hhd : ∑ p ∈ pixels, (if decide (pixelOf hd.1 = p) = true then 1 else 0) = 1 := by
      simp only [decide_eq_true_eq, Finset.sum_ite_eq, hcov hd List.mem_cons_self, ↓reduceIte]
    rw [hhd, ih (fun l hl ↦ hcov l (List.mem_cons_of_mem hd hl)), Nat.add_comm]
/-- **Pixel sub-domain density conservation**: percentage densities across `pixels` sum to `100`. -/
theorem sum_pixelDensity_eq_hundred {v : ℕ} {β : Type*} [DecidableEq β]
    (pixelOf : BoxDomain v → β) (pixels : Finset β) {L : List (BoxDomain v × Bool × ℕ)}
    (hL : L ≠ []) (hcov : ∀ l ∈ L, pixelOf l.1 ∈ pixels) :
    ∑ p ∈ pixels,
      (100 * ((L.countP (fun l ↦ decide (pixelOf l.1 = p)) : ℝ) / (L.length : ℝ))) = 100 := by
  have hlen_ne : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hL).ne'
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
    sum_countP_pixelOf_eq_length pixelOf pixels L hcov, div_self hlen_ne, mul_one]
/-- Unconditional conservation of percentage pixel sub-domain density across `runADS` leaves. -/
theorem sum_runADS_pixelDensity_eq_hundred {v : ℕ} {β : Type*} [DecidableEq β]
    (errEst : BoxDomain v → ℝ) (axisChoice : BoxDomain v → Fin v) (tol : ℝ)
    (maxSplits : ℕ) (B : BoxDomain v) (pixelOf : BoxDomain v → β) (pixels : Finset β)
    (hcov : ∀ l ∈ (runADS errEst axisChoice tol maxSplits B).leaves, pixelOf l.1 ∈ pixels) :
    ∑ p ∈ pixels,
      (100 * (((runADS errEst axisChoice tol maxSplits B).leaves.countP
        (fun l ↦ decide (pixelOf l.1 = p)) : ℝ) /
        ((runADS errEst axisChoice tol maxSplits B).leafCount : ℝ))) = 100 := by
  rw [ADSTree.leafCount_def]
  exact sum_pixelDensity_eq_hundred pixelOf pixels
    (runADS errEst axisChoice tol maxSplits B).leaves_ne_nil hcov

end AutomaticDomainSplitting

end Dynamics.BallisticCapture
