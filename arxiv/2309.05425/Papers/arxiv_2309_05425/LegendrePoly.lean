module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthonormal Legendre Polynomials, Carrier Spaces, and Rodrigues Formula

Establishes the function-space carriers on `[-1, 1]` and `Q = [-1, 1]^2`, the canonical continuous
linear embedding `C(Q) →L[ℝ] L²(Q)`, the `L²([-1, 1])`-orthonormal Legendre polynomials
`\varphi_k`, their Rodrigues representation, `L²` orthonormality, and exact boundary derivative
identities and lower bounds at `t = 1`.

## Main declarations

* `unitIntervalIcc`, `unitIntervalIcc_def`, `unitSquare`, `unitSquare_def`, `L2Interval`,
  `L2Square`, `ContinuousSquare`, `measurableSet_unitSquare`, `volume_unitIntervalIcc`,
  `volume_unitSquare`, `abs_apply_le_norm`, `abs_eval_le_norm`, `toL2SquareCLM`,
  `coeFn_toL2SquareCLM`, `norm_toL2SquareCLM_le`, `toL2SquareCLM_injective`.
* `legendrePolyON`, `natDegree_legendrePolyON`, `legendreON`, `legendreON_zero`,
  `legendreON_at_one`, `legendreON_one_at_one`, `legendreON_at_neg_one`, `legendreONDeriv`,
  `legendreONDeriv_eq_iteratedDeriv`, `legendreONDeriv_eq_zero_of_lt`,
  `hasDerivAt_legendreONDeriv`, `differentiable_legendreONDeriv`, `deriv_legendreONDeriv`.
* `integral_legendre_mul_legendre`, `derivative_legendre_succ_two_sub`, `legendre_eq_rodrigues`,
  `legendreON_eq_rodrigues`, `integral_legendreON_mul`, `abs_legendreON_le`,
  `iteratedDerivative_legendre_eval_one`, `legendreONDeriv_at_one_eq`,
  `legendreONDeriv_at_one_nonneg`, `legendreONDeriv_at_one_ge`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 2 (L229–245, L277): function spaces `L_2(Q)` and `C(Q)` and orthonormal Legendre
    polynomials via the Rodrigues formula.
  - Section 5 (L1016–1050, L1205–1236): exact boundary values and lower bounds for
    `\varphi_k^{(r)}(1)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Nat Real Topology ENNReal Polynomial

namespace Papers.arxiv_2309_05425

-- ## 1. Canonical function-space carriers on `[-1, 1]` and `[-1, 1]^2`

/-- The closed interval `[-1, 1]`. -/
abbrev unitIntervalIcc : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `unitIntervalIcc`. -/
lemma unitIntervalIcc_def : unitIntervalIcc = Set.Icc (-1 : ℝ) 1 := rfl

/-- The unit square `Q = [-1, 1]^2`. -/
abbrev unitSquare : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `unitSquare`. -/
lemma unitSquare_def : unitSquare = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := rfl

/-- The Hilbert space `L^2([-1, 1])` with respect to Lebesgue measure restricted to `[-1, 1]`. -/
abbrev L2Interval : Type := Lp ℝ 2 (volume.restrict unitIntervalIcc)

/-- The Hilbert space `L^2([-1, 1]^2)` with respect to Lebesgue measure restricted to
`unitSquare`. -/
abbrev L2Square : Type := Lp ℝ 2 (volume.restrict unitSquare)

/-- The Banach space `C(Q)` of continuous real-valued functions on `unitSquare`. -/
abbrev ContinuousSquare : Type := ContinuousMap unitSquare ℝ

private lemma isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

/-- Measurability of `unitSquare` as a subset of `ℝ × ℝ`. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  (isClosed_Icc.prod isClosed_Icc).measurableSet

/-- `unitSquare` is a compact topological space. -/
scoped instance instCompactSpaceUnitSquare : CompactSpace unitSquare :=
  isCompact_iff_compactSpace.mp isCompact_unitSquare

/-- Lebesgue measure of `unitIntervalIcc` is `2`. -/
theorem volume_unitIntervalIcc : volume unitIntervalIcc = 2 := by
  rw [unitIntervalIcc_def, Real.volume_Icc, show (1 : ℝ) - (-1 : ℝ) = 2 by ring,
    ENNReal.ofReal_ofNat]

/-- Lebesgue measure of `unitSquare` is `4`. -/
theorem volume_unitSquare : volume unitSquare = 4 := by
  rw [unitSquare_def, Measure.volume_eq_prod, Measure.prod_prod, ← unitIntervalIcc_def,
    volume_unitIntervalIcc]
  norm_num

/-- `volume.restrict unitSquare` is a finite measure. -/
scoped instance instIsFiniteMeasureRestrictUnitSquare :
    IsFiniteMeasure (volume.restrict unitSquare) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]; norm_num⟩

/-- Pointwise evaluation of `g : ContinuousSquare` is bounded by `‖g‖`. -/
theorem abs_apply_le_norm (g : ContinuousSquare) (p : unitSquare) : |g p| ≤ ‖g‖ := by
  simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm p

/-- Coordinatewise evaluation of `g : ContinuousSquare` at `(t, τ) ∈ Q` is bounded by `‖g‖`. -/
theorem abs_eval_le_norm (g : ContinuousSquare) {t τ : ℝ} (ht : t ∈ unitIntervalIcc)
    (hτ : τ ∈ unitIntervalIcc) : |g ⟨(t, τ), ⟨ht, hτ⟩⟩| ≤ ‖g‖ :=
  abs_apply_le_norm g ⟨(t, τ), ⟨ht, hτ⟩⟩

/-- Canonical continuous linear embedding `C(Q) →L[ℝ] L²(Q)` extending continuous functions on
`unitSquare` by zero outside `unitSquare`. -/
def toL2SquareCLM : ContinuousSquare →L[ℝ] L2Square :=
  let toFun : ContinuousSquare → ℝ × ℝ → ℝ :=
    fun g p ↦ if hp : p ∈ unitSquare then g ⟨p, hp⟩ else 0
  have hmem (g : ContinuousSquare) : MemLp (toFun g) 2 (volume.restrict unitSquare) := by
    have hext : toFun g = Function.extend Subtype.val g (fun _ ↦ 0) := by
      ext p; dsimp only [toFun]; split_ifs with hp
      · exact (Subtype.coe_injective.extend_apply g (fun _ ↦ (0 : ℝ)) ⟨p, hp⟩).symm
      · refine (Function.extend_apply' g (fun _ ↦ (0 : ℝ)) p ?_).symm
        rintro ⟨q, rfl⟩; exact hp q.2
    have hmeas : Measurable (toFun g) := by
      rw [hext]
      exact (MeasurableEmbedding.subtype_coe
        measurableSet_unitSquare).measurable_extend
        g.continuous.measurable measurable_const
    refine MemLp.of_bound hmeas.aestronglyMeasurable ‖g‖ (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [toFun]; split_ifs with hp
    · rw [Real.norm_eq_abs]; exact abs_apply_le_norm g ⟨p, hp⟩
    · rw [norm_zero]; exact norm_nonneg g
  have hnorm (g : ContinuousSquare) : ‖(hmem g).toLp (toFun g)‖ ≤ 2 * ‖g‖ := by
    have hbd : ∀ᵐ p ∂(volume.restrict unitSquare), ‖(hmem g).toLp (toFun g) p‖ ≤ ‖g‖ := by
      filter_upwards [(hmem g).coeFn_toLp] with p hp
      rw [hp]; dsimp only [toFun]; split_ifs with hpu
      · rw [Real.norm_eq_abs]; exact abs_apply_le_norm g ⟨p, hpu⟩
      · rw [norm_zero]; exact norm_nonneg g
    have h := Lp.norm_le_of_ae_bound (norm_nonneg g) hbd
    have hvol : measureUnivNNReal (volume.restrict unitSquare) = 4 := by
      rw [← ENNReal.coe_inj, coe_measureUnivNNReal, Measure.restrict_apply_univ, volume_unitSquare]
      norm_num
    rw [hvol] at h
    simpa only [NNReal.coe_ofNat, ENNReal.toReal_ofNat,
      show (4 : ℝ) ^ (2 : ℝ)⁻¹ = 2 by norm_num] using h
  LinearMap.mkContinuous
    { toFun := fun g ↦ (hmem g).toLp (toFun g)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem g₁).toLp (toFun g₁)) ((hmem g₂).toLp (toFun g₂)),
          (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp] with p h hadd h1 h2
        rw [h, hadd, Pi.add_apply, h1, h2]; dsimp only [toFun]; split_ifs with hp
        · exact ContinuousMap.add_apply g₁ g₂ ⟨p, hp⟩
        · exact (add_zero 0).symm
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(hmem (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem g).toLp (toFun g)), (hmem g).coeFn_toLp] with p h hsmul h1
        rw [RingHom.id_apply, h, hsmul, Pi.smul_apply, h1, smul_eq_mul]; dsimp only [toFun]
        split_ifs with hp
        · exact ContinuousMap.smul_apply c g ⟨p, hp⟩
        · exact (mul_zero c).symm }
    2 hnorm

/-- Almost-everywhere representative of `toL2SquareCLM g` on `unitSquare`. -/
theorem coeFn_toL2SquareCLM (g : ContinuousSquare) :
    ⇑(toL2SquareCLM g) =ᵐ[volume.restrict unitSquare]
      fun p ↦ if hp : p ∈ unitSquare then g ⟨p, hp⟩ else 0 := by
  dsimp only [toL2SquareCLM]; rw [LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _

/-- Operator-type `L²`-sup norm bound `‖toL2SquareCLM g‖ ≤ 2 * ‖g‖`. -/
theorem norm_toL2SquareCLM_le (g : ContinuousSquare) : ‖toL2SquareCLM g‖ ≤ 2 * ‖g‖ := by
  refine (toL2SquareCLM.le_opNorm g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
  dsimp only [toL2SquareCLM]; exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The canonical embedding `toL2SquareCLM : C(Q) →L[ℝ] L²(Q)` is injective. -/
theorem toL2SquareCLM_injective : Function.Injective toL2SquareCLM := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  ext p
  by_contra hne
  have hopen_sub : IsOpen {q : unitSquare | g q ≠ 0} := isOpen_ne.preimage g.continuous
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hopen_sub
  have hpV : p.1 ∈ V := by
    have hp_mem : p ∈ {q : unitSquare | g q ≠ 0} := hne
    rw [← hV_eq] at hp_mem; exact hp_mem
  have hcl : closure (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = unitSquare := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), unitSquare_def]
  have hmem_cl : p.1 ∈ closure (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    rw [hcl]; exact p.2
  obtain ⟨x, hxV, hxU⟩ := mem_closure_iff.mp hmem_cl V hV_open hpV
  have hW_open : IsOpen (V ∩ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) :=
    hV_open.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hW_pos : 0 < volume (V ∩ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) :=
    hW_open.measure_pos volume ⟨x, hxV, hxU⟩
  have hW_sub : V ∩ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆ unitSquare :=
    Set.inter_subset_right.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hae : ∀ᵐ q ∂(volume.restrict unitSquare),
      (if hq : q ∈ unitSquare then g ⟨q, hq⟩ else 0) = 0 := by
    filter_upwards [coeFn_toL2SquareCLM g,
      Lp.coeFn_zero ℝ 2 (volume.restrict unitSquare)] with q h1 h2
    rw [hg] at h1; exact h1.symm.trans h2
  have hnull : volume (V ∩ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1)) = 0 := by
    rw [← Set.inter_eq_left.mpr hW_sub, ← Measure.restrict_apply hW_open.measurableSet]
    refine measure_mono_null (fun q ⟨hqV, hqU⟩ ↦ ?_) hae
    have hqQ : q ∈ unitSquare := hW_sub ⟨hqV, hqU⟩
    have hq_ne : g ⟨q, hqQ⟩ ≠ 0 := by
      have hmem : (⟨q, hqQ⟩ : unitSquare) ∈ Subtype.val ⁻¹' V := hqV
      rwa [hV_eq] at hmem
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq]; split_ifs; exact hq_ne
  exact hW_pos.ne' hnull

-- ## 2. Orthonormal Legendre polynomials, Rodrigues formula, and derivatives

/-- The `k`-th `L^2([-1, 1])`-orthonormal Legendre polynomial
`\varphi_k(X) = \sqrt{k + 1/2}\, P_k(X)`. -/
def legendrePolyON (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) * Polynomial.legendre k

/-- Definitional unfolding of `legendrePolyON`. -/
lemma legendrePolyON_def (k : ℕ) :
    legendrePolyON k = Polynomial.C (Real.sqrt ((k : ℝ) + 1 / 2)) * Polynomial.legendre k := rfl

private lemma sqrt_add_half_pos (k : ℕ) : 0 < Real.sqrt ((k : ℝ) + 1 / 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- The `k`-th orthonormal Legendre polynomial has natural degree `k`. -/
@[simp] theorem natDegree_legendrePolyON (k : ℕ) : (legendrePolyON k).natDegree = k := by
  rw [legendrePolyON_def, Polynomial.natDegree_C_mul (sqrt_add_half_pos k).ne',
    Polynomial.natDegree_legendre]

/-- The `k`-th `L^2([-1, 1])`-orthonormal Legendre function `\varphi_k(t)` on `ℝ`. -/
def legendreON (k : ℕ) (t : ℝ) : ℝ := (legendrePolyON k).eval t

/-- Definitional unfolding of `legendreON`. -/
lemma legendreON_def (k : ℕ) : legendreON k = fun t ↦ (legendrePolyON k).eval t := rfl

/-- Evaluation of `legendreON k` in terms of `Polynomial.legendre k`. -/
lemma legendreON_apply (k : ℕ) (t : ℝ) :
    legendreON k t = Real.sqrt ((k : ℝ) + 1 / 2) * (Polynomial.legendre k).eval t := by
  simp [legendreON_def, legendrePolyON_def]

/-- Constant value `\varphi_0(t) = \sqrt{1/2}`. -/
theorem legendreON_zero (t : ℝ) : legendreON 0 t = Real.sqrt (1 / 2) := by
  rw [legendreON_apply, Polynomial.legendre_zero, Polynomial.eval_one, mul_one]; norm_num

/-- Boundary evaluation `\varphi_k(1) = \sqrt{k + 1/2}`. -/
theorem legendreON_at_one (k : ℕ) : legendreON k 1 = Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [legendreON_apply, Polynomial.legendre_eval_one, mul_one]

/-- Boundary evaluation `\varphi_1(1) = \sqrt{3/2}`. -/
theorem legendreON_one_at_one : legendreON 1 1 = Real.sqrt (3 / 2) := by
  rw [legendreON_at_one]; norm_num

/-- Boundary evaluation `\varphi_k(-1) = (-1)^k \sqrt{k + 1/2}`. -/
theorem legendreON_at_neg_one (k : ℕ) :
    legendreON k (-1) = (-1 : ℝ) ^ k * Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [legendreON_apply, Polynomial.legendre_eval_neg_one, mul_comm]

/-- Continuity of `legendreON k`. -/
@[fun_prop] theorem continuous_legendreON (k : ℕ) : Continuous (legendreON k) := by
  rw [legendreON_def]; exact (legendrePolyON k).continuous

/-- The `r`-th derivative `\varphi_k^{(r)}(t)` of the `k`-th orthonormal Legendre polynomial. -/
def legendreONDeriv (r k : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.derivative^[r] (legendrePolyON k)).eval t

/-- Definitional unfolding of `legendreONDeriv`. -/
lemma legendreONDeriv_def (r k : ℕ) :
    legendreONDeriv r k = fun t ↦ (Polynomial.derivative^[r] (legendrePolyON k)).eval t := rfl

private lemma iterate_derivative_C_mul (r : ℕ) (c : ℝ) (p : ℝ[X]) :
    Polynomial.derivative^[r] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Polynomial.derivative_C_mul]

/-- Evaluation of `legendreONDeriv r k` in terms of `Polynomial.legendre k`. -/
lemma legendreONDeriv_apply (r k : ℕ) (t : ℝ) :
    legendreONDeriv r k t =
      Real.sqrt ((k : ℝ) + 1 / 2) *
        (Polynomial.derivative^[r] (Polynomial.legendre k)).eval t := by
  dsimp only [legendreONDeriv, legendrePolyON]
  rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

/-- Zeroth derivative of `legendreON k` is `legendreON k`. -/
@[simp] theorem legendreONDeriv_zero (k : ℕ) (t : ℝ) : legendreONDeriv 0 k t = legendreON k t := by
  simp [legendreONDeriv_def, legendreON_def]

private lemma iteratedDeriv_polynomial_eval (r : ℕ) (p : ℝ[X]) (t : ℝ) :
    iteratedDeriv r (fun x ↦ p.eval x) t = (Polynomial.derivative^[r] p).eval t := by
  induction r generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun x ↦ p.eval x) = fun x ↦ (Polynomial.derivative p).eval x :=
      funext fun x ↦ (p.hasDerivAt x).deriv
    rw [hd, ih]

/-- `legendreONDeriv r k t` coincides with the analytic `r`-th iterated derivative
`iteratedDeriv r (legendreON k) t`. -/
theorem legendreONDeriv_eq_iteratedDeriv (r k : ℕ) (t : ℝ) :
    iteratedDeriv r (legendreON k) t = legendreONDeriv r k t := by
  rw [legendreON_def, legendreONDeriv_def]
  exact iteratedDeriv_polynomial_eval r (legendrePolyON k) t

/-- Vanishing of `legendreONDeriv r k` when `k < r`. -/
theorem legendreONDeriv_eq_zero_of_lt {r k : ℕ} (hk : k < r) (t : ℝ) :
    legendreONDeriv r k t = 0 := by
  dsimp only [legendreONDeriv]
  rw [Polynomial.iterate_derivative_eq_zero (by rwa [natDegree_legendrePolyON]),
    Polynomial.eval_zero]

/-- Continuity of `legendreONDeriv r k`. -/
@[fun_prop] theorem continuous_legendreONDeriv (r k : ℕ) : Continuous (legendreONDeriv r k) := by
  rw [legendreONDeriv_def]; exact (Polynomial.derivative^[r] (legendrePolyON k)).continuous

/-- Pointwise derivative `HasDerivAt (legendreONDeriv r k) (legendreONDeriv (r + 1) k t) t`. -/
theorem hasDerivAt_legendreONDeriv (r k : ℕ) (t : ℝ) :
    HasDerivAt (legendreONDeriv r k) (legendreONDeriv (r + 1) k t) t := by
  simpa only [legendreONDeriv_def, Function.iterate_succ_apply'] using
    (Polynomial.derivative^[r] (legendrePolyON k)).hasDerivAt t

/-- Differentiability of `legendreONDeriv r k`. -/
@[fun_prop] theorem differentiable_legendreONDeriv (r k : ℕ) :
    Differentiable ℝ (legendreONDeriv r k) :=
  fun t ↦ (hasDerivAt_legendreONDeriv r k t).differentiableAt

/-- `deriv (legendreONDeriv r k) = legendreONDeriv (r + 1) k`. -/
theorem deriv_legendreONDeriv (r k : ℕ) :
    deriv (legendreONDeriv r k) = legendreONDeriv (r + 1) k :=
  funext fun t ↦ (hasDerivAt_legendreONDeriv r k t).deriv

private lemma dvd_pow_sub_iterate_derivative {p : ℝ[X]} {a : ℝ} {k j : ℕ}
    (h : (Polynomial.X - Polynomial.C a) ^ k ∣ p) (hj : j ≤ k) :
    (Polynomial.X - Polynomial.C a) ^ (k - j) ∣ Polynomial.derivative^[j] p := by
  induction j generalizing p with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih h (Nat.le_of_succ_le hj)
    have hkj : k - j = (k - (j + 1)) + 1 := by omega
    have hpow : Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (k - (j + 1) + 1)) =
        Polynomial.C ((k - (j + 1) + 1 : ℕ) : ℝ) *
          (Polynomial.X - Polynomial.C a) ^ (k - (j + 1)) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, Polynomial.C_eq_natCast]
    rw [Function.iterate_succ_apply', hq, hkj, Polynomial.derivative_mul, hpow, pow_succ']
    refine ⟨Polynomial.C ((k - (j + 1) + 1 : ℕ) : ℝ) * q +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative q, ?_⟩
    ring

private lemma iterate_derivative_X_sub_C_pow_self (a : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ k) = Polynomial.C (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel,
      iterate_derivative_C_mul, ih, ← Polynomial.C_mul, Nat.factorial_succ]
    congr 1; push_cast; ring

private lemma rodrigues_eval_boundary (k j : ℕ) (hj : j < k) (x : ℝ) (hx : x = 1 ∨ x = -1) :
    (Polynomial.derivative^[j] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k)).eval x = 0 := by
  have hfac : (Polynomial.X ^ 2 - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp [Polynomial.C_neg]; ring
  have hd : (Polynomial.X - Polynomial.C x) ^ k ∣ (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k := by
    rcases hx with rfl | rfl <;> rw [hfac, mul_pow]
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := dvd_pow_sub_iterate_derivative hd hj.le
  rw [hq, show k - j = (k - j - 1) + 1 by omega, pow_succ', Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, zero_mul]

private lemma integral_rodrigues_mul_poly (k i : ℕ) (hik : i ≤ k) (q : ℝ[X]) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.derivative^[i] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k)).eval t * q.eval t =
      (-1 : ℝ) ^ i * ∫ t in (-1 : ℝ)..1,
        ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k).eval t * (Polynomial.derivative^[i] q).eval t := by
  induction i generalizing q with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, one_mul]
  | succ i ih =>
    let P := Polynomial.derivative^[i] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k)
    have h1 : IntervalIntegrable (fun t ↦ (Polynomial.derivative P).eval t * q.eval t)
        volume (-1) 1 := (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun t ↦ P.eval t * (Polynomial.derivative q).eval t)
        volume (-1) 1 := (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ P.eval t * q.eval t)
      (f' := fun t ↦ (Polynomial.derivative P).eval t * q.eval t +
        P.eval t * (Polynomial.derivative q).eval t)
      (fun t _ ↦ (P.hasDerivAt t).fun_mul (q.hasDerivAt t)) (h1.add h2)
    have hb1 : P.eval 1 = 0 := rodrigues_eval_boundary k i (by omega) 1 (Or.inl rfl)
    have hbm1 : P.eval (-1) = 0 := rodrigues_eval_boundary k i (by omega) (-1) (Or.inr rfl)
    rw [intervalIntegral.integral_add h1 h2, hb1, hbm1, zero_mul, zero_mul, sub_self] at hibp
    have hstep : ∫ t in (-1 : ℝ)..1, (Polynomial.derivative P).eval t * q.eval t =
        -(∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.derivative q).eval t) := by linarith
    have hih := ih (Nat.le_of_succ_le hik) (Polynomial.derivative q)
    rw [Function.iterate_succ_apply', hstep]
    change -(∫ t in (-1 : ℝ)..1, P.eval t * (Polynomial.derivative q).eval t) = _
    rw [hih, ← Function.iterate_succ_apply, pow_succ']; ring

/-- Orthogonality and `L^2([-1, 1])` normalization of classical real Legendre polynomials. -/
theorem integral_legendre_mul_legendre (m k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  rw [show (fun t : ℝ ↦ (Polynomial.legendre m).eval t * (Polynomial.legendre k).eval t) =
      fun t ↦ Real.assocLegendre m 0 t * Real.assocLegendre k 0 t by ext t; simp]
  split_ifs with hmk
  · subst hmk; simpa [Nat.factorial_ne_zero] using
      SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_self (n := m) (m := 0) (by simp)
  · exact SphericalHarmonic.integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne 0 hmk

private lemma abs_legendre_eval_le_one (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.legendre m).eval t| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(Polynomial.legendre m).eval s| ≤ 1 by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [Polynomial.legendre_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul] at hneg
  intro s hs
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  let P := Polynomial.legendre m
  let P' := Polynomial.derivative P
  let E : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * (P'.eval x) ^ 2 + (m : ℝ) * (m + 1) * (P.eval x) ^ 2
  have hderiv (x : ℝ) : HasDerivAt E (2 * x * (P'.eval x) ^ 2) x := by
    refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
      (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul ((P'.hasDerivAt x).pow 2)).add
      (((P.hasDerivAt x).pow 2).const_mul ((m : ℝ) * (m + 1)))).congr_deriv ?_
    have hode := congr_arg (Polynomial.eval x) (Polynomial.legendre_ode m)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination 2 * P'.eval x * hode
  have hmono : MonotoneOn E (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hderiv x).deriv]
      have hx0 : 0 < x := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx).1
      positivity)
  have hEs : E s ≤ E 1 := hmono hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hE1 : E 1 = (m : ℝ) * (m + 1) := by dsimp [E, P]; rw [Polynomial.legendre_eval_one]; ring
  have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
    mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) * (m + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by positivity)
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [hEs, hE1, hterm, hm_pos])

private lemma eval_sum_C_mul {n : ℕ} (c : ℕ → ℝ) (q : ℕ → ℝ[X]) (t : ℝ) :
    (∑ k ∈ Finset.range n, Polynomial.C (c k) * q k).eval t =
      ∑ k ∈ Finset.range n, c k * (q k).eval t := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t) (fun k ↦ Polynomial.C (c k) * q k) (Finset.range n)

private lemma degree_lt_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (h : p = 0 ∨ p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  rcases h with rfl | h
  · simp
  · by_cases hp0 : p = 0
    · simp [hp0]
    · rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]

private lemma exists_eq_sum_legendre {p : ℝ[X]} {n : ℕ} (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp
      omega
    exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | succ n ih =>
    by_cases hlt : p.degree < (n : WithBot ℕ)
    · obtain ⟨c, hc⟩ := ih hlt
      refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      rw [hc]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = n := by
        rw [Polynomial.degree_eq_natDegree hp_ne] at hp hlt
        have h1 := Nat.cast_lt.mp hp
        have h2 : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let α : ℝ := p.leadingCoeff / (Polynomial.legendre n).leadingCoeff
      let q : ℝ[X] := p - Polynomial.C α * Polynomial.legendre n
      have hq_deg : q.degree < (n : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · exact degree_lt_of_natDegree_lt (Or.inl hq0)
        · refine degree_lt_of_natDegree_lt (Or.inr (lt_of_le_of_ne
            ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le
              ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_legendre n).le)))
            fun hq_eq ↦ Polynomial.leadingCoeff_ne_zero.mpr hq0 ?_))
          rw [Polynomial.leadingCoeff, hq_eq]
          simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            show p.coeff n = p.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree],
            show (Polynomial.legendre n).coeff n = (Polynomial.legendre n).leadingCoeff by
              rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre], α]
          field_simp [Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero n)]
          ring
      obtain ⟨c, hc⟩ := ih hq_deg
      refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      rw [show ∑ k ∈ Finset.range n,
          Polynomial.C (if k < n then c k else α) * Polynomial.legendre k = q by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]]
      dsimp only [q]; abel

/-- Telescoping derivative identity `P_{n+2}' - P_n' = (2n + 3) P_{n+1}` for real Legendre
polynomials. -/
theorem derivative_legendre_succ_two_sub (n : ℕ) :
    Polynomial.derivative (Polynomial.legendre (n + 2)) -
        Polynomial.derivative (Polynomial.legendre n) =
      Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.legendre (n + 1) := by
  let F : ℝ[X] := Polynomial.legendre (n + 2) - Polynomial.legendre n
  let D : ℝ[X] :=
    Polynomial.derivative (Polynomial.legendre (n + 2)) -
      Polynomial.derivative (Polynomial.legendre n)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre (n := n + 2) (p := D) <| degree_lt_of_natDegree_lt <|
    Or.inr <| (Polynomial.natDegree_sub_le _ _).trans_lt <| max_lt
      ((Polynomial.natDegree_derivative_le _).trans_lt
        (by rw [Polynomial.natDegree_legendre]; omega))
      ((Polynomial.natDegree_derivative_le _).trans_lt
        (by rw [Polynomial.natDegree_legendre]; omega))
  have hint_sum (m : ℕ) (d : ℕ → ℝ) (k : ℕ) :
      ∫ t in (-1 : ℝ)..1,
          (∑ j ∈ Finset.range m, Polynomial.C (d j) * Polynomial.legendre j).eval t *
            (Polynomial.legendre k).eval t =
        if k < m then d k * (2 / (2 * (k : ℝ) + 1)) else 0 := by
    rw [show (fun t ↦ (∑ j ∈ Finset.range m, Polynomial.C (d j) * Polynomial.legendre j).eval t *
          (Polynomial.legendre k).eval t) =
        fun t ↦ ∑ j ∈ Finset.range m,
          d j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t) by
        ext t; rw [eval_sum_C_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous fun t ↦
        d j * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t)).intervalIntegrable
        (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    split_ifs with hkm
    · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_range.mpr hkm) hk)]
      simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]
  have hc_zero : ∀ k < n + 1, c k = 0 := fun k hk ↦ by
    obtain ⟨d, hd⟩ := exists_eq_sum_legendre (n := n)
        (p := Polynomial.derivative (Polynomial.legendre k)) <| by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · exact degree_lt_of_natDegree_lt (Or.inr ((Polynomial.natDegree_derivative_le _).trans_lt
          (by rw [Polynomial.natDegree_legendre]; omega)))
    have h1 : IntervalIntegrable (fun t ↦ D.eval t * (Polynomial.legendre k).eval t) volume
        (-1) 1 := (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable
        (fun t ↦ F.eval t * (Polynomial.derivative (Polynomial.legendre k)).eval t) volume
        (-1) 1 := (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ F.eval t * (Polynomial.legendre k).eval t)
      (f' := fun t ↦ D.eval t * (Polynomial.legendre k).eval t +
        F.eval t * (Polynomial.derivative (Polynomial.legendre k)).eval t)
      (fun t _ ↦ by
        simpa only [D, ← Polynomial.derivative_sub] using
          (F.hasDerivAt t).fun_mul ((Polynomial.legendre k).hasDerivAt t))
      (h1.add h2)
    have hF1 : F.eval 1 = 0 := by
      dsimp [F]
      rw [Polynomial.eval_sub, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one,
        sub_self]
    have hFm1 : F.eval (-1) = 0 := by
      dsimp [F]
      rw [Polynomial.eval_sub, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
        pow_add]
      norm_num
    have hintF : ∫ t in (-1 : ℝ)..1,
        F.eval t * (Polynomial.derivative (Polynomial.legendre k)).eval t = 0 := by
      rw [hd, show (fun t ↦ F.eval t *
            (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.legendre j).eval t) =
          fun t ↦ (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.legendre j).eval t *
              (Polynomial.legendre (n + 2)).eval t -
            (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.legendre j).eval t *
              (Polynomial.legendre n).eval t by
          ext t; simp only [F, Polynomial.eval_sub]; ring,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t ↦ _).intervalIntegrable _ _),
        hint_sum, hint_sum]
      simp [show ¬ (n + 2 < n) by omega]
    rw [intervalIntegral.integral_add h1 h2, hF1, hFm1, hintF, hc, hint_sum] at hibp
    simp only [show k < n + 2 by omega, ↓reduceIte, zero_mul, sub_self, add_zero] at hibp
    exact (mul_eq_zero.mp hibp).resolve_right (by positivity)
  have hD_eq : D = Polynomial.C (c (n + 1)) * Polynomial.legendre (n + 1) := by
    rw [hc, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
  have hd1 (m : ℕ) : (Polynomial.derivative (Polynomial.legendre m)).eval 1 =
      (m : ℝ) * (m + 1) / 2 := by
    have hode := congr_arg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode m)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      Polynomial.legendre_eval_one] at hode
    linarith
  have hc_val : c (n + 1) = 2 * (n : ℝ) + 3 := by
    have h1 := congr_arg (Polynomial.eval (1 : ℝ)) hD_eq
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.legendre_eval_one, mul_one, hd1] at h1
    push_cast at h1; linarith
  simpa only [D, hc_val] using hD_eq

/-- **Rodrigues formula** for classical Legendre polynomials `Polynomial.legendre k`:
`P_k(X) = (2^k k!)⁻¹ (d/dX)^k [(X^2 - 1)^k]`. -/
theorem legendre_eq_rodrigues (k : ℕ) :
    Polynomial.legendre k =
      Polynomial.C ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ *
        Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k) := by
  let W : ℝ[X] := (Polynomial.X ^ 2 - 1) ^ k
  let R : ℝ[X] := Polynomial.C ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ * Polynomial.derivative^[k] W
  have hdeg_W : W.natDegree ≤ 2 * k := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h2 : (Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left k h2).trans_eq (mul_comm k 2)
  have hdeg_R : R.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
      have hd : (Polynomial.derivative^[k] W).natDegree ≤ k := by
        have := Polynomial.natDegree_iterate_derivative W k; omega
      exact ((Polynomial.natDegree_C_mul_le _ _).trans hd).trans_lt (Nat.lt_succ_self k)
  obtain ⟨c, hc⟩ := exists_eq_sum_legendre hdeg_R
  have hint_sum (m : ℕ) :
      ∫ t in (-1 : ℝ)..1, R.eval t * (Polynomial.legendre m).eval t =
        if m < k + 1 then c m * (2 / (2 * (m : ℝ) + 1)) else 0 := by
    rw [hc]
    have hfun : (fun t ↦ (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (c j) * Polynomial.legendre j).eval t *
          (Polynomial.legendre m).eval t) =
        fun t ↦ ∑ j ∈ Finset.range (k + 1), c j *
          ((Polynomial.legendre j).eval t * (Polynomial.legendre m).eval t) := by
      ext t; rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
    split_ifs with hmk
    · rw [Finset.sum_eq_single m (fun _ _ hjm ↦ by simp [hjm])
        (fun hm ↦ absurd (Finset.mem_range.mpr hmk) hm)]
      simp
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show j ≠ m by omega]
  have hc_zero : ∀ m < k, c m = 0 := fun m hm ↦ by
    have h0 : ∫ t in (-1 : ℝ)..1, R.eval t * (Polynomial.legendre m).eval t = 0 := by
      rw [show (fun t ↦ R.eval t * (Polynomial.legendre m).eval t) =
          fun t ↦ ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ *
            ((Polynomial.derivative^[k] W).eval t * (Polynomial.legendre m).eval t) by
          ext t; simp only [R, Polynomial.eval_mul, Polynomial.eval_C]; ring,
        intervalIntegral.integral_const_mul,
        integral_rodrigues_mul_poly k k le_rfl (Polynomial.legendre m),
        Polynomial.iterate_derivative_eq_zero (by rwa [Polynomial.natDegree_legendre])]
      simp
    rw [hint_sum m] at h0
    simp only [show m < k + 1 by omega, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by positivity)
  have hR_eq : R = Polynomial.C (c k) * Polynomial.legendre k := by
    rw [hc, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
      rw [hc_zero m (Finset.mem_range.mp hm), map_zero, zero_mul], zero_add]
  have hR_one : R.eval 1 = 1 := by
    have hW_fac : W =
        (Polynomial.X - Polynomial.C 1) ^ k * (Polynomial.X + Polynomial.C 1) ^ k := by
      dsimp [W]; rw [← mul_pow]; congr 1; simp only [Polynomial.C_1]; ring
    have hleib := congr_arg (Polynomial.eval (1 : ℝ))
      (Polynomial.iterate_derivative_mul (n := k) ((Polynomial.X - Polynomial.C 1) ^ k)
        ((Polynomial.X + Polynomial.C 1) ^ k))
    rw [← hW_fac, ← Polynomial.coe_evalRingHom, map_sum] at hleib
    have hsum1 : ∑ i ∈ Finset.range (k + 1),
        (Polynomial.evalRingHom (1 : ℝ))
          (k.choose i • (Polynomial.derivative^[k - i] ((Polynomial.X - Polynomial.C 1) ^ k) *
            Polynomial.derivative^[i] ((Polynomial.X + Polynomial.C 1) ^ k))) =
        (k ! : ℝ) * (2 : ℝ) ^ k := by
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.choose_zero_right, one_nsmul, Nat.sub_zero, Function.iterate_zero_apply,
          Polynomial.coe_evalRingHom, Polynomial.eval_mul, iterate_derivative_X_sub_C_pow_self,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        norm_num
      · intro i hi hi0
        have hik_lt : k - i < k := by have := Finset.mem_range.mp hi; omega
        obtain ⟨q, hq⟩ := dvd_pow_sub_iterate_derivative
          (dvd_refl ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ k)) hik_lt.le
        rw [Polynomial.coe_evalRingHom, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          hq, show k - (k - i) = (k - (k - i) - 1) + 1 by omega, pow_succ']
        simp
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hk
    rw [Nat.succ_eq_add_one, hsum1, Polynomial.coe_evalRingHom] at hleib
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, hleib]
    field_simp [(by positivity : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0)]
  have hck : c k = 1 := by
    have h1 := congr_arg (Polynomial.eval (1 : ℝ)) hR_eq
    rw [hR_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.legendre_eval_one,
      mul_one] at h1
    exact h1.symm
  change Polynomial.legendre k = R; rw [hR_eq, hck, map_one, one_mul]

/-- Pointwise Rodrigues formula for `legendreON k t`. -/
theorem legendreON_eq_rodrigues (k : ℕ) (t : ℝ) :
    legendreON k t = Real.sqrt ((k : ℝ) + 1 / 2) * ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ *
      (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ k)).eval t := by
  rw [legendreON_apply, legendre_eq_rodrigues k, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

/-- Orthonormality of `legendreON` on `[-1, 1]`. -/
theorem integral_legendreON_mul (k l : ℕ) :
    ∫ t in (-1 : ℝ)..1, legendreON k t * legendreON l t = if k = l then 1 else 0 := by
  rw [show (fun t : ℝ ↦ legendreON k t * legendreON l t) =
      fun t ↦ (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
        ((Polynomial.legendre k).eval t * (Polynomial.legendre l).eval t) by
      ext t; rw [legendreON_apply, legendreON_apply]; ring,
    intervalIntegral.integral_const_mul, integral_legendre_mul_legendre]
  split_ifs with hkl
  · subst hkl; have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]; field_simp [hpos.ne']
  · simp

/-- Uniform pointwise bound `|\varphi_k(t)| ≤ \sqrt{k + 1/2}` on `[-1, 1]`. -/
theorem abs_legendreON_le (k : ℕ) {t : ℝ} (ht : t ∈ unitIntervalIcc) :
    |legendreON k t| ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [legendreON_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one k ht)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Exact closed form for `(P_k^{(r)})(1)` when `r ≤ k`. -/
theorem iteratedDerivative_legendre_eval_one {r k : ℕ} (hrk : r ≤ k) :
    (Polynomial.derivative^[r] (Polynomial.legendre k)).eval 1 =
      ((k + r)! : ℝ) / ((2 : ℝ) ^ r * (r ! : ℝ) * ((k - r)! : ℝ)) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero_apply, Polynomial.legendre_eval_one, add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  | succ r ih =>
    have hode := Polynomial.iterate_derivative_legendre_eval_ode k r 1
    rw [one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
    have hstep : 2 * ((r : ℝ) + 1) *
        (Polynomial.derivative^[r + 1] (Polynomial.legendre k)).eval 1 =
        ((k : ℝ) - r) * (k + r + 1) *
          (Polynomial.derivative^[r] (Polynomial.legendre k)).eval 1 := by linarith
    rw [ih (Nat.le_of_succ_le hrk)] at hstep
    have hfac_num : ((k + (r + 1))! : ℝ) = ((k : ℝ) + r + 1) * ((k + r)! : ℝ) := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac_sub : ((k - r)! : ℝ) = ((k : ℝ) - r) * ((k - (r + 1))! : ℝ) := by
      rw [show k - r = (k - (r + 1)) + 1 by omega, Nat.factorial_succ]
      have hcast : ((k - (r + 1) : ℕ) : ℝ) = (k : ℝ) - r - 1 := by
        rw [Nat.cast_sub hrk]; push_cast; ring
      push_cast; rw [hcast]; ring
    have hfac_r : ((r + 1)! : ℝ) = ((r : ℝ) + 1) * (r ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hr1 : (2 : ℝ) * ((r : ℝ) + 1) ≠ 0 := by positivity
    have hkr_ne : (k : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : r < k)).ne'
    have hden : (2 : ℝ) ^ (r + 1) * ((r + 1)! : ℝ) * ((k - (r + 1))! : ℝ) ≠ 0 := by positivity
    rw [pow_succ', hfac_num, hfac_r]
    calc
      (Polynomial.derivative^[r + 1] (Polynomial.legendre k)).eval 1
          = (((k : ℝ) - r) * (k + r + 1) *
              (((k + r)! : ℝ) / ((2 : ℝ) ^ r * (r ! : ℝ) * ((k - r)! : ℝ)))) /
              (2 * ((r : ℝ) + 1)) := by rw [← hstep]; field_simp [hr1]
      _ = _ := by rw [hfac_sub]; field_simp [hr1, hkr_ne, hden]

/-- Exact closed form for `\varphi_k^{(r)}(1)` when `r ≤ k`. -/
theorem legendreONDeriv_at_one_eq {r k : ℕ} (hrk : r ≤ k) :
    legendreONDeriv r k 1 = Real.sqrt ((k : ℝ) + 1 / 2) *
      ((k + r)! : ℝ) / ((2 : ℝ) ^ r * (r ! : ℝ) * ((k - r)! : ℝ)) := by
  rw [legendreONDeriv_apply, iteratedDerivative_legendre_eval_one hrk, mul_div_assoc']

/-- Boundary derivative `\varphi_k^{(r)}(1)` is always nonnegative. -/
theorem legendreONDeriv_at_one_nonneg (r k : ℕ) : 0 ≤ legendreONDeriv r k 1 := by
  by_cases hrk : r ≤ k
  · rw [legendreONDeriv_at_one_eq hrk]; positivity
  · rw [legendreONDeriv_eq_zero_of_lt (Nat.lt_of_not_ge hrk)]

/-- Lower bound on `\varphi_k^{(r)}(1)` for `1 ≤ N` and `N + r ≤ k`:
`N^{2r + 1/2} / (2^r r!) ≤ \varphi_k^{(r)}(1)`. -/
theorem legendreONDeriv_at_one_ge {r k N : ℕ} (hN : 1 ≤ N) (hNk : N + r ≤ k) :
    ((N : ℝ) ^ (2 * r + 1 / 2 : ℝ)) / ((2 : ℝ) ^ r * (r ! : ℝ)) ≤ legendreONDeriv r k 1 := by
  have hrk : r ≤ k := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpow_le : (N : ℝ) ^ (2 * r) ≤ ((k + r)! : ℝ) / ((k - r)! : ℝ) := by
    have hrec : ∀ m : ℕ, m ≤ r → (N : ℝ) ^ (2 * m) ≤ ((k + m)! : ℝ) / ((k - m)! : ℝ) := by
      intro m hm; induction m with
      | zero => simp [Nat.factorial_ne_zero]
      | succ m ih =>
        have h1 : (N : ℝ) ^ (2 * (m + 1)) = (N : ℝ) ^ (2 * m) * ((N : ℝ) * N) := by
          rw [mul_add, mul_one, pow_add, pow_two]
        have h2 : ((k + (m + 1))! : ℝ) / ((k - (m + 1))! : ℝ) =
            (((k + m)! : ℝ) / ((k - m)! : ℝ)) * (((k : ℝ) + m + 1) * ((k : ℝ) - m)) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ,
            show k - m = (k - (m + 1)) + 1 by omega, Nat.factorial_succ]
          have hcast : ((k - (m + 1) : ℕ) : ℝ) = (k : ℝ) - m - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hden1 : ((k - (m + 1))! : ℝ) ≠ 0 := by positivity
          have hkr_ne : (k : ℝ) - m ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : m < k)).ne'
          push_cast; rw [hcast]; field_simp [hden1, hkr_ne]; ring
        rw [h1, h2]
        refine mul_le_mul (ih (Nat.le_of_succ_le hm)) (mul_le_mul
          (by exact_mod_cast (by omega : N ≤ k + m + 1))
          (by rw [← Nat.cast_sub (by omega)]; exact_mod_cast (by omega : N ≤ k - m))
          hN_pos.le (by positivity)) (by positivity) (by positivity)
    exact hrec r le_rfl
  have hsqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hN_pos.le ((Nat.cast_le.mpr (by omega : N ≤ k)).trans (by linarith))
      (by norm_num)
  have hnum : (N : ℝ) ^ (2 * r + 1 / 2 : ℝ) ≤
      Real.sqrt ((k : ℝ) + 1 / 2) * (((k + r)! : ℝ) / ((k - r)! : ℝ)) := by
    rw [show (2 * (r : ℝ) + 1 / 2 : ℝ) = (1 / 2 : ℝ) + ((2 * r : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hN_pos, Real.rpow_natCast]
    exact mul_le_mul hsqrt hpow_le (by positivity) (Real.sqrt_nonneg _)
  rw [legendreONDeriv_at_one_eq hrk]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r * (r ! : ℝ) := by positivity
  rw [show Real.sqrt ((k : ℝ) + 1 / 2) * ((k + r)! : ℝ) /
      ((2 : ℝ) ^ r * (r ! : ℝ) * ((k - r)! : ℝ)) =
      (Real.sqrt ((k : ℝ) + 1 / 2) * (((k + r)! : ℝ) / ((k - r)! : ℝ))) /
        ((2 : ℝ) ^ r * (r ! : ℝ)) by
    field_simp [hden_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r)))]]
  exact div_le_div_of_nonneg_right hnum hden_pos.le

end Papers.arxiv_2309_05425
