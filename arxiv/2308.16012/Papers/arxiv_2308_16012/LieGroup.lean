module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Munthe-Kaas, "Geometric integration on
   symmetric spaces", arXiv:2308.16012 (v1), https://arxiv.org/abs/2308.16012. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Basic
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
public import PaperLib.Geometry.Lie.SymmetricPair
public import Papers.arxiv_2308_16012.Integrator

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Symmetric Spaces on Lie Groups, CSGI, and Involutive Automorphisms

This module formalizes Section 3.1 (`sec:Lie`) and Section 3.1.1 (`sec:lieaut`) of Hans
Munthe-Kaas, *Geometric integration on symmetric spaces* (`arXiv:2308.16012v1`):

1. **Pointed symmetric space $L^+ = (L, \cdot, e)$**:
   - Symmetric product $x \cdot y = x y^{-1} x$ (`groupSymMul`), quadratic representation
     $Q_x y = x y x$ (`groupQuadRep_apply`), and the `PointedSymmetricSpace Rˣ` instance on the
     unit group of any normed `ℝ`-algebra (`unitsPointedSymmetricSpace`).
2. **Infinitesimal generator, geodesic exponential, Jacobi brackets, and triple bracket**:
   - $\xi_V(g) = \frac{1}{2}(Vg + gV)$ (`groupInfinitesimalGen`), geodesic curve
     $y(t) = \exp(\frac{1}{2} t V) g \exp(\frac{1}{2} t V)$ (`hasDerivAt_groupGeodesic`), and
     $\mathrm{Exp}(V) = \exp(V)$ (`groupGeodesic_at_one_eq_exp`).
   - Jacobi brackets of left- and right-invariant vector fields: $[V^r, W^\ell]_J = 0$,
     $[V^r, W^r]_J = -[V, W]^r$, $[V^\ell, W^\ell]_J = [V, W]^\ell$, and the triple bracket
     $[V, W, Z] = [[\xi_V, \xi_W]_J, \xi_Z]_J(e) = \frac{1}{4}[[V, W], Z]$
     (`groupTripleBracket_eq`).
   - Parallel transport $\Gamma_V W = \exp(\frac{1}{2} V) W \exp(\frac{1}{2} V)$ and proof of
     Proposition 2.1 via $\mathrm{dexp}_V$ (`TauCeti.Lie.banachDexpFactor`) and
     `exp_neg_half_mul_exp_banachDexpFactor_mul_exp_neg_half`.
3. **Canonical Symmetric Group Integrator (Algorithm 4 — CSGI) and SPD preservation**:
   - `IsCSGIStageSolution`, `csgiStep`, symmetry preservation (`csgiStep_isHermitian`), and
     positive definiteness preservation (`csgiStep_posDef`).
4. **Involutive automorphisms $S$, $\mathbb{Z}_2$-grading, and generalized polar decomposition**:
   - Subgroup $L^S = \{x \mid S(x) = x\}$ (`fixedSubgroup`), symmetric subspace
     $L_S = \{x \mid S(x) = x^{-1}\}$ (`antiFixedSubspace`, closed under $x \cdot y = x y^{-1} x$),
     generalized polar decomposition $A = QP \implies S(A)^{-1} A = P^2$ (`generalizedPolar_sq`),
     `csgi_polar_factorization`, Lie algebra $\mathbb{Z}_2$-grading
     (`LieEquiv.IsInvolutive.isSymmetricDecomposition`), and the $\mathrm{GL}(n, \mathbb{R})$ /
     $O(n)$ / SPD realization (`glInvTransposeEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16012

/-! ### 1. Pointed Symmetric Space $L^+ = (L, \cdot, e)$ and Quadratic Representation -/

section GroupSymmetricSpace

/-- Symmetric product $x \cdot y = x y^{-1} x$ on a group `L` (Section 3.1). -/
def groupSymMul {L : Type*} [Group L] (x y : L) : L :=
  x * y⁻¹ * x

theorem groupSymMul_def {L : Type*} [Group L] (x y : L) :
    groupSymMul x y = x * y⁻¹ * x := rfl

@[simp] theorem groupSymMul_self {L : Type*} [Group L] (x : L) :
    groupSymMul x x = x := by
  simp [groupSymMul]

@[simp] theorem groupSymMul_left_involutive {L : Type*} [Group L] (x y : L) :
    groupSymMul x (groupSymMul x y) = y := by
  simp only [groupSymMul, mul_inv_rev, inv_inv]
  group

theorem groupSymMul_left_distrib {L : Type*} [Group L] (x y z : L) :
    groupSymMul x (groupSymMul y z) = groupSymMul (groupSymMul x y) (groupSymMul x z) := by
  simp only [groupSymMul, mul_inv_rev, inv_inv]
  group

/-- Quadratic representation $Q_x y = x \cdot (1 \cdot y) = x y x$ on $L^+$ (Section 3.1). -/
@[simp] theorem groupQuadRep_apply {L : Type*} [Group L] (x y : L) :
    groupSymMul x (groupSymMul 1 y) = x * y * x := by
  simp [groupSymMul]

/-- Isolated fixed point lemma in the unit group `Rˣ` of a normed `ℝ`-algebra: if
`‖(y * x⁻¹ : R) - 1‖ < 1` and `x * y⁻¹ * x = y`, then `y = x`. -/
theorem units_eq_of_groupSymMul_eq {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {x y : Rˣ} (hnear : ‖((y * x⁻¹ : Rˣ) : R) - 1‖ < 1) (hsym : groupSymMul x y = y) :
    y = x := by
  let u : R := ((y * x⁻¹ : Rˣ) : R)
  have hu_sq : u * u = 1 := by
    have hinv : y⁻¹ * x = x⁻¹ * y := by
      have h1 : x⁻¹ * (x * y⁻¹ * x) = x⁻¹ * y := congrArg (fun z ↦ x⁻¹ * z) hsym
      simpa [mul_assoc] using h1
    have hprod : (y * x⁻¹) * (y * x⁻¹) = (1 : Rˣ) := by
      calc (y * x⁻¹) * (y * x⁻¹)
          = y * (x⁻¹ * y) * x⁻¹ := by simp only [mul_assoc]
        _ = y * (y⁻¹ * x) * x⁻¹ := by rw [← hinv]
        _ = (y * y⁻¹) * (x * x⁻¹) := by simp only [mul_assoc]
        _ = 1 := by simp
    exact congrArg Units.val hprod
  have h2u : (u - 1) * (2 : R) = -((u - 1) * (u - 1)) := by
    have hdiff : (u - 1) * (u + 1) = 0 := by
      calc (u - 1) * (u + 1) = u * u - 1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr hu_sq
    calc (u - 1) * (2 : R)
        = (u - 1) * ((u + 1) - (u - 1)) := by
          congr 1; exact (by norm_num : (2 : R) = 1 + 1) ▸ (by noncomm_ring)
      _ = (u - 1) * (u + 1) - (u - 1) * (u - 1) := mul_sub _ _ _
      _ = -((u - 1) * (u - 1)) := by rw [hdiff, zero_sub]
  have hnorm2 : ‖(u - 1) * (2 : R)‖ = 2 * ‖u - 1‖ := by
    have h2 : (u - 1) * (2 : R) = (2 : ℝ) • (u - 1) := by
      rw [two_smul]
      noncomm_ring
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hle : 2 * ‖u - 1‖ ≤ ‖u - 1‖ * ‖u - 1‖ := by
    rw [← hnorm2, h2u, norm_neg]
    exact norm_mul_le _ _
  have hu1 : u = 1 := by
    by_contra hne
    have hpos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [show ‖u - 1‖ < 1 from hnear]
  have hyx : y * x⁻¹ = 1 := Units.ext hu1
  exact mul_inv_eq_one.mp hyx

/-- For any normed `ℝ`-algebra `R`, the unit group `Rˣ` with `x · y = x y⁻¹ x` and base point
`1` is a pointed symmetric space $L^+$ (Section 3.1). -/
instance unitsPointedSymmetricSpace {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] :
    PointedSymmetricSpace Rˣ where
  symMul := groupSymMul
  symMul_self := groupSymMul_self
  symMul_left_involutive := groupSymMul_left_involutive
  symMul_left_distrib := groupSymMul_left_distrib
  exists_nhds_eq_of_symMul_eq x := by
    let f : Rˣ → R := fun y ↦ ((y * x⁻¹ : Rˣ) : R) - 1
    have hf_cont : Continuous f :=
      ((Units.continuous_val.comp (continuous_id.mul continuous_const)).sub continuous_const)
    have hf_x : f x = 0 := by simp [f]
    have hmem : {y : Rˣ | ‖f y‖ < 1} ∈ nhds x := by
      refine (isOpen_lt (continuous_norm.comp hf_cont) continuous_const).mem_nhds ?_
      simp [hf_x]
    exact ⟨{y : Rˣ | ‖f y‖ < 1}, hmem, fun y hy hsym ↦ units_eq_of_groupSymMul_eq hy hsym⟩
  basepoint := 1

end GroupSymmetricSpace

/-! ### 2. Infinitesimal Generator, Geodesic Exponential, Jacobi Brackets & Triple Bracket -/

section BanachLieGroupOperations

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Infinitesimal generator $\xi_V(g) = \frac{1}{2}(V g + g V)$ of the quadratic representation
on a Banach/matrix Lie group (Section 3.1). -/
noncomputable def groupInfinitesimalGen (V g : R) : R :=
  (2 : ℝ)⁻¹ • (V * g + g * V)

omit [CompleteSpace R] in
theorem groupInfinitesimalGen_def (V g : R) :
    groupInfinitesimalGen V g = (2 : ℝ)⁻¹ • (V * g + g * V) := rfl

omit [CompleteSpace R] in
@[simp] theorem groupInfinitesimalGen_one (V : R) :
    groupInfinitesimalGen V 1 = V := by
  simp only [groupInfinitesimalGen_def, mul_one, one_mul, ← two_smul ℝ V, smul_smul]
  norm_num

/-- Geodesic curve $y(t) = \exp(\frac{1}{2} t V) \, g \, \exp(\frac{1}{2} t V)$ through $g$ in
direction $\xi_V(g)$ (Section 3.1). -/
noncomputable def groupGeodesic (V g : R) (t : ℝ) : R :=
  NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * g * NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V)

/-- Differential equation $y'(t) = \xi_V(y(t))$ satisfied by $y(t) =
\exp(\frac{1}{2} t V) g \exp(\frac{1}{2} t V)$ for all $t \in \mathbb{R}$ (Section 3.1). -/
theorem hasDerivAt_groupGeodesic (V g : R) (t : ℝ) :
    HasDerivAt (groupGeodesic V g) (groupInfinitesimalGen V (groupGeodesic V g t)) t := by
  have hcomm : Commute (((2 : ℝ)⁻¹ * t) • V) ((2 : ℝ)⁻¹ • V) :=
    ((Commute.refl V).smul_left _).smul_right _
  have hcommV : NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * ((2 : ℝ)⁻¹ • V) =
      ((2 : ℝ)⁻¹ • V) * NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) :=
    (Commute.exp_left hcomm).eq
  have hcommV0 : NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * V =
      V * NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) :=
    (((Commute.refl V).smul_left _).exp_left).eq
  have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * s) (2 : ℝ)⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)⁻¹
  have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (((2 : ℝ)⁻¹ * s) • V))
      ((2 : ℝ)⁻¹ • (NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * V)) t :=
    (_root_.hasDerivAt_exp_smul_const V ((2 : ℝ)⁻¹ * t)).scomp t hlin
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (((2 : ℝ)⁻¹ * s) • V))
      (NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * ((2 : ℝ)⁻¹ • V)) t := by
    convert hexp0 using 1
    rw [Algebra.mul_smul_comm]
  have hleft : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (((2 : ℝ)⁻¹ * s) • V) * g)
      ((NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V) * ((2 : ℝ)⁻¹ • V)) * g) t :=
    hexp.mul_const g
  have hprod := hleft.mul hexp
  convert hprod using 1
  · ext s; simp [groupGeodesic]
  · dsimp only [groupInfinitesimalGen, groupGeodesic]
    rw [hcommV]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, mul_assoc]
    rw [hcommV0]

/-- At $t = 0$, $\left.\frac{d}{dt}\right|_{t=0} Q_{\exp(\frac{1}{2} t V)} g = \xi_V(g)$
(Eq. `eq:Exp1`, Section 3.1). -/
theorem hasDerivAt_groupQuadRep_half (V g : R) :
    HasDerivAt (groupGeodesic V g) (groupInfinitesimalGen V g) 0 := by
  have h := hasDerivAt_groupGeodesic V g 0
  have hg0 : groupGeodesic V g 0 = g := by simp [groupGeodesic]
  rwa [hg0] at h

/-- Instantiation of `IsInfinitesimalGen` on a Banach algebra Lie group (`CSI.tex` line 405):
$\xi_V(g) = \left.\frac{d}{dt}\right|_{t=0} Q_{\exp(\frac{1}{2} t V)} g = \frac{1}{2}(Vg + gV)$. -/
theorem isInfinitesimalGen_group (V : R) :
    IsInfinitesimalGen (fun x y : R ↦ x * y * x)
      (fun t : ℝ ↦ NormedSpace.exp (((2 : ℝ)⁻¹ * t) • V)) V (groupInfinitesimalGen V) := by
  refine ⟨?_, fun g ↦ hasDerivAt_groupQuadRep_half V g⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * s) (2 : ℝ)⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)⁻¹
  have hexp := (_root_.hasDerivAt_exp_smul_const V ((2 : ℝ)⁻¹ * (0 : ℝ))).scomp 0 hlin
  simpa [Function.comp_def] using hexp

/-- Exponential map valued in the unit group `Rˣ` of a Banach `ℝ`-algebra `R` (Section 3.1). -/
noncomputable def expUnits (V : R) : Rˣ where
  val := NormedSpace.exp V
  inv := NormedSpace.exp (-V)
  val_inv := by
    let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    rw [← NormedSpace.exp_add_of_commute (Commute.refl V).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    rw [← NormedSpace.exp_add_of_commute (Commute.refl V).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

@[simp] theorem expUnits_val (V : R) : ((expUnits V : Rˣ) : R) = NormedSpace.exp V := rfl

@[simp] theorem expUnits_zero : expUnits (0 : R) = 1 := by
  ext
  simp [expUnits]

/-- On $L^+ = (R^\times, \cdot, 1)$, $t \mapsto \exp(t V)$ is a pointed symmetric space
homomorphism from $(\mathbb{R}, \cdot, 0)$ to $(R^\times, \cdot, 1)$ (Proposition 2.3,
Section 3.1). -/
theorem expUnits_ray_isPointedSymHom (V : R) :
    IsPointedSymHom (fun t : ℝ ↦ expUnits (t • V)) := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  refine ⟨fun s t ↦ ?_, by simp [PointedSymmetricSpace.basepoint]⟩
  ext
  change NormedSpace.exp ((2 * s - t) • V) =
    NormedSpace.exp (s • V) * NormedSpace.exp (-(t • V)) * NormedSpace.exp (s • V)
  have hc1 : Commute (s • V) (-(t • V)) :=
    ((Commute.refl V).smul_left s |>.smul_right t).neg_right
  have hc2 : Commute (s • V + -(t • V)) (s • V) :=
    ((Commute.refl V).smul_left s |>.smul_right s).add_left
      (((Commute.refl V).smul_left t |>.smul_right s).neg_left)
  rw [← NormedSpace.exp_add_of_commute hc1, ← NormedSpace.exp_add_of_commute hc2]
  congr 1
  module

/-- Concrete `GeodesicExpModel` on $L^+ = (R^\times, \cdot, 1)$ given by $\mathrm{Exp}(V) =
\exp(V)$ (Section 3.1, Proposition 2.3). -/
noncomputable def unitsGeodesicExpModel : GeodesicExpModel Rˣ R Units.val id where
  expMap := expUnits
  exp_zero := expUnits_zero
  ray_isPointedSymHom := expUnits_ray_isPointedSymHom
  ray_hasDerivAt_zero V := by
    simpa [expUnits] using _root_.hasDerivAt_exp_smul_const V (0 : ℝ)

/-- Proposition 2.3 (Uniqueness on Banach/matrix Lie groups $R^\times$): Any pointed symmetric
space homomorphism $\gamma : (\mathbb{R}, \cdot, 0) \to (R^\times, \cdot, 1)$ with derivative
$V \in R$ at $0$ satisfies $\gamma(t) = \exp(t V)$ for all $t \in \mathbb{R}$. -/
theorem unique_units_pointedSymHom_of_deriv {γ : ℝ → Rˣ} {V : R}
    (hhom : IsPointedSymHom γ)
    (hderiv : HasDerivAt (fun t : ℝ ↦ ((γ t : Rˣ) : R)) V 0) :
    ∀ t : ℝ, ((γ t : Rˣ) : R) = NormedSpace.exp (t • V) := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let a : ℝ → R := fun s ↦ ((γ s : Rˣ) : R)
  let b : ℝ → R := fun s ↦ NormedSpace.exp (s • V)
  have ha0 : a 0 = 1 := congrArg Units.val hhom.2
  have hb0 : b 0 = 1 := by simp [b]
  have ha_dbl : ∀ s : ℝ, a (2 * s) = a s * a s := fun s ↦ by
    have h := congrArg Units.val (hhom.1 s 0)
    rw [real_symMul_eq, sub_zero] at h
    change a (2 * s) = ((groupSymMul (γ s) (γ 0) : Rˣ) : R) at h
    have hγ0 : γ 0 = 1 := hhom.2
    rw [hγ0] at h
    simpa [a, groupSymMul] using h
  have hb_dbl : ∀ s : ℝ, b (2 * s) = b s * b s := fun s ↦ by
    dsimp only [b]
    rw [show (2 * s) • V = s • V + s • V by module,
      NormedSpace.exp_add_of_commute (Commute.refl _)]
  have hpow_dbl : ∀ (f : ℝ → R), (∀ s, f (2 * s) = f s * f s) →
      ∀ k : ℕ, ∀ u : ℝ, f ((2 : ℝ) ^ k * u) = f u ^ (2 ^ k) := by
    intro f hf k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [show (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) by ring, hf, ih u,
        ← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
  let d : ℝ → R := fun u ↦ a u - b u
  have hd_step : ∀ u : ℝ,
      ‖d (2 * u)‖ ≤ 2 * Real.exp ((‖a u - 1‖ + ‖b u - 1‖) / 2) * ‖d u‖ := by
    intro u
    have halg : d (2 * u) = (2 : ℝ) • d u + (a u - 1) * d u + d u * (b u - 1) := by
      dsimp only [d]
      rw [ha_dbl, hb_dbl, two_smul]
      noncomm_ring
    have hnorm2 : ‖(2 : ℝ) • d u‖ = 2 * ‖d u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle1 : ‖d (2 * u)‖ ≤
        2 * ‖d u‖ + ‖a u - 1‖ * ‖d u‖ + ‖d u‖ * ‖b u - 1‖ := by
      rw [halg]
      calc ‖(2 : ℝ) • d u + (a u - 1) * d u + d u * (b u - 1)‖
          ≤ ‖(2 : ℝ) • d u + (a u - 1) * d u‖ + ‖d u * (b u - 1)‖ := norm_add_le _ _
        _ ≤ ‖(2 : ℝ) • d u‖ + ‖(a u - 1) * d u‖ + ‖d u * (b u - 1)‖ := by
            linarith [norm_add_le ((2 : ℝ) • d u) ((a u - 1) * d u)]
        _ ≤ 2 * ‖d u‖ + ‖a u - 1‖ * ‖d u‖ + ‖d u‖ * ‖b u - 1‖ := by
            rw [hnorm2]
            linarith [norm_mul_le (a u - 1) (d u), norm_mul_le (d u) (b u - 1)]
    have hexp_le : 1 + (‖a u - 1‖ + ‖b u - 1‖) / 2 ≤
        Real.exp ((‖a u - 1‖ + ‖b u - 1‖) / 2) := by
      linarith [Real.add_one_le_exp ((‖a u - 1‖ + ‖b u - 1‖) / 2)]
    calc ‖d (2 * u)‖
        ≤ 2 * (1 + (‖a u - 1‖ + ‖b u - 1‖) / 2) * ‖d u‖ := by linarith
      _ ≤ 2 * Real.exp ((‖a u - 1‖ + ‖b u - 1‖) / 2) * ‖d u‖ := by
          gcongr
  intro t
  by_cases ht : t = 0
  · subst ht; simpa [a, b, hb0] using ha0
  · have hb_deriv : HasDerivAt b V 0 := by
      simpa [b] using _root_.hasDerivAt_exp_smul_const V (0 : ℝ)
    have hd_deriv : HasDerivAt d 0 0 := by
      convert hderiv.sub hb_deriv using 1
      simp [sub_self]
    have hd0 : d 0 = 0 := by simp [d, ha0, hb0]
    have hseq : Filter.Tendsto (fun k : ℕ ↦ t / (2 : ℝ) ^ k) Filter.atTop
        (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_ne_zero ht (pow_ne_zero k two_ne_zero)⟩
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hscale_lim : ∀ {f : ℝ → R} {w : R}, f 0 = 1 → HasDerivAt f w 0 →
        Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖f (t / (2 : ℝ) ^ k) - 1‖) Filter.atTop
          (nhds (|t| * ‖w‖)) := by
      intro f w hf0 hfd
      have hmul := Filter.Tendsto.const_mul |t| ((hfd.tendsto_slope_zero.comp hseq).norm)
      refine hmul.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, hf0, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_div]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      rw [abs_of_pos h2k]
      have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
      field_simp
    have hd_lim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖d (t / (2 : ℝ) ^ k)‖)
        Filter.atTop (nhds 0) := by
      have hmul := Filter.Tendsto.const_mul |t| ((hd_deriv.tendsto_slope_zero.comp hseq).norm)
      simp only [norm_zero, mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, hd0, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_div]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      rw [abs_of_pos h2k]
      have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
      field_simp
    let C : ℝ := |t| * ‖V‖ + 1
    have hC_pos : 0 < C := by positivity
    have hsum_lim : Filter.Tendsto
        (fun k : ℕ ↦ (2 : ℝ) ^ k *
          ((‖a (t / (2 : ℝ) ^ k) - 1‖ + ‖b (t / (2 : ℝ) ^ k) - 1‖) / 2))
        Filter.atTop (nhds (|t| * ‖V‖)) := by
      have h := ((hscale_lim ha0 hderiv).add (hscale_lim hb0 hb_deriv)).div_const 2
      have hlim_eq : (|t| * ‖V‖ + |t| * ‖V‖) / 2 = |t| * ‖V‖ := by ring
      rw [hlim_eq] at h
      refine h.congr fun k ↦ by ring
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        (2 : ℝ) ^ k * ((‖a (t / (2 : ℝ) ^ k) - 1‖ + ‖b (t / (2 : ℝ) ^ k) - 1‖) / 2) < C :=
      hsum_lim.eventually (gt_mem_nhds (by dsimp [C]; linarith))
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
    have hstep_k₀ : ∀ m : ℕ,
        ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ ≤
          2 * Real.exp (C * (2 : ℝ)⁻¹ ^ (m + 1)) * ‖d (t / (2 : ℝ) ^ (k₀ + m + 1))‖ := by
      intro m
      have hrew : t / (2 : ℝ) ^ (k₀ + m) = 2 * (t / (2 : ℝ) ^ (k₀ + m + 1)) := by
        rw [pow_succ]
        field_simp
      rw [hrew]
      have hk := hk₀ (k₀ + m + 1) (by omega)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k₀ + m + 1) := pow_pos zero_lt_two _
      have hdiv_le :
          (‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖ + ‖b (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖) / 2 ≤
          C * (2 : ℝ)⁻¹ ^ (m + 1) := by
        have h1 :
            (‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖ +
              ‖b (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖) / 2 ≤
            C / (2 : ℝ) ^ (k₀ + m + 1) := (le_div_iff₀' h2pos).mpr hk.le
        have h2 : C / (2 : ℝ) ^ (k₀ + m + 1) ≤ C / (2 : ℝ) ^ (m + 1) := by
          refine div_le_div_of_nonneg_left hC_pos.le (pow_pos zero_lt_two _) ?_
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc (‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖ +
                ‖b (t / (2 : ℝ) ^ (k₀ + m + 1)) - 1‖) / 2
            ≤ C / (2 : ℝ) ^ (m + 1) := h1.trans h2
          _ = C * (2 : ℝ)⁻¹ ^ (m + 1) := by rw [div_eq_mul_inv, inv_pow]
      exact (hd_step _).trans (by gcongr)
    have hiter : ∀ m : ℕ,
        ‖d (t / (2 : ℝ) ^ k₀)‖ ≤
          (2 : ℝ) ^ m *
            Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) *
            ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hst := hstep_k₀ m
        calc ‖d (t / (2 : ℝ) ^ k₀)‖
            ≤ (2 : ℝ) ^ m *
                Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) *
                (2 * Real.exp (C * (2 : ℝ)⁻¹ ^ (m + 1)) *
                  ‖d (t / (2 : ℝ) ^ (k₀ + (m + 1)))‖) := by
              exact ih.trans (mul_le_mul_of_nonneg_left hst (by positivity))
          _ = (2 : ℝ) ^ (m + 1) *
                Real.exp (∑ j ∈ Finset.range (m + 1), C * (2 : ℝ)⁻¹ ^ (j + 1)) *
                ‖d (t / (2 : ℝ) ^ (k₀ + (m + 1)))‖ := by
              rw [Finset.sum_range_succ, Real.exp_add, pow_succ]
              ring
    have hgeom_le : ∀ m : ℕ, (∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1)) ≤ 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hsum_eq : ∀ r : ℕ, (∑ j ∈ Finset.range r, (2 : ℝ)⁻¹ ^ (j + 1)) =
            1 - (2 : ℝ)⁻¹ ^ r := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr => rw [Finset.sum_range_succ, ihr, pow_succ]; ring
        rw [hsum_eq]
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
        linarith
    have hbound : ∀ m : ℕ,
        ‖d (t / (2 : ℝ) ^ k₀)‖ ≤
          (Real.exp C / (2 : ℝ) ^ k₀) *
            ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖) := by
      intro m
      have hexp_bound :
          Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) ≤ Real.exp C := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (by nlinarith [hgeom_le m])
      calc ‖d (t / (2 : ℝ) ^ k₀)‖
          ≤ (2 : ℝ) ^ m * Real.exp C * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ :=
            (hiter m).trans (by gcongr)
        _ = (Real.exp C / (2 : ℝ) ^ k₀) *
              ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖) := by
            have h2k₀ : (2 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero k₀ two_ne_zero
            rw [pow_add]
            field_simp
    have htail_lim : Filter.Tendsto
        (fun m : ℕ ↦ (Real.exp C / (2 : ℝ) ^ k₀) *
          ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun m : ℕ ↦ (2 : ℝ) ^ (m + k₀) * ‖d (t / (2 : ℝ) ^ (m + k₀))‖)
          Filter.atTop (nhds 0) :=
        (Filter.tendsto_add_atTop_iff_nat k₀).mpr hd_lim
      have h2 : Filter.Tendsto
          (fun m : ℕ ↦ (2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖)
          Filter.atTop (nhds 0) :=
        h1.congr fun m ↦ by rw [add_comm]
      simpa using h2.const_mul (Real.exp C / (2 : ℝ) ^ k₀)
    have hd_k₀_le : ‖d (t / (2 : ℝ) ^ k₀)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htail_lim
        (Filter.Eventually.of_forall hbound)
    have hd_k₀_zero : d (t / (2 : ℝ) ^ k₀) = 0 :=
      norm_le_zero_iff.mp hd_k₀_le
    have hab_k₀ : a (t / (2 : ℝ) ^ k₀) = b (t / (2 : ℝ) ^ k₀) :=
      sub_eq_zero.mp hd_k₀_zero
    have hrew_t : t = (2 : ℝ) ^ k₀ * (t / (2 : ℝ) ^ k₀) := by
      have h2k₀ : (2 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero k₀ two_ne_zero
      field_simp
    change a t = b t
    rw [hrew_t, hpow_dbl a ha_dbl k₀, hpow_dbl b hb_dbl k₀, hab_k₀]

/-- At $g = 1$, the geodesic curve is $y(t) = \exp(t V)$, so $\mathrm{Exp}(V) = \exp(V)$
(Section 3.1). -/
theorem groupGeodesic_at_one_eq_exp (V : R) (t : ℝ) :
    groupGeodesic V 1 t = NormedSpace.exp (t • V) := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  simp only [groupGeodesic, mul_one]
  have hcomm : Commute (((2 : ℝ)⁻¹ * t) • V) (((2 : ℝ)⁻¹ * t) • V) := Commute.refl _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul,
    show (2 : ℝ)⁻¹ * t + (2 : ℝ)⁻¹ * t = t by ring]

/-- Right-invariant vector field $V^r(g) = V g$ on `R` (Section 3.1). -/
noncomputable def rightInvVF (V : R) : R →L[ℝ] R :=
  ContinuousLinearMap.mul ℝ R V

/-- Left-invariant vector field $V^\ell(g) = g V$ on `R` (Section 3.1). -/
noncomputable def leftInvVF (V : R) : R →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R).flip V

omit [CompleteSpace R] in
@[simp] theorem rightInvVF_apply (V g : R) : rightInvVF V g = V * g := rfl

omit [CompleteSpace R] in
@[simp] theorem leftInvVF_apply (V g : R) : leftInvVF V g = g * V := rfl

/-- Jacobi bracket $[X, Y]_J(g) = DY(g)(X(g)) - DX(g)(Y(g))$ of smooth vector fields on `R`. -/
noncomputable def jacobiBracket (X Y : R → R) (g : R) : R :=
  fderiv ℝ Y g (X g) - fderiv ℝ X g (Y g)

omit [CompleteSpace R] in
/-- Right- and left-invariant vector fields commute under the Jacobi bracket:
$[V^r, W^\ell]_J = 0$ (Section 3.1). -/
theorem jacobiBracket_rightInv_leftInv (V W g : R) :
    jacobiBracket (rightInvVF V) (leftInvVF W) g = 0 := by
  simp only [jacobiBracket, ContinuousLinearMap.fderiv, rightInvVF_apply, leftInvVF_apply,
    mul_assoc, sub_self]

omit [CompleteSpace R] in
/-- Jacobi bracket of right-invariant vector fields:
$[V^r, W^r]_J = -[V, W]^r$ (Section 3.1). -/
theorem jacobiBracket_rightInv_rightInv (V W g : R) :
    jacobiBracket (rightInvVF V) (rightInvVF W) g = -((V * W - W * V) * g) := by
  simp only [jacobiBracket, ContinuousLinearMap.fderiv, rightInvVF_apply]
  noncomm_ring

omit [CompleteSpace R] in
/-- Jacobi bracket of left-invariant vector fields:
$[V^\ell, W^\ell]_J = [V, W]^\ell$ (Section 3.1). -/
theorem jacobiBracket_leftInv_leftInv (V W g : R) :
    jacobiBracket (leftInvVF V) (leftInvVF W) g = g * (V * W - W * V) := by
  simp only [jacobiBracket, ContinuousLinearMap.fderiv, leftInvVF_apply]
  noncomm_ring

omit [CompleteSpace R] in
/-- Triple bracket on $L^+$ at $o = e$:
$[V, W, Z] = [[\xi_V, \xi_W]_J, \xi_Z]_J(e) = \frac{1}{4}[[V, W], Z]$ (Section 3.1). -/
theorem groupTripleBracket_eq (V W Z : R) :
    jacobiBracket (jacobiBracket (groupInfinitesimalGen V) (groupInfinitesimalGen W))
      (groupInfinitesimalGen Z) 1 =
      (4 : ℝ)⁻¹ • ((V * W - W * V) * Z - Z * (V * W - W * V)) := by
  let B : R →L[ℝ] R :=
    ((4 : ℝ)⁻¹ • rightInvVF (W * V - V * W)) + ((4 : ℝ)⁻¹ • leftInvVF (V * W - W * V))
  have hVW : jacobiBracket (groupInfinitesimalGen V) (groupInfinitesimalGen W) = B := by
    ext g
    simp only [jacobiBracket, groupInfinitesimalGen_def, B, add_apply,
      smul_apply, rightInvVF_apply, leftInvVF_apply]
    have hf : ∀ U : R, (groupInfinitesimalGen U : R → R) =
        ((2 : ℝ)⁻¹ • (rightInvVF U + leftInvVF U) : R →L[ℝ] R) := fun U ↦ by
      ext x; simp [groupInfinitesimalGen_def]
    rw [hf V, hf W, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp only [smul_apply, add_apply, rightInvVF_apply, leftInvVF_apply,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, ← smul_sub, smul_smul]
    norm_num
    rw [← smul_add]
    refine congrArg (fun x : R ↦ (1 / 4 : ℝ) • x) ?_
    noncomm_ring
  rw [hVW]
  simp only [jacobiBracket]
  have hfZ : (groupInfinitesimalGen Z : R → R) =
      ((2 : ℝ)⁻¹ • (rightInvVF Z + leftInvVF Z) : R →L[ℝ] R) := by
    ext x; simp [groupInfinitesimalGen_def]
  rw [hfZ, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp only [B, add_apply, smul_apply, rightInvVF_apply, leftInvVF_apply, mul_one, one_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, smul_smul]
  norm_num
  rw [← smul_neg, ← smul_neg, ← smul_add,
    show (1 / 8 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_smul]
  refine congrArg (fun x : R ↦ (1 / 4 : ℝ) • x) ?_
  rw [← two_smul ℝ Z, smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_neg, ← smul_add,
    smul_smul]
  norm_num
  noncomm_ring

/-! ### 3. Parallel Transport $\Gamma_V$ and Proof of Proposition 2.1 via $\mathrm{dexp}_V$ -/

/-- Parallel transport $\Gamma_V W = \exp(\frac{1}{2} V) W \exp(\frac{1}{2} V)$ along the
geodesic of $V$ on $L^+$ (Section 3.1). -/
noncomputable def groupParallelTransport (V W : R) : R :=
  NormedSpace.exp ((2 : ℝ)⁻¹ • V) * W * NormedSpace.exp ((2 : ℝ)⁻¹ • V)

/-- Inverse parallel transport $\Gamma_V^{-1} W = \exp(-\frac{1}{2} V) W \exp(-\frac{1}{2} V)$
on $L^+$ (Section 3.1). -/
noncomputable def groupParallelTransportInv (V W : R) : R :=
  NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * W * NormedSpace.exp (-(2 : ℝ)⁻¹ • V)

@[simp] theorem groupParallelTransportInv_apply_groupParallelTransport (V W : R) :
    groupParallelTransportInv V (groupParallelTransport V W) = W := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  simp only [groupParallelTransportInv, groupParallelTransport]
  have h1 : NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp ((2 : ℝ)⁻¹ • V) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl V).smul_left _ |>.smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp ((2 : ℝ)⁻¹ • V) * NormedSpace.exp (-(2 : ℝ)⁻¹ • V) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl V).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp (-(2 : ℝ)⁻¹ • V) *
        (NormedSpace.exp ((2 : ℝ)⁻¹ • V) * W * NormedSpace.exp ((2 : ℝ)⁻¹ • V)) *
        NormedSpace.exp (-(2 : ℝ)⁻¹ • V)
      = (NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp ((2 : ℝ)⁻¹ • V)) * W *
          (NormedSpace.exp ((2 : ℝ)⁻¹ • V) * NormedSpace.exp (-(2 : ℝ)⁻¹ • V)) := by
        simp only [mul_assoc]
    _ = W := by rw [h1, h2, one_mul, mul_one]

/-- Section 3.1 conjugacy identity: applying $\Gamma_V^{-1}$ to the right-trivialized tangent
$\exp(V) \cdot \mathrm{banachDexpFactor}(V)(W)$ produces
$\exp(\frac{1}{2}\mathrm{ad}_V)(\mathrm{banachDexpFactor}(V)(W))$. -/
theorem exp_neg_half_mul_exp_banachDexpFactor_mul_exp_neg_half (V W : R) :
    groupParallelTransportInv V (NormedSpace.exp V * TauCeti.Lie.banachDexpFactor V W) =
      NormedSpace.exp ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V)
        (TauCeti.Lie.banachDexpFactor V W) := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  simp only [groupParallelTransportInv]
  have hsplit : NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp V =
      NormedSpace.exp ((2 : ℝ)⁻¹ • V) := by
    nth_rw 2 [← one_smul ℝ V]
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl V).smul_left _ |>.smul_right _), ← add_smul,
      show -(2 : ℝ)⁻¹ + 1 = (2 : ℝ)⁻¹ by norm_num]
  calc NormedSpace.exp (-(2 : ℝ)⁻¹ • V) *
        (NormedSpace.exp V * TauCeti.Lie.banachDexpFactor V W) *
        NormedSpace.exp (-(2 : ℝ)⁻¹ • V)
      = (NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp V) *
          TauCeti.Lie.banachDexpFactor V W * NormedSpace.exp (-(2 : ℝ)⁻¹ • V) := by
        simp only [mul_assoc]
    _ = NormedSpace.exp ((2 : ℝ)⁻¹ • V) * TauCeti.Lie.banachDexpFactor V W *
          NormedSpace.exp (-((2 : ℝ)⁻¹ • V)) := by rw [hsplit, neg_smul]
    _ = NormedSpace.exp (TauCeti.Lie.continuousCommutator ℝ ((2 : ℝ)⁻¹ • V))
          (TauCeti.Lie.banachDexpFactor V W) :=
        (TauCeti.Lie.exp_continuousCommutator_apply ((2 : ℝ)⁻¹ • V) _).symm
    _ = NormedSpace.exp ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V)
          (TauCeti.Lie.banachDexpFactor V W) := by
        rw [map_smul]

/-- Operator identity in the Section 3.1 proof of Proposition 2.1: multiplying both
$\exp(\frac{1}{2} x) \frac{1 - e^{-x}}{x}$ and $\mathrm{dExpOp}((\frac{1}{2} x)^2)$ by
$x = \mathrm{ad}_V$ yields $\exp(\frac{1}{2} x) - \exp(-\frac{1}{2} x)$. -/
theorem continuousCommutator_mul_exp_half_banachDexpFactor (V : R) :
    TauCeti.Lie.continuousCommutator ℝ V *
      (NormedSpace.exp ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V) *
        TauCeti.Lie.banachDexpFactor V) =
    TauCeti.Lie.continuousCommutator ℝ V *
      dExpOp (((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V) ^ 2) := by
  let _instQ : NormedAlgebra ℚ (R →L[ℝ] R) := NormedAlgebra.restrictScalars ℚ ℝ (R →L[ℝ] R)
  let x : R →L[ℝ] R := TauCeti.Lie.continuousCommutator ℝ V
  let y : R →L[ℝ] R := (2 : ℝ)⁻¹ • x
  have hx2 : x = (2 : ℝ) • y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hcomm : Commute x (NormedSpace.exp y) :=
    ((Commute.refl x).smul_right _).exp_right
  have hlhs : x * (NormedSpace.exp y * TauCeti.Lie.banachDexpFactor V) =
      NormedSpace.exp y - NormedSpace.exp (-y) := by
    calc x * (NormedSpace.exp y * TauCeti.Lie.banachDexpFactor V)
        = (x * NormedSpace.exp y) * TauCeti.Lie.banachDexpFactor V := by rw [mul_assoc]
      _ = (NormedSpace.exp y * x) * TauCeti.Lie.banachDexpFactor V := by rw [hcomm.eq]
      _ = NormedSpace.exp y * (x * TauCeti.Lie.banachDexpFactor V) := by rw [mul_assoc]
      _ = NormedSpace.exp y * (1 - NormedSpace.exp (-x)) := by
        rw [TauCeti.Lie.continuousCommutator_mul_banachDexpFactor V]
      _ = NormedSpace.exp y - NormedSpace.exp y * NormedSpace.exp (-x) := mul_sub _ _ _
      _ = NormedSpace.exp y - NormedSpace.exp (-y) := by
        congr 1
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl x).smul_left _ |>.neg_right)]
        congr 1
        dsimp only [y]
        module
  have hrhs : x * dExpOp (y ^ 2) = NormedSpace.exp y - NormedSpace.exp (-y) := by
    calc x * dExpOp (y ^ 2)
        = ((2 : ℝ) • y) * dExpOp (y ^ 2) := by rw [← hx2]
      _ = (2 : ℝ) • (y * dExpOp (y ^ 2)) := smul_mul_assoc _ _ _
      _ = (2 : ℝ) • ((2 : ℝ)⁻¹ • (NormedSpace.exp y - NormedSpace.exp (-y))) := by
        rw [mul_dExpOp_sq y]
      _ = NormedSpace.exp y - NormedSpace.exp (-y) := by
        rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  exact hlhs.trans hrhs.symm

@[simp] theorem groupParallelTransport_apply_groupParallelTransportInv (V W : R) :
    groupParallelTransport V (groupParallelTransportInv V W) = W := by
  let _instQ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  simp only [groupParallelTransportInv, groupParallelTransport]
  have h1 : NormedSpace.exp ((2 : ℝ)⁻¹ • V) * NormedSpace.exp (-(2 : ℝ)⁻¹ • V) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl V).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp ((2 : ℝ)⁻¹ • V) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl V).smul_left _ |>.smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp ((2 : ℝ)⁻¹ • V) *
        (NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * W * NormedSpace.exp (-(2 : ℝ)⁻¹ • V)) *
        NormedSpace.exp ((2 : ℝ)⁻¹ • V)
      = (NormedSpace.exp ((2 : ℝ)⁻¹ • V) * NormedSpace.exp (-(2 : ℝ)⁻¹ • V)) * W *
          (NormedSpace.exp (-(2 : ℝ)⁻¹ • V) * NormedSpace.exp ((2 : ℝ)⁻¹ • V)) := by
        simp only [mul_assoc]
    _ = W := by rw [h1, h2, one_mul, mul_one]

/-- Continuous linear equivalence $\Gamma_V : R \simeq_L R$ for parallel transport
$\Gamma_V W = \exp(\frac{1}{2} V) W \exp(\frac{1}{2} V)$ along the geodesic of $V$ on $L^+$
(Section 3.1). -/
noncomputable def groupParallelTransportEquiv (V : R) : R ≃L[ℝ] R where
  toLinearEquiv :=
    { toFun := groupParallelTransport V
      invFun := groupParallelTransportInv V
      map_add' W₁ W₂ := by
        simp only [groupParallelTransport]
        noncomm_ring
      map_smul' c W := by
        simp [groupParallelTransport, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      left_inv := groupParallelTransportInv_apply_groupParallelTransport V
      right_inv := groupParallelTransport_apply_groupParallelTransportInv V }
  continuous_toFun := by
    unfold groupParallelTransport
    fun_prop
  continuous_invFun := by
    unfold groupParallelTransportInv
    fun_prop

@[simp] theorem groupParallelTransportEquiv_apply (V W : R) :
    groupParallelTransportEquiv V W = groupParallelTransport V W := rfl

@[simp] theorem groupParallelTransportEquiv_symm_apply (V W : R) :
    (groupParallelTransportEquiv V).symm W = groupParallelTransportInv V W := rfl

/-- Bounded linear operator $\mathrm{ad}^2_V = (\frac{1}{2} \mathrm{ad}_V)^2$ on a Banach
algebra $R$, satisfying $\mathrm{ad}^2_V W = [W, V, V] = \frac{1}{4}[V, [V, W]]$
(`CSI.tex` line 415). -/
noncomputable def groupAdSqCLM (V : R) : R →L[ℝ] R :=
  ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V) ^ 2

omit [CompleteSpace R] in
theorem groupAdSqCLM_apply_eq_tripleBracket (V W : R) :
    groupAdSqCLM V W =
      jacobiBracket (jacobiBracket (groupInfinitesimalGen W) (groupInfinitesimalGen V))
        (groupInfinitesimalGen V) 1 := by
  rw [groupTripleBracket_eq]
  have hlhs : groupAdSqCLM V W =
      (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (V * (V * W - W * V) - (V * W - W * V) * V)) := by
    have hsq : groupAdSqCLM V W =
        ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V)
          (((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V) W) := rfl
    rw [hsq]
    simp only [smul_apply, map_smul, TauCeti.Lie.continuousCommutator_apply]
  rw [hlhs, smul_smul, show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num]
  congr 1
  noncomm_ring

/-- Exact unconditional Section 3.1 operator identity (`CSI.tex` lines 417–420):
$\exp(\frac{1}{2} \mathrm{ad}_V) \cdot \mathrm{banachDexpFactor}(V) =
\mathrm{dExpOp}(\mathrm{ad}^2_V)$ on all of $R$. -/
theorem exp_half_mul_banachDexpFactor_eq_dExpOp (V : R) :
    NormedSpace.exp ((2 : ℝ)⁻¹ • TauCeti.Lie.continuousCommutator ℝ V) *
      TauCeti.Lie.banachDexpFactor V =
    dExpOp (groupAdSqCLM V) := by
  rw [TauCeti.Lie.banachDexpFactor_eq_oneSubExpNegDivSelf, groupAdSqCLM]
  exact exp_half_mul_oneSubExpNegDivSelf_eq_dExpOp (TauCeti.Lie.continuousCommutator ℝ V)

/-- Proposition 2.1 (`prop:dExp`, proved in Section 3.1, `CSI.tex` lines 413–421) in Fréchet
derivative form: $D\exp(V) = \Gamma_V \circ \mathrm{dExpOp}(\mathrm{ad}^2_V)$. -/
theorem hasFDerivAt_exp_eq_groupParallelTransport_dExpOp (V : R) :
    HasFDerivAt (NormedSpace.exp : R → R)
      ((groupParallelTransportEquiv V).toContinuousLinearMap.comp
        (dExpOp (groupAdSqCLM V))) V := by
  have hfd := TauCeti.hasFDerivAt_exp (𝕂 := ℝ) V
  convert hfd using 1
  ext W
  rw [ContinuousLinearMap.comp_apply, TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor]
  apply (groupParallelTransportEquiv V).symm.injective
  change (groupParallelTransportEquiv V).symm
      (groupParallelTransportEquiv V ((dExpOp (groupAdSqCLM V)) W)) =
    (groupParallelTransportEquiv V).symm (NormedSpace.exp V * TauCeti.Lie.banachDexpFactor V W)
  rw [ContinuousLinearEquiv.symm_apply_apply, groupParallelTransportEquiv_symm_apply,
    exp_neg_half_mul_exp_banachDexpFactor_mul_exp_neg_half]
  exact congrArg (fun L : R →L[ℝ] R ↦ L W) (exp_half_mul_banachDexpFactor_eq_dExpOp V).symm

/-- Proposition 2.1 (`prop:dExp`, `CSI.tex` lines 203–212 & 413–421): For all $V, W \in R$,
$\left.\frac{d}{dt}\right|_{t=0} \exp(V + t W) = \Gamma_V(\mathrm{dExp}_V W)$, instantiating
`IsDExpFormula` on every Banach `ℝ`-algebra. -/
theorem isDExpFormula_groupExp :
    IsDExpFormula (NormedSpace.exp : R → R) groupParallelTransportEquiv
      (fun V ↦ dExpOp (groupAdSqCLM V)) := by
  intro V W
  have hlin : HasDerivAt (fun t : ℝ ↦ V + t • W) W (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • W) ((1 : ℝ) • W) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).smul_const W
    simpa using h1.const_add V
  have hfd : HasFDerivAt (NormedSpace.exp : R → R)
      ((groupParallelTransportEquiv V).toContinuousLinearMap.comp
        (dExpOp (groupAdSqCLM V))) (V + (0 : ℝ) • W) := by
    simpa using hasFDerivAt_exp_eq_groupParallelTransport_dExpOp V
  simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) hlin

/-- Proposition 2.2 (`CSI.tex` lines 228–237) specialized to a Banach Lie group $L^+$ with the
convergent Bernoulli inverse operator `dExpInvOp`: whenever $\|\mathrm{ad}^2_{\theta(t)}\| < 3$
and $y(s) = \exp(\theta(s))$ solves $y'(s) = F(y(s))$ with $F(\exp(\theta)) = \Gamma_\theta
f(\exp(\theta))$, we have $\theta'(t) = \mathrm{dExp}_{\theta(t)}^{-1} f(\exp(\theta(t)))$. -/
theorem group_dexpinv_ode {F f : R → R}
    (hF : ∀ V : R, F (NormedSpace.exp V) = groupParallelTransport V (f (NormedSpace.exp V)))
    {θ : ℝ → R} {θ' : R} {t : ℝ}
    (hnorm : ‖groupAdSqCLM (θ t)‖ < 3)
    (hθ : HasDerivAt θ θ' t)
    (hy : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (θ s)) (F (NormedSpace.exp (θ t))) t) :
    θ' = dExpInvOp (groupAdSqCLM (θ t)) (f (NormedSpace.exp (θ t))) := by
  have hy1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (θ s))
      (groupParallelTransportEquiv (θ t) (dExpOp (groupAdSqCLM (θ t)) θ')) t := by
    simpa [Function.comp_def] using
      (hasFDerivAt_exp_eq_groupParallelTransport_dExpOp (θ t)).comp_hasDerivAt t hθ
  have heq : groupParallelTransport (θ t) (dExpOp (groupAdSqCLM (θ t)) θ') =
      groupParallelTransport (θ t) (f (NormedSpace.exp (θ t))) := by
    rw [← hF (θ t)]
    exact hy1.unique hy
  have hd : dExpOp (groupAdSqCLM (θ t)) θ' = f (NormedSpace.exp (θ t)) :=
    (groupParallelTransportEquiv (θ t)).injective heq
  have hinv := congrArg (fun L : R →L[ℝ] R ↦ L θ') (dExpInvOp_mul_dExpOp hnorm)
  change dExpInvOp (groupAdSqCLM (θ t)) (dExpOp (groupAdSqCLM (θ t)) θ') = θ' at hinv
  rw [← hinv, hd]

/-- Canonical connection at the identity $e = 1$ on $L^+$ (`CSI.tex` line 351):
$\nabla_F G(1) = \left.\frac{d}{dt}\right|_{t=0} \Gamma_{t F(1)}^{-1} G(\exp(t F(1))) =
DG(1)(F(1)) - \frac{1}{2}(F(1) G(1) + G(1) F(1))$. -/
theorem isCanonicalConnectionAtBase_group {F G : R → R} {DG : R →L[ℝ] R}
    (hG : HasFDerivAt G DG 1) :
    IsCanonicalConnectionAtBase (1 : R) (NormedSpace.exp : R → R)
      (fun V ↦ (groupParallelTransportEquiv V).toLinearEquiv) F G
      (DG (F 1) - (2 : ℝ)⁻¹ • (F 1 * G 1 + G 1 * F 1)) := by
  have hexp_F : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • F 1)) (F 1) 0 := by
    simpa using _root_.hasDerivAt_exp_smul_const (F 1) (0 : ℝ)
  have hG_comp : HasDerivAt (fun t : ℝ ↦ G (NormedSpace.exp (t • F 1))) (DG (F 1)) 0 := by
    have hG0 : HasFDerivAt G DG (NormedSpace.exp ((0 : ℝ) • F 1)) := by simpa using hG
    simpa [Function.comp_def] using hG0.comp_hasDerivAt 0 hexp_F
  have hexp_neg : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-(2 : ℝ)⁻¹ • (t • F 1)))
      (-(2 : ℝ)⁻¹ • F 1) 0 := by
    have hfn : (fun t : ℝ ↦ NormedSpace.exp (-(2 : ℝ)⁻¹ • (t • F 1))) =
        fun t : ℝ ↦ NormedSpace.exp (t • (-(2 : ℝ)⁻¹ • F 1)) := by
      ext t; congr 1; module
    rw [hfn]
    simpa using _root_.hasDerivAt_exp_smul_const (-(2 : ℝ)⁻¹ • F 1) (0 : ℝ)
  have hleft : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp (-(2 : ℝ)⁻¹ • (t • F 1)) * G (NormedSpace.exp (t • F 1)))
      ((-(2 : ℝ)⁻¹ • F 1) * G 1 + DG (F 1)) 0 := by
    convert hexp_neg.mul hG_comp using 1
    simp
  have htot := hleft.mul hexp_neg
  rw [isCanonicalConnectionAtBase_iff]
  convert htot using 1
  · ext t; rfl
  · simp only [zero_smul, smul_zero, NormedSpace.exp_zero, one_mul, mul_one, neg_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_mul, mul_neg]
    module

/-- Torsion-freeness of the canonical symmetric-space connection at the basepoint $e = 1$ on $L^+$
(`CSI.tex` lines 196 & 350): $\nabla_F G(1) - \nabla_G F(1) = [F, G]_J(1)$. -/
theorem group_canonicalConnection_torsion_free {F G : R → R}
    (hF : DifferentiableAt ℝ F 1) (hG : DifferentiableAt ℝ G 1)
    {gradFG gradGF : R}
    (hFG : IsCanonicalConnectionAtBase (1 : R) (NormedSpace.exp : R → R)
      (fun V ↦ (groupParallelTransportEquiv V).toLinearEquiv) F G gradFG)
    (hGF : IsCanonicalConnectionAtBase (1 : R) (NormedSpace.exp : R → R)
      (fun V ↦ (groupParallelTransportEquiv V).toLinearEquiv) G F gradGF) :
    gradFG - gradGF = jacobiBracket F G 1 := by
  have heqFG := hFG.unique (isCanonicalConnectionAtBase_group hG.hasFDerivAt)
  have heqGF := hGF.unique (isCanonicalConnectionAtBase_group hF.hasFDerivAt)
  rw [heqFG, heqGF, jacobiBracket]
  have hcomm_add : F 1 * G 1 + G 1 * F 1 = G 1 * F 1 + F 1 * G 1 := add_comm _ _
  rw [hcomm_add]
  module

end BanachLieGroupOperations

/-! ### 4. Algorithm 4 (CSGI) and SPD Preservation on Matrices -/

section MatrixCSGI

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Algorithm 4 (`alg:matrix_case` — CSGI): Stage relations on invertible symmetric matrices
with $o = I$: $\theta_i = \sum_j a_{ij} \tilde{K}_j$,
$K_i = h \exp(-\theta_i / 2) s_\ell^{-1} F(s_\ell \exp(\theta_i) s_\ell) s_\ell^{-1}
\exp(-\theta_i / 2)$, and $\tilde{K}_i = \mathrm{dExp}_{\theta_i}^{-1}(K_i)$. -/
def IsCSGIStageSolution {s : ℕ} (T : ButcherTableau s)
    (dExpInv : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (F : Matrix n n ℝ → Matrix n n ℝ) (h : ℝ) (s_l : Matrix n n ℝ)
    (K K_tilde : Fin s → Matrix n n ℝ) : Prop :=
  ∀ i : Fin s,
    let θ_i := ∑ j : Fin s, T.matrix i j • K_tilde j
    K i = h • (NormedSpace.exp (-(2 : ℝ)⁻¹ • θ_i) * s_l⁻¹ *
      F (s_l * NormedSpace.exp θ_i * s_l) * s_l⁻¹ * NormedSpace.exp (-(2 : ℝ)⁻¹ • θ_i)) ∧
    K_tilde i = dExpInv θ_i (K i)

/-- Algorithm 4 (`alg:matrix_case` — CSGI) output update:
$y_{\ell+1} = s_\ell \exp\!\left(\sum_{j=1}^r b_j \tilde{K}_j\right) s_\ell$. -/
noncomputable def csgiStep {s : ℕ} (T : ButcherTableau s)
    (s_l : Matrix n n ℝ) (K_tilde : Fin s → Matrix n n ℝ) : Matrix n n ℝ :=
  let θ_l := ∑ j : Fin s, T.weights j • K_tilde j
  s_l * NormedSpace.exp θ_l * s_l

/-- Real matrix exponential preserves Hermitian symmetry (`IsHermitian`, i.e., $A^T = A$). -/
private lemma isHermitian_normedSpace_exp {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).IsHermitian :=
  Matrix.IsHermitian.exp hA

/-- Algorithm 4 (`alg:matrix_case`) symmetry preservation: if $s_\ell$ is symmetric
(`s_l.IsHermitian`) and the stage direction $\theta_\ell = \sum_j b_j \tilde{K}_j$ is symmetric
(`θ_l.IsHermitian`), then $y_{\ell+1} = s_\ell \exp(\theta_\ell) s_\ell$ is symmetric
(`IsHermitian`). -/
theorem csgiStep_isHermitian {s : ℕ} (T : ButcherTableau s)
    {s_l : Matrix n n ℝ} (hs : s_l.IsHermitian)
    {K_tilde : Fin s → Matrix n n ℝ}
    (hθ : (∑ j : Fin s, T.weights j • K_tilde j).IsHermitian) :
    (csgiStep T s_l K_tilde).IsHermitian := by
  let θ_l := ∑ j : Fin s, T.weights j • K_tilde j
  have hE : (NormedSpace.exp θ_l).IsHermitian := isHermitian_normedSpace_exp hθ
  rw [csgiStep, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hs, hE, Matrix.mul_assoc]

/-- Algorithm 4 (`alg:matrix_case`) manifold preservation: if $s_\ell$ is symmetric positive
definite (`s_l.PosDef`) and the stage direction $\theta_\ell = \sum_j b_j \tilde{K}_j$ is
symmetric (`θ_l.IsHermitian`), then $y_{\ell+1} = s_\ell \exp(\theta_\ell) s_\ell$ is symmetric
positive definite (`PosDef`). -/
theorem csgiStep_posDef {s : ℕ} (T : ButcherTableau s)
    {s_l : Matrix n n ℝ} (hs : s_l.PosDef)
    {K_tilde : Fin s → Matrix n n ℝ}
    (hθ : (∑ j : Fin s, T.weights j • K_tilde j).IsHermitian) :
    (csgiStep T s_l K_tilde).PosDef := by
  let θ_l := ∑ j : Fin s, T.weights j • K_tilde j
  let E_half := NormedSpace.exp ((1 / 2 : ℝ) • θ_l)
  have hθ_half : ((1 / 2 : ℝ) • θ_l).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hθ]
  have hE_herm : E_half.IsHermitian := isHermitian_normedSpace_exp hθ_half
  have hE_star : star E_half = E_half := hE_herm
  have hs_star : star s_l = s_l := hs.isHermitian
  have hE_unit : IsUnit E_half :=
    ⟨⟨E_half, NormedSpace.exp (-((1 / 2 : ℝ) • θ_l)),
      Matrix.exp_mul_exp_neg _, Matrix.exp_neg_mul_exp _⟩, rfl⟩
  have hB_unit : IsUnit (E_half * s_l) := hE_unit.mul hs.isUnit
  have hexp_split : NormedSpace.exp θ_l = E_half * E_half :=
    Matrix.exp_eq_mul_exp_half θ_l
  have hfac : csgiStep T s_l K_tilde =
      star (E_half * s_l) * (1 : Matrix n n ℝ) * (E_half * s_l) := by
    dsimp only [csgiStep]
    rw [star_mul, hE_star, hs_star, hexp_split, mul_one]
    simp only [mul_assoc]
  rw [hfac]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hB_unit).mpr Matrix.PosDef.one

end MatrixCSGI

/-! ### 5. Involutive Automorphisms $S$, $\mathbb{Z}_2$-Grading, and Generalized Polar
Decomposition -/

section InvolutiveGroupAutomorphisms

open scoped Matrix

/-- Fixed subgroup $L^S = \{x \in L \mid S(x) = x\}$ of a group automorphism $S : L \simeq* L$
(Section 3.1.1). -/
def fixedSubgroup {L : Type*} [Group L] (S : L ≃* L) : Subgroup L where
  carrier := {x : L | S x = x}
  one_mem' := map_one S
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
  inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢; rw [ha]

@[simp] theorem mem_fixedSubgroup_iff {L : Type*} [Group L] (S : L ≃* L) (x : L) :
    x ∈ fixedSubgroup S ↔ S x = x := Iff.rfl

/-- Symmetric subspace $L_S = \{x \in L \mid S(x) = x^{-1}\}$ of alternating elements of a
group automorphism $S : L \simeq* L$ (Section 3.1.1). -/
def antiFixedSubspace {L : Type*} [Group L] (S : L ≃* L) : Set L :=
  {x : L | S x = x⁻¹}

@[simp] theorem mem_antiFixedSubspace_iff {L : Type*} [Group L] (S : L ≃* L) (x : L) :
    x ∈ antiFixedSubspace S ↔ S x = x⁻¹ := Iff.rfl

theorem one_mem_antiFixedSubspace {L : Type*} [Group L] (S : L ≃* L) :
    (1 : L) ∈ antiFixedSubspace S := by
  simp [antiFixedSubspace]

/-- $L_S$ is closed under the symmetric product $x \cdot y = x y^{-1} x$, forming a symmetric
subspace of $L^+$ (Section 3.1.1). -/
theorem antiFixedSubspace_symMul_mem {L : Type*} [Group L] (S : L ≃* L)
    {x y : L} (hx : x ∈ antiFixedSubspace S) (hy : y ∈ antiFixedSubspace S) :
    groupSymMul x y ∈ antiFixedSubspace S := by
  simp only [mem_antiFixedSubspace_iff, groupSymMul, map_mul, map_inv] at hx hy ⊢
  rw [hx, hy, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- Generalized polar decomposition identity (Section 3.1.1): if $A = Q P$ with $S(Q) = Q$ and
$S(P) = P^{-1}$, then $S(A)^{-1} A = P^2$. -/
theorem generalizedPolar_sq {L : Type*} [Group L] (S : L ≃* L)
    {A Q P : L} (hA : A = Q * P) (hQ : Q ∈ fixedSubgroup S) (hP : P ∈ antiFixedSubspace S) :
    (S A)⁻¹ * A = P * P := by
  rw [hA, map_mul, hQ, hP, mul_inv_rev, inv_inv]
  group

/-- Algorithm 4 polar factorization step (Section 3.1.1): if $S(s) = s^{-1}$ and
$S(E) = E^{-1}$ (for $E = \exp(\frac{1}{2}\theta)$ with $dS(\theta) = -\theta$) and
$A = E s$, then $s E^2 s = S(A)^{-1} A$. -/
theorem csgi_polar_factorization {L : Type*} [Group L] (S : L ≃* L)
    {s E : L} (hs : s ∈ antiFixedSubspace S) (hE : E ∈ antiFixedSubspace S) :
    s * (E * E) * s = (S (E * s))⁻¹ * (E * s) := by
  rw [map_mul, hE, hs, mul_inv_rev, inv_inv, inv_inv]
  group

/-- Lie algebra $\mathbb{Z}_2$-grading $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$
induced by an involutive Lie algebra automorphism $dS : \mathfrak{g} \simeq_{\mathrm{Lie}}
\mathfrak{g}$ (Section 3.1.1, via `PaperLib.Geometry.Lie.SymmetricPair`). -/
theorem involutive_lieAut_z2_grading {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h2 : IsUnit (2 : R)) {dS : L ≃ₗ⁅R⁆ L} (hdS : dS.IsInvolutive) :
    LieAlgebra.IsSymmetricDecomposition dS.toLieHom.fixedSubalgebra dS.antiFixedSubmodule ∧
      IsLieTripleSystem (hdS.isSymmetricDecomposition h2).lieTriple :=
  ⟨hdS.isSymmetricDecomposition h2, (hdS.isSymmetricDecomposition h2).isLieTripleSystem_lieTriple⟩

/-- The involutive automorphism $S(A) = A^{-T}$ on $\mathrm{GL}(n, \mathbb{R})$
(Section 3.1.1). -/
noncomputable def glInvTransposeEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.GeneralLinearGroup n ℝ ≃* Matrix.GeneralLinearGroup n ℝ where
  toFun A :=
    { val := (A : Matrix n n ℝ)⁻¹ᵀ
      inv := (A : Matrix n n ℝ)ᵀ
      val_inv := by
        have hdet : IsUnit (A : Matrix n n ℝ).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
      inv_val := by
        have hdet : IsUnit (A : Matrix n n ℝ).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one] }
  invFun A :=
    { val := (A : Matrix n n ℝ)⁻¹ᵀ
      inv := (A : Matrix n n ℝ)ᵀ
      val_inv := by
        have hdet : IsUnit (A : Matrix n n ℝ).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
      inv_val := by
        have hdet : IsUnit (A : Matrix n n ℝ).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one] }
  left_inv A := by
    ext i j
    simp [Matrix.transpose_nonsing_inv]
  right_inv A := by
    ext i j
    simp [Matrix.transpose_nonsing_inv]
  map_mul' A B := by
    ext i j
    simp only [Units.val_mul]
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul]

@[simp] theorem glInvTransposeEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℝ) :
    ((glInvTransposeEquiv n A : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ) =
      (A : Matrix n n ℝ)⁻¹ᵀ := rfl

/-- The fixed subgroup of $S(A) = A^{-T}$ on $\mathrm{GL}(n, \mathbb{R})$ is the orthogonal group
$O(n)$ ($A^T A = I$) (Section 3.1.1). -/
theorem mem_fixedSubgroup_glInvTranspose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℝ) :
    A ∈ fixedSubgroup (glInvTransposeEquiv n) ↔
      (A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ) = 1 := by
  rw [mem_fixedSubgroup_iff, Units.ext_iff]
  dsimp only [glInvTransposeEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  have hdet : IsUnit (A : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  constructor
  · intro h
    have htr := congrArg Matrix.transpose h
    rw [Matrix.transpose_transpose] at htr
    calc (A : Matrix n n ℝ)ᵀ * (A : Matrix n n ℝ)
        = (A : Matrix n n ℝ)⁻¹ * (A : Matrix n n ℝ) := by rw [htr]
      _ = 1 := Matrix.nonsing_inv_mul _ hdet
  · intro h
    have hinv : (A : Matrix n n ℝ)⁻¹ = (A : Matrix n n ℝ)ᵀ :=
      Matrix.inv_eq_left_inv h
    rw [hinv, Matrix.transpose_transpose]

/-- The alternating symmetric subspace $L_S$ of $S(A) = A^{-T}$ on $\mathrm{GL}(n, \mathbb{R})$
consists of invertible symmetric matrices $A^T = A$ (Section 3.1.1). -/
theorem mem_antiFixedSubspace_glInvTranspose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℝ) :
    A ∈ antiFixedSubspace (glInvTransposeEquiv n) ↔
      (A : Matrix n n ℝ)ᵀ = (A : Matrix n n ℝ) := by
  rw [mem_antiFixedSubspace_iff, Units.ext_iff]
  dsimp only [glInvTransposeEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  have hdet : IsUnit (A : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hAinv : ((A⁻¹ : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ) = (A : Matrix n n ℝ)⁻¹ :=
    (Matrix.inv_eq_left_inv (A := (A : Matrix n n ℝ))
      (B := ((A⁻¹ : Matrix.GeneralLinearGroup n ℝ) : Matrix n n ℝ))
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])).symm
  constructor
  · intro h
    rw [hAinv] at h
    have hmul0 : ((A : Matrix n n ℝ)⁻¹)ᵀ * (A : Matrix n n ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
    have hmul' : (A : Matrix n n ℝ)⁻¹ * (A : Matrix n n ℝ)ᵀ = 1 := by rwa [h] at hmul0
    calc (A : Matrix n n ℝ)ᵀ
        = ((A : Matrix n n ℝ) * (A : Matrix n n ℝ)⁻¹) * (A : Matrix n n ℝ)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      _ = (A : Matrix n n ℝ) * ((A : Matrix n n ℝ)⁻¹ * (A : Matrix n n ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (A : Matrix n n ℝ) := by rw [hmul', Matrix.mul_one]
  · intro h
    rw [hAinv]
    have hinv : ((A : Matrix n n ℝ)ᵀ)⁻¹ = (A : Matrix n n ℝ)⁻¹ := by rw [h]
    rw [← Matrix.transpose_nonsing_inv] at hinv
    exact hinv

end InvolutiveGroupAutomorphisms

end Papers.arxiv_2308_16012
