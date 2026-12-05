module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Operators and Anchor-First Bregman Distances

Section 1 notation, self-adjoint positive-definite operators, induced primal and dual norms, and
anchor-first Bregman distances for Yurii Nesterov, *Primal subgradient methods with predefined
stepsizes* (`arXiv:2311.13838v1`), formalized under standard Lean axioms on top of
`PaperLib.Optimization.FirstOrder.BregmanProximal`.

## Main declarations

- `Papers.arxiv_2311_13838.norm_strongDual_eq_sSup_closedBall`: closed-unit-ball supremum
  representation of the dual norm on `StrongDual ℝ E` for any real normed space `E`.
- `Papers.arxiv_2311_13838.SelfAdjointPosDefOp`: self-adjoint positive-definite continuous
  linear equivalences `B : E ≃L[ℝ] StrongDual ℝ E`, with primal norm `B.norm`, dual norm
  `B.dualNorm`, quadratic prox-function `B.quadProx`, Cauchy–Schwarz and triangle inequalities,
  Fréchet differentiability, convexity, strict convexity, Hilbert specialization
  `SelfAdjointPosDefOp.ofHilbert`, and weighted diagonal instantiation
  `SelfAdjointPosDefOp.diagonal`.
- `Papers.arxiv_2311_13838.nesterovBregman`: anchor-first Bregman distance
  `β_d(x, y) = d y - d x - Dd(x)(y - x)` with three-point and symmetrized identities,
  nonnegativity, `1`-strong-convexity quadratic growth `nesterovBregman_ge_half_norm_sq`, and
  quadratic evaluations.

## Source correspondence

- `main.tex`, Section 1 (Notation, lines 208–244):
  - Dual norm formula: `norm_strongDual_eq_sSup_closedBall`.
  - `\label{def-Euclid}` `(1.5)`: `SelfAdjointPosDefOp`, `SelfAdjointPosDefOp.norm`,
    `SelfAdjointPosDefOp.dualNorm`, `SelfAdjointPosDefOp.quadProx`,
    `SelfAdjointPosDefOp.ofHilbert`, `SelfAdjointPosDefOp.diagonal`,
    `SelfAdjointPosDefOp.diagonal_anisotropic_two_witness`.
  - `\label{def-Breg}` `(1.6)`, `\label{def-Strong}` `(1.7)`, `\label{eq-BGrow}` `(1.8)`:
    `nesterovBregman`, `nesterovBregman_nonneg`, `nesterovBregman_ge_half_norm_sq`.
- `main.tex`, Section 9 (`\label{ex-BConv}`, Part 1, lines
  1503–1504): `SelfAdjointPosDefOp.nesterovBregman_quadProx`,
  `SelfAdjointPosDefOp.convexOn_nesterovBregman_quadProx_left`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Optimization Set
open scoped InnerProductSpace Topology

/-! ### Dual norm supremum over the closed unit ball -/

section DualNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any real normed vector space `E`, the operator norm of `g : StrongDual ℝ E` equals the
supremum of `g x` over `Metric.closedBall 0 1`. -/
theorem norm_strongDual_eq_sSup_closedBall (g : StrongDual ℝ E) :
    ‖g‖ = sSup ((fun x : E ↦ g x) '' Metric.closedBall 0 1) := by
  let S : Set ℝ := (fun x : E ↦ g x) '' Metric.closedBall 0 1
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, Metric.mem_closedBall_self zero_le_one, g.map_zero⟩
  have hbdd_le : ∀ r ∈ S, r ≤ ‖g‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (le_abs_self (g x)).trans <| (Real.norm_eq_abs _).symm ▸
      (g.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg g) hx1)
  have hbdd : BddAbove S := ⟨‖g‖, hbdd_le⟩
  refine le_antisymm (g.opNorm_le_bound (le_csSup hbdd h0_mem) fun x ↦ ?_)
    (csSup_le ⟨0, h0_mem⟩ hbdd_le)
  rw [Real.norm_eq_abs]
  by_cases hx : ‖x‖ = 0
  · simp [norm_eq_zero.mp hx]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hu1 : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx]
    have hu2 : -(‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : E) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_cancel₀ hx]
    have h1 : ‖x‖⁻¹ * g x ≤ sSup S := by simpa using le_csSup hbdd ⟨_, hu1, rfl⟩
    have h2 : -(‖x‖⁻¹ * g x) ≤ sSup S := by simpa using le_csSup hbdd ⟨_, hu2, rfl⟩
    have hm1 := mul_le_mul_of_nonneg_left h1 hxpos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hxpos.le
    have hc1 : ‖x‖ * (‖x‖⁻¹ * g x) = g x := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    have hc2 : ‖x‖ * -(‖x‖⁻¹ * g x) = -g x := by linear_combination -hc1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end DualNorm

/-! ### Self-adjoint positive-definite operators and `B`-Euclidean norms -/

/-- A self-adjoint positive-definite continuous linear equivalence `B : E ≃L[ℝ] StrongDual ℝ E`
on a real normed vector space `E`, inducing primal and dual Euclidean norms and the associated
quadratic prox-function. -/
@[ext]
structure SelfAdjointPosDefOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying continuous linear isomorphism from `E` onto `StrongDual ℝ E`. -/
  equiv : E ≃L[ℝ] StrongDual ℝ E
  /-- Self-adjointness of the induced bilinear pairing: `⟨B x, y⟩ = ⟨B y, x⟩`. -/
  symm_apply : ∀ x y : E, equiv x y = equiv y x
  /-- Strict positive definiteness off the origin: `0 < ⟨B x, x⟩` whenever `x ≠ 0`. -/
  pos_def : ∀ x : E, x ≠ 0 → 0 < equiv x x

namespace SelfAdjointPosDefOp

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : SelfAdjointPosDefOp E)

/-- The primal `B`-Euclidean norm `‖x‖_B = √⟨B x, x⟩`. -/
noncomputable def norm (x : E) : ℝ := Real.sqrt (B.equiv x x)

/-- The dual `B`-Euclidean norm `‖g‖_B^* = √⟨g, B⁻¹ g⟩`. -/
noncomputable def dualNorm (g : StrongDual ℝ E) : ℝ := Real.sqrt (g (B.equiv.symm g))

/-- The quadratic prox-function `d(x) = (1 / 2) * ⟨B x, x⟩` associated with `B`. -/
noncomputable def quadProx (x : E) : ℝ := (1 / 2 : ℝ) * B.equiv x x

/-- Unapplied definitional unfolding of `SelfAdjointPosDefOp.norm`. -/
theorem norm_def : B.norm = fun x ↦ Real.sqrt (B.equiv x x) := by rfl

/-- Pointwise evaluation of `SelfAdjointPosDefOp.norm`. -/
theorem norm_apply (x : E) : B.norm x = Real.sqrt (B.equiv x x) := by rfl

/-- Unapplied definitional unfolding of `SelfAdjointPosDefOp.dualNorm`. -/
theorem dualNorm_def : B.dualNorm = fun g ↦ Real.sqrt (g (B.equiv.symm g)) := by rfl

/-- Pointwise evaluation of `SelfAdjointPosDefOp.dualNorm`. -/
theorem dualNorm_apply (g : StrongDual ℝ E) : B.dualNorm g = Real.sqrt (g (B.equiv.symm g)) := by
  rfl

/-- Unapplied definitional unfolding of `SelfAdjointPosDefOp.quadProx`. -/
theorem quadProx_def : B.quadProx = fun x ↦ (1 / 2 : ℝ) * B.equiv x x := by rfl

/-- Pointwise evaluation of `SelfAdjointPosDefOp.quadProx`. -/
theorem quadProx_apply (x : E) : B.quadProx x = (1 / 2 : ℝ) * B.equiv x x := by rfl

/-- Nonnegativity of the quadratic form `⟨B x, x⟩`. -/
theorem equiv_nonneg (x : E) : 0 ≤ B.equiv x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (B.pos_def x hx).le

@[simp, grind =]
theorem equiv_self_eq_zero_iff {x : E} : B.equiv x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (B.pos_def x hx).ne' h, fun h ↦ by simp [h]⟩

/-- Symmetry of the inverse dual pairing: `⟨g, B⁻¹ h⟩ = ⟨h, B⁻¹ g⟩`. -/
theorem equiv_symm_apply_comm (g h : StrongDual ℝ E) :
    g (B.equiv.symm h) = h (B.equiv.symm g) := by
  conv_lhs => rw [← B.equiv.apply_symm_apply g]
  conv_rhs => rw [← B.equiv.apply_symm_apply h]
  exact B.symm_apply (B.equiv.symm g) (B.equiv.symm h)

/-- Nonnegativity of the inverse dual quadratic form `⟨g, B⁻¹ g⟩`. -/
theorem symm_nonneg (g : StrongDual ℝ E) : 0 ≤ g (B.equiv.symm g) := by
  have hg : g (B.equiv.symm g) = B.equiv (B.equiv.symm g) (B.equiv.symm g) := by
    rw [B.equiv.apply_symm_apply]
  rw [hg]
  exact B.equiv_nonneg (B.equiv.symm g)

@[simp, grind =]
theorem norm_zero : B.norm 0 = 0 := by simp [norm_apply]

@[simp, grind =]
theorem dualNorm_zero : B.dualNorm 0 = 0 := by simp [dualNorm_apply]

/-- Nonnegativity of `B.norm`. -/
theorem norm_nonneg (x : E) : 0 ≤ B.norm x := Real.sqrt_nonneg _

/-- Nonnegativity of `B.dualNorm`. -/
theorem dualNorm_nonneg (g : StrongDual ℝ E) : 0 ≤ B.dualNorm g := Real.sqrt_nonneg _

@[simp, grind =]
theorem norm_sq (x : E) : B.norm x ^ 2 = B.equiv x x := Real.sq_sqrt (B.equiv_nonneg x)

@[simp, grind =]
theorem dualNorm_sq (g : StrongDual ℝ E) : B.dualNorm g ^ 2 = g (B.equiv.symm g) :=
  Real.sq_sqrt (B.symm_nonneg g)

@[simp, grind =]
theorem norm_neg (x : E) : B.norm (-x) = B.norm x := by simp [norm_apply]

@[simp, grind =]
theorem dualNorm_neg (g : StrongDual ℝ E) : B.dualNorm (-g) = B.dualNorm g := by
  simp [dualNorm_apply]

@[simp, grind =]
theorem norm_smul (c : ℝ) (x : E) : B.norm (c • x) = |c| * B.norm x := by
  have h : B.equiv (c • x) (c • x) = c ^ 2 * B.equiv x x := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [norm_apply, norm_apply, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem dualNorm_smul (c : ℝ) (g : StrongDual ℝ E) : B.dualNorm (c • g) = |c| * B.dualNorm g := by
  have h : (c • g) (B.equiv.symm (c • g)) = c ^ 2 * g (B.equiv.symm g) := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [dualNorm_apply, dualNorm_apply, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem norm_eq_zero_iff {x : E} : B.norm x = 0 ↔ x = 0 := by
  rw [norm_apply, Real.sqrt_eq_zero (B.equiv_nonneg x), B.equiv_self_eq_zero_iff]

@[simp, grind =]
theorem dualNorm_eq_zero_iff {g : StrongDual ℝ E} : B.dualNorm g = 0 ↔ g = 0 := by
  rw [dualNorm_apply, Real.sqrt_eq_zero (B.symm_nonneg g)]
  have hg : g (B.equiv.symm g) = B.equiv (B.equiv.symm g) (B.equiv.symm g) := by
    rw [B.equiv.apply_symm_apply]
  rw [hg, B.equiv_self_eq_zero_iff, ContinuousLinearEquiv.map_eq_zero_iff]

@[simp, grind =]
theorem norm_pos_iff {x : E} : 0 < B.norm x ↔ x ≠ 0 :=
  (B.norm_nonneg x).lt_iff_ne.trans (ne_comm.trans B.norm_eq_zero_iff.not)

@[simp, grind =]
theorem dualNorm_pos_iff {g : StrongDual ℝ E} : 0 < B.dualNorm g ↔ g ≠ 0 :=
  (B.dualNorm_nonneg g).lt_iff_ne.trans (ne_comm.trans B.dualNorm_eq_zero_iff.not)

@[simp, grind =]
theorem norm_equiv_symm (g : StrongDual ℝ E) : B.norm (B.equiv.symm g) = B.dualNorm g := by
  rw [norm_apply, dualNorm_apply, B.equiv.apply_symm_apply]

@[simp, grind =]
theorem dualNorm_equiv (x : E) : B.dualNorm (B.equiv x) = B.norm x := by
  rw [dualNorm_apply, norm_apply, B.equiv.symm_apply_apply]

/-- Polarization identity for `B.norm (x + y) ^ 2`. -/
theorem norm_add_sq (x y : E) :
    B.norm (x + y) ^ 2 = B.norm x ^ 2 + 2 * B.equiv x y + B.norm y ^ 2 := by
  simp only [norm_sq, map_add, add_apply]; rw [B.symm_apply y x]; ring

/-- Polarization identity for `B.norm (x - y) ^ 2`. -/
theorem norm_sub_sq (x y : E) :
    B.norm (x - y) ^ 2 = B.norm x ^ 2 - 2 * B.equiv x y + B.norm y ^ 2 := by
  simp only [norm_sq, map_sub, sub_apply]; rw [B.symm_apply y x]; ring

/-- Symmetry of `B`-Euclidean distance: `B.norm (x - y) = B.norm (y - x)`. -/
theorem norm_sub_rev (x y : E) : B.norm (x - y) = B.norm (y - x) := by
  rw [← B.norm_neg (x - y), neg_sub]

/-- **Cauchy–Schwarz inequality** for `B`: `|⟨B x, y⟩| ≤ ‖x‖_B * ‖y‖_B`. -/
theorem abs_equiv_apply_le (x y : E) : |B.equiv x y| ≤ B.norm x * B.norm y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hyy : 0 < B.equiv y y := B.pos_def y hy
    let t : ℝ := B.equiv x y / B.equiv y y
    have hnn : 0 ≤ B.equiv (x - t • y) (x - t • y) * B.equiv y y :=
      mul_nonneg (B.equiv_nonneg _) hyy.le
    have hexp : B.equiv (x - t • y) (x - t • y) * B.equiv y y =
        B.equiv x x * B.equiv y y - (B.equiv x y) ^ 2 := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, B.symm_apply y x, t]
      have : B.equiv y y ≠ 0 := hyy.ne'
      field_simp; ring
    have hsq : (B.equiv x y) ^ 2 ≤ (B.norm x * B.norm y) ^ 2 := by
      rw [mul_pow, B.norm_sq, B.norm_sq]; linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (B.norm_nonneg x) (B.norm_nonneg y)))

/-- **Primal–dual Cauchy–Schwarz inequality**: `|⟨g, x⟩| ≤ ‖g‖_B^* * ‖x‖_B`. -/
theorem abs_apply_le_dualNorm_mul_norm (g : StrongDual ℝ E) (x : E) :
    |g x| ≤ B.dualNorm g * B.norm x := by
  conv_lhs => rw [← B.equiv.apply_symm_apply g]
  rw [← B.norm_equiv_symm]
  exact B.abs_equiv_apply_le (B.equiv.symm g) x

/-- Triangle inequality for `B.norm`. -/
theorem norm_add_le (x y : E) : B.norm (x + y) ≤ B.norm x + B.norm y := by
  have hcs := (le_abs_self _).trans (B.abs_equiv_apply_le x y)
  have hsq : B.norm (x + y) ^ 2 ≤ (B.norm x + B.norm y) ^ 2 := by rw [B.norm_add_sq]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (B.norm_nonneg x) (B.norm_nonneg y))).2

/-- Triangle inequality for `B.dualNorm`. -/
theorem dualNorm_add_le (g h : StrongDual ℝ E) :
    B.dualNorm (g + h) ≤ B.dualNorm g + B.dualNorm h := by
  rw [← B.norm_equiv_symm, map_add, ← B.norm_equiv_symm g, ← B.norm_equiv_symm h]
  exact B.norm_add_le _ _

@[simp, grind =]
theorem quadProx_zero : B.quadProx 0 = 0 := by simp [quadProx_apply]

/-- Nonnegativity of `B.quadProx`. -/
theorem quadProx_nonneg (x : E) : 0 ≤ B.quadProx x :=
  mul_nonneg (by positivity) (B.equiv_nonneg x)

/-- Representation `B.quadProx x = (1 / 2) * B.norm x ^ 2`. -/
theorem quadProx_eq_half_norm_sq (x : E) : B.quadProx x = (1 / 2 : ℝ) * B.norm x ^ 2 := by
  rw [quadProx_apply, B.norm_sq]

/-- Fréchet derivative of `B.quadProx` at `x` is `B.equiv x`. -/
theorem hasFDerivAt_quadProx (x : E) : HasFDerivAt B.quadProx (B.equiv x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : E ↦ B.quadProx (x + h) - B.quadProx x - B.equiv x h) = B.quadProx := by
    ext h
    simp only [quadProx_apply, map_add, add_apply, B.symm_apply h x]
    ring
  rw [hrem]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  let M : ℝ := (1 / 2 : ℝ) * ‖B.equiv.toContinuousLinearMap‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / M, div_pos hc hM, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (B.quadProx_nonneg h), quadProx_apply]
  have hnn : 0 ≤ ‖h‖ := _root_.norm_nonneg h
  have hquad : B.equiv h h ≤ ‖B.equiv.toContinuousLinearMap‖ * ‖h‖ * ‖h‖ :=
    (le_abs_self _).trans <| (Real.norm_eq_abs _).symm ▸ ((B.equiv h).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (B.equiv.toContinuousLinearMap.le_opNorm h) hnn)
  have hle1 : (1 / 2 : ℝ) * B.equiv h h ≤ (M * ‖h‖) * ‖h‖ := by dsimp only [M]; nlinarith
  have hle2 : M * ‖h‖ ≤ c := (mul_div_cancel₀ c hM.ne' ▸ mul_lt_mul_of_pos_left hh hM).le
  exact hle1.trans (mul_le_mul_of_nonneg_right hle2 hnn)

/-- Global Fréchet differentiability of `B.quadProx`. -/
theorem differentiable_quadProx : Differentiable ℝ B.quadProx :=
  fun x ↦ (B.hasFDerivAt_quadProx x).differentiableAt

@[simp, grind =]
theorem fderiv_quadProx (x : E) : fderiv ℝ B.quadProx x = B.equiv x :=
  (B.hasFDerivAt_quadProx x).fderiv

/-- Strict convexity of `B.quadProx` on any convex set `s : Set E`. -/
theorem strictConvexOn_quadProx {s : Set E} (hs : Convex ℝ s) :
    StrictConvexOn ℝ s B.quadProx := by
  rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt hs
    (fun x _ ↦ (B.hasFDerivAt_quadProx x).hasFDerivWithinAt)]
  intro x _ y _ hxy
  have hsub : (B.equiv x - B.equiv y) (x - y) = B.equiv (x - y) (x - y) := by
    simp only [map_sub, sub_apply]
  rw [hsub]
  exact B.pos_def (x - y) (sub_ne_zero.mpr hxy)

/-- Convexity of `B.quadProx` on any convex set `s : Set E`. -/
theorem convexOn_quadProx {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s B.quadProx :=
  (B.strictConvexOn_quadProx hs).convexOn

end General

/-! ### Concrete Hilbert and anisotropic diagonal instantiations -/

section Concrete

/-- Canonical `SelfAdjointPosDefOp` on a real Hilbert space `H` induced by
`InnerProductSpace.toDual ℝ H`. -/
noncomputable def ofHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : SelfAdjointPosDefOp H where
  equiv := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  symm_apply x y := by
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm y x
  pos_def x hx := by
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply]
    exact real_inner_self_pos.mpr hx

section HilbertLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp, grind =]
theorem ofHilbert_equiv_apply (x : H) : (ofHilbert H).equiv x = innerSL ℝ x := by
  ext y; simp [ofHilbert]

@[simp, grind =]
theorem ofHilbert_equiv_symm_apply (g : StrongDual ℝ H) :
    (ofHilbert H).equiv.symm g = (InnerProductSpace.toDual ℝ H).symm g := by rfl

@[simp, grind =]
theorem ofHilbert_norm (x : H) : (ofHilbert H).norm x = ‖x‖ := by
  rw [norm_apply, ofHilbert_equiv_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (_root_.norm_nonneg x)]

@[simp, grind =]
theorem ofHilbert_dualNorm (g : StrongDual ℝ H) : (ofHilbert H).dualNorm g = ‖g‖ := by
  rw [← norm_equiv_symm, ofHilbert_norm, ofHilbert_equiv_symm_apply,
    LinearIsometryEquiv.norm_map]

@[simp, grind =]
theorem ofHilbert_quadProx (x : H) : (ofHilbert H).quadProx x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [quadProx_eq_half_norm_sq, ofHilbert_norm]

end HilbertLemmas

/-- Positive diagonal operator on `EuclideanSpace ℝ (Fin n)` with strictly positive coordinate
weights `w : Fin n → ℝ`, mapping `x` to `y ↦ ∑ i, w i * x i * y i`. -/
noncomputable def diagonal {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    SelfAdjointPosDefOp (EuclideanSpace ℝ (Fin n)) where
  equiv :=
    (LinearEquiv.toContinuousLinearEquiv
      ({ toFun := fun x ↦ WithLp.toLp 2 fun i ↦ w i * x.ofLp i
         map_add' := fun x y ↦ by ext i; simp [mul_add]
         map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
         invFun := fun x ↦ WithLp.toLp 2 fun i ↦ (w i)⁻¹ * x.ofLp i
         left_inv := fun x ↦ by ext i; simp [← mul_assoc, inv_mul_cancel₀ (hw i).ne']
         right_inv := fun x ↦ by ext i; simp [← mul_assoc, mul_inv_cancel₀ (hw i).ne'] } :
        EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))).trans
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv
  symm_apply x y := by
    simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    change ∑ i : Fin n, y.ofLp i * (w i * x.ofLp i) = ∑ i : Fin n, x.ofLp i * (w i * y.ofLp i)
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  pos_def x hx := by
    simp only [ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    change 0 < ∑ i : Fin n, x.ofLp i * (w i * x.ofLp i)
    have hex : ∃ i : Fin n, x.ofLp i ≠ 0 := by
      by_contra! h0; exact hx (by ext i; exact h0 i)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · nlinarith [hw i, sq_nonneg (x.ofLp i)]
    · have hsq : 0 < x.ofLp i₀ * x.ofLp i₀ := mul_self_pos.mpr hi₀
      have hmul : 0 < w i₀ * (x.ofLp i₀ * x.ofLp i₀) := mul_pos (hw i₀) hsq
      linarith

@[simp, grind =]
theorem diagonal_equiv_apply_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (diagonal w hw).equiv x y = ∑ i : Fin n, w i * x.ofLp i * y.ofLp i := by
  simp only [diagonal, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  change ∑ i : Fin n, y.ofLp i * (w i * x.ofLp i) = ∑ i : Fin n, w i * x.ofLp i * y.ofLp i
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem diagonal_equiv_symm_innerSL {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (z : EuclideanSpace ℝ (Fin n)) :
    (diagonal w hw).equiv.symm (innerSL ℝ z) = WithLp.toLp 2 (fun i ↦ (w i)⁻¹ * z.ofLp i) := by
  apply (diagonal w hw).equiv.injective
  rw [(diagonal w hw).equiv.apply_symm_apply]
  ext y
  rw [diagonal_equiv_apply_apply, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [WithLp.ofLp_toLp, ← mul_assoc, mul_inv_cancel₀ (hw i).ne', one_mul, mul_comm]

/-- Concrete anisotropic verification on `EuclideanSpace ℝ (Fin 2)` with weights `![1, 4]`:
at `x = (1, 1)` the weighted norm equals `√5 ≠ √2 = ‖x‖`, and at `g = ⟪(1, 2), ·⟫` the dual norm
equals `√2`. -/
theorem diagonal_anisotropic_two_witness :
    ∃ (hw : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i),
      let B := diagonal ![1, 4] hw
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
      B.norm x = Real.sqrt 5 ∧ B.norm x ≠ ‖x‖ ∧ B.dualNorm (innerSL ℝ z) = Real.sqrt 2 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hw, ?_⟩
  let B := diagonal ![1, 4] hw
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hnorm_x : B.norm x = Real.sqrt 5 := by
    rw [norm_apply, diagonal_equiv_apply_apply, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hnorm_eucl : ‖x‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdual_z : B.dualNorm (innerSL ℝ z) = Real.sqrt 2 := by
    rw [dualNorm_apply, diagonal_equiv_symm_innerSL, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hnorm_x, ?_, hdual_z⟩
  rw [hnorm_x, hnorm_eucl]
  intro heq
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) heq
  simp [Real.sq_sqrt] at hsq

end Concrete

end SelfAdjointPosDefOp

/-! ### Anchor-first Bregman distance `β_d(x, y)` -/

section NesterovBregman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Anchor-first Bregman distance `β_d(x, y) = d y - d x - Dd(x)(y - x)` with anchor `x` and
evaluation point `y`, equal to `Optimization.bregmanDivergence d y x`. -/
noncomputable def nesterovBregman (d : E → ℝ) (x y : E) : ℝ := bregmanDivergence d y x

/-- Equivalence between `nesterovBregman d x y` and `bregmanDivergence d y x`. -/
theorem nesterovBregman_eq_bregmanDivergence (d : E → ℝ) (x y : E) :
    nesterovBregman d x y = bregmanDivergence d y x := by rfl

/-- Explicit `fderiv` formula `nesterovBregman d x y = d y - d x - fderiv ℝ d x (y - x)`. -/
theorem nesterovBregman_def (d : E → ℝ) (x y : E) :
    nesterovBregman d x y = d y - d x - fderiv ℝ d x (y - x) := bregmanDivergence_def d y x

@[simp, grind =]
theorem nesterovBregman_self (d : E → ℝ) (x : E) : nesterovBregman d x x = 0 :=
  bregmanDivergence_self d x

/-- Evaluation of `nesterovBregman d x y` from `HasFDerivAt d d' x`. -/
theorem nesterovBregman_eq_of_hasFDerivAt {d : E → ℝ} {d' : E →L[ℝ] ℝ} {x : E}
    (hd : HasFDerivAt d d' x) (y : E) :
    nesterovBregman d x y = d y - d x - d' (y - x) := hd.bregmanDivergence_eq y

/-- **Three-point identity** for `nesterovBregman`:
`β_d(y, z) = β_d(x, z) - β_d(x, y) - (Dd(y) - Dd(x))(z - y)`. -/
theorem nesterovBregman_three_point (d : E → ℝ) (x y z : E) :
    nesterovBregman d y z =
      nesterovBregman d x z - nesterovBregman d x y - (fderiv ℝ d y - fderiv ℝ d x) (z - y) := by
  have h := bregmanDivergence_three_point d z y x
  simp only [← nesterovBregman_eq_bregmanDivergence] at h; linarith

/-- **Symmetrized identity** for `nesterovBregman`:
`β_d(x, y) + β_d(y, x) = (Dd(x) - Dd(y))(x - y)`. -/
theorem nesterovBregman_add_symm (d : E → ℝ) (x y : E) :
    nesterovBregman d x y + nesterovBregman d y x = (fderiv ℝ d x - fderiv ℝ d y) (x - y) := by
  rw [nesterovBregman_eq_bregmanDivergence, nesterovBregman_eq_bregmanDivergence, add_comm]
  exact bregmanDivergence_add_symm d x y

/-- Nonnegativity of `nesterovBregman d x y` for `d` convex on `U` and differentiable at
`x ∈ U`. -/
theorem nesterovBregman_nonneg {U : Set E} {d : E → ℝ} (hd : ConvexOn ℝ U d) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) (hdiff : DifferentiableAt ℝ d x) :
    0 ≤ nesterovBregman d x y := by
  have h := bregmanDivergence_ge_half_mul_norm_sq (strongConvexOn_zero.mpr hd) hy hx hdiff
  rw [← nesterovBregman_eq_bregmanDivergence] at h; linarith

/-- Quadratic lower bound `(m / 2) * ‖x - y‖ ^ 2 ≤ nesterovBregman d x y` for an `m`-strongly
convex potential `d` on `U` differentiable at `x ∈ U`. -/
theorem nesterovBregman_ge_half_mul_norm_sq {U : Set E} {d : E → ℝ} {m : ℝ} {x y : E}
    (hd : StrongConvexOn U m d) (hx : x ∈ U) (hy : y ∈ U) (hdiff : DifferentiableAt ℝ d x) :
    m / 2 * ‖x - y‖ ^ 2 ≤ nesterovBregman d x y := by
  rw [nesterovBregman_eq_bregmanDivergence, norm_sub_rev]
  exact bregmanDivergence_ge_half_mul_norm_sq hd hy hx hdiff

/-- Unit-modulus quadratic growth `(1 / 2) * ‖x - y‖ ^ 2 ≤ nesterovBregman d x y` when `d` is
`1`-strongly convex on `U` and Fréchet differentiable at `x ∈ U`. -/
theorem nesterovBregman_ge_half_norm_sq {U : Set E} {d : E → ℝ} {x y : E}
    (hd : StrongConvexOn U 1 d) (hx : x ∈ U) (hy : y ∈ U) (hdiff : DifferentiableAt ℝ d x) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ nesterovBregman d x y :=
  nesterovBregman_ge_half_mul_norm_sq hd hx hy hdiff

@[simp, grind =]
theorem SelfAdjointPosDefOp.nesterovBregman_quadProx (B : SelfAdjointPosDefOp E) (x y : E) :
    nesterovBregman B.quadProx x y = (1 / 2 : ℝ) * B.norm (x - y) ^ 2 := by
  rw [nesterovBregman_eq_of_hasFDerivAt (B.hasFDerivAt_quadProx x) y, B.quadProx_apply,
    B.quadProx_apply, map_sub, B.norm_sub_sq, B.norm_sq, B.norm_sq]
  ring

/-- Convexity of `x ↦ nesterovBregman B.quadProx x y` in its first argument on any convex `s`. -/
theorem SelfAdjointPosDefOp.convexOn_nesterovBregman_quadProx_left (B : SelfAdjointPosDefOp E)
    {s : Set E} (hs : Convex ℝ s) (y : E) :
    ConvexOn ℝ s (fun x ↦ nesterovBregman B.quadProx x y) := by
  have heq : (fun x ↦ nesterovBregman B.quadProx x y) = fun x ↦ B.quadProx (x - y) := by
    ext x; rw [B.nesterovBregman_quadProx, B.quadProx_eq_half_norm_sq]
  rw [heq]
  exact ((B.convexOn_quadProx convex_univ).comp_affineMap
    (AffineMap.id ℝ E - AffineMap.const ℝ E y)).subset (subset_univ s) hs

end NesterovBregman

section NesterovBregmanHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form evaluation of `nesterovBregman` for `z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2` on a Hilbert
space. -/
@[grind =]
theorem nesterovBregman_half_norm_sq (x y : H) :
    nesterovBregman (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [nesterovBregman_eq_bregmanDivergence, bregmanDivergence_half_norm_sq, norm_sub_rev]

@[simp, grind =]
theorem nesterovBregman_inv_two_mul_norm_sq (x y : H) :
    nesterovBregman (fun z : H ↦ (2 : ℝ)⁻¹ * ‖z‖ ^ 2) x y = (2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
  simpa only [one_div] using nesterovBregman_half_norm_sq x y

end NesterovBregmanHilbert

end Papers.arxiv_2311_13838
