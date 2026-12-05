module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Serry, Sean D. Peterson, Jun
   Liu, "Euler-Bernoulli beams with contact forces: existence, uniqueness, and numerical
   solutions", arXiv:2307.02597, https://arxiv.org/abs/2307.02597v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02597.DiscreteBVP
public import Papers.arxiv_2307_02597.TruncationStencil

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Convergence of the Discrete Contact AVE Solution and Vocal-Fold Static Posturing Example

This module completes the numerical analysis of the fourth-order Euler-Bernoulli beam boundary
value problem with piecewise linear unilateral contact force $f(x, y) = -K(y - g(x))\mathbf{H}(y -
g(x))$ on $[a, b]$. We establish the exact residual identity satisfied by the true nodal vector
$\mathcal{W}^{\mathrm{true}} = (w(x_1), \dots, w(x_N))^{\mathsf{T}}$ in the shifted absolute
value equation $(\mathcal{A} + \frac{h^4 K}{2} I)\mathcal{W}^{\mathrm{true}} = \bar{\mathcal{B}} +
\frac{h^4 K}{2}\mathcal{G} - \frac{h^4 K}{2}|\mathcal{W}^{\mathrm{true}} - \mathcal{G}| +
\mathcal{E}_N$, prove the mesh-independent $O(\sqrt{h})$ Euclidean convergence theorem
$\|\mathcal{W}^{\mathrm{true}} - \mathcal{W}\|_2 \le \tilde{C}\sqrt{h}$, and specialize the
entire existence, uniqueness, contractive iteration, and convergence pipeline to the vocal-fold
static posturing benchmark on $[0, 1]$ with $K = 10^4$, $g(x) = x / 2$, $w(0) = w(1) = 0$, and
$w''(0) = w''(1) = -20$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02597.toEuclideanLin_beamMatrix_nodalVec_eq`,
  `Papers.arxiv_2307_02597.toEuclideanLin_aveShiftedMatrix_nodalVec_eq`: exact discrete BVP and
  shifted AVE residual identities for the nodal evaluation $\mathcal{W}^{\mathrm{true}} =
  \mathrm{nodalVec}\,a\,b\,N\,w$ of any classical beam BVP solution $w$ when $2 \le N$.
* `Papers.arxiv_2307_02597.norm_nodalVec_sub_aveUniqueSol_le_of_lipschitz`,
  `Papers.arxiv_2307_02597.exists_norm_nodalVec_sub_aveUniqueSol_le`,
  `Papers.arxiv_2307_02597.exists_norm_nodalVec_sub_aveUniqueSol_le_for_all_pos`: explicit and
  existential $O(\sqrt{h})$ Euclidean error bounds $\|\mathcal{W}^{\mathrm{true}} - \mathcal{W}\|_2
  \le \tilde{C}\sqrt{h}$ for all $N \ge 2$ and all $N \ge 1$ when $g \in C^1[a, b]$ and $0 \le K$.
* `Papers.arxiv_2307_02597.vocalFoldContactSurface`,
  `Papers.arxiv_2307_02597.vocalFoldContactForce`,
  `Papers.arxiv_2307_02597.vocalFoldExactSol`,
  `Papers.arxiv_2307_02597.vocalFoldDiscreteSol`,
  `Papers.arxiv_2307_02597.vocalFoldContractionFactor_eq`,
  `Papers.arxiv_2307_02597.tendsto_vocalFold_iter_and_norm_sub_le`,
  `Papers.arxiv_2307_02597.exists_vocalFold_convergence`: complete instantiation of the
  continuous BVP, discrete AVE, geometric fixed-point iteration from $W^0 = 0$ (including the
  $20$-step bound), and $O(\sqrt{h})$ convergence theorem on the vocal-fold static posturing
  example ($N \in \{10, 20, 50, 100\}$ and general $N \ge 1$).

## Source correspondence

`Main.tex` (`arXiv:2307.02597v1`):
* Section 6.1: exact nodal residual identity `\label{eq:AVETrue}`
  (`toEuclideanLin_aveShiftedMatrix_nodalVec_eq`), Euclidean convergence Theorem 7
  (`\label{thm:Convergence}`, `exists_norm_nodalVec_sub_aveUniqueSol_le` and
  `exists_norm_nodalVec_sub_aveUniqueSol_le_for_all_pos`).
* Section 6.2: illustrative vocal-fold static posturing example on
  $[0, 1]$ with $K = 10^4$, $g(x) = x / 2$, $w(0) = w(1) = 0$, $w''(0) = w''(1) = -20$, zero
  initial iterate $W^0 = 0$, contraction factor $\mathcal{C} = 625 / 627$, and meshes
  $N \in \{10, 20, 50, 100\}$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix NNReal Topology

namespace Papers.arxiv_2307_02597

/-! ### 1. Exact Nodal Residual Identities for Classical Solutions -/

/-- Exact discrete beam BVP residual identity
$\mathcal{A}\mathcal{W}^{\mathrm{true}} = \bar{\mathcal{B}} +
h^4 \mathcal{F}(\mathcal{W}^{\mathrm{true}}) + \mathcal{E}_N$ satisfied by the nodal evaluation
$\mathcal{W}^{\mathrm{true}} = \mathrm{nodalVec}\,a\,b\,N\,w$ of any classical solution $w$ to
the fourth-order beam BVP when $a \le b$ and $2 \le N$. -/
theorem toEuclideanLin_beamMatrix_nodalVec_eq {a b α₁ α₂ β₁ β₂ : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} {N : ℕ} (hab : a ≤ b) (hN : 2 ≤ N)
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ f w) :
    Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w) =
      beamBoundaryVec a b α₁ α₂ β₁ β₂ f N +
        meshStep a b N ^ 4 • nodalForceVec a b f N (nodalVec a b N w) +
        stencilTruncationVec a b N w := by
  rcases (isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw with ⟨_, hwa, hwb, hw2a, hw2b, hw4⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  ext i
  have hrow := mulVec_beamMatrix_nodalVec_eq a b hN w i
  have hxi : interiorNode a b N i ∈ Icc a b := interiorNode_mem_Icc hab i
  change (beamMatrix N *ᵥ (nodalVec a b N w).ofLp) i = _
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    beamBoundaryVec_apply, nodalForceVec_apply, nodalVec_apply, gridNode_zero,
    gridNode_succ_last, hwa, hwb, hw2a, hw2b, hw4 ha, hw4 hb, hw4 hxi] at hrow ⊢
  split_ifs at hrow ⊢ <;> linarith

/-- Exact shifted absolute-value-equation residual identity
$(\mathcal{A} + \frac{h^4 K}{2} I)\mathcal{W}^{\mathrm{true}} = \bar{\mathcal{B}} +
\frac{h^4 K}{2}\mathcal{G} - \frac{h^4 K}{2}|\mathcal{W}^{\mathrm{true}} - \mathcal{G}| +
\mathcal{E}_N$ for the nodal evaluation $\mathcal{W}^{\mathrm{true}}$ of any classical solution
$w$ to the piecewise linear unilateral contact beam BVP when $a \le b$ and $2 \le N$. -/
theorem toEuclideanLin_aveShiftedMatrix_nodalVec_eq {a b α₁ α₂ β₁ β₂ K : ℝ} {g w : ℝ → ℝ}
    {N : ℕ} (hab : a ≤ b) (hN : 2 ≤ N)
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w) :
    Matrix.toEuclideanLin (aveShiftedMatrix a b K N) (nodalVec a b N w) =
      beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
        (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
        (meshStep a b N ^ 4 * K / 2) • vecAbs (nodalVec a b N w - contactNodalVec a b g N) +
        stencilTruncationVec a b N w := by
  have hres := aveShiftedMatrix_residual_eq a b α₁ α₂ β₁ β₂ K g N (nodalVec a b N w)
  rw [toEuclideanLin_beamMatrix_nodalVec_eq hab hN hw] at hres
  have hsub : Matrix.toEuclideanLin (aveShiftedMatrix a b K N) (nodalVec a b N w) -
      (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
        (meshStep a b N ^ 4 * K / 2) • contactNodalVec a b g N -
        (meshStep a b N ^ 4 * K / 2) • vecAbs (nodalVec a b N w - contactNodalVec a b g N)) =
      stencilTruncationVec a b N w := by
    rw [hres]; abel
  exact sub_eq_iff_eq_add'.mp hsub

/-! ### 2. $O(\sqrt{h})$ Euclidean Convergence of the Discrete Contact AVE Solution -/

/-- Explicit $O(\sqrt{h})$ Euclidean convergence bound
$\|\mathcal{W}^{\mathrm{true}} - \mathcal{W}\|_2 \le \frac{31}{120} L (b - a)^{9/2} \sqrt{h}$
when $w \in C^4[a, b]$ solves the piecewise linear contact beam BVP and $w^{(4)}$ is
$L$-Lipschitz on $[a, b]$, valid for all $N \ge 2$. -/
theorem norm_nodalVec_sub_aveUniqueSol_le_of_lipschitz
    {a b α₁ α₂ β₁ β₂ K : ℝ} (hab : a < b) (hK : 0 ≤ K) {g w : ℝ → ℝ} {L : ℝ≥0}
    (hw : IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w)
    (hL : LipschitzOnWith L (iteratedDerivWithin 4 w (Icc a b)) (Icc a b))
    {N : ℕ} (hN : 2 ≤ N) :
    ‖nodalVec a b N w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖ ≤
      ((31 / 120 : ℝ) * (L : ℝ) * (b - a) ^ 4 * Real.sqrt (b - a)) *
        Real.sqrt (meshStep a b N) := by
  have hw_cd : ContDiffOn ℝ 4 w (Icc a b) := ((isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw).1
  have hstab := norm_sub_le_of_isAVESol hab hK (nodalVec a b N w)
    (isAVESol_aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N)
  have hres : Matrix.toEuclideanLin (beamMatrix N) (nodalVec a b N w) -
      (beamBoundaryVec a b α₁ α₂ β₁ β₂ (pwlContactForce K g) N +
        meshStep a b N ^ 4 • nodalForceVec a b (pwlContactForce K g) N (nodalVec a b N w)) =
      stencilTruncationVec a b N w := by
    rw [toEuclideanLin_beamMatrix_nodalVec_eq hab.le hN hw]; abel
  rw [hres] at hstab
  have htrunc : ‖stencilTruncationVec a b N w‖ ≤
      (62 / 15 : ℝ) * (L : ℝ) * Real.sqrt (b - a) *
        (meshStep a b N ^ 4 * Real.sqrt (meshStep a b N)) :=
    (norm_stencilTruncationVec_le hab hN hw_cd hL).trans_eq (by ring)
  have hh_pos : 0 < meshStep a b N := meshStep_pos hab N
  have hh4_ne : meshStep a b N ^ 4 ≠ 0 := (pow_pos hh_pos 4).ne'
  have hba4_nonneg : 0 ≤ (b - a) ^ 4 := pow_nonneg (sub_pos.mpr hab).le 4
  have hcoeff_nonneg : 0 ≤ (b - a) ^ 4 / (16 * meshStep a b N ^ 4) := by positivity
  calc
    ‖nodalVec a b N w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖
      ≤ ((b - a) ^ 4 / (16 * meshStep a b N ^ 4)) * ‖stencilTruncationVec a b N w‖ := hstab
    _ ≤ ((b - a) ^ 4 / (16 * meshStep a b N ^ 4)) *
          ((62 / 15 : ℝ) * (L : ℝ) * Real.sqrt (b - a) *
            (meshStep a b N ^ 4 * Real.sqrt (meshStep a b N))) :=
        mul_le_mul_of_nonneg_left htrunc hcoeff_nonneg
    _ = ((31 / 120 : ℝ) * (L : ℝ) * (b - a) ^ 4 * Real.sqrt (b - a)) *
          Real.sqrt (meshStep a b N) := by
        field_simp; ring

/-- Euclidean $O(\sqrt{h})$ convergence of the discrete contact AVE solution $\mathcal{W}$ to the
nodal evaluation $\mathcal{W}^{\mathrm{true}}$ of the unique classical solution $w$ to the
piecewise linear unilateral contact beam BVP when $g \in C^1[a, b]$ and $0 \le K$ (for all
$N \ge 2$). -/
theorem exists_norm_nodalVec_sub_aveUniqueSol_le
    {a b α₁ α₂ β₁ β₂ K : ℝ} (hab : a < b) (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ w : ℝ → ℝ,
      IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w ∧
      (∀ w' : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w' →
        EqOn w' w (Icc a b)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        ‖nodalVec a b N w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖ ≤
          C * Real.sqrt (meshStep a b N) := by
  obtain ⟨w, hw⟩ := exists_isBeamBVPSol_pwlContactForce hab hK hg.continuousOn
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_iteratedDerivWithin_four_of_pwlContactForce K hg hw
  refine ⟨w, hw, fun w' hw' ↦ eqOn_of_isBeamBVPSol_pwlContactForce hab hK hw' hw,
    (31 / 120 : ℝ) * (L : ℝ) * (b - a) ^ 4 * Real.sqrt (b - a) + 1, by positivity,
    fun N hN ↦ ?_⟩
  have hle := norm_nodalVec_sub_aveUniqueSol_le_of_lipschitz hab hK hw hL hN
  have hsqrt_nonneg : 0 ≤ Real.sqrt (meshStep a b N) := Real.sqrt_nonneg _
  nlinarith

/-- Euclidean $O(\sqrt{h})$ convergence of the discrete contact AVE solution $\mathcal{W}$ to the
nodal evaluation $\mathcal{W}^{\mathrm{true}}$ of the unique classical solution $w$ across every
positive grid size $N \in \mathbb{N}$ ($1 \le N$) when $g \in C^1[a, b]$ and $0 \le K$. -/
theorem exists_norm_nodalVec_sub_aveUniqueSol_le_for_all_pos
    {a b α₁ α₂ β₁ β₂ K : ℝ} (hab : a < b) (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ w : ℝ → ℝ,
      IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w ∧
      (∀ w' : ℝ → ℝ, IsBeamBVPSol a b α₁ α₂ β₁ β₂ (pwlContactForce K g) w' →
        EqOn w' w (Icc a b)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ‖nodalVec a b N w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g N‖ ≤
          C * Real.sqrt (meshStep a b N) := by
  obtain ⟨w, hw, huniq, C₂, hC₂, hbound₂⟩ :=
    exists_norm_nodalVec_sub_aveUniqueSol_le hab hK hg
  let C₁ : ℝ :=
    ‖nodalVec a b 1 w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g 1‖ / Real.sqrt (meshStep a b 1)
  have hC₁_nonneg : 0 ≤ C₁ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  let C : ℝ := max C₂ C₁ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max C₂ C₁ := le_trans hC₁_nonneg (le_max_right C₂ C₁)
    linarith
  refine ⟨w, hw, huniq, C, hC_pos, fun N hN ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hsqrt1_pos : 0 < Real.sqrt (meshStep a b 1) := Real.sqrt_pos.mpr (meshStep_pos hab 1)
    have h1 : ‖nodalVec a b 1 w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g 1‖ =
        C₁ * Real.sqrt (meshStep a b 1) := by
      dsimp [C₁]; rw [div_mul_cancel₀ _ hsqrt1_pos.ne']
    have hC₁_le : C₁ ≤ C := by
      have : C₁ ≤ max C₂ C₁ := le_max_right C₂ C₁
      linarith
    calc
      ‖nodalVec a b 1 w - aveUniqueSol a b α₁ α₂ β₁ β₂ hK g 1‖
        = C₁ * Real.sqrt (meshStep a b 1) := h1
      _ ≤ C * Real.sqrt (meshStep a b 1) :=
          mul_le_mul_of_nonneg_right hC₁_le hsqrt1_pos.le
  · have hC₂_le : C₂ ≤ C := by
      have : C₂ ≤ max C₂ C₁ := le_max_left C₂ C₁
      linarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (meshStep a b N) := Real.sqrt_nonneg _
    exact (hbound₂ N hN2).trans (mul_le_mul_of_nonneg_right hC₂_le hsqrt_nonneg)

/-! ### 3. Illustrative Vocal-Fold Static Posturing Example -/

/-- Contact surface $g(x) = x / 2$ for the vocal-fold static posturing example on $[0, 1]$. -/
noncomputable def vocalFoldContactSurface (x : ℝ) : ℝ := x / 2

/-- Definitional formula for `vocalFoldContactSurface`. -/
theorem vocalFoldContactSurface_def : vocalFoldContactSurface = fun x ↦ x / 2 := rfl

/-- Pointwise evaluation of `vocalFoldContactSurface`. -/
@[simp, grind =]
theorem vocalFoldContactSurface_apply (x : ℝ) : vocalFoldContactSurface x = x / 2 := rfl

/-- Smoothness ($C^1[0, 1]$) of `vocalFoldContactSurface`. -/
theorem contDiffOn_one_vocalFoldContactSurface :
    ContDiffOn ℝ 1 vocalFoldContactSurface (Icc (0 : ℝ) 1) := by
  have h : vocalFoldContactSurface = fun x : ℝ ↦ x * (1 / 2 : ℝ) := by
    ext x; simp [vocalFoldContactSurface_apply, div_eq_mul_inv]
  rw [h]
  exact ContDiffOn.mul contDiffOn_id contDiffOn_const

/-- Piecewise linear contact force $f(x, y) = -10^4 (y - x / 2)\mathbf{H}(y - x / 2)$ for the
vocal-fold static posturing example. -/
noncomputable def vocalFoldContactForce : ℝ → ℝ → ℝ :=
  pwlContactForce (10 ^ 4) vocalFoldContactSurface

/-- Definitional formula for `vocalFoldContactForce`. -/
theorem vocalFoldContactForce_def :
    vocalFoldContactForce = pwlContactForce (10 ^ 4) vocalFoldContactSurface := rfl

/-- Existence and uniqueness in $C([0, 1], \mathbb{R})$ of the solution to the vocal-fold static
posturing beam BVP. -/
theorem existsUnique_vocalFoldExactSol :
    ∃! w : C(Icc (0 : ℝ) 1, ℝ),
      IsBeamBVPSolOn 0 1 0 0 (-20) (-20) vocalFoldContactForce w :=
  existsUnique_isBeamBVPSolOn_pwlContactForce (a := 0) (b := 1)
    (α₁ := 0) (α₂ := 0) (β₁ := -20) (β₂ := -20) (K := 10 ^ 4)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 10 ^ 4)
    contDiffOn_one_vocalFoldContactSurface.continuousOn

/-- Unique continuous solution $w \in C([0, 1], \mathbb{R})$ to the vocal-fold static posturing
beam BVP $w^{(4)} = -10^4(w - x/2)\mathbf{H}(w - x/2)$, $w(0) = w(1) = 0$,
$w''(0) = w''(1) = -20$. -/
noncomputable def vocalFoldExactSol : C(Icc (0 : ℝ) 1, ℝ) :=
  Classical.choose existsUnique_vocalFoldExactSol

/-- Specification theorem confirming that `vocalFoldExactSol` solves the vocal-fold BVP. -/
theorem isBeamBVPSolOn_vocalFoldExactSol :
    IsBeamBVPSolOn 0 1 0 0 (-20) (-20) vocalFoldContactForce vocalFoldExactSol :=
  (Classical.choose_spec existsUnique_vocalFoldExactSol).1

/-- Uniqueness theorem confirming that any $C([0, 1], \mathbb{R})$ solution to the vocal-fold BVP
equals `vocalFoldExactSol`. -/
theorem eq_vocalFoldExactSol {w : C(Icc (0 : ℝ) 1, ℝ)}
    (hw : IsBeamBVPSolOn 0 1 0 0 (-20) (-20) vocalFoldContactForce w) :
    w = vocalFoldExactSol :=
  (Classical.choose_spec existsUnique_vocalFoldExactSol).2 w hw

/-- Unique discrete AVE solution $\mathcal{W}_N \in \mathbb{R}^N$ for the vocal-fold static
posturing example at mesh size $N \in \mathbb{N}$. -/
noncomputable def vocalFoldDiscreteSol (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  aveUniqueSol 0 1 0 0 (-20) (-20) (by norm_num : (0 : ℝ) ≤ 10 ^ 4) vocalFoldContactSurface N

/-- Definitional formula for `vocalFoldDiscreteSol`. -/
theorem vocalFoldDiscreteSol_def (N : ℕ) :
    vocalFoldDiscreteSol N =
      aveUniqueSol 0 1 0 0 (-20) (-20) (by norm_num : (0 : ℝ) ≤ 10 ^ 4)
        vocalFoldContactSurface N := rfl

/-- Exact contraction factor $\mathcal{C} = 10^4 / (10^4 + 32) = 625 / 627 < 1$ for the vocal-fold
static posturing fixed-point iteration independent of $N$. -/
theorem vocalFoldContractionFactor_eq :
    aveContractionFactor 0 1 (10 ^ 4) = 625 / 627 := by
  rw [aveContractionFactor_def]; norm_num

/-- Global convergence and explicit geometric error decay from the zero initial guess $W^0 = 0$
for the vocal-fold static posturing AVE iterations at any grid size $N$. -/
theorem tendsto_vocalFold_iter_and_norm_sub_le (N : ℕ) :
    Filter.Tendsto
        (fun j : ℕ ↦ (aveIterOp 0 1 0 0 (-20) (-20) (10 ^ 4) vocalFoldContactSurface N)^[j] 0)
        Filter.atTop (nhds (vocalFoldDiscreteSol N)) ∧
      ∀ j : ℕ,
        ‖(aveIterOp 0 1 0 0 (-20) (-20) (10 ^ 4) vocalFoldContactSurface N)^[j] 0 -
            vocalFoldDiscreteSol N‖ ≤
          (625 / 627 : ℝ) ^ j * (627 / 2 : ℝ) *
            ‖aveIterOp 0 1 0 0 (-20) (-20) (10 ^ 4) vocalFoldContactSurface N 0‖ := by
  have hmain := tendsto_aveIter_and_norm_sub_le 0 1 0 0 (-20) (-20)
    (by norm_num : (0 : ℝ) ≤ 10 ^ 4) vocalFoldContactSurface N 0
  refine ⟨hmain.1, fun j ↦ ?_⟩
  have hle := hmain.2 j
  rw [vocalFoldContractionFactor_eq, sub_zero] at hle
  have hconst : (625 / 627 : ℝ) ^ j * (1 / (1 - (625 / 627 : ℝ))) =
      (625 / 627 : ℝ) ^ j * (627 / 2 : ℝ) := by norm_num
  rwa [hconst] at hle

/-- Mesh-independent $O(1 / \sqrt{N + 1})$ convergence of `vocalFoldDiscreteSol N` to the nodal
values of the unique classical solution $w$ to the vocal-fold static posturing BVP across all
$N \ge 1$ (including $N \in \{10, 20, 50, 100\}$). -/
theorem exists_vocalFold_convergence :
    ∃ w : ℝ → ℝ,
      IsBeamBVPSol 0 1 0 0 (-20) (-20) vocalFoldContactForce w ∧
      (Icc (0 : ℝ) 1).domRestrict w = (vocalFoldExactSol : Icc (0 : ℝ) 1 → ℝ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ‖nodalVec 0 1 N w - vocalFoldDiscreteSol N‖ ≤ C * Real.sqrt (1 / ((N : ℝ) + 1)) := by
  obtain ⟨w, hw, _, C, hC, hbound⟩ :=
    exists_norm_nodalVec_sub_aveUniqueSol_le_for_all_pos
      (a := 0) (b := 1) (α₁ := 0) (α₂ := 0) (β₁ := -20) (β₂ := -20) (K := 10 ^ 4)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 10 ^ 4)
      contDiffOn_one_vocalFoldContactSurface
  have hw_cd : ContinuousOn w (Icc (0 : ℝ) 1) :=
    (((isBeamBVPSol_iff _ _ _ _ _ _ _ _).mp hw).1).continuousOn
  have hw_eq : (Icc (0 : ℝ) 1).domRestrict w = (vocalFoldExactSol : Icc (0 : ℝ) 1 → ℝ) := by
    let wC : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨(Icc (0 : ℝ) 1).domRestrict w, continuousOn_iff_continuous_domRestrict.mp hw_cd⟩
    have hwC : IsBeamBVPSolOn 0 1 0 0 (-20) (-20) vocalFoldContactForce wC :=
      (isBeamBVPSolOn_iff _ _ _ _ _ _ _ _).mpr ⟨w, fun _ ↦ rfl, hw⟩
    exact congrArg DFunLike.coe (eq_vocalFoldExactSol hwC)
  refine ⟨w, hw, hw_eq, C, hC, fun N hN ↦ ?_⟩
  have hle := hbound N hN
  rw [← vocalFoldDiscreteSol_def, meshStep_def, sub_zero] at hle
  exact hle

end Papers.arxiv_2307_02597
