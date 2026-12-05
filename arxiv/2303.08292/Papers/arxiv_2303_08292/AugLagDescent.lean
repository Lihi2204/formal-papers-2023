module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Breckling, Malena I. Español, Victoria
   Uribe, Chrisitan Bobmara, Jordan Pillow, Brandon Baldonado, "Box-Constrained $L_1/L_2$
   Minimization in Single-View Tomographic Reconstruction", arXiv:2303.08292,
   https://arxiv.org/abs/2303.08292v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08292.AdmmAlgorithms

/-!
# Coercivity, Outer KKT Optimality, and Augmented Lagrangian Descent for Box-$L_1/L_2$ ADMM

This module develops the Lyapunov and variational machinery underlying Section 2.2 of Breckling
et al. (`arXiv:2303.08292`):
1. **Quadratic coercivity modulus**: `quadEnergyUnit` and
   `exists_coercivity_const_of_ker_inf_eq_bot`, producing a penalty-independent coercivity
   constant $\mu_1 > 0$ for
   $v \mapsto \frac{\lambda}{2}\|Av\|_2^2 + \frac{\rho_2}{2}\|\nabla v\|_2^2$ across all
   $\rho_2 \ge 1$ whenever $\lambda > 0$ and $\ker A \cap \ker \nabla = \{0\}$.
2. **Outer subproblem KKT & trajectory specification**: `IsOuterSubproblemOptimal`, the inner-loop
   fixed-point bridge `isOuterSubproblemOptimal_of_l1L2InnerStep_eq_self`, `IsBoxL1L2OuterSeq`,
   and the augmented Lagrangian `boxL1L2AugLag`.
3. **Augmented Lagrangian descent & residual vanishing**: `u_subproblem_auglag_descent`,
   `h_subproblem_auglag_descent`, `dual_b2_lipschitz_bound`, and
   `auglag_sufficient_descent_and_tendsto` proving $\Delta u_k \to 0$, $\Delta \mathbf{h}_k \to 0$,
   and $\nabla u_{k+1} - \mathbf{h}_{k+1} \to 0$ for sufficiently large $\rho_2$.

## Main declarations

- `quadEnergyUnit`, `exists_coercivity_const_of_ker_inf_eq_bot`: uniform quadratic coercivity under
  $\ker A \cap \ker \nabla = \{0\}$.
- `IsOuterSubproblemOptimal`, `isOuterSubproblemOptimal_of_l1L2InnerStep_eq_self`: KKT optimality of
  the outer $u$-subproblem and bridge from inner ADMM fixed points.
- `IsBoxL1L2OuterSeq`, `boxL1L2AugLag`: outer ADMM trajectory specification and Lyapunov potential.
- `boxGradL1Bound`, `u_subproblem_auglag_descent`, `h_subproblem_auglag_descent`,
  `dual_b2_lipschitz_bound`, `auglag_sufficient_descent_and_tendsto`: block descent, dual
  Lipschitz control, and summability of consecutive steps and splitting residuals.

## Source correspondence

From `ex_article.tex`:
- Section 2.2, `\label{alg:box}` and convergence theorem (lines 159–198):
  `quadEnergyUnit`, `exists_coercivity_const_of_ker_inf_eq_bot`, `IsOuterSubproblemOptimal`,
  `isOuterSubproblemOptimal_of_l1L2InnerStep_eq_self`, `IsBoxL1L2OuterSeq`, `boxL1L2AugLag`,
  `u_subproblem_auglag_descent`, `h_subproblem_auglag_descent`, `dual_b2_lipschitz_bound`,
  `auglag_sufficient_descent_and_tendsto`.

## Formalization Notes

None (inherits the index-notation corrections on `\label{alg:box}` documented in
`Papers/arxiv_2303_08292/AdmmAlgorithms.lean`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2303_08292

/-! ### 1. Coercivity Modulus under $\ker A \cap \ker \nabla = \{0\}$ -/

section Coercivity

/-- Unit-penalty quadratic energy
$v \mapsto \frac{\lambda}{2}\|Av\|_2^2 + \frac{1}{2}\|\nabla v\|_2^2$. -/
noncomputable def quadEnergyUnit {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin n × Fin m)) : ℝ :=
  (lam / 2) * ‖A v‖ ^ 2 + (1 / 2 : ℝ) * ‖grad2D n m v‖ ^ 2

/-- Nonnegativity of `quadEnergyUnit` when $\lambda \ge 0$. -/
lemma quadEnergyUnit_nonneg {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam : ℝ} (hlam : 0 ≤ lam)
    (v : EuclideanSpace ℝ (Fin n × Fin m)) :
    0 ≤ quadEnergyUnit A lam v := by
  rw [quadEnergyUnit]; positivity

/-- Strict positivity of `quadEnergyUnit` for every nonzero $v$ when $\lambda > 0$ and
$\ker A \cap \ker \nabla = \{0\}$. -/
lemma quadEnergyUnit_pos_of_ne_zero {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap = ⊥)
    {v : EuclideanSpace ℝ (Fin n × Fin m)} (hv : v ≠ 0) :
    0 < quadEnergyUnit A lam v := by
  by_contra hle
  push Not at hle
  have hnn := quadEnergyUnit_nonneg A hlam.le v
  have h0 : quadEnergyUnit A lam v = 0 := le_antisymm hle hnn
  rw [quadEnergyUnit] at h0
  have hA0 : (lam / 2) * ‖A v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖grad2D n m v‖]
  have hg0 : (1 / 2 : ℝ) * ‖grad2D n m v‖ ^ 2 = 0 := by linarith
  have hAv : A v = 0 := by
    have hsq : ‖A v‖ ^ 2 = 0 := (mul_eq_zero.mp hA0).resolve_left (by positivity)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hgv : grad2D n m v = 0 := by
    have hsq : ‖grad2D n m v‖ ^ 2 = 0 := (mul_eq_zero.mp hg0).resolve_left (by norm_num)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hv_mem : v ∈ LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap :=
    ⟨LinearMap.mem_ker.mpr hAv, LinearMap.mem_ker.mpr hgv⟩
  rw [hker, Submodule.mem_bot] at hv_mem
  exact hv hv_mem

/-- Existence of a uniform coercivity constant $\mu_1 > 0$ (independent of $\rho_2 \ge 1$) such
that $(\mu_1 / 2)\|v\|_2^2 \le \frac{\lambda}{2}\|Av\|_2^2 + \frac{\rho_2}{2}\|\nabla v\|_2^2$
for all $v \in \mathbb{R}^{n \times m}$ when $\lambda > 0$ and
$\ker A \cap \ker \nabla = \{0\}$. -/
theorem exists_coercivity_const_of_ker_inf_eq_bot {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker A.toLinearMap ⊓ LinearMap.ker (grad2DCLM n m).toLinearMap = ⊥) :
    ∃ mu1 : ℝ, 0 < mu1 ∧ ∀ {rho2 : ℝ}, 1 ≤ rho2 →
      ∀ v : EuclideanSpace ℝ (Fin n × Fin m),
        (mu1 / 2) * ‖v‖ ^ 2 ≤ (lam / 2) * ‖A v‖ ^ 2 + (rho2 / 2) * ‖grad2D n m v‖ ^ 2 := by
  by_cases hne : Nonempty (Fin n × Fin m)
  · have : Nonempty (Fin n × Fin m) := hne
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (quadEnergyUnit A lam) := by
      unfold quadEnergyUnit
      fun_prop
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1).exists_isMinOn
        hsphere_ne hcont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have hm₀_pos : 0 < quadEnergyUnit A lam v₀ :=
      quadEnergyUnit_pos_of_ne_zero A hlam hker hv₀_ne
    refine ⟨2 * quadEnergyUnit A lam v₀, by positivity, fun {rho2} hrho2 v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin n × Fin m) := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin m)) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
      have hw_le : quadEnergyUnit A lam v₀ ≤ quadEnergyUnit A lam w := hv₀_min hw_mem
      have hw_scale : quadEnergyUnit A lam w = (‖v‖ ^ 2)⁻¹ * quadEnergyUnit A lam v := by
        simp only [quadEnergyUnit, w, map_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hnv_pos.le)]
        field_simp [hnv_pos.ne']
      have hunit : quadEnergyUnit A lam v₀ * ‖v‖ ^ 2 ≤ quadEnergyUnit A lam v := by
        rw [hw_scale] at hw_le
        have hmul := mul_le_mul_of_nonneg_right hw_le (sq_nonneg ‖v‖)
        rw [mul_comm ((‖v‖ ^ 2)⁻¹), inv_mul_cancel_right₀ (pow_ne_zero 2 hnv_pos.ne')] at hmul
        exact hmul
      have hrho_le : quadEnergyUnit A lam v ≤
          (lam / 2) * ‖A v‖ ^ 2 + (rho2 / 2) * ‖grad2D n m v‖ ^ 2 := by
        rw [quadEnergyUnit]
        nlinarith [sq_nonneg ‖grad2D n m v‖]
      linarith [show (2 * quadEnergyUnit A lam v₀ / 2) * ‖v‖ ^ 2 =
        quadEnergyUnit A lam v₀ * ‖v‖ ^ 2 by ring]
  · refine ⟨1, zero_lt_one, fun {rho2} hrho2 v ↦ ?_⟩
    have hv0 : v = 0 := by
      ext idx
      exact False.elim (hne ⟨idx⟩)
    simp [hv0]

end Coercivity

/-! ### 2. Inner Subproblem Optimality and Outer ADMM Trajectory -/

section OuterTrajectory

/-- First-order KKT optimality condition for the outer $u$-subproblem
$u^+ \in \arg\min_{w \in [\alpha, \beta]^{nm}} \left\{ \frac{\|\nabla w\|_1}{\|\mathbf{h}\|_2} +
\frac{\lambda}{2}\|Aw - d\|_2^2 + \frac{\rho_2}{2}\|\nabla w - \mathbf{h} + \mathbf{b}_2\|_2^2
\right\}$. -/
def IsOuterSubproblemOptimal {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β lam rho2 : ℝ)
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    (uNext : EuclideanSpace ℝ (Fin n × Fin m)) : Prop :=
  uNext ∈ boxSet α β ∧
    ∃ g1 g3 : EuclideanSpace ℝ (Fin n × Fin m),
      lam • A.adjoint (A uNext - d) +
          rho2 • grad2DAdj n m (grad2D n m uNext - h + b2) + g1 + g3 = 0 ∧
        (∀ w : EuclideanSpace ℝ (Fin n × Fin m),
          ⟪g1, w - uNext⟫_ℝ ≤
            (EuclideanSpace.l1Norm (grad2D n m w) -
              EuclideanSpace.l1Norm (grad2D n m uNext)) / ‖h‖) ∧
        (∀ w ∈ boxSet α β, ⟪g3, w - uNext⟫_ℝ ≤ 0)

/-- Any fixed point $s = (u^+, \mathbf{d}^+, v^+, \mathbf{b}_1^+, e^+)$ of the inner ADMM
iteration `l1L2InnerStep` (with $\|\mathbf{h}\|_2 > 0$, $\lambda \ge 0$, $\rho_1 > 0$,
$\rho_2 \ge 0$, $\rho_3 > 0$, and $\alpha \le \beta$) satisfies `IsOuterSubproblemOptimal` with
multipliers $g_1 = \rho_1 \nabla^* \mathbf{b}_1^+$ and $g_3 = \rho_3 e^+$. -/
theorem isOuterSubproblemOptimal_of_l1L2InnerStep_eq_self {n m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) {α β : ℝ} (hαβ : α ≤ β)
    {lam rho1 rho2 rho3 : ℝ} (hlam : 0 ≤ lam) (hrho1 : 0 < rho1) (hrho2 : 0 ≤ rho2)
    (hrho3 : 0 < rho3)
    {h : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)} (hh : 0 < ‖h‖)
    (b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2))
    {s : BoxL1L2InnerState n m}
    (hfp : l1L2InnerStep A d α β hlam hrho1.le hrho2 hrho3 h b2 s = s) :
    IsOuterSubproblemOptimal A d α β lam rho2 h b2 s.1 := by
  rcases s with ⟨u, dVar, v, b1, e⟩
  have hu_eq : (l1L2InnerEquiv A hlam (add_nonneg hrho1.le hrho2) hrho3).symm
      (lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
        rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e)) = u :=
    congrArg Prod.fst hfp
  have hd_eq : EuclideanSpace.softThreshold ((rho1 * ‖h‖)⁻¹) (grad2D n m u + b1) = dVar := by
    have h1 := congrArg (fun x ↦ x.2.1) hfp
    rw [l1L2InnerStep_apply] at h1
    dsimp only at h1
    rw [hu_eq] at h1
    exact h1
  have hv_eq : boxProj α β (u + e) = v := by
    have h1 := congrArg (fun x ↦ x.2.2.1) hfp
    rw [l1L2InnerStep_apply] at h1
    dsimp only at h1
    rw [hu_eq] at h1
    exact h1
  have hb1_eq : b1 + grad2D n m u - dVar = b1 := by
    have h1 := congrArg (fun x ↦ x.2.2.2.1) hfp
    rw [l1L2InnerStep_apply] at h1
    dsimp only at h1
    rw [hu_eq, hd_eq] at h1
    exact h1
  have he_eq : e + u - v = e := by
    have h1 := congrArg (fun x ↦ x.2.2.2.2) hfp
    rw [l1L2InnerStep_apply] at h1
    dsimp only at h1
    rw [hu_eq, hv_eq] at h1
    exact h1
  have huv : v = u := by
    have h1 : e + u - v - e = u - v := by abel
    rw [he_eq, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have hdg : dVar = grad2D n m u := by
    have h1 : b1 + grad2D n m u - dVar - b1 = grad2D n m u - dVar := by abel
    rw [hb1_eq, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have hbox : boxProj α β (u + e) = u := hv_eq.trans huv
  have hu_mem : u ∈ boxSet α β := by rw [← hbox]; exact boxProj_mem_boxSet hαβ _
  have hnorm_cone := (boxProj_add_eq_self_iff_mem_frechetNormalCone hαβ u e).mp hbox
  have he_var : ∀ w ∈ boxSet α β, ⟪e, w - u⟫_ℝ ≤ 0 :=
    (innerSL_mem_frechetNormalCone_boxSet_iff.mp hnorm_cone).2
  have hsoft : grad2D n m u = EuclideanSpace.softThreshold ((rho1 * ‖h‖)⁻¹) (grad2D n m u + b1) :=
    (hd_eq.trans hdg).symm
  have hprox := (proximal_l1Norm_le_forall_iff_eq_softThreshold
    (inv_nonneg.mpr (mul_nonneg hrho1.le hh.le)) (grad2D n m u + b1) (grad2D n m u)).mpr hsoft
  have hlin : l1L2InnerOp A lam rho1 rho2 rho3 u =
      lam • A.adjoint d + rho1 • grad2DAdj n m (dVar - b1) +
        rho2 • grad2DAdj n m (h - b2) + rho3 • (v - e) :=
    ((l1L2InnerEquiv A hlam (add_nonneg hrho1.le hrho2) hrho3).symm_apply_eq.mp hu_eq).symm
  rw [l1L2InnerOp_apply, laplacian2D_apply, hdg, huv] at hlin
  have hkkt : lam • A.adjoint (A u - d) +
      rho2 • grad2DAdj n m (grad2D n m u - h + b2) +
      rho1 • grad2DAdj n m b1 + rho3 • e = 0 := by
    have hsub : (lam • A.adjoint (A u) - (rho1 + rho2) • -grad2DAdj n m (grad2D n m u) + rho3 • u) -
        (lam • A.adjoint d + rho1 • grad2DAdj n m (grad2D n m u - b1) +
          rho2 • grad2DAdj n m (h - b2) + rho3 • (u - e)) = 0 :=
      sub_eq_zero.mpr hlin
    simp only [map_sub, smul_sub, add_smul, smul_neg, sub_neg_eq_add] at hsub
    have heq : (lam • A.adjoint (A u) +
          (rho1 • grad2DAdj n m (grad2D n m u) + rho2 • grad2DAdj n m (grad2D n m u)) + rho3 • u) -
        (lam • A.adjoint d + (rho1 • grad2DAdj n m (grad2D n m u) - rho1 • grad2DAdj n m b1) +
          (rho2 • grad2DAdj n m h - rho2 • grad2DAdj n m b2) + (rho3 • u - rho3 • e)) =
        lam • A.adjoint (A u - d) +
          rho2 • grad2DAdj n m (grad2D n m u - h + b2) +
          rho1 • grad2DAdj n m b1 + rho3 • e := by
      simp only [map_sub, map_add, smul_sub, smul_add]; abel
    rw [← heq]; exact hsub
  refine ⟨hu_mem, rho1 • grad2DAdj n m b1, rho3 • e, hkkt, ?_, ?_⟩
  · intro w
    rw [inner_smul_left, conj_trivial, inner_grad2DAdj_left]
    set ip := ⟪b1, grad2D n m (w - u)⟫_ℝ
    set Lw := EuclideanSpace.l1Norm (grad2D n m w)
    set Lu := EuclideanSpace.l1Norm (grad2D n m u)
    set C0 : ℝ := (rho1 / 2) * ‖grad2D n m (w - u)‖ ^ 2
    have hC0 : 0 ≤ C0 := by positivity
    have hstep : ∀ t : ℝ, 0 < t → t < 1 → rho1 * ip ≤ (Lw - Lu) / ‖h‖ + t * C0 := by
      intro t ht0 ht1
      let zt := (1 - t) • grad2D n m u + t • grad2D n m w
      have hle := hprox zt
      have h1 : ‖(grad2D n m u + b1) - grad2D n m u‖ ^ 2 = ‖b1‖ ^ 2 := by
        rw [add_sub_cancel_left]
      have h2 : ‖(grad2D n m u + b1) - zt‖ ^ 2 =
          ‖b1‖ ^ 2 - 2 * t * ip + t ^ 2 * ‖grad2D n m (w - u)‖ ^ 2 := by
        have hs : (grad2D n m u + b1) - zt = b1 - t • grad2D n m (w - u) := by
          dsimp only [zt]; rw [map_sub, smul_sub, sub_smul, one_smul]; abel
        rw [hs, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
        dsimp only [ip]; ring
      have hl1 : EuclideanSpace.l1Norm zt ≤ (1 - t) * Lu + t * Lw := by
        dsimp only [zt, Lu, Lw]
        calc EuclideanSpace.l1Norm ((1 - t) • grad2D n m u + t • grad2D n m w)
            ≤ EuclideanSpace.l1Norm ((1 - t) • grad2D n m u) +
                EuclideanSpace.l1Norm (t • grad2D n m w) :=
              EuclideanSpace.l1Norm_add_le _ _
          _ = |1 - t| * EuclideanSpace.l1Norm (grad2D n m u) +
                |t| * EuclideanSpace.l1Norm (grad2D n m w) := by
              rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul]
          _ = (1 - t) * EuclideanSpace.l1Norm (grad2D n m u) +
                t * EuclideanSpace.l1Norm (grad2D n m w) := by
              rw [abs_of_pos (sub_pos.mpr ht1), abs_of_pos ht0]
      rw [h1, h2] at hle
      have hscale := mul_le_mul_of_nonneg_left hle hrho1.le
      simp only [mul_add, ← mul_assoc, ← div_eq_inv_mul] at hscale
      have hdiv_Lu : rho1 * (Lu / (rho1 * ‖h‖)) = Lu / ‖h‖ := by
        field_simp [hrho1.ne', hh.ne']
      have hdiv_zt : rho1 * (zt.l1Norm / (rho1 * ‖h‖)) = zt.l1Norm / ‖h‖ := by
        field_simp [hrho1.ne', hh.ne']
      rw [hdiv_Lu, hdiv_zt] at hscale
      have hcomb : t * (rho1 * ip) ≤ t * ((Lw - Lu) / ‖h‖ + t * C0) := by
        have hlin : rho1 * (1 / 2) * (‖b1‖ ^ 2 - 2 * t * ip + t ^ 2 * ‖grad2D n m (w - u)‖ ^ 2) =
            rho1 * (1 / 2) * ‖b1‖ ^ 2 - t * (rho1 * ip) + t * (t * C0) := by
          dsimp only [C0]; ring
        have hlin2 : ((1 - t) * Lu + t * Lw) / ‖h‖ = Lu / ‖h‖ + t * ((Lw - Lu) / ‖h‖) := by
          ring
        have hlin3 : t * ((Lw - Lu) / ‖h‖ + t * C0) =
            t * ((Lw - Lu) / ‖h‖) + t * (t * C0) := by ring
        have hdiv_hl1 : zt.l1Norm / ‖h‖ ≤ ((1 - t) * Lu + t * Lw) / ‖h‖ :=
          div_le_div_of_nonneg_right hl1 hh.le
        linarith only [hscale, hdiv_hl1, hlin, hlin2, hlin3]
      exact le_of_mul_le_mul_left hcomb ht0
    by_contra hlt
    push Not at hlt
    set eps := rho1 * ip - (Lw - Lu) / ‖h‖
    have heps : 0 < eps := sub_pos.mpr hlt
    set t := min (1 / 2 : ℝ) (eps / (2 * C0 + 2))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos heps (by linarith))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbound := hstep t ht0 ht1
    have ht_le : t ≤ eps / (2 * C0 + 2) := min_le_right _ _
    have htC0 : t * C0 < eps := by
      have hmul : t * (2 * C0 + 2) ≤ eps := (le_div_iff₀ (by linarith)).mp ht_le
      nlinarith
    linarith only [hbound, htC0]
  · intro w hw
    rw [inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hrho3.le (he_var w hw)

/-- Specification of an outer ADMM sequence $(u^{(k)}, \mathbf{h}^{(k)}, \mathbf{b}_2^{(k)})$
for box-constrained $L_1/L_2$ minimization. -/
structure IsBoxL1L2OuterSeq {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β lam rho2 : ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin n × Fin m))
    (h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)) : Prop where
  /-- Outer $u$-subproblem KKT optimality at step $k$. -/
  u_opt : ∀ k, IsOuterSubproblemOptimal A d α β lam rho2 (h k) (b2 k) (u (k + 1))
  /-- Outer $\mathbf{h}$-subproblem update rule at step $k$. -/
  h_upd : ∀ k, IsAlg1HUpdate (EuclideanSpace.l1Norm (grad2D n m (u (k + 1)))) rho2
    (grad2D n m (u (k + 1)) + b2 k) (h (k + 1))
  /-- Outer dual multiplier $\mathbf{b}_2$-update at step $k$. -/
  b2_upd : ∀ k, b2 (k + 1) = b2 k + grad2D n m (u (k + 1)) - h (k + 1)

/-- Augmented Lagrangian Lyapunov potential
$\mathcal{L}_{\rho_2}(u, \mathbf{h}, \mathbf{b}_2) = \frac{\|\nabla u\|_1}{\|\mathbf{h}\|_2} +
\frac{\lambda}{2}\|Au - d\|_2^2 + \frac{\rho_2}{2}\|\nabla u - \mathbf{h} + \mathbf{b}_2\|_2^2 -
\frac{\rho_2}{2}\|\mathbf{b}_2\|_2^2$. -/
noncomputable def boxL1L2AugLag {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (lam rho2 : ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin m))
    (h b2 : EuclideanSpace ℝ (Fin n × Fin m × Fin 2)) : ℝ :=
  EuclideanSpace.l1Norm (grad2D n m u) / ‖h‖ +
    (lam / 2) * ‖A u - d‖ ^ 2 +
    (rho2 / 2) * ‖grad2D n m u - h + b2‖ ^ 2 -
    (rho2 / 2) * ‖b2‖ ^ 2

end OuterTrajectory

/-! ### 3. Augmented Lagrangian Descent, Dual Lipschitz Bound & Summability -/

section LyapunovDescent

/-- Norm bound $\|\nabla u\|_1 \le \sqrt{2nm}\,\|\nabla\|\,\|u\|_2$. -/
lemma l1Norm_grad2D_le_const (n m : ℕ) (u : EuclideanSpace ℝ (Fin n × Fin m)) :
    EuclideanSpace.l1Norm (grad2D n m u) ≤
      Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖u‖ := by
  have h1 : EuclideanSpace.l1Norm (grad2D n m u) ≤
      Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2D n m u‖ := by
    rw [EuclideanSpace.l1Norm_def]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Fin n × Fin m × Fin 2 ↦ (1 : ℝ)) (fun i ↦ |grad2D n m u i|)
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_pow,
      sq_abs] at hcs
    have hnorm : Real.sqrt (∑ i : Fin n × Fin m × Fin 2, grad2D n m u i ^ 2) =
        ‖grad2D n m u‖ := by
      rw [EuclideanSpace.norm_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rwa [hnorm] at hcs
  calc EuclideanSpace.l1Norm (grad2D n m u)
      ≤ Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2D n m u‖ := h1
    _ ≤ Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * (‖grad2DCLM n m‖ * ‖u‖) := by
        gcongr; exact (grad2DCLM n m).le_opNorm u
    _ = Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖u‖ := by ring

/-- Euclidean norm bound on `boxSet α β`. -/
lemma norm_le_of_mem_boxSet {n m : ℕ} {α β : ℝ}
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    ‖u‖ ≤ Real.sqrt (Fintype.card (Fin n × Fin m)) * max |α| |β| := by
  have hsq : ‖u‖ ^ 2 ≤ (Fintype.card (Fin n × Fin m) : ℝ) * max |α| |β| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n × Fin m, ‖u i‖ ^ 2
        ≤ ∑ _i : Fin n × Fin m, max |α| |β| ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hmem := hu i
          have habs : |u i| ≤ max |α| |β| := by
            rcases le_total 0 (u i) with h0 | h0
            · rw [abs_of_nonneg h0]
              exact le_trans hmem.2 (le_trans (le_abs_self β) (le_max_right _ _))
            · rw [abs_of_nonpos h0]
              have hneg : -u i ≤ -α := neg_le_neg hmem.1
              exact le_trans hneg (le_trans (neg_le_abs α) (le_max_left _ _))
          rw [← sq_abs (u i)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (Fintype.card (Fin n × Fin m) : ℝ) * max |α| |β| ^ 2 := by simp
  have hnn : 0 ≤ Real.sqrt (Fintype.card (Fin n × Fin m)) * max |α| |β| := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hnn).mp ?_
  calc ‖u‖ ^ 2 ≤ (Fintype.card (Fin n × Fin m) : ℝ) * max |α| |β| ^ 2 := hsq
    _ = (Real.sqrt (Fintype.card (Fin n × Fin m)) * max |α| |β|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Uniform upper bound $A_{\max}$ on $\|\nabla u\|_1$ over $u \in \text{boxSet}\ \alpha\ \beta$. -/
noncomputable def boxGradL1Bound (n m : ℕ) (α β : ℝ) : ℝ :=
  Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ *
    (Real.sqrt (Fintype.card (Fin n × Fin m)) * max |α| |β|)

/-- Nonnegativity of `boxGradL1Bound`. -/
lemma boxGradL1Bound_nonneg (n m : ℕ) (α β : ℝ) : 0 ≤ boxGradL1Bound n m α β := by
  rw [boxGradL1Bound]; positivity

/-- Upper bound $\|\nabla u\|_1 \le A_{\max}$ for every $u \in \text{boxSet}\ \alpha\ \beta$. -/
lemma l1Norm_grad2D_le_boxGradL1Bound {n m : ℕ} {α β : ℝ}
    {u : EuclideanSpace ℝ (Fin n × Fin m)} (hu : u ∈ boxSet α β) :
    EuclideanSpace.l1Norm (grad2D n m u) ≤ boxGradL1Bound n m α β := by
  calc EuclideanSpace.l1Norm (grad2D n m u)
      ≤ Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖u‖ :=
        l1Norm_grad2D_le_const n m u
    _ ≤ boxGradL1Bound n m α β := by
        rw [boxGradL1Bound]; gcongr; exact norm_le_of_mem_boxSet hu

/-- Descent of the augmented Lagrangian in the $u$-update:
$\mathcal{L}_{\rho_2}(u^{(k+1)}, \mathbf{h}^{(k)}, \mathbf{b}_2^{(k)}) +
\frac{\mu_1}{2}\|u^{(k+1)} - u^{(k)}\|_2^2 \le
\mathcal{L}_{\rho_2}(u^{(k)}, \mathbf{h}^{(k)}, \mathbf{b}_2^{(k)})$ for $k \ge 1$. -/
lemma u_subproblem_auglag_descent {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam rho2 mu1 : ℝ}
    (hcoerc : ∀ v : EuclideanSpace ℝ (Fin n × Fin m),
      (mu1 / 2) * ‖v‖ ^ 2 ≤ (lam / 2) * ‖A v‖ ^ 2 + (rho2 / 2) * ‖grad2D n m v‖ ^ 2)
    {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
    {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)}
    (hseq : IsBoxL1L2OuterSeq A d α β lam rho2 u h b2)
    {c : ℝ} (hc : 0 < c) (hh_lb : ∀ k, c ≤ ‖h k‖)
    {k : ℕ} (hk : 1 ≤ k) :
    boxL1L2AugLag A d lam rho2 (u (k + 1)) (h k) (b2 k) +
      (mu1 / 2) * ‖u (k + 1) - u k‖ ^ 2 ≤
      boxL1L2AugLag A d lam rho2 (u k) (h k) (b2 k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have huk_mem : u (k' + 1) ∈ boxSet α β := (hseq.u_opt k').1
  obtain ⟨_, g1, g3, hkkt, hg1, hg3⟩ := hseq.u_opt (k' + 1)
  set uNext := u (k' + 1 + 1)
  set uCur := u (k' + 1)
  set hkVec := h (k' + 1)
  set b2k := b2 (k' + 1)
  have hhk_pos : 0 < ‖hkVec‖ := lt_of_lt_of_le hc (hh_lb (k' + 1))
  have hA_diff : (lam / 2) * ‖A uCur - d‖ ^ 2 - (lam / 2) * ‖A uNext - d‖ ^ 2 =
      lam * ⟪A.adjoint (A uNext - d), uCur - uNext⟫_ℝ + (lam / 2) * ‖A (uCur - uNext)‖ ^ 2 := by
    have hs : A uCur - d = (A uNext - d) + A (uCur - uNext) := by rw [map_sub]; abel
    rw [hs, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]; ring
  have hg_diff : (rho2 / 2) * ‖grad2D n m uCur - hkVec + b2k‖ ^ 2 -
      (rho2 / 2) * ‖grad2D n m uNext - hkVec + b2k‖ ^ 2 =
      rho2 * ⟪grad2DAdj n m (grad2D n m uNext - hkVec + b2k), uCur - uNext⟫_ℝ +
        (rho2 / 2) * ‖grad2D n m (uCur - uNext)‖ ^ 2 := by
    have hs : grad2D n m uCur - hkVec + b2k =
        (grad2D n m uNext - hkVec + b2k) + grad2D n m (uCur - uNext) := by
      rw [map_sub]; abel
    rw [hs, norm_add_sq_real, inner_grad2DAdj_left]; ring
  have hkkt_inner : ⟪lam • A.adjoint (A uNext - d) +
      rho2 • grad2DAdj n m (grad2D n m uNext - hkVec + b2k) + g1 + g3, uCur - uNext⟫_ℝ = 0 := by
    rw [hkkt, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, conj_trivial] at hkkt_inner
  have hg1_le := hg1 uCur
  rw [sub_div] at hg1_le
  have hg3_le := hg3 uCur huk_mem
  have hco := hcoerc (uCur - uNext)
  rw [norm_sub_rev uCur uNext] at hco
  rw [boxL1L2AugLag, boxL1L2AugLag]
  linarith [hA_diff, hg_diff, hkkt_inner, hg1_le, hg3_le, hco]

private lemma inv_norm_sub_inv_norm_add_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) {h h' : E}
    (hh : c ≤ ‖h‖) (hh' : c ≤ ‖h'‖) :
    1 / ‖h'‖ - 1 / ‖h‖ + ⟪h', h' - h⟫_ℝ / ‖h'‖ ^ 3 ≤ ‖h' - h‖ ^ 2 / c ^ 3 := by
  set r := ‖h'‖
  set s := ‖h‖
  have hr : 0 < r := lt_of_lt_of_le hc hh'
  have hs : 0 < s := lt_of_lt_of_le hc hh
  have hs2 : s ^ 2 = r ^ 2 - 2 * ⟪h', h' - h⟫_ℝ + ‖h' - h‖ ^ 2 := by
    have hsplit : h = h' - (h' - h) := (sub_sub_cancel h' h).symm
    change ‖h‖ ^ 2 = ‖h'‖ ^ 2 - 2 * ⟪h', h' - h⟫_ℝ + ‖h' - h‖ ^ 2
    conv_lhs => rw [hsplit]
    rw [norm_sub_sq_real]
  have hip : ⟪h', h' - h⟫_ℝ = (r ^ 2 - s ^ 2 + ‖h' - h‖ ^ 2) / 2 := by linarith
  have hid : 1 / r - 1 / s + ⟪h', h' - h⟫_ℝ / r ^ 3 =
      ‖h' - h‖ ^ 2 / (2 * r ^ 3) - (r - s) ^ 2 * (2 * r + s) / (2 * r ^ 3 * s) := by
    rw [hip]
    field_simp [hr.ne', hs.ne']
    ring
  have hrem_nn : 0 ≤ (r - s) ^ 2 * (2 * r + s) / (2 * r ^ 3 * s) := by positivity
  have hc3_le : c ^ 3 ≤ 2 * r ^ 3 := by
    have hc3_r3 : c ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hc.le hh' 3
    nlinarith [pow_pos hr 3]
  have hbd : ‖h' - h‖ ^ 2 / (2 * r ^ 3) ≤ ‖h' - h‖ ^ 2 / c ^ 3 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hc 3) hc3_le
  change 1 / r - 1 / s + ⟪h', h' - h⟫_ℝ / r ^ 3 ≤ ‖h' - h‖ ^ 2 / c ^ 3
  linarith [hid, hrem_nn, hbd]

/-- Descent of the augmented Lagrangian in the $\mathbf{h}$-update:
$\mathcal{L}_{\rho_2}(u^{(k+1)}, \mathbf{h}^{(k+1)}, \mathbf{b}_2^{(k)}) +
(\rho_2 / 2 - A_{\max} / c^3)\|\mathbf{h}^{(k+1)} - \mathbf{h}^{(k)}\|_2^2 \le
\mathcal{L}_{\rho_2}(u^{(k+1)}, \mathbf{h}^{(k)}, \mathbf{b}_2^{(k)})$. -/
lemma h_subproblem_auglag_descent {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β lam rho2 : ℝ)
    (hrho2 : 0 < rho2)
    {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
    {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)}
    (hseq : IsBoxL1L2OuterSeq A d α β lam rho2 u h b2)
    {c : ℝ} (hc : 0 < c) (hh_lb : ∀ k, c ≤ ‖h k‖) (k : ℕ) :
    boxL1L2AugLag A d lam rho2 (u (k + 1)) (h (k + 1)) (b2 k) +
      (rho2 / 2 - boxGradL1Bound n m α β / c ^ 3) * ‖h (k + 1) - h k‖ ^ 2 ≤
      boxL1L2AugLag A d lam rho2 (u (k + 1)) (h k) (b2 k) := by
  set uNext := u (k + 1)
  set hk := h k
  set hk1 := h (k + 1)
  set b2k := b2 k
  set z := grad2D n m uNext + b2k
  set a := EuclideanSpace.l1Norm (grad2D n m uNext)
  have ha_nn : 0 ≤ a := EuclideanSpace.l1Norm_nonneg _
  have ha_le : a ≤ boxGradL1Bound n m α β :=
    l1Norm_grad2D_le_boxGradL1Bound (hseq.u_opt k).1
  have hhk_lb : c ≤ ‖hk‖ := hh_lb k
  have hhk1_lb : c ≤ ‖hk1‖ := hh_lb (k + 1)
  have hopt := rho2_smul_sub_eq_of_isAlg1HUpdate ha_nn hrho2 (hseq.h_upd k)
  have hquad : (rho2 / 2) * ‖grad2D n m uNext - hk1 + b2k‖ ^ 2 -
      (rho2 / 2) * ‖grad2D n m uNext - hk + b2k‖ ^ 2 =
      ⟪rho2 • (hk1 - z), hk1 - hk⟫_ℝ - (rho2 / 2) * ‖hk1 - hk‖ ^ 2 := by
    have hs1 : grad2D n m uNext - hk1 + b2k = z - hk1 := by dsimp only [z]; abel
    have hs2 : grad2D n m uNext - hk + b2k = z - hk := by dsimp only [z]; abel
    have hs3 : z - hk = (z - hk1) + (hk1 - hk) := by abel
    rw [hs1, hs2, hs3, norm_add_sq_real, inner_smul_left, conj_trivial]
    have hneg : ⟪hk1 - z, hk1 - hk⟫_ℝ = -⟪z - hk1, hk1 - hk⟫_ℝ := by
      rw [← neg_sub z hk1, inner_neg_left]
    have hlin : (rho2 / 2) * (‖z - hk1‖ ^ 2 + 2 * ⟪z - hk1, hk1 - hk⟫_ℝ + ‖hk1 - hk‖ ^ 2) =
        (rho2 / 2) * ‖z - hk1‖ ^ 2 - rho2 * ⟪hk1 - z, hk1 - hk⟫_ℝ +
          (rho2 / 2) * ‖hk1 - hk‖ ^ 2 := by
      rw [hneg]; ring
    linarith [hlin]
  rw [hopt, inner_smul_left, conj_trivial] at hquad
  have hinv := inv_norm_sub_inv_norm_add_inner_le hc hhk_lb hhk1_lb
  have ha_inv : a * (1 / ‖hk1‖ - 1 / ‖hk‖ + ⟪hk1, hk1 - hk⟫_ℝ / ‖hk1‖ ^ 3) ≤
      (boxGradL1Bound n m α β / c ^ 3) * ‖hk1 - hk‖ ^ 2 := by
    calc a * (1 / ‖hk1‖ - 1 / ‖hk‖ + ⟪hk1, hk1 - hk⟫_ℝ / ‖hk1‖ ^ 3)
        ≤ a * (‖hk1 - hk‖ ^ 2 / c ^ 3) := mul_le_mul_of_nonneg_left hinv ha_nn
      _ ≤ boxGradL1Bound n m α β * (‖hk1 - hk‖ ^ 2 / c ^ 3) :=
          mul_le_mul_of_nonneg_right ha_le (by positivity)
      _ = (boxGradL1Bound n m α β / c ^ 3) * ‖hk1 - hk‖ ^ 2 := by ring
  rw [boxL1L2AugLag, boxL1L2AugLag]
  have hdiv1 : a / ‖hk1‖ = a * (1 / ‖hk1‖) := div_eq_mul_one_div _ _
  have hdiv2 : a / ‖hk‖ = a * (1 / ‖hk‖) := div_eq_mul_one_div _ _
  have hdiv3 : a / ‖hk1‖ ^ 3 * ⟪hk1, hk1 - hk⟫_ℝ = a * (⟪hk1, hk1 - hk⟫_ℝ / ‖hk1‖ ^ 3) := by ring
  linarith [hquad, ha_inv, hdiv1, hdiv2, hdiv3]

private lemma norm_inv_cube_smul_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) {h h' : E}
    (hh : c ≤ ‖h‖) (hh' : c ≤ ‖h'‖) :
    ‖(1 / ‖h'‖ ^ 3) • h' - (1 / ‖h‖ ^ 3) • h‖ ≤ (4 / c ^ 3) * ‖h' - h‖ := by
  set r := ‖h'‖
  set s := ‖h‖
  have hr : 0 < r := lt_of_lt_of_le hc hh'
  have hs : 0 < s := lt_of_lt_of_le hc hh
  have hsplit : (1 / r ^ 3) • h' - (1 / s ^ 3) • h =
      (1 / r ^ 3) • (h' - h) + ((s ^ 3 - r ^ 3) / (r ^ 3 * s ^ 3)) • h := by
    have hcoeff : 1 / r ^ 3 - 1 / s ^ 3 = (s ^ 3 - r ^ 3) / (r ^ 3 * s ^ 3) := by
      field_simp [hr.ne', hs.ne']
    rw [← hcoeff, smul_sub, sub_smul]
    abel
  have h1 : ‖(1 / r ^ 3) • (h' - h)‖ ≤ (1 / c ^ 3) * ‖h' - h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hdiff_abs : |s - r| ≤ ‖h' - h‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le h' h
  have hquad : c ^ 3 * (s ^ 2 + s * r + r ^ 2) ≤ 3 * (r ^ 3 * s ^ 2) := by
    have hc3_r3 : c ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hc.le hh' 3
    have hc2_r2 : c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hc.le hh' 2
    have hc2_s2 : c ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hc.le hh 2
    have h1' : c ^ 3 * s ^ 2 ≤ r ^ 3 * s ^ 2 := mul_le_mul_of_nonneg_right hc3_r3 (sq_nonneg s)
    have h2' : c ^ 3 * (s * r) ≤ r ^ 3 * s ^ 2 := by
      have ha : c ^ 2 * r ≤ r ^ 3 := by nlinarith [hc.le, hh', hc2_r2]
      have hb : c * s ≤ s ^ 2 := by nlinarith [hc.le, hh]
      calc c ^ 3 * (s * r) = (c ^ 2 * r) * (c * s) := by ring
        _ ≤ r ^ 3 * s ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
    have h3' : c ^ 3 * r ^ 2 ≤ r ^ 3 * s ^ 2 := by
      have ha : c * r ^ 2 ≤ r ^ 3 := by nlinarith [hc.le, hh']
      calc c ^ 3 * r ^ 2 = (c * r ^ 2) * c ^ 2 := by ring
        _ ≤ r ^ 3 * s ^ 2 := mul_le_mul ha hc2_s2 (sq_nonneg c) (by positivity)
    linarith
  have h2 : ‖((s ^ 3 - r ^ 3) / (r ^ 3 * s ^ 3)) • h‖ ≤ (3 / c ^ 3) * ‖h' - h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < r ^ 3 * s ^ 3)]
    change |s ^ 3 - r ^ 3| / (r ^ 3 * s ^ 3) * s ≤ (3 / c ^ 3) * ‖h' - h‖
    have hfac : |s ^ 3 - r ^ 3| = |s - r| * (s ^ 2 + s * r + r ^ 2) := by
      rw [show s ^ 3 - r ^ 3 = (s - r) * (s ^ 2 + s * r + r ^ 2) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < s ^ 2 + s * r + r ^ 2)]
    rw [hfac, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < r ^ 3 * s ^ 3)]
    calc |s - r| * (s ^ 2 + s * r + r ^ 2) * s
        ≤ ‖h' - h‖ * (s ^ 2 + s * r + r ^ 2) * s := by gcongr
      _ = ‖h' - h‖ * s * (c ^ 3 * (s ^ 2 + s * r + r ^ 2)) / c ^ 3 := by
          field_simp [hc.ne']
      _ ≤ ‖h' - h‖ * s * (3 * (r ^ 3 * s ^ 2)) / c ^ 3 := by
          gcongr
      _ = (3 / c ^ 3) * ‖h' - h‖ * (r ^ 3 * s ^ 3) := by
          field_simp [hc.ne']
  calc ‖(1 / r ^ 3) • h' - (1 / s ^ 3) • h‖
      = ‖(1 / r ^ 3) • (h' - h) + ((s ^ 3 - r ^ 3) / (r ^ 3 * s ^ 3)) • h‖ := by rw [hsplit]
    _ ≤ ‖(1 / r ^ 3) • (h' - h)‖ + ‖((s ^ 3 - r ^ 3) / (r ^ 3 * s ^ 3)) • h‖ :=
        norm_add_le _ _
    _ ≤ (1 / c ^ 3) * ‖h' - h‖ + (3 / c ^ 3) * ‖h' - h‖ := add_le_add h1 h2
    _ = (4 / c ^ 3) * ‖h' - h‖ := by ring

/-- Dual multiplier Lipschitz bound for $k \ge 1$:
$\|\rho_2 \mathbf{b}_2^{(k+1)} - \rho_2 \mathbf{b}_2^{(k)}\|_2 \le
L_u \|u^{(k+1)} - u^{(k)}\|_2 + L_h \|\mathbf{h}^{(k+1)} - \mathbf{h}^{(k)}\|_2$. -/
lemma dual_b2_lipschitz_bound {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β lam rho2 : ℝ)
    (hrho2 : 0 < rho2)
    {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
    {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)}
    (hseq : IsBoxL1L2OuterSeq A d α β lam rho2 u h b2)
    {c : ℝ} (hc : 0 < c) (hh_lb : ∀ k, c ≤ ‖h k‖)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ≤
      (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2) *
        ‖u (k + 1) - u k‖ +
      (4 * boxGradL1Bound n m α β / c ^ 3) * ‖h (k + 1) - h k‖ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set uNext := u (k' + 1 + 1)
  set uCur := u (k' + 1)
  set hk1 := h (k' + 1 + 1)
  set hkVec := h (k' + 1)
  set aNext := EuclideanSpace.l1Norm (grad2D n m uNext)
  set aCur := EuclideanSpace.l1Norm (grad2D n m uCur)
  have haNext_nn : 0 ≤ aNext := EuclideanSpace.l1Norm_nonneg _
  have haCur_nn : 0 ≤ aCur := EuclideanSpace.l1Norm_nonneg _
  have haCur_le : aCur ≤ boxGradL1Bound n m α β :=
    l1Norm_grad2D_le_boxGradL1Bound (hseq.u_opt k').1
  have hb2_next : rho2 • b2 (k' + 1 + 1) = -((aNext / ‖hk1‖ ^ 3) • hk1) := by
    rw [hseq.b2_upd (k' + 1), add_comm (b2 (k' + 1))]
    exact rho2_smul_b2_eq_of_isAlg1HUpdate haNext_nn hrho2 (hseq.h_upd (k' + 1))
  have hb2_cur : rho2 • b2 (k' + 1) = -((aCur / ‖hkVec‖ ^ 3) • hkVec) := by
    rw [hseq.b2_upd k', add_comm (b2 k')]
    exact rho2_smul_b2_eq_of_isAlg1HUpdate haCur_nn hrho2 (hseq.h_upd k')
  have hdiff_eq : rho2 • b2 (k' + 1 + 1) - rho2 • b2 (k' + 1) =
      ((aCur - aNext) / ‖hk1‖ ^ 3) • hk1 +
        aCur • ((1 / ‖hkVec‖ ^ 3) • hkVec - (1 / ‖hk1‖ ^ 3) • hk1) := by
    ext i
    simp only [hb2_next, hb2_cur, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have ha_abs : |aCur - aNext| ≤
      Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖uNext - uCur‖ := by
    have h1 : aCur - aNext ≤ EuclideanSpace.l1Norm (grad2D n m (uNext - uCur)) := by
      have hs : grad2D n m uCur = grad2D n m uNext + grad2D n m (uCur - uNext) := by
        rw [map_sub]; abel
      have htri : aCur ≤ aNext + EuclideanSpace.l1Norm (grad2D n m (uCur - uNext)) := by
        dsimp only [aCur, aNext]; rw [hs]; exact EuclideanSpace.l1Norm_add_le _ _
      have hneg : EuclideanSpace.l1Norm (grad2D n m (uCur - uNext)) =
          EuclideanSpace.l1Norm (grad2D n m (uNext - uCur)) := by
        have : grad2D n m (uCur - uNext) = -grad2D n m (uNext - uCur) := by
          rw [map_sub, map_sub, neg_sub]
        rw [this, EuclideanSpace.l1Norm_neg]
      linarith
    have h2 : aNext - aCur ≤ EuclideanSpace.l1Norm (grad2D n m (uNext - uCur)) := by
      have hs : grad2D n m uNext = grad2D n m uCur + grad2D n m (uNext - uCur) := by
        rw [map_sub]; abel
      have htri : aNext ≤ aCur + EuclideanSpace.l1Norm (grad2D n m (uNext - uCur)) := by
        dsimp only [aCur, aNext]; rw [hs]; exact EuclideanSpace.l1Norm_add_le _ _
      linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (l1Norm_grad2D_le_const n m (uNext - uCur))
  have hhk1_lb : c ≤ ‖hk1‖ := hh_lb (k' + 1 + 1)
  have hhk1_pos : 0 < ‖hk1‖ := lt_of_lt_of_le hc hhk1_lb
  have hterm1 : ‖((aCur - aNext) / ‖hk1‖ ^ 3) • hk1‖ ≤
      (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2) *
        ‖uNext - uCur‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hhk1_pos 3)]
    have hcancel : |aCur - aNext| / ‖hk1‖ ^ 3 * ‖hk1‖ = |aCur - aNext| / ‖hk1‖ ^ 2 := by
      field_simp [hhk1_pos.ne']
    rw [hcancel]
    have hsq : c ^ 2 ≤ ‖hk1‖ ^ 2 := by nlinarith
    calc |aCur - aNext| / ‖hk1‖ ^ 2
        ≤ |aCur - aNext| / c ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) hsq
      _ ≤ (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ * ‖uNext - uCur‖) /
            c ^ 2 := div_le_div_of_nonneg_right ha_abs (sq_nonneg c)
      _ = (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2) *
            ‖uNext - uCur‖ := by ring
  have hterm2 : ‖aCur • ((1 / ‖hkVec‖ ^ 3) • hkVec - (1 / ‖hk1‖ ^ 3) • hk1)‖ ≤
      (4 * boxGradL1Bound n m α β / c ^ 3) * ‖hk1 - hkVec‖ := by
    rw [norm_smul, Real.norm_of_nonneg haCur_nn, norm_sub_rev]
    have hlip := norm_inv_cube_smul_sub_le hc (hh_lb (k' + 1)) hhk1_lb
    calc aCur * ‖(1 / ‖hk1‖ ^ 3) • hk1 - (1 / ‖hkVec‖ ^ 3) • hkVec‖
        ≤ aCur * ((4 / c ^ 3) * ‖hk1 - hkVec‖) :=
          mul_le_mul_of_nonneg_left hlip haCur_nn
      _ ≤ boxGradL1Bound n m α β * ((4 / c ^ 3) * ‖hk1 - hkVec‖) :=
          mul_le_mul_of_nonneg_right haCur_le (by positivity)
      _ = (4 * boxGradL1Bound n m α β / c ^ 3) * ‖hk1 - hkVec‖ := by ring
  calc ‖rho2 • b2 (k' + 1 + 1) - rho2 • b2 (k' + 1)‖
      ≤ ‖((aCur - aNext) / ‖hk1‖ ^ 3) • hk1‖ +
          ‖aCur • ((1 / ‖hkVec‖ ^ 3) • hkVec - (1 / ‖hk1‖ ^ 3) • hk1)‖ := by
        rw [hdiff_eq]; exact norm_add_le _ _
    _ ≤ (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2) *
          ‖uNext - uCur‖ +
        (4 * boxGradL1Bound n m α β / c ^ 3) * ‖hk1 - hkVec‖ :=
        add_le_add hterm1 hterm2

/-- Sufficient descent of the augmented Lagrangian $\mathcal{L}_{\rho_2}$ and uniform lower
boundedness for $\rho_2 \ge \rho_{2,0}$, implying $\Delta u_k \to 0$, $\Delta \mathbf{h}_k \to 0$,
and $\nabla u_{k+1} - \mathbf{h}_{k+1} \to 0$. -/
theorem auglag_sufficient_descent_and_tendsto {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : EuclideanSpace ℝ (Fin n × Fin m) →L[ℝ] F) (d : F) (α β : ℝ)
    {lam mu1 c rho2 : ℝ} (hlam : 0 ≤ lam) (hmu1 : 0 < mu1) (hc : 0 < c)
    (hcoerc : ∀ {rho2' : ℝ}, 1 ≤ rho2' → ∀ v : EuclideanSpace ℝ (Fin n × Fin m),
      (mu1 / 2) * ‖v‖ ^ 2 ≤ (lam / 2) * ‖A v‖ ^ 2 + (rho2' / 2) * ‖grad2D n m v‖ ^ 2)
    (hrho2_1 : 1 ≤ rho2)
    (hrho2_u : 8 * (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) *
      ‖grad2DCLM n m‖ / c ^ 2) ^ 2 / mu1 ≤ rho2)
    (hrho2_h : 4 * (boxGradL1Bound n m α β / c ^ 3) +
      4 * (4 * boxGradL1Bound n m α β / c ^ 3) + 2 ≤ rho2)
    {u : ℕ → EuclideanSpace ℝ (Fin n × Fin m)}
    {h b2 : ℕ → EuclideanSpace ℝ (Fin n × Fin m × Fin 2)}
    (hseq : IsBoxL1L2OuterSeq A d α β lam rho2 u h b2)
    (hh_lb : ∀ k, c ≤ ‖h k‖) :
    Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖h (k + 1) - h k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad2D n m (u (k + 1)) - h (k + 1)) atTop (𝓝 0) := by
  have hrho2_pos : 0 < rho2 := lt_of_lt_of_le zero_lt_one hrho2_1
  set Lu := Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2
  set Lh := 4 * boxGradL1Bound n m α β / c ^ 3
  have hLu : 0 ≤ Lu := by positivity
  have hLh : 0 ≤ Lh := by
    have := boxGradL1Bound_nonneg n m α β; positivity
  have hAmax_div_nn : 0 ≤ boxGradL1Bound n m α β / c ^ 3 :=
    div_nonneg (boxGradL1Bound_nonneg n m α β) (pow_nonneg hc.le 3)
  have hdesc : ∀ k, 1 ≤ k →
      boxL1L2AugLag A d lam rho2 (u (k + 1)) (h (k + 1)) (b2 (k + 1)) +
        (mu1 / 4) * ‖u (k + 1) - u k‖ ^ 2 + ‖h (k + 1) - h k‖ ^ 2 ≤
        boxL1L2AugLag A d lam rho2 (u k) (h k) (b2 k) := by
    intro k hk
    have hu_d := u_subproblem_auglag_descent A d α β (hcoerc hrho2_1) hseq hc hh_lb hk
    have hh_d := h_subproblem_auglag_descent A d α β lam rho2 hrho2_pos hseq hc hh_lb k
    have hb2_d : boxL1L2AugLag A d lam rho2 (u (k + 1)) (h (k + 1)) (b2 (k + 1)) -
        boxL1L2AugLag A d lam rho2 (u (k + 1)) (h (k + 1)) (b2 k) =
        (1 / rho2) * ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ^ 2 := by
      have hb_eq : grad2D n m (u (k + 1)) - h (k + 1) + b2 k = b2 (k + 1) := by
        rw [hseq.b2_upd k]; abel
      have hb_diff : grad2D n m (u (k + 1)) - h (k + 1) = b2 (k + 1) - b2 k := by
        rw [hseq.b2_upd k]; abel
      have hb_next : grad2D n m (u (k + 1)) - h (k + 1) + b2 (k + 1) =
          (b2 (k + 1) - b2 k) + b2 (k + 1) := by rw [hb_diff]
      rw [boxL1L2AugLag, boxL1L2AugLag, hb_eq, hb_next]
      have hnorm_id : ‖(b2 (k + 1) - b2 k) + b2 (k + 1)‖ ^ 2 -
          ‖b2 (k + 1)‖ ^ 2 - ‖b2 (k + 1)‖ ^ 2 + ‖b2 k‖ ^ 2 =
          2 * ‖b2 (k + 1) - b2 k‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_left,
          real_inner_self_eq_norm_sq, real_inner_comm (b2 k) (b2 (k + 1))]
        ring
      have hrhs : (1 / rho2) * ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ^ 2 =
          rho2 * ‖b2 (k + 1) - b2 k‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hrho2_pos.le]
        field_simp [hrho2_pos.ne']
      have hscale : (rho2 / 2) * (‖(b2 (k + 1) - b2 k) + b2 (k + 1)‖ ^ 2 -
          ‖b2 (k + 1)‖ ^ 2 - ‖b2 (k + 1)‖ ^ 2 + ‖b2 k‖ ^ 2) =
          rho2 * ‖b2 (k + 1) - b2 k‖ ^ 2 := by
        rw [hnorm_id]; ring
      linarith [hscale, hrhs]
    have hlip := dual_b2_lipschitz_bound A d α β lam rho2 hrho2_pos hseq hc hh_lb hk
    have hlip_sq : ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ^ 2 ≤
        2 * Lu ^ 2 * ‖u (k + 1) - u k‖ ^ 2 + 2 * Lh ^ 2 * ‖h (k + 1) - h k‖ ^ 2 := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hsq2 : (Lu * ‖u (k + 1) - u k‖ + Lh * ‖h (k + 1) - h k‖) ^ 2 ≤
          2 * Lu ^ 2 * ‖u (k + 1) - u k‖ ^ 2 + 2 * Lh ^ 2 * ‖h (k + 1) - h k‖ ^ 2 := by
        nlinarith [sq_nonneg (Lu * ‖u (k + 1) - u k‖ - Lh * ‖h (k + 1) - h k‖)]
      linarith
    have hb2_bound : (1 / rho2) * ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ^ 2 ≤
        (mu1 / 4) * ‖u (k + 1) - u k‖ ^ 2 +
          (rho2 / 2 - boxGradL1Bound n m α β / c ^ 3 - 1) * ‖h (k + 1) - h k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlip_sq (by positivity : 0 ≤ 1 / rho2)
      have hcoeff_u : (1 / rho2) * (2 * Lu ^ 2) ≤ mu1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hrho2_pos]
        have hmul_u := (div_le_iff₀ hmu1).mp hrho2_u
        dsimp only [Lu] at hmul_u ⊢; nlinarith
      have hcoeff_h : (1 / rho2) * (2 * Lh ^ 2) ≤
          rho2 / 2 - boxGradL1Bound n m α β / c ^ 3 - 1 := by
        have h1 : Lh ≤ rho2 / 4 := by
          dsimp only [Lh] at hrho2_h ⊢; linarith
        have h2 : (1 / rho2) * (2 * Lh ^ 2) ≤ Lh / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hrho2_pos zero_lt_two]
          nlinarith
        dsimp only [Lh] at hrho2_h h1 h2 ⊢; linarith
      have hu_nn : 0 ≤ ‖u (k + 1) - u k‖ ^ 2 := sq_nonneg _
      have hh_nn : 0 ≤ ‖h (k + 1) - h k‖ ^ 2 := sq_nonneg _
      calc (1 / rho2) * ‖rho2 • b2 (k + 1) - rho2 • b2 k‖ ^ 2
          ≤ (1 / rho2) * (2 * Lu ^ 2 * ‖u (k + 1) - u k‖ ^ 2 +
              2 * Lh ^ 2 * ‖h (k + 1) - h k‖ ^ 2) := hmul
        _ = ((1 / rho2) * (2 * Lu ^ 2)) * ‖u (k + 1) - u k‖ ^ 2 +
              ((1 / rho2) * (2 * Lh ^ 2)) * ‖h (k + 1) - h k‖ ^ 2 := by ring
        _ ≤ (mu1 / 4) * ‖u (k + 1) - u k‖ ^ 2 +
              (rho2 / 2 - boxGradL1Bound n m α β / c ^ 3 - 1) * ‖h (k + 1) - h k‖ ^ 2 := by
            gcongr
    linarith [hu_d, hh_d, hb2_d, hb2_bound]
  set Lmin : ℝ := -((boxGradL1Bound n m α β / c ^ 2) ^ 2 / (2 * rho2))
  have hlb : ∀ k, 1 ≤ k → Lmin ≤ boxL1L2AugLag A d lam rho2 (u k) (h k) (b2 k) := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    set uCur := u (k' + 1)
    set hkVec := h (k' + 1)
    set aCur := EuclideanSpace.l1Norm (grad2D n m uCur)
    have haCur_nn : 0 ≤ aCur := EuclideanSpace.l1Norm_nonneg _
    have haCur_le : aCur ≤ boxGradL1Bound n m α β :=
      l1Norm_grad2D_le_boxGradL1Bound (hseq.u_opt k').1
    have hhk_lb : c ≤ ‖hkVec‖ := hh_lb (k' + 1)
    have hhk_pos : 0 < ‖hkVec‖ := lt_of_lt_of_le hc hhk_lb
    have hb2_cur : rho2 • b2 (k' + 1) = -((aCur / ‖hkVec‖ ^ 3) • hkVec) := by
      rw [hseq.b2_upd k', add_comm (b2 k')]
      exact rho2_smul_b2_eq_of_isAlg1HUpdate haCur_nn hrho2_pos (hseq.h_upd k')
    have hb2_norm : ‖rho2 • b2 (k' + 1)‖ ≤ boxGradL1Bound n m α β / c ^ 2 := by
      rw [hb2_cur, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcancel : aCur / ‖hkVec‖ ^ 3 * ‖hkVec‖ = aCur / ‖hkVec‖ ^ 2 := by
        field_simp [hhk_pos.ne']
      rw [hcancel]
      have hsq : c ^ 2 ≤ ‖hkVec‖ ^ 2 := by nlinarith
      calc aCur / ‖hkVec‖ ^ 2
          ≤ aCur / c ^ 2 := div_le_div_of_nonneg_left haCur_nn (sq_pos_of_pos hc) hsq
        _ ≤ boxGradL1Bound n m α β / c ^ 2 :=
            div_le_div_of_nonneg_right haCur_le (sq_nonneg c)
    have hb2_sq : (rho2 / 2) * ‖b2 (k' + 1)‖ ^ 2 ≤
        (boxGradL1Bound n m α β / c ^ 2) ^ 2 / (2 * rho2) := by
      have hsm : ‖rho2 • b2 (k' + 1)‖ = rho2 * ‖b2 (k' + 1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hrho2_pos.le]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hb2_norm 2
      rw [hsm] at hsq
      have hdiv := div_le_div_of_nonneg_right hsq (by linarith : 0 ≤ 2 * rho2)
      have heq : (rho2 * ‖b2 (k' + 1)‖) ^ 2 / (2 * rho2) =
          (rho2 / 2) * ‖b2 (k' + 1)‖ ^ 2 := by field_simp [hrho2_pos.ne']
      rwa [heq] at hdiv
    have h1 : 0 ≤ aCur / ‖hkVec‖ := by positivity
    have h2 : 0 ≤ (lam / 2) * ‖A uCur - d‖ ^ 2 := by positivity
    have h3 : 0 ≤ (rho2 / 2) * ‖grad2D n m uCur - hkVec + b2 (k' + 1)‖ ^ 2 := by positivity
    rw [boxL1L2AugLag]; dsimp only [Lmin]; linarith
  have hsum_bound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 +
        ‖h (k + 2) - h (k + 1)‖ ^ 2) ≤
        boxL1L2AugLag A d lam rho2 (u 1) (h 1) (b2 1) - Lmin := by
    intro N
    have htel : ∀ M : ℕ,
        boxL1L2AugLag A d lam rho2 (u (M + 1)) (h (M + 1)) (b2 (M + 1)) +
          ∑ k ∈ Finset.range M, ((mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 +
            ‖h (k + 2) - h (k + 1)‖ ^ 2) ≤
          boxL1L2AugLag A d lam rho2 (u 1) (h 1) (b2 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        have hd := hdesc (M + 1) (by omega)
        linarith
    have hM := htel N
    have hL := hlb (N + 1) (by omega)
    linarith
  have hsummable : Summable (fun k : ℕ ↦
      (mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖h (k + 2) - h (k + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bound
  have htend0 := hsummable.tendsto_atTop_zero
  have hu_sq0 : Tendsto (fun k : ℕ ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hle0 : ∀ k, 0 ≤ (mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 := fun _ ↦ by positivity
    have hle1 : ∀ k, (mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 ≤
        (mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖h (k + 2) - h (k + 1)‖ ^ 2 :=
      fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 hle0 hle1
    have hconst : (fun k ↦ (mu1 / 4)⁻¹ * ((mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2)) =
        fun k ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2 := by
      ext k; field_simp [hmu1.ne']
    rw [← hconst]
    simpa only [mul_zero] using h0.const_mul (mu1 / 4)⁻¹
  have hh_sq0 : Tendsto (fun k : ℕ ↦ ‖h (k + 2) - h (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hle0 : ∀ k, 0 ≤ ‖h (k + 2) - h (k + 1)‖ ^ 2 := fun _ ↦ sq_nonneg _
    have hle1 : ∀ k, ‖h (k + 2) - h (k + 1)‖ ^ 2 ≤
        (mu1 / 4) * ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖h (k + 2) - h (k + 1)‖ ^ 2 :=
      fun _ ↦ le_add_of_nonneg_left (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 hle0 hle1
  have hu_norm_shift : Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsqrt := hu_sq0.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hh_norm_shift : Tendsto (fun k ↦ ‖h (k + 1) - h k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsqrt := hh_sq0.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hres0 : Tendsto (fun k ↦ grad2D n m (u (k + 1)) - h (k + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle0 : ∀ k, 0 ≤ ‖grad2D n m (u (k + 1 + 1)) - h (k + 1 + 1)‖ := fun _ ↦ norm_nonneg _
    have hle1 : ∀ k, ‖grad2D n m (u (k + 1 + 1)) - h (k + 1 + 1)‖ ≤
        (Lu / rho2) * ‖u (k + 1 + 1) - u (k + 1)‖ +
          (Lh / rho2) * ‖h (k + 1 + 1) - h (k + 1)‖ := by
      intro k
      have hb_eq : grad2D n m (u (k + 1 + 1)) - h (k + 1 + 1) =
          b2 (k + 1 + 1) - b2 (k + 1) := by
        rw [hseq.b2_upd (k + 1)]; abel
      have hlip := dual_b2_lipschitz_bound A d α β lam rho2 hrho2_pos hseq hc hh_lb
        (by omega : 1 ≤ k + 1)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hrho2_pos.le, ← hb_eq] at hlip
      have hdiv := div_le_div_of_nonneg_right hlip hrho2_pos.le
      rw [mul_div_cancel_left₀ _ hrho2_pos.ne'] at hdiv
      dsimp only [Lu, Lh] at hdiv ⊢
      linarith [show (Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2 *
            ‖u (k + 1 + 1) - u (k + 1)‖ +
          4 * boxGradL1Bound n m α β / c ^ 3 *
            ‖h (k + 1 + 1) - h (k + 1)‖) / rho2 =
        Real.sqrt (Fintype.card (Fin n × Fin m × Fin 2)) * ‖grad2DCLM n m‖ / c ^ 2 / rho2 *
            ‖u (k + 1 + 1) - u (k + 1)‖ +
          4 * boxGradL1Bound n m α β / c ^ 3 / rho2 *
            ‖h (k + 1 + 1) - h (k + 1)‖ by ring]
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim_rhs : Tendsto (fun k ↦ (Lu / rho2) * ‖u (k + 1 + 1) - u (k + 1)‖ +
        (Lh / rho2) * ‖h (k + 1 + 1) - h (k + 1)‖) atTop (𝓝 0) := by
      have hu1 := (tendsto_add_atTop_iff_nat 1).mpr hu_norm_shift
      have hh1 := (tendsto_add_atTop_iff_nat 1).mpr hh_norm_shift
      simpa using (hu1.const_mul (Lu / rho2)).add (hh1.const_mul (Lh / rho2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hle0 hle1
  exact ⟨hu_norm_shift, hh_norm_shift, hres0⟩

end LyapunovDescent

end Papers.arxiv_2303_08292
