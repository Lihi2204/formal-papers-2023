module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.Model
public import Papers.arxiv_2302_04612.InnerExpansions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coupling Energy $L^2$-Gradient Decompositions, Normal Variation, and Hessian Expansions

Formalization of Section 4.1
(`\label{sec:formal asymptotics:expanding the L2 gradient of the coupling energy}`, L4665–5209) of
Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$: decompositions $A_\varepsilon +
B_\varepsilon$ and $C_\varepsilon + D_\varepsilon + E_\varepsilon$, first variation of the diffuse
unit normal, Lemma 4.1 inner expansions of the diffuse normal, tangential projector, phase-field
Hessian, and normal Jacobian, and inner expansions of $g_\varepsilon$, $\mu_\varepsilon$,
$A_\varepsilon$, $C_\varepsilon$, and the $B_\varepsilon$ integrand.

## Main declarations

- **Coupling $L^2$-gradient decompositions**: `couplingGradMembrA`, `couplingGradMembrB`,
  `l2GradCouplingMembr_eq_add`, `l2GradCouplingMembr_split_tube`, `couplingGradCortexC`,
  `couplingGradCortexD`, `cortexNormalDiv`, `couplingGradCortexE`, `l2GradCouplingCortex_eq_sum`,
  `l2GradCouplingCortex_split_tube`.
- **Diffuse-normal variation & identities**: `hasDerivAt_pfUnitNormal_pert`,
  `pfUnitNormal_pert_sub_isBigO`, `couplingDensity_pert_sub_isBigO`,
  `ambientJacobianMat_pfUnitNormal_eq`, `gradient_inv_norm_gradient_eq`.
- **Lemma 4.1 & inner expansions**: `pfUnitNormal_normalRay_sub_isBigO`,
  `pfTangentProj_normalRay_sub_isBigO`, `matVecMul_pfTangentProj_normalRay_isBigO`,
  `hessian_optimalProfile_scaledDist_eq`, `pfHessian_normalRay_isBigO`,
  `ambientJacobianMat_pfUnitNormal_normalRay_isBigO`, `glEnergyDensity_optimalProfile_isBigO`,
  `glChemPot_optimalProfile_isBigO`, `couplingGradMembrA_inner_isBigO`,
  `couplingGradCortexC_inner_isBigO`, `couplingGradMembrB_integrand_isBigO`.

## Source correspondence

Section 4.1 (L4714–5209) of `main_arxive.tex` (`arXiv:2302.04612v1`):
L4714–4759 (`A_ε + B_ε`), L4783–4794 (variation of `ν_ψ`), L4957–5010 (`C_ε + D_ε + E_ε`),
L5012–5184 (Lemma 4.1 normal and Hessian expansions), and L4810–4953, L5186–5209 (`A_ε`, `C_ε`, and
the `B_ε` integrand).

## Formalization notes

- L4894 writes $1 / |\psi_0|$ omitting $\nabla$ (cf. $1 / |\nabla\psi_0|$ at L4790); see
  `hasDerivAt_pfUnitNormal_pert`.
- L5194–5202 writes $T_\delta(\Sigma)$ and $x$ instead of $T_\delta(\Gamma)$ and $y$ in
  $C_\varepsilon(x)$ (cf. L4978–4981); `couplingGradCortexC` retains the membrane domain and $y$.
-/

@[expose] public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private asymptotic and calculus helpers -/

section PrivateHelpers

private lemma isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ m) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 m)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hmn

private lemma isBigO_pow_one_le {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  simpa only [pow_one] using isBigO_pow_le hn

private lemma isBigO_pow_zero_le {n : ℕ} :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [pow_zero] using isBigO_pow_le (Nat.zero_le n)

private lemma isBigO_id_one : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (isBigO_pow_zero_le (n := 1)).congr' (Eventually.of_forall fun _ ↦ pow_one _) EventuallyEq.rfl

private lemma isBigO_inv_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ n)) :
    (fun ε : ℝ ↦ ε⁻¹ * f ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (n - 1)) := by
  refine ((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).mul hf).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  cases n with
  | zero => cases hn
  | succ k => rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, Nat.add_sub_cancel]

private lemma isBigO_e3_iff {l : Filter ℝ} {v : ℝ → E3} {g : ℝ → ℝ} :
    (v =O[l] g) ↔ ∀ i : Fin 3, (fun ε ↦ v ε i) =O[l] g := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h.bound
    exact Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ (PiLp.norm_apply_le (v ε) i).trans hε⟩
  · choose C hC using fun i ↦ (h i).bound
    refine Asymptotics.isBigO_iff.mpr ⟨∑ i : Fin 3, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with ε hε
    have hsum : ‖v ε‖ ≤ ∑ i : Fin 3, ‖v ε i‖ := by
      have hsq : ‖v ε‖ ^ 2 ≤ (∑ i : Fin 3, ‖v ε i‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        nlinarith [norm_nonneg (v ε 0), norm_nonneg (v ε 1), norm_nonneg (v ε 2)]
      nlinarith [norm_nonneg (v ε), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        norm_nonneg (v ε i)]
    exact hsum.trans ((Finset.sum_le_sum fun i _ ↦ (hε i).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans_eq
      (Finset.sum_mul _ _ _).symm)

private lemma isBigO_matrix_iff {l : Filter ℝ} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → ℝ} :
    (M =O[l] g) ↔ ∀ i j : Fin 3, (fun ε ↦ M ε i j) =O[l] g := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h.bound
    exact Asymptotics.isBigO_iff.mpr
      ⟨C, hC.mono fun ε hε ↦ (Matrix.norm_apply_le_norm (M ε)).trans hε⟩
  · choose C hC using fun p : Fin 3 × Fin 3 ↦ (h p.1 p.2).bound
    refine Asymptotics.isBigO_iff.mpr ⟨∑ p : Fin 3 × Fin 3, |C p|, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hC] with ε hε
    refine (Matrix.norm_le_iff (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (norm_nonneg _))).mpr fun i j ↦ (hε (i, j)).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦ |C p|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i, j)))) (norm_nonneg _))

private lemma isBigO_matVecMul {l : Filter ℝ} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → E3}
    {f g : ℝ → ℝ} (hM : M =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ matVecMul (M ε) (v ε)) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_e3_iff]; intro i; simp only [matVecMul_apply]
  exact (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin 3))) fun j _ ↦
    (isBigO_matrix_iff.mp hM i j).mul (isBigO_e3_iff.mp hv j)).congr'
    (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl

private lemma isBigO_outerProd {l : Filter ℝ} {u v : ℝ → E3} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ outerProd (u ε) (v ε)) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_matrix_iff]; intro i j; simp only [outerProd_apply]
  exact (isBigO_e3_iff.mp hu i).mul (isBigO_e3_iff.mp hv j)

private lemma isBigO_matrix_mul {l : Filter ℝ} {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f g : ℝ → ℝ} (hA : A =O[l] f) (hB : B =O[l] g) :
    (fun ε ↦ A ε * B ε) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_matrix_iff]; intro i j; simp only [Matrix.mul_apply]
  exact (Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin 3))) fun k _ ↦
    (isBigO_matrix_iff.mp hA i k).mul (isBigO_matrix_iff.mp hB k j)).congr'
    (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl

private lemma isBigO_inner {l : Filter ℝ} {u v : ℝ → E3} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ ⟪u ε, v ε⟫) =O[l] (fun ε ↦ f ε * g ε) := by
  obtain ⟨C, hC⟩ := (hu.norm_left.mul hv.norm_left).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ ?_⟩
  rw [Real.norm_eq_abs] at hε ⊢
  exact (abs_real_inner_le_norm (u ε) (v ε)).trans (by simpa [Real.norm_eq_abs, abs_mul] using hε)

private lemma isBigO_smul {l : Filter ℝ} {a : ℝ → ℝ} {v : ℝ → E3} {f g : ℝ → ℝ}
    (ha : a =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ a ε • v ε) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_e3_iff]; intro i; simp only [PiLp.smul_apply, smul_eq_mul]
  exact ha.mul (isBigO_e3_iff.mp hv i)

private lemma isBigO_matrix_smul {l : Filter ℝ} {a : ℝ → ℝ} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {f g : ℝ → ℝ} (ha : a =O[l] f) (hM : M =O[l] g) :
    (fun ε ↦ a ε • M ε) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_matrix_iff]; intro i j; simp only [Matrix.smul_apply, smul_eq_mul]
  exact ha.mul (isBigO_matrix_iff.mp hM i j)

private lemma isBigO_const_one {α : Type*} [NormedAddCommGroup α] (a : α) :
    (fun _ : ℝ ↦ a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_const a one_ne_zero _

private lemma eventually_small_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
    (gt_mem_nhds (by simpa using hδ)))

private lemma normalRay_tube_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) {t : ℝ} (ht : |t| < δ) :
    normalRay d y t ∈ openTube d δ ∧ gradient d (normalRay d y t) = gradient d y ∧
      d (normalRay d y t) = t ∧ closestPointMap d (normalRay d y t) = y := by
  have hy0 : d y = 0 := mem_levelSet_iff.mp hy
  have hseg := normalRay_mem_openTube hcont hC2 heik
    (show y ∈ openTube d δ by simpa [mem_openTube_iff, hy0] using hδ)
    (by rw [hy0, zero_add]; exact ht)
  have hd := signedDist_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  have hg := gradient_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  rw [hy0, zero_add] at hd
  exact ⟨hseg t right_mem_uIcc, hg, hd, by
    rw [closestPointMap_def, hd, hg, normalRay_def, add_sub_cancel_right]⟩

private lemma eventually_normalRay_mem_openTube {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), normalRay d y (ε * z) ∈ openTube d δ := by
  have hc : Continuous (fun ε : ℝ ↦ |d (normalRay d y (ε * z))|) := by
    rw [show (fun ε : ℝ ↦ |d (normalRay d y (ε * z))|) =
      fun ε ↦ |d (y + (ε * z) • gradient d y)| from funext fun _ ↦ by rw [normalRay_def]]
    fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually
    (gt_mem_nhds (by simpa [mem_levelSet_iff.mp hy] using hδ)))] with ε hε
  exact mem_openTube_iff.mpr hε

private lemma continuousOn_tube_isBigO_one {α : Type*} [NormedAddCommGroup α]
    {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {F : E3 → α} (hF : ContinuousOn F (openTube d δ)) :
    (fun ε : ℝ ↦ F (normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hy_tube : y ∈ openTube d δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hy] using hδ
  have hray : Continuous (fun ε : ℝ ↦ normalRay d y (ε * z)) := by
    change Continuous (fun ε : ℝ ↦ y + (ε * z) • gradient d y); fun_prop
  exact ((((hF y hy_tube).continuousAt ((isOpen_openTube hcont δ).mem_nhds hy_tube)).comp_of_eq
    hray.continuousAt (by simp)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private lemma norm_grad_ray_sub_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ} {a : ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * a) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖ - ε⁻¹ * |a|)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  obtain ⟨C, hC⟩ := hgrad.bound; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_normalRay_mem_openTube hδ hcont hy z, hC] with
    ε hε hx_mem hbd
  have hsc : ‖(ε⁻¹ * a) • gradient d (normalRay d y (ε * z))‖ = ε⁻¹ * |a| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε), heik.2 _ hx_mem, mul_one]
  rw [← hsc, Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans hbd

private lemma gradient_normalRay_isBigO_one {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) :
    (fun ε : ℝ ↦ gradient d (normalRay d y (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_normalRay_mem_openTube hδ hcont hy z] with ε hx_mem
  rw [heik.2 _ hx_mem, norm_one, mul_one]

private lemma inv_gradNorm_optimalProfile_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    ((fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ - ε * (optimalProfileDeriv z)⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3)) ∧
    ((fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) ∧
    ((fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ * (ε⁻¹ * optimalProfileDeriv z) - 1)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2)) := by
  have hqp := optimalProfileDeriv_pos z
  have hnorm_sub : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖ -
      (ε⁻¹ * optimalProfileDeriv z + 0)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    simpa only [abs_of_pos hqp, add_zero] using norm_grad_ray_sub_isBigO hδ hcont heik hy z hgrad
  have hinv3 : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ -
      ε * (optimalProfileDeriv z)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
    simpa only [zero_div, mul_zero, sub_zero] using pfGradNorm_inv_expansion hqp hnorm_sub
  have hinv_O : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((hinv3.trans (isBigO_pow_one_le (by decide : 1 ≤ 3))).add
      (((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left (optimalProfileDeriv z)⁻¹).congr'
        (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hsc : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ *
      (ε⁻¹ * optimalProfileDeriv z) - 1) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    refine (hinv3.mul (((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left
      (optimalProfileDeriv z)).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _)
      EventuallyEq.rfl)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [hε.ne', hqp.ne']
    · filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [hε.ne']
  exact ⟨hinv3, hinv_O, hsc⟩

private lemma eventually_gradient_ne_zero_of_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * a) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), gradient (ψ ε) (normalRay d y (ε * z)) ≠ 0 := by
  obtain ⟨C, hC⟩ := (norm_grad_ray_sub_isBigO hδ hcont heik hy z hgrad).bound
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε * (|C| * ε) < a := nhdsWithin_le_nhds
    ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ ε * (|C| * ε)) 0).eventually
      (gt_mem_nhds (by simpa using ha)))
  filter_upwards [self_mem_nhdsWithin, hsmall, hC] with ε hε hε_lt hbd
  have hε_pos : 0 < ε := hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos] at hbd
  intro hg0
  rw [hg0, norm_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (inv_pos.mpr hε_pos).le
    (abs_nonneg _)), abs_of_pos ha] at hbd
  have hmul := mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε_pos.le)) hε_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at hmul; linarith

private lemma isBigO_prod_eps {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hg : (fun ε ↦ g ε - b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ f ε * g ε - a * b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hf_O1 : f =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hf.trans isBigO_id_one).add (isBigO_const_one a)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  exact (((hf_O1.mul hg).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)).add (hf.const_mul_left b)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_inner_eps {u v : ℝ → E3} {a b : E3}
    (hu : (fun ε ↦ u ε - a) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hv : (fun ε ↦ v ε - b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ ⟪u ε, v ε⟫ - ⟪a, b⟫) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  have hu_O1 : u =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hu.trans isBigO_id_one).add (isBigO_const_one a)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  exact (((isBigO_inner hu_O1 hv).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)).add
    ((isBigO_inner hu (isBigO_const_one b)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_sub_right, inner_sub_left]; ring)
    EventuallyEq.rfl

private lemma isBigO_smul_eps {f : ℝ → ℝ} {v : ℝ → E3} {a : ℝ} {v₀ : E3}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε))
    (hv : (fun ε ↦ v ε - v₀) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ f ε • v ε - a • v₀) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
  rw [isBigO_e3_iff]; intro i
  refine (isBigO_prod_eps hf (isBigO_e3_iff.mp hv i)).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl

private lemma isBigO_pole_one_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - ε⁻¹ * a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg : (fun ε ↦ g ε - b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ f ε * g ε - ε⁻¹ * (a * b)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hf_pole : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε.1)]
      exact (one_le_inv₀ hε.1).mpr hε.2.le
    exact ((hf.trans h1).add (((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left a).congr'
      (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  exact (((hf_pole.mul hg).congr' EventuallyEq.rfl
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact inv_mul_cancel₀ hε.ne')).add
    (hf.const_mul_left b)).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_pole_one_smul {f : ℝ → ℝ} {v : ℝ → E3} {a : ℝ} {v₀ : E3}
    (hf : (fun ε ↦ f ε - ε⁻¹ * a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv : (fun ε ↦ v ε - v₀) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ f ε • v ε - (ε⁻¹ * a) • v₀) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isBigO_e3_iff]; intro i
  refine (isBigO_pole_one_mul hf (isBigO_e3_iff.mp hv i)).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]; rfl

private lemma eps_smul_gradient_normalRay_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {φ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (φ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ε • gradient (φ ε) (normalRay d y (ε * z)) -
        optimalProfileDeriv z • gradient d y)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine ((isBigO_smul (isBigO_refl (fun ε : ℝ ↦ ε) _) hgrad).congr' ?_
    (Eventually.of_forall fun _ ↦ (sq _).symm)).trans (isBigO_pow_one_le (by decide : 1 ≤ 2))
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z] with ε hε hε_lt
  rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul,
    (normalRay_tube_props hδ hcont hC2 heik hy hε_lt).2.1]

private lemma hasGradientAt_of_hasFDerivAt {f : E3 → ℝ} {g x : E3}
    (h : HasFDerivAt f (innerSL ℝ g) x) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]; convert h using 1; ext v; rfl

private lemma hasFDerivAt_innerSL_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  convert hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt using 1; ext v; rfl

private lemma fderiv_eq_inner_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (v : E3) : fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  rw [(hasFDerivAt_innerSL_gradient hf).fderiv]; rfl

private lemma hasGradientAt_comp_hasDerivAt {g : ℝ → ℝ} {f : E3 → ℝ} {g' : ℝ} {f' x : E3}
    (hg : HasDerivAt g g' (f x)) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ g (f y)) (g' • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hg.hasFDerivAt.comp x hf).congr_fderiv ?_
  ext v; simp [map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : E3 → ℝ} {x : E3}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma fderiv_eq_matVecMul_ambientJacobianMat {F : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (v : E3) :
    fderiv ℝ F x v = matVecMul (ambientJacobianMat F x) v := by
  ext i
  let p : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hproj := p.hasFDerivAt.comp x hF.hasFDerivAt
  have hcoord : (fderiv ℝ F x v).ofLp i = fderiv ℝ (p ∘ F) x v := by
    change p (fderiv ℝ F x v) = fderiv ℝ (p ∘ F) x v
    rw [hproj.fderiv]; rfl
  rw [hcoord, fderiv_eq_inner_gradient (p.differentiableAt.comp x hF)]
  change ⟪gradient (fun y ↦ F y i) x, v⟫ = (matVecMul (ambientJacobianMat F x) v).ofLp i
  rw [matVecMul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ambientJacobianMat_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma hasFDerivAt_inv_norm {g₀ : E3} (hg₀ : g₀ ≠ 0) :
    HasFDerivAt (fun g : E3 ↦ ‖g‖⁻¹) ((-(‖g₀‖ ^ 2)⁻¹) • innerSL ℝ (‖g₀‖⁻¹ • g₀)) g₀ := by
  have h0 := (hasGradientAt_sphereSignedDist 0 hg₀).hasFDerivAt
  rw [show sphereSignedDist 0 = fun g : E3 ↦ ‖g‖ from funext fun g ↦ by simp] at h0
  exact (hasDerivAt_inv (norm_ne_zero_iff.mpr hg₀)).comp_hasFDerivAt g₀
    (by convert h0 using 1; ext v; rfl)

private lemma hasFDerivAt_unitVec {g₀ : E3} (hg₀ : g₀ ≠ 0) :
    HasFDerivAt (fun g : E3 ↦ ‖g‖⁻¹ • g)
      (‖g₀‖⁻¹ • (ContinuousLinearMap.id ℝ E3 -
        (innerSL ℝ (‖g₀‖⁻¹ • g₀)).smulRight (‖g₀‖⁻¹ • g₀))) g₀ := by
  have hne : ‖g₀‖ ≠ 0 := norm_ne_zero_iff.mpr hg₀
  refine ((hasFDerivAt_inv_norm hg₀).smul (hasFDerivAt_id g₀)).congr_fderiv ?_
  ext v i
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, id_eq]
  field_simp [hne]; ring

end PrivateHelpers

/-! ### 1. Decompositions of $\nabla_\phi^{L^2}\mathcal{C}_\varepsilon$ and
$\nabla_\psi^{L^2}\mathcal{C}_\varepsilon$ -/

section GradientDecompositions

/-- Chemical-potential membrane coupling term
$A_\varepsilon(S, c, \phi, \psi, \rho_a)(y) = \mu_\varepsilon(\phi)(y)\,C_\psi(y)$. -/
noncomputable def couplingGradMembrA (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) : ℝ :=
  glChemPot ε φ y * couplingIntCortex S ε c ψ ρa y
theorem couplingGradMembrA_def (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) :
    couplingGradMembrA S ε c φ ψ ρa y = glChemPot ε φ y * couplingIntCortex S ε c ψ ρa y := rfl

/-- Gradient-transport membrane coupling term
$B_\varepsilon(S, c, \phi, \psi, \rho_a)(y) =
-\int_S \varepsilon g_\varepsilon(\psi)(x)\,\langle \nabla\phi(y), \nabla_y c(x, y, \rho_a(x),
\nu_\psi(x)) \rangle\,dx$. -/
noncomputable def couplingGradMembrB (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) : ℝ :=
  -∫ x in S, ε * glEnergyDensity ε ψ x *
    ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫
theorem couplingGradMembrB_def (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) :
    couplingGradMembrB S ε c φ ψ ρa y =
      -∫ x in S, ε * glEnergyDensity ε ψ x *
        ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫ := rfl

/-- Exact decomposition $\nabla_\phi^{L^2}\mathcal{C}_\varepsilon = A_\varepsilon + B_\varepsilon$
on $\Omega$. -/
theorem l2GradCouplingMembr_eq_add (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (y : E3) :
    l2GradCouplingMembr Ω ε c φ ψ ρa y =
      couplingGradMembrA Ω ε c φ ψ ρa y + couplingGradMembrB Ω ε c φ ψ ρa y := by
  rw [l2GradCouplingMembr_def, couplingGradMembrA_def, couplingGradMembrB_def, sub_eq_add_neg]

/-- Tubular–outer integral split of $\nabla_\phi^{L^2}\mathcal{C}_\varepsilon$ when $U \subseteq
\Omega$ is measurable and the cortex coupling integrands are integrable over $\Omega$. -/
theorem l2GradCouplingMembr_split_tube {Ω U : Set E3} (hU_sub : U ⊆ Ω) (hU_meas : MeasurableSet U)
    (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) (φ ψ ρa : E3 → ℝ) (y : E3)
    (h1 : IntegrableOn (fun x ↦ glEnergyDensity ε ψ x * c x y (ρa x) (pfUnitNormal ψ x)) Ω)
    (h2 : IntegrableOn (fun x ↦ ε * glEnergyDensity ε ψ x *
      ⟪gradient φ y, gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫) Ω) :
    l2GradCouplingMembr Ω ε c φ ψ ρa y =
      (couplingGradMembrA U ε c φ ψ ρa y + couplingGradMembrB U ε c φ ψ ρa y) +
      (couplingGradMembrA (Ω \ U) ε c φ ψ ρa y + couplingGradMembrB (Ω \ U) ε c φ ψ ρa y) := by
  have hsp1 := integral_inter_add_sdiff hU_meas h1
  have hsp2 := integral_inter_add_sdiff hU_meas h2
  rw [inter_eq_self_of_subset_right hU_sub] at hsp1 hsp2
  rw [l2GradCouplingMembr_def, couplingGradMembrA_def, couplingGradMembrA_def,
    couplingGradMembrB_def, couplingGradMembrB_def, couplingIntCortex_def, couplingIntCortex_def,
    couplingIntCortex_def, ← hsp1, ← hsp2]
  ring

/-- Chemical-potential cortex coupling term
$C_\varepsilon(S, c, \phi, \psi, \rho_a)(x) = \mu_\varepsilon(\psi)(x)\,C_\phi(x)$. -/
noncomputable def couplingGradCortexC (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : ℝ :=
  glChemPot ε ψ x * couplingIntMembr S ε c φ ψ ρa x
theorem couplingGradCortexC_def (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    couplingGradCortexC S ε c φ ψ ρa x =
      glChemPot ε ψ x * couplingIntMembr S ε c φ ψ ρa x := rfl

/-- Gradient-transport cortex coupling term $D_\varepsilon(S, c, \phi, \psi, \rho_a)(x)$. -/
noncomputable def couplingGradCortexD (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : ℝ :=
  -∫ y in S, ε * glEnergyDensity ε φ y *
    ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫
theorem couplingGradCortexD_def (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    couplingGradCortexD S ε c φ ψ ρa x =
      -∫ y in S, ε * glEnergyDensity ε φ y *
        ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫ := rfl

/-- Normal-variation divergence integrand inside $E_\varepsilon$:
$\mathrm{div}_x\bigl(g_\varepsilon(\psi)\,\|\nabla\psi\|^{-1}\,\mathbb{P}_{\nu_\psi}\,
\nabla_\nu c\bigr)(x)$ with membrane variable $y$. -/
noncomputable def cortexNormalDiv (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (ψ ρa : E3 → ℝ) (y x : E3) : ℝ :=
  euclideanDiv (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
    matVecMul (pfTangentProj ψ z) (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) x
theorem cortexNormalDiv_def (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) (ψ ρa : E3 → ℝ) (y x : E3) :
    cortexNormalDiv ε c ψ ρa y x = euclideanDiv (fun z ↦ (glEnergyDensity ε ψ z *
      ‖gradient ψ z‖⁻¹) • matVecMul (pfTangentProj ψ z)
        (gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z))) x := rfl

/-- Normal-variation divergence cortex coupling term
$E_\varepsilon(S, c, \phi, \psi, \rho_a)(x) =
-\int_S g_\varepsilon(\phi)(y)\,\mathrm{cortexNormalDiv}(\dots, y, x)\,dy$. -/
noncomputable def couplingGradCortexE (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) : ℝ :=
  -∫ y in S, glEnergyDensity ε φ y * cortexNormalDiv ε c ψ ρa y x
theorem couplingGradCortexE_def (S : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    couplingGradCortexE S ε c φ ψ ρa x =
      -∫ y in S, glEnergyDensity ε φ y * cortexNormalDiv ε c ψ ρa y x := rfl

/-- Exact decomposition $\nabla_\psi^{L^2}\mathcal{C}_\varepsilon = C_\varepsilon + D_\varepsilon
+ E_\varepsilon$ on $\Omega$. -/
theorem l2GradCouplingCortex_eq_sum (Ω : Set E3) (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ)
    (φ ψ ρa : E3 → ℝ) (x : E3) :
    l2GradCouplingCortex Ω ε c φ ψ ρa x =
      couplingGradCortexC Ω ε c φ ψ ρa x + couplingGradCortexD Ω ε c φ ψ ρa x +
        couplingGradCortexE Ω ε c φ ψ ρa x := by
  rw [l2GradCouplingCortex_def, couplingGradCortexC_def, couplingGradCortexD_def,
    couplingGradCortexE_def]
  simp only [cortexNormalDiv_def]; ring

/-- Tubular–outer integral split of $\nabla_\psi^{L^2}\mathcal{C}_\varepsilon$ when $U \subseteq
\Omega$ is measurable and all three membrane integrands are integrable over $\Omega$. -/
theorem l2GradCouplingCortex_split_tube {Ω U : Set E3} (hU_sub : U ⊆ Ω) (hU_meas : MeasurableSet U)
    (ε : ℝ) (c : E3 → E3 → ℝ → E3 → ℝ) (φ ψ ρa : E3 → ℝ) (x : E3)
    (h1 : IntegrableOn (fun y ↦ glEnergyDensity ε φ y * c x y (ρa x) (pfUnitNormal ψ x)) Ω)
    (h2 : IntegrableOn (fun y ↦ ε * glEnergyDensity ε φ y *
      ⟪gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x, gradient ψ x⟫) Ω)
    (h3 : IntegrableOn (fun y ↦ glEnergyDensity ε φ y * cortexNormalDiv ε c ψ ρa y x) Ω) :
    l2GradCouplingCortex Ω ε c φ ψ ρa x =
      (couplingGradCortexC U ε c φ ψ ρa x + couplingGradCortexD U ε c φ ψ ρa x +
        couplingGradCortexE U ε c φ ψ ρa x) +
      (couplingGradCortexC (Ω \ U) ε c φ ψ ρa x + couplingGradCortexD (Ω \ U) ε c φ ψ ρa x +
        couplingGradCortexE (Ω \ U) ε c φ ψ ρa x) := by
  have hsp1 := integral_inter_add_sdiff hU_meas h1
  have hsp2 := integral_inter_add_sdiff hU_meas h2
  have hsp3 := integral_inter_add_sdiff hU_meas h3
  rw [inter_eq_self_of_subset_right hU_sub] at hsp1 hsp2 hsp3
  rw [l2GradCouplingCortex_eq_sum, couplingGradCortexC_def, couplingGradCortexC_def,
    couplingGradCortexC_def, couplingIntMembr_def, couplingIntMembr_def, couplingIntMembr_def,
    couplingGradCortexD_def, couplingGradCortexD_def, couplingGradCortexD_def,
    couplingGradCortexE_def, couplingGradCortexE_def, couplingGradCortexE_def, ← hsp1, ← hsp2,
    ← hsp3]
  ring

end GradientDecompositions

/-! ### 2. First variation of the diffuse unit normal and differential identities -/

section DiffuseNormalVariation

/-- Exact directional derivative of $\varepsilon \mapsto \nu_{\psi_0 + \varepsilon s_1}(x)$ at
$\varepsilon = 0$: $\frac{1}{\|\nabla\psi_0(x)\|}\,\mathbb{P}_{\nu_{\psi_0}}(x)\,\nabla s_1(x)$
when $\nabla\psi_0(x) \ne 0$. -/
theorem hasDerivAt_pfUnitNormal_pert {ψ₀ s₁ : E3 → ℝ} {x : E3}
    (hψ₀ : DifferentiableAt ℝ ψ₀ x) (hs₁ : DifferentiableAt ℝ s₁ x) (hne : gradient ψ₀ x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ pfUnitNormal (fun z ↦ ψ₀ z + ε * s₁ z) x)
      (‖gradient ψ₀ x‖⁻¹ • matVecMul (pfTangentProj ψ₀ x) (gradient s₁ x)) 0 := by
  have hg_pert : ∀ ε : ℝ, gradient (fun z ↦ ψ₀ z + ε * s₁ z) x =
      gradient ψ₀ x + ε • gradient s₁ x := fun ε ↦ by
    have hfd : HasFDerivAt (fun z ↦ ψ₀ z + ε * s₁ z)
        (innerSL ℝ (gradient ψ₀ x + ε • gradient s₁ x)) x :=
      ((hasFDerivAt_innerSL_gradient hψ₀).fun_add
        ((hasFDerivAt_innerSL_gradient hs₁).const_mul ε)).congr_fderiv (by ext v; simp)
    exact (hasGradientAt_of_hasFDerivAt hfd).gradient
  have hline : HasDerivAt (fun ε : ℝ ↦ gradient ψ₀ x + ε • gradient s₁ x) (gradient s₁ x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (gradient s₁ x)).const_add _
  have hu : HasFDerivAt (fun g : E3 ↦ ‖g‖⁻¹ • g)
      (‖gradient ψ₀ x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 -
        (innerSL ℝ (‖gradient ψ₀ x‖⁻¹ • gradient ψ₀ x)).smulRight
          (‖gradient ψ₀ x‖⁻¹ • gradient ψ₀ x)))
      (gradient ψ₀ x + (0 : ℝ) • gradient s₁ x) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_unitVec hne
  have hcomp := hu.comp_hasDerivAt 0 hline
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · simp [pfUnitNormal_def, hg_pert]
  · simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, matVecMul_pfTangentProj,
      pfUnitNormal_def]

/-- First-order asymptotic perturbation bound for the diffuse normal:
$\nu_{\psi_0 + \varepsilon s_1}(x) - \nu_{\psi_0}(x) = O(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem pfUnitNormal_pert_sub_isBigO {ψ₀ s₁ : E3 → ℝ} {x : E3}
    (hψ₀ : DifferentiableAt ℝ ψ₀ x) (hs₁ : DifferentiableAt ℝ s₁ x) (hne : gradient ψ₀ x ≠ 0) :
    (fun ε : ℝ ↦ pfUnitNormal (fun z ↦ ψ₀ z + ε * s₁ z) x - pfUnitNormal ψ₀ x)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  simpa using (hasDerivAt_pfUnitNormal_pert hψ₀ hs₁ hne).isBigO_sub.congr'
    (Eventually.of_forall fun _ ↦ by simp [pfUnitNormal_def])
    (Eventually.of_forall fun _ ↦ by simp)

/-- First-order coupling-density perturbation bound: if $c(x, y, \cdot, \cdot)$ is differentiable
at $(\rho_0, \nu_{\psi_0}(x))$, then
$c(x, y, \rho_0 + \varepsilon r_1, \nu_{\psi_0 + \varepsilon s_1}(x)) -
c(x, y, \rho_0, \nu_{\psi_0}(x)) = O(\varepsilon)$ as $\varepsilon \to 0$. -/
theorem couplingDensity_pert_sub_isBigO {f : ℝ → E3 → ℝ} {ψ₀ s₁ : E3 → ℝ} {x : E3} {ρ₀ r₁ : ℝ}
    (hψ₀ : DifferentiableAt ℝ ψ₀ x) (hs₁ : DifferentiableAt ℝ s₁ x) (hne : gradient ψ₀ x ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (ρ₀, pfUnitNormal ψ₀ x)) :
    (fun ε : ℝ ↦ f (ρ₀ + ε * r₁) (pfUnitNormal (fun z ↦ ψ₀ z + ε * s₁ z) x) -
        f ρ₀ (pfUnitNormal ψ₀ x))
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hcurve : HasDerivAt (fun ε : ℝ ↦ (ρ₀ + ε * r₁, pfUnitNormal (fun z ↦ ψ₀ z + ε * s₁ z) x))
      (r₁, ‖gradient ψ₀ x‖⁻¹ • matVecMul (pfTangentProj ψ₀ x) (gradient s₁ x)) 0 :=
    (by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const r₁).const_add ρ₀ :
      HasDerivAt (fun ε : ℝ ↦ ρ₀ + ε * r₁) r₁ 0).prodMk
      (hasDerivAt_pfUnitNormal_pert hψ₀ hs₁ hne)
  have hf' : HasFDerivAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) (ρ₀, pfUnitNormal ψ₀ x))
      (ρ₀ + 0 * r₁, pfUnitNormal (fun z ↦ ψ₀ z + 0 * s₁ z) x) := by
    simpa only [zero_mul, add_zero] using hf.hasFDerivAt
  simpa using (hf'.comp_hasDerivAt 0 hcurve).isBigO_sub

/-- Exact ambient Jacobian of the diffuse unit normal $\nu_\psi$ at a $C^2$ point with
$\nabla\psi(x) \ne 0$:
$\nabla_x \nu_\psi(x) = \|\nabla\psi(x)\|^{-1}\,\mathbb{P}_{\nu_\psi}(x)\,\nabla^2\psi(x)$. -/
theorem ambientJacobianMat_pfUnitNormal_eq {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    ambientJacobianMat (pfUnitNormal ψ) x =
      ‖gradient ψ x‖⁻¹ • (pfTangentProj ψ x * euclideanHessian ψ x) := by
  have hgd := differentiableAt_gradient_of_contDiffAt_two hψ
  have hcomp : HasFDerivAt (pfUnitNormal ψ)
      ((‖gradient ψ x‖⁻¹ • (ContinuousLinearMap.id ℝ E3 -
        (innerSL ℝ (‖gradient ψ x‖⁻¹ • gradient ψ x)).smulRight
          (‖gradient ψ x‖⁻¹ • gradient ψ x))).comp (fderiv ℝ (gradient ψ) x)) x :=
    (hasFDerivAt_unitVec hne).comp x hgd.hasFDerivAt
  ext i j
  have h_e3 : fderiv ℝ (pfUnitNormal ψ) x (stdBasisVec j) =
      ‖gradient ψ x‖⁻¹ • matVecMul (pfTangentProj ψ x)
        (matVecMul (euclideanHessian ψ x) (stdBasisVec j)) := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      fderiv_gradient_eq_matVecMul_euclideanHessian hgd, matVecMul_pfTangentProj,
      pfUnitNormal_def]
  have hi := congrArg (fun v : E3 ↦ v i) h_e3
  rw [fderiv_eq_matVecMul_ambientJacobianMat hcomp.differentiableAt, matVecMul_stdBasisVec_apply,
    PiLp.smul_apply, smul_eq_mul, ← matVecMul_mul, matVecMul_stdBasisVec_apply] at hi
  simpa only [Matrix.smul_apply, smul_eq_mul] using hi

/-- Exact gradient of $\|\nabla\psi\|^{-1}$ at a $C^2$ point with $\nabla\psi(x) \ne 0$:
$\nabla(\|\nabla\psi\|^{-1})(x) = -\|\nabla\psi(x)\|^{-2}\,\nabla^2\psi(x)\,\nu_\psi(x)$. -/
theorem gradient_inv_norm_gradient_eq {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    gradient (fun z ↦ ‖gradient ψ z‖⁻¹) x =
      (-(‖gradient ψ x‖ ^ 2)⁻¹) • matVecMul (euclideanHessian ψ x) (pfUnitNormal ψ x) := by
  have hgd := differentiableAt_gradient_of_contDiffAt_two hψ
  have hcomp := (hasFDerivAt_inv_norm hne).comp x hgd.hasFDerivAt
  apply ext_inner_right ℝ; intro v
  change ⟪gradient ((fun g : E3 ↦ ‖g‖⁻¹) ∘ gradient ψ) x, v⟫ = _
  rw [← fderiv_eq_inner_gradient hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    fderiv_gradient_eq_matVecMul_euclideanHessian hgd, ← pfUnitNormal_def,
    ← inner_matVecMul_of_isSymm (euclideanHessian_isSymm hψ), smul_eq_mul, ← real_inner_smul_left]

end DiffuseNormalVariation

/-! ### 3. Lemma 4.1: Normal, projector, and phase-field Hessian inner expansions -/

section NormalAndHessianExpansions

/-- Lemma 4.1 (4.4): diffuse unit normal expansion $\nu_{\psi_\varepsilon}(x_\varepsilon) =
\nabla d(x_\varepsilon) + O(\varepsilon^2)$ along normal rays when
$\nabla\psi_\varepsilon(x_\varepsilon) = \varepsilon^{-1} q'(z) \nabla d(x_\varepsilon) +
O(\varepsilon)$. -/
theorem pfUnitNormal_normalRay_sub_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ pfUnitNormal (ψ ε) (normalRay d y (ε * z)) -
        gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  obtain ⟨-, hinv_O, hsc⟩ := inv_gradNorm_optimalProfile_props hδ hcont heik hy z hgrad
  have h1 := (isBigO_smul hinv_O hgrad).congr' EventuallyEq.rfl
    (Eventually.of_forall fun ε ↦ (sq ε).symm)
  have h2 := (isBigO_smul hsc (gradient_normalRay_isBigO_one hδ hcont heik hy z)).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  refine (h1.add h2).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only [pfUnitNormal_def]
  rw [smul_sub, smul_smul, sub_smul, one_smul]; abel

/-- Diffuse tangential projection expansion $\mathbb{P}_{\nu_{\psi_\varepsilon}}(x_\varepsilon) -
P_d(x_\varepsilon) = O(\varepsilon^2)$ along normal rays. -/
theorem pfTangentProj_normalRay_sub_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ pfTangentProj (ψ ε) (normalRay d y (ε * z)) -
        tangentProjMatrix d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hν := pfUnitNormal_normalRay_sub_isBigO hδ hcont heik hy z hgrad
  have hνd := gradient_normalRay_isBigO_one hδ hcont heik hy z
  have h1 := (isBigO_outerProd hν hνd).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ mul_one _)
  have h2 := (isBigO_outerProd hνd hν).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)
  have h3 := (isBigO_outerProd hν hν).congr' EventuallyEq.rfl
    (Eventually.of_forall fun ε ↦ show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring)
  refine (((h1.add h2).add (h3.trans (isBigO_pow_le (by decide : 2 ≤ 4)))).neg_left).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, pfTangentProj_def,
    tangentProjMatrix_def, Matrix.one_apply, outerProd_apply, PiLp.sub_apply]
  ring

/-- Annihilation of $\nabla d$ by the diffuse tangential projector to second order:
$\mathbb{P}_{\nu_{\psi_\varepsilon}}(x_\varepsilon)\,\nabla d(x_\varepsilon) = O(\varepsilon^2)$. -/
theorem matVecMul_pfTangentProj_normalRay_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ matVecMul (pfTangentProj (ψ ε) (normalRay d y (ε * z)))
        (gradient d (normalRay d y (ε * z))))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hP := pfTangentProj_normalRay_sub_isBigO hδ hcont heik hy z hgrad
  have hνd := gradient_normalRay_isBigO_one hδ hcont heik hy z
  refine (isBigO_matVecMul hP hνd).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_normalRay_mem_openTube hδ hcont hy z] with ε hx_mem
  rw [sub_matVecMul, matVecMul_tangentProjMatrix_gradient_eq_zero (heik.2 _ hx_mem), sub_zero]

/-- Exact ambient Hessian formula for the optimal profile $x \mapsto q(d(x)/\varepsilon)$ on a
$C^2$ open tube:
$\nabla^2(q(d/\varepsilon))(x) = \varepsilon^{-2} q''(d(x)/\varepsilon)\,\nabla d(x)\otimes\nabla
d(x) + \varepsilon^{-1} q'(d(x)/\varepsilon)\,\nabla^2 d(x)$. -/
theorem hessian_optimalProfile_scaledDist_eq {d : E3 → ℝ} {δ : ℝ} (ε : ℝ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) {x : E3} (hx : x ∈ openTube d δ) :
    euclideanHessian (fun w ↦ optimalProfile (d w / ε)) x =
      ((ε⁻¹) ^ 2 * optimalProfileDeriv2 (d x / ε)) •
          outerProd (gradient d x) (gradient d x) +
        (ε⁻¹ * optimalProfileDeriv (d x / ε)) • euclideanHessian d x := by
  have hU := isOpen_openTube hcont δ
  have hgrad_ev : gradient (fun w ↦ optimalProfile (d w / ε)) =ᶠ[𝓝 x]
      fun w ↦ (ε⁻¹ * optimalProfileDeriv (d w / ε)) • gradient d w := by
    filter_upwards [hU.mem_nhds hx] with w hw
    have hdw := ((hC2 w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ (d w) := by
      simpa using (hasDerivAt_id' (d w)).div_const ε
    have hq : HasDerivAt (fun r : ℝ ↦ optimalProfile (r / ε))
        (ε⁻¹ * optimalProfileDeriv (d w / ε)) (d w) :=
      (HasDerivAt.comp (h₂ := optimalProfile) (d w)
        (hasDerivAt_optimalProfile (d w / ε)) hdiv).congr_deriv (mul_comm _ _)
    exact (hasGradientAt_comp_hasDerivAt hq hdw.hasGradientAt).gradient
  have hdx2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hgd_diff := differentiableAt_gradient_of_contDiffAt_two hdx2
  have hc_fd : HasFDerivAt (fun w ↦ ε⁻¹ * optimalProfileDeriv (d w / ε))
      (((ε⁻¹) ^ 2 * optimalProfileDeriv2 (d x / ε)) • innerSL ℝ (gradient d x)) x := by
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) ε⁻¹ (d x) := by
      simpa using (hasDerivAt_id' (d x)).div_const ε
    have hq' : HasDerivAt (fun r : ℝ ↦ ε⁻¹ * optimalProfileDeriv (r / ε))
        ((ε⁻¹) ^ 2 * optimalProfileDeriv2 (d x / ε)) (d x) :=
      ((HasDerivAt.comp (h₂ := optimalProfileDeriv) (d x)
        (hasDerivAt_optimalProfileDeriv (d x / ε)) hdiv).const_mul ε⁻¹).congr_deriv (by ring)
    exact (hq'.comp_hasFDerivAt x
      (hasFDerivAt_innerSL_gradient (hdx2.differentiableAt (by norm_num)))).congr_fderiv
      (by ext v; simp [smul_eq_mul])
  have hprod : HasFDerivAt (fun w ↦ (ε⁻¹ * optimalProfileDeriv (d w / ε)) • gradient d w)
      ((ε⁻¹ * optimalProfileDeriv (d x / ε)) • fderiv ℝ (gradient d) x +
        (((ε⁻¹) ^ 2 * optimalProfileDeriv2 (d x / ε)) • innerSL ℝ (gradient d x)).smulRight
          (gradient d x)) x := hc_fd.smul hgd_diff.hasFDerivAt
  have hgrad_diff : DifferentiableAt ℝ (gradient (fun w ↦ optimalProfile (d w / ε))) x :=
    hprod.differentiableAt.congr_of_eventuallyEq hgrad_ev
  ext i j
  rw [euclideanHessian_apply_eq_inner hgrad_diff i j, hgrad_ev.fderiv_eq, hprod.fderiv,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    fderiv_gradient_eq_matVecMul_euclideanHessian hgd_diff]
  simp only [inner_stdBasisVec_left, PiLp.add_apply, PiLp.smul_apply, matVecMul_stdBasisVec_apply,
    inner_stdBasisVec_right, Matrix.add_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul]
  ring

private lemma hessian_secondOrder_profile_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) :
    (fun ε : ℝ ↦ euclideanHessian (fun w ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε w))
          (normalRay d y (ε * z)) -
        deriv (deriv (fun s ↦ ψ₂ (y, s))) z •
          outerProd (gradient d (normalRay d y (ε * z))) (gradient d (normalRay d y (ε * z))))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  let gz : E3 × ℝ → ℝ := fun r ↦ fderiv ℝ ψ₂ r (0, 1)
  let gy : Fin 3 → E3 × ℝ → ℝ := fun k r ↦ fderiv ℝ ψ₂ r (stdBasisVec k, 0)
  let W : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun w ↦
    tangentProjMatrix d w - d w • euclideanHessian d w
  have hgz_cd : ContDiff ℝ 1 gz :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).contDiff.comp
      (hψ₂.fderiv_right (m := 1) (by norm_num))
  have hgy_cd (k : Fin 3) : ContDiff ℝ 1 (gy k) :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasisVec k, (0 : ℝ))).contDiff.comp
      (hψ₂.fderiv_right (m := 1) (by norm_num))
  have hgd_cd := contDiffOn_gradient_of_contDiffOn hU hC3
  have hgd_coord (m : Fin 3) : ContDiffOn ℝ 1 (fun w ↦ gradient d w m) (openTube d δ) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) m).contDiff.comp_contDiffOn hgd_cd).of_le one_le_two
  have hW_cd (i k : Fin 3) : ContDiffOn ℝ 1 (fun w ↦ W w i k) (openTube d δ) := by
    rw [show (fun w ↦ W w i k) = fun w ↦
        ((if i = k then (1 : ℝ) else 0) - gradient d w i * gradient d w k) -
          d w * euclideanHessian d w i k from funext fun w ↦ by
      simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, tangentProjMatrix_apply]]
    exact (contDiffOn_const.sub ((hgd_coord i).mul (hgd_coord k))).sub
      ((hC3.of_le (by norm_num)).mul (contDiffOn_euclideanHessian_apply (n := 1) hU hC3 i k))
  have hgz_z : deriv (deriv (fun s ↦ ψ₂ (y, s))) z = fderiv ℝ gz (y, z) (0, 1) := by
    rw [show deriv (fun s ↦ ψ₂ (y, s)) = fun s ↦ gz (y, s) from funext fun s ↦
      ((hψ₂.differentiable (by norm_num) (y, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))).deriv]
    exact ((hgz_cd.differentiable one_ne_zero (y, z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z))).deriv
  have hΦ_fd (ε : ℝ) {w : E3} (hw : w ∈ openTube d δ) :
      HasFDerivAt (interfacialCoord d ε)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (W w)).prod (ε⁻¹ • innerSL ℝ (gradient d w))) w := by
    have hdw2 := (hC2 w hw).contDiffAt (hU.mem_nhds hw)
    have h2 : HasFDerivAt (fun u ↦ d u / ε) (ε⁻¹ • innerSL ℝ (gradient d w)) w := by
      rw [show (fun u ↦ d u / ε) = fun u ↦ ε⁻¹ * d u from funext fun u ↦ div_eq_inv_mul _ _]
      exact (hasFDerivAt_innerSL_gradient (hdw2.differentiableAt (by norm_num))).const_mul ε⁻¹
    exact (hasFDerivAt_closestPointMap hdw2).prodMk h2
  have hcomp_fd {g : E3 × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (ε : ℝ) {w : E3} (hw : w ∈ openTube d δ) :
      DifferentiableAt ℝ (fun u ↦ g (interfacialCoord d ε u)) w ∧
      ∀ j : Fin 3, fderiv ℝ (fun u ↦ g (interfacialCoord d ε u)) w (EuclideanSpace.single j 1) =
        fderiv ℝ g (interfacialCoord d ε w) (matVecMul (W w) (stdBasisVec j), 0) +
          ε⁻¹ * gradient d w j * fderiv ℝ g (interfacialCoord d ε w) (0, 1) := by
    have hgf := (hg.differentiable one_ne_zero (interfacialCoord d ε w)).hasFDerivAt.comp w
      (hΦ_fd ε hw)
    refine ⟨hgf.differentiableAt, fun j ↦ ?_⟩
    change fderiv ℝ (g ∘ interfacialCoord d ε) w (EuclideanSpace.single j 1) = _
    rw [hgf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      innerSL_apply_apply, ← stdBasisVec_def, inner_stdBasisVec_right, ← matVecMul_def, smul_eq_mul,
      show (matVecMul (W w) (stdBasisVec j), ε⁻¹ * gradient d w j) =
        (matVecMul (W w) (stdBasisVec j), 0) + (ε⁻¹ * gradient d w j) • ((0 : E3), (1 : ℝ)) by
        ext <;> simp, map_add, map_smul, smul_eq_mul]
  have hgrad_coord {ε : ℝ} (hε : ε ≠ 0) {w : E3} (hw : w ∈ openTube d δ) (i : Fin 3) :
      gradient (fun u ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε u)) w i =
        ε * gz (interfacialCoord d ε w) * gradient d w i +
          ε ^ 2 * ∑ k : Fin 3, W w i k * gy k (interfacialCoord d ε w) := by
    have hdw2 := (hC2 w hw).contDiffAt (hU.mem_nhds hw)
    have hW_symm : (W w).IsSymm :=
      (tangentProjMatrix_isSymm d w).sub ((euclideanHessian_isSymm hdw2).smul (d w))
    let gvec : E3 := (ε * gz (interfacialCoord d ε w)) • gradient d w +
      WithLp.toLp 2 (fun m ↦ ε ^ 2 * ∑ k : Fin 3, W w m k * gy k (interfacialCoord d ε w))
    have hfd : HasFDerivAt (fun u ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε u)) (innerSL ℝ gvec) w := by
      refine (((hψ₂.differentiable (by norm_num) (interfacialCoord d ε w)).hasFDerivAt.comp w
        (hΦ_fd ε hw)).const_mul (ε ^ 2)).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        innerSL_apply_apply, ← matVecMul_def, smul_eq_mul]
      set u := matVecMul (W w) v
      let L₁ : E3 →L[ℝ] ℝ := (fderiv ℝ ψ₂ (interfacialCoord d ε w)).comp
        (ContinuousLinearMap.inl ℝ E3 ℝ)
      have hu_eval : fderiv ℝ ψ₂ (interfacialCoord d ε w) (u, 0) =
          ∑ k : Fin 3, u k * gy k (interfacialCoord d ε w) := by
        change L₁ u = _
        conv_lhs => rw [← sum_smul_stdBasisVec u, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]; rfl
      have hsp : (u, ε⁻¹ * ⟪gradient d w, v⟫) =
          (u, 0) + (ε⁻¹ * ⟪gradient d w, v⟫) • ((0 : E3), (1 : ℝ)) := by ext <;> simp
      have hsum_u : ∑ k : Fin 3, u k * gy k (interfacialCoord d ε w) =
          ∑ m : Fin 3, (∑ k : Fin 3, W w m k * gy k (interfacialCoord d ε w)) * v m := by
        simp_rw [show ∀ k, u k = ∑ m : Fin 3, W w m k * v m from fun k ↦ by
          rw [matVecMul_apply]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hW_symm.apply k m]]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsp, map_add, hu_eval, map_smul, smul_eq_mul]
      change ε ^ 2 * ((∑ k : Fin 3, u k * gy k (interfacialCoord d ε w)) +
        ε⁻¹ * ⟪gradient d w, v⟫ * gz (interfacialCoord d ε w)) = ⟪gvec, v⟫
      rw [hsum_u, show ⟪gvec, v⟫ = (ε * gz (interfacialCoord d ε w)) * ⟪gradient d w, v⟫ +
          ∑ m : Fin 3, (ε ^ 2 * ∑ k : Fin 3, W w m k * gy k (interfacialCoord d ε w)) * v m by
        dsimp only [gvec]; rw [inner_add_left, real_inner_smul_left, PiLp.inner_apply]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring,
        mul_add, Finset.mul_sum, show ε ^ 2 * (ε⁻¹ * ⟪gradient d w, v⟫ *
          gz (interfacialCoord d ε w)) = ε * gz (interfacialCoord d ε w) * ⟪gradient d w, v⟫ by
          field_simp [hε], add_comm]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
    rw [(hasGradientAt_of_hasFDerivAt hfd).gradient]; simp [gvec, smul_eq_mul]
  rw [isBigO_matrix_iff]; intro i j
  set x : ℝ → E3 := fun ε ↦ normalRay d y (ε * z)
  let B : E3 → ℝ := fun w ↦
    fderiv ℝ gz (y, z) (matVecMul (W w) (stdBasisVec j), 0) * gradient d w i +
      gz (y, z) * fderiv ℝ (fun u ↦ gradient d u i) w (EuclideanSpace.single j 1) +
      ∑ k : Fin 3, W w i k * gradient d w j * fderiv ℝ (gy k) (y, z) (0, 1)
  let C : E3 → ℝ := fun w ↦
    ∑ k : Fin 3, (fderiv ℝ (fun u ↦ W u i k) w (EuclideanSpace.single j 1) * gy k (y, z) +
      W w i k * fderiv ℝ (gy k) (y, z) (matVecMul (W w) (stdBasisVec j), 0))
  have hWj_cont : ContinuousOn (fun w ↦ matVecMul (W w) (stdBasisVec j)) (openTube d δ) := by
    rw [show (fun w ↦ matVecMul (W w) (stdBasisVec j)) =
      fun w ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun m ↦ W w m j) from funext fun w ↦ by
        ext m; exact (matVecMul_stdBasisVec_apply (W w) m j).trans rfl]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun m ↦ (hW_cd m j).continuousOn)
  have hB_cont : ContinuousOn B (openTube d δ) := by
    have hL0 := ((fderiv ℝ gz (y, z)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)).continuous
    have hfd_gi : ContinuousOn
        (fun w ↦ fderiv ℝ (fun u ↦ gradient d u i) w (EuclideanSpace.single j 1))
        (openTube d δ) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
        (((hgd_coord i).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
          fun w hw ↦ (fderivWithin_of_isOpen hU hw).symm)
    have hterm (k : Fin 3) : ContinuousOn
        (fun w ↦ W w i k * gradient d w j * fderiv ℝ (gy k) (y, z) (0, 1)) (openTube d δ) :=
      ((hW_cd i k).continuousOn.mul (hgd_coord j).continuousOn).mul continuousOn_const
    have hsum : ContinuousOn
        (fun w ↦ ∑ k : Fin 3, W w i k * gradient d w j * fderiv ℝ (gy k) (y, z) (0, 1))
        (openTube d δ) := by
      simp only [Fin.sum_univ_three]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact (((hL0.comp_continuousOn hWj_cont).mul (hgd_coord i).continuousOn).add
      (continuousOn_const.mul hfd_gi)).add hsum
  have hC_cont : ContinuousOn C (openTube d δ) := by
    have hterm (k : Fin 3) : ContinuousOn (fun w ↦
        fderiv ℝ (fun u ↦ W u i k) w (EuclideanSpace.single j 1) * gy k (y, z) +
          W w i k * fderiv ℝ (gy k) (y, z) (matVecMul (W w) (stdBasisVec j), 0))
        (openTube d δ) := by
      have hLk := ((fderiv ℝ (gy k) (y, z)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)).continuous
      have hfd_W : ContinuousOn
          (fun w ↦ fderiv ℝ (fun u ↦ W u i k) w (EuclideanSpace.single j 1)) (openTube d δ) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous
          |>.comp_continuousOn (((hW_cd i k).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun w hw ↦ (fderivWithin_of_isOpen hU hw).symm)
      exact (hfd_W.mul continuousOn_const).add
        ((hW_cd i k).continuousOn.mul (hLk.comp_continuousOn hWj_cont))
    dsimp only [C]; simp only [Fin.sum_univ_three]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have h1 : (fun ε : ℝ ↦ ε * B (x ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul
      (continuousOn_tube_isBigO_one hδ hcont hy z hB_cont)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have h2 : (fun ε : ℝ ↦ ε ^ 2 * C (x ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) _).mul
      (continuousOn_tube_isBigO_one hδ hcont hy z hC_cont)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).trans
      (isBigO_pow_one_le (by decide : 1 ≤ 2))
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z] with ε hε hε_lt
  obtain ⟨hx_mem, -, hd_x, hP_x⟩ := normalRay_tube_props hδ hcont hC2 heik hy hε_lt
  have hcoord_x : interfacialCoord d ε (x ε) = (y, z) := by
    rw [interfacialCoord_def, hP_x, hd_x, mul_div_cancel_left₀ z hε.ne']
  have hev : (fun w ↦ gradient (fun u ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε u)) w i) =ᶠ[𝓝 (x ε)]
      fun w ↦ (ε * gz (interfacialCoord d ε w)) * gradient d w i +
        ε ^ 2 * ∑ k : Fin 3, W w i k * gy k (interfacialCoord d ε w) :=
    Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun w hw ↦ by
      simpa only [mul_assoc] using hgrad_coord hε.ne' hw i
  have hgz_d : DifferentiableAt ℝ (fun u ↦ gz (interfacialCoord d ε u)) (x ε) :=
    (hcomp_fd hgz_cd ε hx_mem).1
  have hgz_xj : fderiv ℝ (fun u ↦ gz (interfacialCoord d ε u)) (x ε)
      (EuclideanSpace.single j 1) =
      fderiv ℝ gz (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
        ε⁻¹ * gradient d (x ε) j * fderiv ℝ gz (y, z) (0, 1) := by
    rw [← hcoord_x]; exact (hcomp_fd hgz_cd ε hx_mem).2 j
  have hgy_d : ∀ k, DifferentiableAt ℝ (fun u ↦ gy k (interfacialCoord d ε u)) (x ε) :=
    fun k ↦ (hcomp_fd (hgy_cd k) ε hx_mem).1
  have hgy_f : ∀ k, fderiv ℝ (fun u ↦ gy k (interfacialCoord d ε u)) (x ε)
      (EuclideanSpace.single j 1) =
      fderiv ℝ (gy k) (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
        ε⁻¹ * gradient d (x ε) j * fderiv ℝ (gy k) (y, z) (0, 1) := fun k ↦ by
    rw [← hcoord_x]; exact (hcomp_fd (hgy_cd k) ε hx_mem).2 j
  have hgi_d : DifferentiableAt ℝ (fun u ↦ gradient d u i) (x ε) :=
    ((hgd_coord i (x ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)).differentiableAt one_ne_zero
  have hW_d : ∀ k, DifferentiableAt ℝ (fun u ↦ W u i k) (x ε) := fun k ↦
    ((hW_cd i k (x ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)).differentiableAt one_ne_zero
  change ε * B (x ε) + ε ^ 2 * C (x ε) =
    (euclideanHessian (fun w ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε w)) (x ε) -
      deriv (deriv (fun s ↦ ψ₂ (y, s))) z • outerProd (gradient d (x ε)) (gradient d (x ε))) i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul, hgz_z]
  rw [euclideanHessian_apply, hev.fderiv_eq,
    fderiv_fun_add ((hgz_d.const_mul ε).fun_mul hgi_d)
      ((DifferentiableAt.fun_sum fun k _ ↦ (hW_d k).fun_mul (hgy_d k)).const_mul (ε ^ 2)),
    add_apply, fderiv_fun_mul (hgz_d.const_mul ε) hgi_d, add_apply,
    fderiv_const_mul hgz_d, fderiv_const_mul
      (DifferentiableAt.fun_sum fun k _ ↦ (hW_d k).fun_mul (hgy_d k)),
    fderiv_fun_sum fun k _ ↦ (hW_d k).fun_mul (hgy_d k)]
  simp only [smul_apply, sum_apply, smul_eq_mul, hgz_xj, hcoord_x]
  have hsum_eq : ∑ c : Fin 3, fderiv ℝ (fun u ↦ W u i c * gy c (interfacialCoord d ε u)) (x ε)
        (EuclideanSpace.single j 1) =
      ∑ k : Fin 3, (gy k (y, z) * fderiv ℝ (fun u ↦ W u i k) (x ε) (EuclideanSpace.single j 1) +
        W (x ε) i k * (fderiv ℝ (gy k) (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
          ε⁻¹ * gradient d (x ε) j * fderiv ℝ (gy k) (y, z) (0, 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [fderiv_fun_mul (hW_d k) (hgy_d k), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, hgy_f k, hcoord_x]; ring
  have hsum2 : ε ^ 2 * ∑ k : Fin 3, (gy k (y, z) *
        fderiv ℝ (fun u ↦ W u i k) (x ε) (EuclideanSpace.single j 1) +
        W (x ε) i k * (fderiv ℝ (gy k) (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
          ε⁻¹ * gradient d (x ε) j * fderiv ℝ (gy k) (y, z) (0, 1))) =
      ε * (∑ k : Fin 3, W (x ε) i k * gradient d (x ε) j * fderiv ℝ (gy k) (y, z) (0, 1)) +
        ε ^ 2 * C (x ε) := by
    dsimp only [C]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hε.ne']; ring
  have h1_c : ε * (fderiv ℝ gz (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
      ε⁻¹ * gradient d (x ε) j * fderiv ℝ gz (y, z) (0, 1)) =
      ε * fderiv ℝ gz (y, z) (matVecMul (W (x ε)) (stdBasisVec j), 0) +
        gradient d (x ε) j * fderiv ℝ gz (y, z) (0, 1) := by field_simp [hε.ne']
  rw [hsum_eq, hsum2, h1_c]
  dsimp only [B]; ring

/-- Lemma 4.1 (4.5): full inner asymptotic expansion of the phase-field Euclidean Hessian along
$x_\varepsilon = y + \varepsilon z \nabla d(y)$. -/
theorem pfHessian_normalRay_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube d δ,
      ψ ε w = optimalProfile (d w / ε) + ε ^ 2 * ψ₂ (interfacialCoord d ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (rem ε) (normalRay d y (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ euclideanHessian (ψ ε) (normalRay d y (ε * z)) -
        (((ε⁻¹) ^ 2 * optimalProfileDeriv2 z) •
            outerProd (gradient d (normalRay d y (ε * z))) (gradient d (normalRay d y (ε * z))) +
          (ε⁻¹ * optimalProfileDeriv z) • euclideanHessian d (normalRay d y (ε * z)) +
          deriv (deriv (fun s ↦ ψ₂ (y, s))) z •
            outerProd (gradient d (normalRay d y (ε * z)))
              (gradient d (normalRay d y (ε * z)))))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  refine ((hessian_secondOrder_profile_isBigO hδ hcont hC3 heik hy z hψ₂).add hrem).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z, hdecomp, hrem_cd] with
    ε hε hε_lt hdec hrcd
  set x := normalRay d y (ε * z)
  obtain ⟨hx_mem, -, hd_x, -⟩ := normalRay_tube_props hδ hcont hC2 heik hy hε_lt
  let f₀ : E3 → ℝ := fun w ↦ optimalProfile (d w / ε)
  let f₂ : E3 → ℝ := fun w ↦ ε ^ 2 * ψ₂ (interfacialCoord d ε w)
  have hdx2 := (hC2 x hx_mem).contDiffAt (hU.mem_nhds hx_mem)
  have hgrad_add : ∀ᶠ w in 𝓝 x, gradient (ψ ε) w = gradient f₀ w + gradient f₂ w +
      gradient (rem ε) w := by
    filter_upwards [hU.mem_nhds hx_mem, hrcd.eventually (by simp)] with w hw hrcdw
    have hrw := hrcdw.differentiableAt (by norm_num)
    have hev_w : ψ ε =ᶠ[𝓝 w] fun u ↦ (f₀ u + f₂ u) + rem ε u :=
      Filter.eventually_of_mem (hU.mem_nhds hw) fun u hu ↦ by simp [f₀, f₂, hdec u hu]
    have hdw2 := (hC2 w hw).contDiffAt (hU.mem_nhds hw)
    have hd_f₀ : DifferentiableAt ℝ f₀ w :=
      (contDiff_optimalProfile.contDiffAt.comp w (hdw2.div_const ε)).differentiableAt (by norm_num)
    have hcp2_w := (contDiffOn_closestPointMap hU hC3 w hw).contDiffAt (hU.mem_nhds hw)
    have hd_f₂ : DifferentiableAt ℝ f₂ w :=
      ((contDiffAt_const (c := ε ^ 2)).mul
        (hψ₂.contDiffAt.comp w (hcp2_w.prodMk (hdw2.div_const ε)))).differentiableAt (by norm_num)
    have h12 : gradient (fun u ↦ f₀ u + f₂ u) w = gradient f₀ w + gradient f₂ w :=
      (hasGradientAt_of_hasFDerivAt (((hasFDerivAt_innerSL_gradient hd_f₀).fun_add
        (hasFDerivAt_innerSL_gradient hd_f₂)).congr_fderiv (by ext v; simp))).gradient
    have h123 : gradient (fun u ↦ (f₀ u + f₂ u) + rem ε u) w =
        gradient (fun u ↦ f₀ u + f₂ u) w + gradient (rem ε) w :=
      (hasGradientAt_of_hasFDerivAt
        (((hasFDerivAt_innerSL_gradient (hd_f₀.fun_add hd_f₂)).fun_add
          (hasFDerivAt_innerSL_gradient hrw)).congr_fderiv (by ext v; simp))).gradient
    rw [hev_w.gradient_eq, h123, h12]
  have hf₀_diff := differentiableAt_gradient_of_contDiffAt_two
    (contDiff_optimalProfile.contDiffAt.comp x (hdx2.div_const ε))
  have hf₂_diff := differentiableAt_gradient_of_contDiffAt_two ((contDiffAt_const (c := ε ^ 2)).mul
    (hψ₂.contDiffAt.comp x (((contDiffOn_closestPointMap hU hC3 x hx_mem).contDiffAt
      (hU.mem_nhds hx_mem)).prodMk (hdx2.div_const ε))))
  have hrem_diff := differentiableAt_gradient_of_contDiffAt_two hrcd
  have hH_add : euclideanHessian (ψ ε) x =
      euclideanHessian f₀ x + euclideanHessian f₂ x + euclideanHessian (rem ε) x := by
    ext i j
    have hi : (fun w ↦ gradient (ψ ε) w i) =ᶠ[𝓝 x]
        fun w ↦ (gradient f₀ w i + gradient f₂ w i) + gradient (rem ε) w i :=
      hgrad_add.mono fun w hw ↦ by simp [hw]
    have hd0 : DifferentiableAt ℝ (fun w ↦ gradient f₀ w i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hf₀_diff
    have hd2 : DifferentiableAt ℝ (fun w ↦ gradient f₂ w i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hf₂_diff
    have hdr : DifferentiableAt ℝ (fun w ↦ gradient (rem ε) w i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hrem_diff
    rw [euclideanHessian_apply, hi.fderiv_eq, fderiv_fun_add (hd0.fun_add hd2) hdr,
      fderiv_fun_add hd0 hd2]
    simp [euclideanHessian_apply]
  have hf₀_hess := hessian_optimalProfile_scaledDist_eq ε hcont hC2 hx_mem
  rw [hd_x, mul_div_cancel_left₀ z hε.ne'] at hf₀_hess
  change euclideanHessian f₂ x - _ + euclideanHessian (rem ε) x = _
  rw [hH_add, show euclideanHessian f₀ x = _ from hf₀_hess]; abel

/-- Inner expansion of the diffuse-normal Jacobian
$\nabla_x \nu_{\psi_\varepsilon}(x_\varepsilon) = P_d(x_\varepsilon)\,\nabla^2 d(x_\varepsilon) +
O(\varepsilon)$ along normal rays. -/
theorem ambientJacobianMat_pfUnitNormal_normalRay_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube d δ,
      ψ ε w = optimalProfile (d w / ε) + ε ^ 2 * ψ₂ (interfacialCoord d ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (rem ε) (normalRay d y (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ambientJacobianMat (pfUnitNormal (ψ ε)) (normalRay d y (ε * z)) -
        tangentProjMatrix d (normalRay d y (ε * z)) * euclideanHessian d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set x : ℝ → E3 := fun ε ↦ normalRay d y (ε * z)
  set q' : ℝ := optimalProfileDeriv z
  set q'' : ℝ := optimalProfileDeriv2 z
  set w₂ : ℝ := deriv (deriv (fun s ↦ ψ₂ (y, s))) z
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨-, hinv_O, hsc2⟩ := inv_gradNorm_optimalProfile_props hδ hcont heik hy z hgrad
  have hP := pfTangentProj_normalRay_sub_isBigO hδ hcont heik hy z hgrad
  have hH := pfHessian_normalRay_isBigO hδ hcont hC3 heik hy z hψ₂ hdecomp hrem_cd hrem
  have hν_bdd := gradient_normalRay_isBigO_one hδ hcont heik hy z
  have hHd_bdd : (fun ε : ℝ ↦ euclideanHessian d (x ε))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_matrix_iff.mpr fun i j ↦ continuousOn_tube_isBigO_one hδ hcont hy z
      (contDiffOn_euclideanHessian_apply hU hC2 i j).continuousOn
  have hPd_bdd : (fun ε : ℝ ↦ tangentProjMatrix d (x ε))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (((isBigO_outerProd hν_bdd hν_bdd).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _)).neg_left.add
      (isBigO_const_one (1 : Matrix (Fin 3) (Fin 3) ℝ))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [tangentProjMatrix_def, add_comm,
        sub_eq_add_neg]) EventuallyEq.rfl
  have hP_bdd : (fun ε : ℝ ↦ pfTangentProj (ψ ε) (x ε))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hP.trans isBigO_pow_zero_le).add hPd_bdd).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [x]; exact sub_add_cancel _ _) EventuallyEq.rfl
  have hPH_O1 : (fun ε : ℝ ↦
      pfTangentProj (ψ ε) (x ε) * euclideanHessian (ψ ε) (x ε) -
        (ε⁻¹ * q') • (tangentProjMatrix d (x ε) * euclideanHessian d (x ε)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hkill : (fun ε : ℝ ↦ pfTangentProj (ψ ε) (x ε) *
        (((ε⁻¹) ^ 2 * q'' + w₂) • outerProd (gradient d (x ε)) (gradient d (x ε))))
        =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hsc : (fun ε : ℝ ↦ (ε⁻¹) ^ 2 * q'' + w₂) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹ ^ 2) :=
        (((isBigO_refl (fun ε : ℝ ↦ ε⁻¹ ^ 2) _).const_mul_left q'').congr'
          (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl).add
          ((isBigO_const_one w₂).trans (Asymptotics.isBigO_iff.mpr ⟨1, by
            filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
            rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (pow_pos (inv_pos.mpr hε.1) 2)]
            exact one_le_pow₀ ((one_le_inv₀ hε.1).mpr hε.2.le)⟩))
      have hPν : (fun ε : ℝ ↦ pfTangentProj (ψ ε) (x ε) *
          outerProd (gradient d (x ε)) (gradient d (x ε)))
          =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
        refine (isBigO_outerProd
          (matVecMul_pfTangentProj_normalRay_isBigO hδ hcont heik hy z hgrad) hν_bdd).congr' ?_
          (Eventually.of_forall fun _ ↦ mul_one _)
        filter_upwards with ε; ext i j; dsimp only [x]
        simp only [Matrix.mul_apply, outerProd_apply, matVecMul_apply, Finset.sum_mul, mul_assoc]
      refine (isBigO_matrix_smul hsc hPν).congr' (Eventually.of_forall fun ε ↦ ?_) ?_
      · ext i j; simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
          mul_left_comm]
      · filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [hε.ne']
    have hrem_P := ((isBigO_matrix_mul hP_bdd hH).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ one_mul _)).trans isBigO_id_one
    have hHd_P : (fun ε : ℝ ↦ (ε⁻¹ * q') •
        ((pfTangentProj (ψ ε) (x ε) - tangentProjMatrix d (x ε)) * euclideanHessian d (x ε)))
        =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hsc : (fun ε : ℝ ↦ ε⁻¹ * q') =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
        ((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left q').congr'
          (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
      refine (isBigO_matrix_smul hsc (isBigO_matrix_mul hP hHd_bdd)).trans
        (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hε0 : 0 < ε := hε.1
      rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc ε⁻¹ * (ε ^ 2 * 1) = ε := by field_simp [hε0.ne']
        _ ≤ 1 := hε.2.le
    refine ((hrem_P.add hkill).add hHd_P).congr' (Eventually.of_forall fun ε ↦ ?_)
      EventuallyEq.rfl
    ext i j; dsimp only [x, q', q'', w₂]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  have ht1 := (isBigO_matrix_smul hinv_O hPH_O1).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ mul_one _)
  have ht2 := (isBigO_matrix_smul (hsc2.trans (isBigO_pow_one_le (by decide : 1 ≤ 2)))
    ((isBigO_matrix_mul hPd_bdd hHd_bdd).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _))).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z,
    eventually_gradient_ne_zero_of_isBigO hδ hcont heik hy z (optimalProfileDeriv_pos z) hgrad,
    hdecomp, hrem_cd] with ε hε hε_lt hne hdec hrcd
  obtain ⟨hx_mem, -, -, -⟩ := normalRay_tube_props hδ hcont hC2 heik hy hε_lt
  have hdx2 := (hC2 (x ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)
  have hcp2 := (contDiffOn_closestPointMap hU hC3 (x ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)
  have hψ_cd2 : ContDiffAt ℝ 2 (ψ ε) (x ε) :=
    (((contDiff_optimalProfile.contDiffAt.comp (x ε) (hdx2.div_const ε)).add
      ((contDiffAt_const (c := ε ^ 2)).mul (hψ₂.contDiffAt.comp (x ε)
        (hcp2.prodMk (hdx2.div_const ε))))).add hrcd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun w hw ↦ hdec w hw)
  change _ = ambientJacobianMat (pfUnitNormal (ψ ε)) (x ε) -
    tangentProjMatrix d (x ε) * euclideanHessian d (x ε)
  rw [ambientJacobianMat_pfUnitNormal_eq hψ_cd2 hne, smul_sub, sub_smul, one_smul, smul_smul]
  abel

end NormalAndHessianExpansions

/-! ### 4. Inner expansions of $A_\varepsilon, B_\varepsilon, C_\varepsilon, D_\varepsilon,
E_\varepsilon, G_\varepsilon, H_\varepsilon$ -/

section TermExpansions

/-- Pointwise inner expansion of the Ginzburg–Landau energy density for an optimal-profile boundary
layer with vanishing first-order term:
$g_\varepsilon(\psi_\varepsilon)(x_\varepsilon) - \varepsilon^{-1}(q'(z))^2 = O(\varepsilon)$. -/
theorem glEnergyDensity_optimalProfile_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay d y (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (normalRay d y (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hnorm_g := norm_grad_ray_sub_isBigO hδ hcont heik hy z hgrad
  have hqp := optimalProfileDeriv_pos z
  have hgl := glEnergyDensity_inner_expansion (r₁ := 0) (a₁ := 0)
    (by simpa [mul_zero, add_zero] using hval)
    (by simpa [abs_of_pos hqp, add_zero] using hnorm_g)
  refine hgl.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [glEnergyDensity_def, ← half_optimalProfileDeriv_sq_eq_doubleWell z]
  ring

/-- Inner expansion of the Ginzburg–Landau chemical potential for an optimal-profile boundary layer:
$\mu_\varepsilon(\psi_\varepsilon)(x_\varepsilon) - q'(z)\,\bar H(y) = O(\varepsilon)$. -/
theorem glChemPot_optimalProfile_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay d y (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube d δ,
      ψ ε w = optimalProfile (d w / ε) + ε ^ 2 * ψ₂ (interfacialCoord d ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (rem ε) (normalRay d y (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay d y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ glChemPot ε (ψ ε) (normalRay d y (ε * z)) -
        optimalProfileDeriv z * extMeanCurv d y)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set x : ℝ → E3 := fun ε ↦ normalRay d y (ε * z)
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hH_mat := pfHessian_normalRay_isBigO hδ hcont hC3 heik hy z hψ₂ hdecomp hrem_cd hrem
  have hlap : (fun ε : ℝ ↦ euclideanLaplacian (ψ ε) (x ε) -
      ((ε⁻¹) ^ 2 * optimalProfileDeriv2 z - ε⁻¹ * (optimalProfileDeriv z * extMeanCurv d (x ε)) +
        deriv (deriv (fun s ↦ ψ₂ (y, s))) z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have htr := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset (Fin 3)))
      (A := fun i ε ↦ (euclideanHessian (ψ ε) (x ε) -
        (((ε⁻¹) ^ 2 * optimalProfileDeriv2 z) • outerProd (gradient d (x ε)) (gradient d (x ε)) +
          (ε⁻¹ * optimalProfileDeriv z) • euclideanHessian d (x ε) +
          deriv (deriv (fun s ↦ ψ₂ (y, s))) z •
            outerProd (gradient d (x ε)) (gradient d (x ε)))) i i)
      fun i _ ↦ isBigO_matrix_iff.mp hH_mat i i
    refine htr.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_normalRay_mem_openTube hδ hcont hy z] with ε hx_mem
    have htr_outer : (outerProd (gradient d (x ε)) (gradient d (x ε))).trace = 1 := by
      rw [trace_outerProd, real_inner_self_eq_norm_sq, heik.2 _ hx_mem, one_pow]
    rw [Finset.sum_apply, show (∑ i : Fin 3, (euclideanHessian (ψ ε) (x ε) -
        (((ε⁻¹) ^ 2 * optimalProfileDeriv2 z) • outerProd (gradient d (x ε)) (gradient d (x ε)) +
          (ε⁻¹ * optimalProfileDeriv z) • euclideanHessian d (x ε) +
          deriv (deriv (fun s ↦ ψ₂ (y, s))) z •
            outerProd (gradient d (x ε)) (gradient d (x ε)))) i i) =
      (euclideanHessian (ψ ε) (x ε) -
        (((ε⁻¹) ^ 2 * optimalProfileDeriv2 z) • outerProd (gradient d (x ε)) (gradient d (x ε)) +
          (ε⁻¹ * optimalProfileDeriv z) • euclideanHessian d (x ε) +
          deriv (deriv (fun s ↦ ψ₂ (y, s))) z •
            outerProd (gradient d (x ε)) (gradient d (x ε)))).trace from rfl,
      Matrix.trace_sub, ← euclideanLaplacian_eq_trace_hessian, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr_outer,
      ← neg_neg (euclideanHessian d (x ε)).trace, ← extMeanCurv_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
    ring
  have hε_lap : (fun ε : ℝ ↦ (-ε) * euclideanLaplacian (ψ ε) (x ε) -
      (-(ε⁻¹ * optimalProfileDeriv2 z) + optimalProfileDeriv z * extMeanCurv d (x ε) -
        ε * deriv (deriv (fun s ↦ ψ₂ (y, s))) z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
    refine (((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hlap).const_mul_left (-1 : ℝ)).congr'
      ?_ (Eventually.of_forall fun _ ↦ by ring)
    filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [hε.ne']; ring
  have hε_W' : (fun ε : ℝ ↦ ε⁻¹ * doubleWellDeriv (ψ ε (x ε)) -
      ε⁻¹ * doubleWellDeriv (optimalProfile z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hsq := ((hval.mul hval).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε ↦ show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring)).trans
      (isBigO_pow_le (by decide : 2 ≤ 4))
    have hcb := (((hval.mul hval).mul hval).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε ↦ show ε ^ 2 * ε ^ 2 * ε ^ 2 = ε ^ 6 by ring)).trans
      (isBigO_pow_le (by decide : 2 ≤ 6))
    have hW'_sub : (fun ε : ℝ ↦ doubleWellDeriv (ψ ε (x ε)) -
        doubleWellDeriv (optimalProfile z)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
      refine (((hval.const_mul_left (doubleWellDeriv2 (optimalProfile z))).add
        (hsq.const_mul_left ((1 / 2 : ℝ) * doubleWellDeriv3 (optimalProfile z)))).add
        (hcb.const_mul_left ((1 / 6 : ℝ) * doubleWellDeriv4 (optimalProfile z)))).congr'
        (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
      dsimp only
      have h := doubleWellDeriv_add (optimalProfile z) (ψ ε (x ε) - optimalProfile z)
      rw [add_sub_cancel] at h; rw [h]; ring
    exact (isBigO_inv_mul_pow_le (by decide : 1 ≤ 2) hW'_sub).congr'
      (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ by simp)
  have hH_ray : (fun ε : ℝ ↦ extMeanCurv d (x ε) - extMeanCurv d y)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((extMeanCurv_normalRay_isBigO hδ hcont hC2 heik hy z).trans
      (isBigO_pow_one_le (by decide : 1 ≤ 2))).add
      (((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left
        (z * (extMeanCurv d y ^ 2 - 2 * extGaussCurv d y))))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hε_term : (fun ε : ℝ ↦ (-ε) * deriv (deriv (fun s ↦ ψ₂ (y, s))) z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left (-deriv (deriv (fun s ↦ ψ₂ (y, s))) z)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  refine (((hε_lap.trans (isBigO_pow_one_le (by decide : 1 ≤ 2))).add hε_W').add
    ((hH_ray.const_mul_left (optimalProfileDeriv z)).add hε_term)).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [glChemPot_def, optimalProfile_ode z]; ring

/-- Inner expansion of $A_\varepsilon(y_\varepsilon)$: multiplication of the membrane chemical
potential $\mu_\varepsilon(\phi_\varepsilon)(y_\varepsilon) = q'(z)\,\bar H_{\Gamma}(y) +
O(\varepsilon)$ by the cortex coupling integral $C_\psi(y_\varepsilon)$. -/
theorem couplingGradMembrA_inner_isBigO {dM : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dM) (hC3 : ContDiffOn ℝ 3 dM (openTube dM δ))
    (heik : IsEikonalOn dM (openTube dM δ)) {y : E3} (hy : y ∈ levelSet dM 0) (z : ℝ)
    {φ₂ : E3 × ℝ → ℝ} (hφ₂ : ContDiff ℝ 2 φ₂) {φ rem : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ φ ε (normalRay dM y (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube dM δ,
      φ ε w = optimalProfile (dM w / ε) + ε ^ 2 * φ₂ (interfacialCoord dM ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (rem ε) (normalRay dM y (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dM y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ} {ψ ρa : ℝ → E3 → ℝ} {Cψ_lim : ℝ}
    (hCψ : (fun ε : ℝ ↦ couplingIntCortex S ε c (ψ ε) (ρa ε) (normalRay dM y (ε * z)) - Cψ_lim)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ couplingGradMembrA S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dM y (ε * z)) -
        optimalProfileDeriv z * extMeanCurv dM y * Cψ_lim)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  simpa only [couplingGradMembrA_def] using isBigO_prod_eps
    (glChemPot_optimalProfile_isBigO hδ hcont hC3 heik hy z hφ₂ hval hdecomp hrem_cd hrem) hCψ

/-- Inner expansion of $C_\varepsilon(x_\varepsilon)$: multiplication of the cortex chemical
potential $\mu_\varepsilon(\psi_\varepsilon)(x_\varepsilon) = q'(z)\,\bar H_{\Sigma}(x) +
O(\varepsilon)$ by the membrane coupling integral $C_\phi(x_\varepsilon)$ (retaining the membrane
integration domain and variable $y$ from L4978–4981). -/
theorem couplingGradCortexC_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ} {φ ρa : ℝ → E3 → ℝ} {Cφ_lim : ℝ}
    (hCφ : (fun ε : ℝ ↦ couplingIntMembr S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        Cφ_lim) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ couplingGradCortexC S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        optimalProfileDeriv z * extMeanCurv dC x * Cφ_lim)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  simpa only [couplingGradCortexC_def] using isBigO_prod_eps
    (glChemPot_optimalProfile_isBigO hδ hcont hC3 heik hx z hψ₂ hval hdecomp hrem_cd hrem) hCφ

/-- Inner expansion of the integrand of $B_\varepsilon$ at $(x_\varepsilon', y_\varepsilon)$ when
$g_\varepsilon(\psi_\varepsilon)(x_\varepsilon') = \varepsilon^{-1} q'(z')^2 + O(\varepsilon)$,
$\nabla_y c(x_\varepsilon', y_\varepsilon, \rho_a(x_\varepsilon'),
\nu_{\psi_\varepsilon}(x_\varepsilon')) = g_0 + O(\varepsilon)$, and
$\nabla\phi_\varepsilon(y_\varepsilon) = \varepsilon^{-1} q'(z)\nabla d_\Gamma(y_\varepsilon) +
O(\varepsilon)$. -/
theorem couplingGradMembrB_integrand_isBigO {dM dC : E3 → ℝ} {δM δC : ℝ}
    (hδM : 0 < δM) (hδC : 0 < δC) (hcontM : Continuous dM) (hcontC : Continuous dC)
    (hC2M : ContDiffOn ℝ 2 dM (openTube dM δM))
    (heikM : IsEikonalOn dM (openTube dM δM)) (heikC : IsEikonalOn dC (openTube dC δC))
    {y x' : E3} (hy : y ∈ levelSet dM 0) (hx' : x' ∈ levelSet dC 0) (z z' : ℝ)
    {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ ρa : ℝ → E3 → ℝ} {g₀ : E3}
    (hgradφ : (fun ε : ℝ ↦ gradient (φ ε) (normalRay dM y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dM (normalRay dM y (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hvalψ : (fun ε : ℝ ↦ ψ ε (normalRay dC x' (ε * z')) - optimalProfile z')
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hgradψ : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x' (ε * z')) -
        (ε⁻¹ * optimalProfileDeriv z') • gradient dC (normalRay dC x' (ε * z')))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hgrad_c : (fun ε : ℝ ↦
        gradient (fun w ↦ c (normalRay dC x' (ε * z')) w (ρa ε (normalRay dC x' (ε * z')))
          (pfUnitNormal (ψ ε) (normalRay dC x' (ε * z')))) (normalRay dM y (ε * z)) - g₀)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ε * glEnergyDensity ε (ψ ε) (normalRay dC x' (ε * z')) *
        ⟪gradient (φ ε) (normalRay dM y (ε * z)),
          gradient (fun w ↦ c (normalRay dC x' (ε * z')) w (ρa ε (normalRay dC x' (ε * z')))
            (pfUnitNormal (ψ ε) (normalRay dC x' (ε * z')))) (normalRay dM y (ε * z))⟫ -
        ε⁻¹ * (optimalProfileDeriv z' ^ 2 *
          (optimalProfileDeriv z * ⟪gradient dM y, g₀⟫)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x' (ε * z')
  set yε : ℝ → E3 := fun ε ↦ normalRay dM y (ε * z)
  set gc : ℝ → E3 := fun ε ↦ gradient (fun w ↦ c (xε ε) w (ρa ε (xε ε))
    (pfUnitNormal (ψ ε) (xε ε))) (yε ε)
  have hgψ := (glEnergyDensity_optimalProfile_isBigO hδC hcontC heikC hx' z' hvalψ hgradψ).trans
    isBigO_id_one
  have hεφ : (fun ε : ℝ ↦ ε • gradient (φ ε) (yε ε) - optimalProfileDeriv z • gradient dM y)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    refine ((isBigO_smul (isBigO_refl (fun ε : ℝ ↦ ε) _) hgradφ).congr' ?_
      (Eventually.of_forall fun _ ↦ (sq _).symm)).trans (isBigO_pow_one_le (by decide : 1 ≤ 2))
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδM z] with ε hε hε_lt
    rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul,
      (normalRay_tube_props hδM hcontM hC2M heikM hy hε_lt).2.1]
  have hεφ_O1 : (fun ε : ℝ ↦ ε • gradient (φ ε) (yε ε)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hεφ.trans isBigO_id_one).add (isBigO_const_one _)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hdot : (fun ε : ℝ ↦ ⟪ε • gradient (φ ε) (yε ε), gc ε⟫ -
      optimalProfileDeriv z * ⟪gradient dM y, g₀⟫) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((isBigO_inner hεφ_O1 hgrad_c).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ one_mul _)).add
      ((isBigO_inner hεφ (isBigO_const_one g₀)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _))).congr'
      (Eventually.of_forall fun ε ↦ by
        dsimp only [yε, xε, gc]
        simp only [inner_sub_right, inner_sub_left, real_inner_smul_left]; ring)
      EventuallyEq.rfl
  exact (isBigO_pole_one_mul hgψ hdot).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only [yε, xε, gc]; rw [real_inner_smul_left]; ring)
    EventuallyEq.rfl

end TermExpansions

end Papers.arxiv_2302_04612
