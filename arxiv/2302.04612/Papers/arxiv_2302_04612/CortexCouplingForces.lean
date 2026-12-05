module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.CouplingForces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Cortex Normal-Variation Divergence, Active-Linker Forces, and Curved-Sphere Witnesses

Formalization of the cortex normal-variation divergence $E_\varepsilon$, the active-linker momentum
forces $G_\varepsilon$ and $H_\varepsilon$, and curved-sphere witnesses in Section 4.1 of
Nöldner–Burger–Garcke (`arXiv:2302.04612v1`) in $\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Cortex $E_\varepsilon$**: `gradient_glEnergyDensity_eq`, `cortexNormalDiv_decomp_eq`,
  `inv_gradNorm_inner_pfTangentProj_grad_glEnergyDensity_isBigO`,
  `trace_transpose_ambientJacobianMat_mul_tangentProjMatrix`, `matrixDiv_pfTangentProj_eq`,
  `matrixDiv_tangentProjMatrix_eq_extMeanCurv`, `matrixDiv_pfTangentProj_normalRay_isBigO`,
  `matrixDiv_inv_gradNorm_smul_pfTangentProj_isBigO`, `cortexNormalDiv_inner_isBigO`,
  `couplingGradCortexE_inner_isBigO`.
- **Momentum forces $G_\varepsilon, H_\varepsilon$**: `pfMeanCurv_optimalProfile_isBigO`,
  `momentumForceG_inner_isBigO`, `momentumForceH_eq_smul_integral`, `momentumForceH_inner_isBigO`.
- **Curved-sphere witnesses**: `sphere_pfUnitNormal_normalRay_sub_isBigO`,
  `sphere_hessian_optimalProfile_scaledDist_eq`, `sphere_matrixDiv_tangentProjMatrix`.

## Source correspondence

Section 4.1 (`\label{sec:formal asymptotics:expanding the L2 gradient of the coupling energy}`) of
`main_arxive.tex` (`arXiv:2302.04612v1`):
L4677–4709 (`momentumForceH_eq_smul_integral`), L5324–5631 ($E_\varepsilon$, including
`\label{equ:formal asymptotics:consequ bound L2 grad coupling energy:dxdnc}` and
`\label{equ:formal asymptotics:consequ bound L2 grad coupling energy:dnc with proj lower order}`),
and L5633–5726 ($G_\varepsilon, H_\varepsilon$).

## Formalization notes

- In the displayed expansion of $H_\varepsilon$ (L5703–5720), $\hat\phi_0'$ and $\hat\psi_0'$ (and
  $\phi_0, \psi_0$) are interchanged between the outer cortex factor and the inner membrane
  integral; `momentumForceH_inner_isBigO` keeps the cortex factor $(q'(z))^2$ outside and the
  membrane integral inside, matching L4693–4708 and L5690–5697.
-/

public section

open Asymptotics EuclideanGeometry Filter MeasureTheory PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "N0" => 𝓝[>] (0 : ℝ)

/-! ### Private asymptotic and differential-calculus helpers -/

section PrivateHelpers

private abbrev coordProj (i : Fin 3) : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[N0] (fun ε : ℝ ↦ ε ^ m) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 m)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hmn

private lemma isBigO_pow_one_le {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[N0] (fun ε : ℝ ↦ ε) := by simpa only [pow_one] using isBigO_pow_le hn

private lemma isBigO_id_one : (fun ε : ℝ ↦ ε) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa only [pow_one, pow_zero] using isBigO_pow_le (Nat.zero_le 1)

private lemma isBigO_const_one {α : Type*} [NormedAddCommGroup α] (a : α) :
    (fun _ : ℝ ↦ a) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := Asymptotics.isBigO_const_const a one_ne_zero _

private lemma isBigO_e3_iff {l : Filter ℝ} {v : ℝ → E3} {g : ℝ → ℝ} :
    (v =O[l] g) ↔ ∀ i : Fin 3, (fun ε ↦ v ε i) =O[l] g := by
  refine ⟨fun h i ↦ let ⟨C, hC⟩ := h.bound
      Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ (PiLp.norm_apply_le (v ε) i).trans hε⟩,
    fun h ↦ ?_⟩
  choose C hC using fun i ↦ (h i).bound
  refine Asymptotics.isBigO_iff.mpr ⟨∑ i : Fin 3, |C i|, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hC] with ε hε
  have hsq : ‖v ε‖ ^ 2 ≤ (∑ i : Fin 3, ‖v ε i‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [norm_nonneg (v ε 0), norm_nonneg (v ε 1), norm_nonneg (v ε 2)]
  have hsum : ‖v ε‖ ≤ ∑ i : Fin 3, ‖v ε i‖ := by
    nlinarith [norm_nonneg (v ε),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (v ε i)]
  exact hsum.trans ((Finset.sum_le_sum fun i _ ↦ (hε i).trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (norm_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)

private lemma isBigO_matrix_iff {l : Filter ℝ} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g : ℝ → ℝ} :
    (M =O[l] g) ↔ ∀ i j : Fin 3, (fun ε ↦ M ε i j) =O[l] g := by
  refine ⟨fun h i j ↦ let ⟨C, hC⟩ := h.bound
      Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ (Matrix.norm_apply_le_norm (M ε)).trans hε⟩,
    fun h ↦ ?_⟩
  choose C hC using fun p : Fin 3 × Fin 3 ↦ (h p.1 p.2).bound
  refine Asymptotics.isBigO_iff.mpr ⟨∑ p : Fin 3 × Fin 3, |C p|,
    (Filter.eventually_all.mpr hC).mono fun ε hε ↦ (Matrix.norm_le_iff (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))).mpr fun i j ↦
      (hε (i, j)).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 ↦ |C p|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (i, j)))) (norm_nonneg _))⟩

private lemma isBigO_matVecMul {l : Filter ℝ} {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ → E3}
    {f g : ℝ → ℝ} (hM : M =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ matVecMul (M ε) (v ε)) =O[l] (fun ε ↦ f ε * g ε) := by
  rw [isBigO_e3_iff]; intro i; simp only [matVecMul_apply]
  exact (Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ ↦
    (isBigO_matrix_iff.mp hM i j).mul (isBigO_e3_iff.mp hv j)).congr'
    (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl

private lemma isBigO_inner {l : Filter ℝ} {u v : ℝ → E3} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) : (fun ε ↦ ⟪u ε, v ε⟫) =O[l] (fun ε ↦ f ε * g ε) := by
  obtain ⟨C, hC⟩ := (hu.norm_left.mul hv.norm_left).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ ?_⟩
  rw [Real.norm_eq_abs] at hε ⊢
  exact (abs_real_inner_le_norm (u ε) (v ε)).trans (by simpa [Real.norm_eq_abs, abs_mul] using hε)

private lemma isBigO_smul {l : Filter ℝ} {a : ℝ → ℝ} {v : ℝ → E3} {f g : ℝ → ℝ}
    (ha : a =O[l] f) (hv : v =O[l] g) : (fun ε ↦ a ε • v ε) =O[l] (fun ε ↦ f ε * g ε) :=
  isBigO_e3_iff.mpr fun i ↦ ha.mul (isBigO_e3_iff.mp hv i)

private lemma isBigO_one_of_sub_eps {α : Type*} [NormedAddCommGroup α] {u : ℝ → α} {a : α}
    (hu : (fun ε ↦ u ε - a) =O[N0] (fun ε ↦ ε)) : u =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((hu.trans isBigO_id_one).add (isBigO_const_one a)).congr'
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

private lemma isBigO_prod_eps {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[N0] (fun ε ↦ ε)) (hg : (fun ε ↦ g ε - b) =O[N0] (fun ε ↦ ε)) :
    (fun ε ↦ f ε * g ε - a * b) =O[N0] (fun ε ↦ ε) :=
  ((((isBigO_one_of_sub_eps hf).mul hg).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)).add (hf.const_mul_left b)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_inner_eps {u v : ℝ → E3} {a b : E3}
    (hu : (fun ε ↦ u ε - a) =O[N0] (fun ε ↦ ε)) (hv : (fun ε ↦ v ε - b) =O[N0] (fun ε ↦ ε)) :
    (fun ε ↦ ⟪u ε, v ε⟫ - ⟪a, b⟫) =O[N0] (fun ε ↦ ε) :=
  (((isBigO_inner (isBigO_one_of_sub_eps hu) hv).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ one_mul _)).add ((isBigO_inner hu (isBigO_const_one b)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _))).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_sub_right, inner_sub_left]; ring)
    EventuallyEq.rfl

private lemma isBigO_pole_one_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - ε⁻¹ * a) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg : (fun ε ↦ g ε - b) =O[N0] (fun ε ↦ ε)) :
    (fun ε ↦ f ε * g ε - ε⁻¹ * (a * b)) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[N0] (fun ε : ℝ ↦ ε⁻¹) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε.1)]
    exact (one_le_inv₀ hε.1).mpr hε.2.le
  have hf_pole : f =O[N0] (fun ε : ℝ ↦ ε⁻¹) :=
    ((hf.trans h1).add (((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left a).congr'
      (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  exact (((hf_pole.mul hg).congr' EventuallyEq.rfl
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact inv_mul_cancel₀ hε.ne')).add
    (hf.const_mul_left b)).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_pole_one_smul {f : ℝ → ℝ} {v : ℝ → E3} {a : ℝ} {v₀ : E3}
    (hf : (fun ε ↦ f ε - ε⁻¹ * a) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hv : (fun ε ↦ v ε - v₀) =O[N0] (fun ε ↦ ε)) :
    (fun ε ↦ f ε • v ε - (ε⁻¹ * a) • v₀) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  isBigO_e3_iff.mpr fun i ↦ (isBigO_pole_one_mul hf (isBigO_e3_iff.mp hv i)).congr'
    (Eventually.of_forall fun _ ↦ by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]; rfl) EventuallyEq.rfl

private lemma eventually_small_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in N0, |ε * z| < δ :=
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
  rw [hy0, zero_add] at hd
  have hg := gradient_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  exact ⟨hseg t right_mem_uIcc, hg, hd,
    by rw [closestPointMap_def, hd, hg, normalRay_def, add_sub_cancel_right]⟩

private lemma continuousOn_tube_isBigO_one {α : Type*} [NormedAddCommGroup α]
    {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {F : E3 → α} (hF : ContinuousOn F (openTube d δ)) :
    (fun ε : ℝ ↦ F (normalRay d y (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hy_tube : y ∈ openTube d δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hy] using hδ
  have hray : Continuous (fun ε : ℝ ↦ normalRay d y (ε * z)) := by
    change Continuous (fun ε : ℝ ↦ y + (ε * z) • gradient d y); fun_prop
  exact ((((hF y hy_tube).continuousAt ((isOpen_openTube hcont δ).mem_nhds hy_tube)).comp_of_eq
    hray.continuousAt (by simp)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private lemma norm_grad_ray_sub_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ} {a : ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * a) • gradient d (normalRay d y (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖ - ε⁻¹ * |a|) =O[N0] (fun ε ↦ ε) := by
  have hmem : ∀ᶠ ε : ℝ in N0, normalRay d y (ε * z) ∈ openTube d δ := by
    have hc : Continuous (fun ε : ℝ ↦ |d (y + (ε * z) • gradient d y)|) := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually
      (gt_mem_nhds (by simpa [mem_levelSet_iff.mp hy] using hδ)))] with ε hε
    exact mem_openTube_iff.mpr (by simpa only [normalRay_def] using hε)
  obtain ⟨C, hC⟩ := hgrad.bound; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmem, hC] with ε hε hx_mem hbd
  rw [← show ‖(ε⁻¹ * a) • gradient d (normalRay d y (ε * z))‖ = ε⁻¹ * |a| by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε),
        heik.2 _ hx_mem, mul_one], Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans hbd

private lemma inv_gradNorm_optimalProfile_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0)
    (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z))) =O[N0] (fun ε ↦ ε)) :
    ((fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ - ε * (optimalProfileDeriv z)⁻¹)
      =O[N0] (fun ε ↦ ε ^ 3)) ∧
    ((fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹) =O[N0] (fun ε ↦ ε)) := by
  have hqp := optimalProfileDeriv_pos z
  have hnorm : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖ -
      (ε⁻¹ * optimalProfileDeriv z + 0)) =O[N0] (fun ε ↦ ε) := by
    simpa only [abs_of_pos hqp, add_zero] using norm_grad_ray_sub_isBigO hδ hcont heik hy z hgrad
  have hinv3 : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay d y (ε * z))‖⁻¹ -
      ε * (optimalProfileDeriv z)⁻¹) =O[N0] (fun ε ↦ ε ^ 3) := by
    simpa only [zero_div, mul_zero, sub_zero] using pfGradNorm_inv_expansion hqp hnorm
  exact ⟨hinv3, ((hinv3.trans (isBigO_pow_one_le (by decide : 1 ≤ 3))).add
      (((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left (optimalProfileDeriv z)⁻¹).congr'
        (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl⟩

private lemma psi_ray_reg {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC3 : ContDiffOn ℝ 3 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {x : E3} (hx : x ∈ levelSet d 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube d δ,
      ψ ε w = optimalProfile (d w / ε) + ε ^ 2 * ψ₂ (interfacialCoord d ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay d x (ε * z)))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay d x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    ∀ᶠ ε in N0, ContDiffAt ℝ 2 (ψ ε) (normalRay d x (ε * z)) ∧
      gradient (ψ ε) (normalRay d x (ε * z)) ≠ 0 := by
  have hU := isOpen_openTube hcont δ; have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have ha := optimalProfileDeriv_pos z
  obtain ⟨C, hC⟩ := (norm_grad_ray_sub_isBigO hδ hcont heik hx z hgrad).bound
  have hsmall : ∀ᶠ ε : ℝ in N0, ε * (|C| * ε) < optimalProfileDeriv z :=
    nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ ε * (|C| * ε)) 0).eventually
      (gt_mem_nhds (by simpa using ha)))
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z, hdecomp, hrem_cd, hsmall, hC]
    with ε hε hε_lt hdec hrcd _ hbd
  set xε := normalRay d x (ε * z)
  have hx_mem := (normalRay_tube_props hδ hcont hC2 heik hx hε_lt).1
  have hdx2 := (hC2 xε hx_mem).contDiffAt (hU.mem_nhds hx_mem)
  refine ⟨(((contDiff_optimalProfile.contDiffAt.comp xε (hdx2.div_const ε)).add
    ((contDiffAt_const (c := ε ^ 2)).mul (hψ₂.contDiffAt.comp xε
      (((contDiffOn_closestPointMap hU hC3 xε hx_mem).contDiffAt (hU.mem_nhds hx_mem)).prodMk
        (hdx2.div_const ε))))).add hrcd).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun w hw ↦ hdec w hw), fun hg0 ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, hg0, norm_zero, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg (inv_pos.mpr hε).le (abs_nonneg _)), abs_of_pos ha] at hbd
  have hmul := mul_le_mul_of_nonneg_left
    (hbd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε.le)) hε.le
  rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul; linarith

private lemma eps_smul_gradient_normalRay_isBigO {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    (heik : IsEikonalOn d (openTube d δ)) {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ)
    {φ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (φ ε) (normalRay d y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient d (normalRay d y (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ ε • gradient (φ ε) (normalRay d y (ε * z)) -
        optimalProfileDeriv z • gradient d y) =O[N0] (fun ε ↦ ε) := by
  refine ((isBigO_smul (isBigO_refl (fun ε : ℝ ↦ ε) _) hgrad).congr' ?_
    (Eventually.of_forall fun _ ↦ (sq _).symm)).trans (isBigO_pow_one_le (by decide : 1 ≤ 2))
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z] with ε hε hε_lt
  rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul,
    (normalRay_tube_props hδ hcont hC2 heik hy hε_lt).2.1]

private lemma hasFDerivAt_innerSL_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  convert hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt using 1; ext v; rfl

private lemma fderiv_eq_inner_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (v : E3) : fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  rw [(hasFDerivAt_innerSL_gradient hf).fderiv]; rfl

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : E3 → ℝ} {x : E3}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma fderiv_eq_matVecMul_ambientJacobianMat {F : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (v : E3) :
    fderiv ℝ F x v = matVecMul (ambientJacobianMat F x) v := by
  ext i
  rw [show (fderiv ℝ F x v).ofLp i = fderiv ℝ (coordProj i ∘ F) x v by
    change coordProj i (fderiv ℝ F x v) = _
    rw [((coordProj i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]; rfl,
    fderiv_eq_inner_gradient ((coordProj i).differentiableAt.comp x hF)]
  change ⟪gradient (fun y ↦ F y i) x, v⟫ = (matVecMul (ambientJacobianMat F x) v).ofLp i
  rw [matVecMul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ambientJacobianMat_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma differentiableAt_inv_gradNorm {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ ‖gradient ψ z‖⁻¹) x := by
  have h0 := (hasGradientAt_sphereSignedDist 0 hne).hasFDerivAt
  rw [show sphereSignedDist 0 = fun g : E3 ↦ ‖g‖ from funext fun g ↦ by simp] at h0
  exact (((hasDerivAt_inv (norm_ne_zero_iff.mpr hne)).comp_hasFDerivAt (gradient ψ x) h0).comp x
    (differentiableAt_gradient_of_contDiffAt_two hψ).hasFDerivAt).differentiableAt

private lemma differentiableAt_pfUnitNormal {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    DifferentiableAt ℝ (pfUnitNormal ψ) x :=
  ((differentiableAt_inv_gradNorm hψ hne).fun_smul
    (differentiableAt_gradient_of_contDiffAt_two hψ)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (pfUnitNormal_def ψ z).symm)

private lemma differentiableAt_pfTangentProj_entry {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun z ↦ pfTangentProj ψ z i j) x := by
  have hν := differentiableAt_pfUnitNormal hψ hne
  rw [show (fun z ↦ pfTangentProj ψ z i j) =
    fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - pfUnitNormal ψ z i * pfUnitNormal ψ z j from
    funext fun z ↦ by simp [pfTangentProj_def, outerProd_apply]]
  exact (differentiableAt_const _).fun_sub
    (((coordProj i).differentiableAt.comp x hν).fun_mul ((coordProj j).differentiableAt.comp x hν))

private lemma matVecMul_ambientJacobianMat_pfUnitNormal_normal_isBigO {dC : E3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ} {u : ℝ → E3} {c : ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hu : (fun ε : ℝ ↦ u ε - c • gradient dC x) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) (normalRay dC x (ε * z)))
        (u ε)) =O[N0] (fun ε ↦ ε) := by
  have hU := isOpen_openTube hcont δ; have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hJ := ambientJacobianMat_pfUnitNormal_normalRay_isBigO hδ hcont hC3 heik hx z hψ₂
    hdecomp hrem_cd hrem hgrad
  have hPH : (fun ε : ℝ ↦ tangentProjMatrix dC (normalRay dC x (ε * z)) *
      euclideanHessian dC (normalRay dC x (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isBigO_matrix_iff]; intro i j; simp only [Matrix.mul_apply]
    refine (Asymptotics.IsBigO.sum (s := Finset.univ) fun k _ ↦ ?_).congr'
      (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl
    have hP : ContinuousOn (fun w ↦ tangentProjMatrix dC w i k) (openTube dC δ) := by
      have hgd := (contDiffOn_gradient_of_contDiffOn hU hC3).continuousOn
      rw [show (fun w ↦ tangentProjMatrix dC w i k) = fun w ↦ (if i = k then (1 : ℝ) else 0) -
        gradient dC w i * gradient dC w k from funext fun w ↦ tangentProjMatrix_apply dC w i k]
      exact continuousOn_const.sub (((coordProj i).continuous.comp_continuousOn hgd).mul
        ((coordProj k).continuous.comp_continuousOn hgd))
    exact ((continuousOn_tube_isBigO_one hδ hcont hx z hP).mul (continuousOn_tube_isBigO_one hδ
      hcont hx z (contDiffOn_euclideanHessian_apply hU hC2 k j).continuousOn)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine (((isBigO_matVecMul hJ (isBigO_one_of_sub_eps hu)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _)).add ((isBigO_matVecMul hPH hu).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
  obtain ⟨hx_mem, hgd_eq, -, -⟩ := normalRay_tube_props hδ hcont hC2 heik hx hε_lt
  have h0 : matVecMul (tangentProjMatrix dC (normalRay dC x (ε * z)) *
      euclideanHessian dC (normalRay dC x (ε * z))) (c • gradient dC x) = 0 := by
    rw [matVecMul_smul, ← hgd_eq, matVecMul_mul,
      matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx_mem, matVecMul_zero, smul_zero]
  rw [sub_matVecMul, matVecMul_sub, h0, sub_zero, sub_add_cancel]

private lemma pfUnitNormal_sub_base_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ pfUnitNormal (ψ ε) (normalRay dC x (ε * z)) - gradient dC x)
      =O[N0] (fun ε ↦ ε) := by
  refine ((pfUnitNormal_normalRay_sub_isBigO hδ hcont heik hx z hgrad).trans
    (isBigO_pow_one_le (by decide : 1 ≤ 2))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
  rw [(normalRay_tube_props hδ hcont hC2 heik hx hε_lt).2.1]

private lemma pfTangentProj_sub_base_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ : ℝ → E3 → ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ pfTangentProj (ψ ε) (normalRay dC x (ε * z)) - tangentProjMatrix dC x)
      =O[N0] (fun ε ↦ ε) := by
  refine ((pfTangentProj_normalRay_sub_isBigO hδ hcont heik hx z hgrad).trans
    (isBigO_pow_one_le (by decide : 1 ≤ 2))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
  rw [tangentProjMatrix_def, tangentProjMatrix_def,
    (normalRay_tube_props hδ hcont hC2 heik hx hε_lt).2.1]

private lemma glEnergyDensity_mul_inv_gradNorm_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (heik : IsEikonalOn dC (openTube dC δ))
    {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (normalRay dC x (ε * z)) *
        ‖gradient (ψ ε) (normalRay dC x (ε * z))‖⁻¹ - optimalProfileDeriv z)
      =O[N0] (fun ε ↦ ε) := by
  have hqp := optimalProfileDeriv_pos z
  obtain ⟨hinv3, hinv_O⟩ := inv_gradNorm_optimalProfile_props hδ hcont heik hx z hgrad
  have ha := (((glEnergyDensity_optimalProfile_isBigO hδ hcont heik hx z hval hgrad).mul
    hinv_O).congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ (sq ε).symm)).trans
    (isBigO_pow_one_le (by decide : 1 ≤ 2))
  have hb := (((((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left
      (optimalProfileDeriv z ^ 2)).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _)
      EventuallyEq.rfl).mul hinv3).congr' EventuallyEq.rfl
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne'])).trans
    (isBigO_pow_one_le (by decide : 1 ≤ 2))
  refine (ha.add hb).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne', hqp.ne']; ring

private lemma matrixDiv_one_sub_outerProd_eq {N : E3 → E3} {x : E3} (hN : DifferentiableAt ℝ N x) :
    matrixDiv (fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) - outerProd (N z) (N z)) x =
      -(matVecMul (ambientJacobianMat N x) (N x) + euclideanDiv N x • N x) := by
  ext i; have hNi : DifferentiableAt ℝ (fun z ↦ N z i) x := (coordProj i).differentiableAt.comp x hN
  let g : E3 → ℝ := fun z ↦ -N z i
  have hg : DifferentiableAt ℝ g x := hNi.neg
  have hd1 : DifferentiableAt ℝ (fun _ : E3 ↦ stdBasisVec i) x := differentiableAt_const _
  have hrow : (fun z ↦ WithLp.toLp 2 fun j ↦
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - outerProd (N z) (N z)) i j) =
      fun z ↦ stdBasisVec i + g z • N z := by
    ext z j; simp [g, Matrix.sub_apply, Matrix.one_apply, outerProd_apply, sub_eq_add_neg, eq_comm]
  have hdiv_add : euclideanDiv (fun z ↦ stdBasisVec i + g z • N z) x =
      euclideanDiv (fun _ ↦ stdBasisVec i) x + euclideanDiv (fun z ↦ g z • N z) x := by
    rw [euclideanDiv_eq_sum_inner (hd1.fun_add (hg.fun_smul hN)), euclideanDiv_eq_sum_inner hd1,
      euclideanDiv_eq_sum_inner (hg.fun_smul hN), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [fderiv_fun_add hd1 (hg.fun_smul hN), add_apply, inner_add_right]
  have hgrad_neg : gradient g x = -gradient (fun z ↦ N z i) x :=
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_innerSL_gradient hNi).neg.congr_fderiv (by ext v; simp))).gradient
  have hJ_in : ⟪gradient (fun z ↦ N z i) x, N x⟫ = matVecMul (ambientJacobianMat N x) (N x) i := by
    rw [PiLp.inner_apply, matVecMul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [ambientJacobianMat_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [matrixDiv_apply, hrow, hdiv_add, euclideanDiv_const, zero_add,
    euclideanDiv_smul hg hN, hgrad_neg, inner_neg_left, hJ_in]
  simp only [g, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

end PrivateHelpers

/-! ### 1. Cortex normal-variation divergence term $E_\varepsilon$ -/

section CortexNormalDivergence

private lemma hasGradientAt_glEnergyDensity (ε : ℝ) {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    HasGradientAt (glEnergyDensity ε ψ)
      (ε • matVecMul (euclideanHessian ψ x) (gradient ψ x) +
        (ε⁻¹ * doubleWellDeriv (ψ x)) • gradient ψ x) x := by
  have hgd := differentiableAt_gradient_of_contDiffAt_two hψ
  have hsq_fd : HasFDerivAt (fun z : E3 ↦ (ε / 2) * ‖gradient ψ z‖ ^ 2)
      (innerSL ℝ (ε • matVecMul (euclideanHessian ψ x) (gradient ψ x))) x :=
    (((hgd.hasFDerivAt.inner ℝ hgd.hasFDerivAt).const_mul (ε / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        change (ε / 2) * ‖gradient ψ z‖ ^ 2 = (ε / 2) * ⟪gradient ψ z, gradient ψ z⟫
        rw [real_inner_self_eq_norm_sq])).congr_fderiv (by
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
        fderiv_gradient_eq_matVecMul_euclideanHessian hgd]
      rw [real_inner_comm (gradient ψ x), inner_matVecMul_of_isSymm (euclideanHessian_isSymm hψ)]
      ring)
  have hW_fd : HasFDerivAt (fun z : E3 ↦ ε⁻¹ * doubleWell (ψ z))
      (innerSL ℝ ((ε⁻¹ * doubleWellDeriv (ψ x)) • gradient ψ x)) x :=
    (((hasDerivAt_doubleWell (ψ x)).const_mul ε⁻¹).comp_hasFDerivAt x
      (hasFDerivAt_innerSL_gradient (hψ.differentiableAt (by norm_num)))).congr_fderiv
      (by ext v; simp [mul_assoc])
  exact hasGradientAt_iff_hasFDerivAt.mpr (((hsq_fd.fun_add hW_fd).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (glEnergyDensity_def ε ψ z).symm)).congr_fderiv
    (by ext v; simp))

/-- Exact spatial gradient of $g_\varepsilon(\psi)$ at a $C^2$ point. -/
theorem gradient_glEnergyDensity_eq (ε : ℝ) {ψ : E3 → ℝ} {x : E3} (hψ : ContDiffAt ℝ 2 ψ x) :
    gradient (glEnergyDensity ε ψ) x =
      ε • matVecMul (euclideanHessian ψ x) (gradient ψ x) +
        (ε⁻¹ * doubleWellDeriv (ψ x)) • gradient ψ x :=
  (hasGradientAt_glEnergyDensity ε hψ).gradient

/-- Exact three-summand product-rule decomposition of `cortexNormalDiv`. -/
theorem cortexNormalDiv_decomp_eq (ε : ℝ) {c : E3 → E3 → ℝ → E3 → ℝ} {ψ ρa : E3 → ℝ}
    {y x : E3} (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0)
    (hV : DifferentiableAt ℝ (fun z ↦ gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z)) x) :
    cortexNormalDiv ε c ψ ρa y x =
      ‖gradient ψ x‖⁻¹ *
          ⟪gradient (fun ν ↦ c x y (ρa x) ν) (pfUnitNormal ψ x),
            matVecMul (pfTangentProj ψ x) (gradient (glEnergyDensity ε ψ) x)⟫ +
        glEnergyDensity ε ψ x * ‖gradient ψ x‖⁻¹ *
          ((ambientJacobianMat (fun z ↦
            gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z)) x)ᵀ *
            pfTangentProj ψ x).trace +
        glEnergyDensity ε ψ x *
          ⟪gradient (fun ν ↦ c x y (ρa x) ν) (pfUnitNormal ψ x),
            matrixDiv (fun z ↦ ‖gradient ψ z‖⁻¹ • pfTangentProj ψ z) x⟫ := by
  let Q : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun z ↦ ‖gradient ψ z‖⁻¹ • pfTangentProj ψ z
  set V : E3 → E3 := fun z ↦ gradient (fun ν ↦ c z y (ρa z) ν) (pfUnitNormal ψ z)
  have hQ_symm : ∀ z, (Q z).IsSymm := fun z ↦ (pfTangentProj_isSymm ψ z).smul _
  have hQ_diff (i j : Fin 3) : DifferentiableAt ℝ (fun z ↦ Q z i j) x :=
    (differentiableAt_inv_gradNorm hψ hne).fun_mul (differentiableAt_pfTangentProj_entry hψ hne i j)
  have hVj (j : Fin 3) : DifferentiableAt ℝ (fun z ↦ V z j) x :=
    (coordProj j).differentiableAt.comp x hV
  have hQV_diff : DifferentiableAt ℝ (fun z ↦ matVecMul (Q z) (V z)) x :=
    (((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ).differentiableAt.comp x (differentiableAt_pi.mpr fun i ↦
        DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦
          (hQ_diff i j).fun_mul (hVj j))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by ext i; simp [matVecMul_apply])
  have hQV_div : euclideanDiv (fun z ↦ matVecMul (Q z) (V z)) x =
      ((ambientJacobianMat V x)ᵀ * Q x).trace + ⟪V x, matrixDiv Q x⟫ := by
    have hcoord (i : Fin 3) :
        fderiv ℝ (fun z ↦ matVecMul (Q z) (V z) i) x (EuclideanSpace.single i 1) =
          ∑ j : Fin 3, (V x j * fderiv ℝ (fun z ↦ Q z j i) x (EuclideanSpace.single i 1) +
            ambientJacobianMat V x j i * Q x j i) := by
      rw [show (fun z ↦ matVecMul (Q z) (V z) i) = fun z ↦ ∑ j : Fin 3, Q z i j * V z j from
          funext fun z ↦ matVecMul_apply (Q z) (V z) i,
        fderiv_fun_sum fun j _ ↦ (hQ_diff i j).fun_mul (hVj j), sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_fun_mul (hQ_diff i j) (hVj j), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, show (fun z ↦ Q z i j) = fun z ↦ Q z j i from
          funext fun z ↦ (hQ_symm z).apply j i, (hQ_symm x).apply j i,
        show fderiv ℝ (fun z ↦ V z j) x (EuclideanSpace.single i 1) =
          ambientJacobianMat V x j i by
          rw [fderiv_eq_inner_gradient (hVj j), ← stdBasisVec_def, inner_stdBasisVec_right,
            ambientJacobianMat_apply]]; ring
    rw [euclideanDiv_def]; simp_rw [hcoord, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦
        V x j * fderiv ℝ (fun z ↦ Q z j i) x (EuclideanSpace.single i 1)), add_comm]
    refine congrArg₂ (· + ·)
      (by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]) ?_
    simp only [PiLp.inner_apply, matrixDiv_apply, euclideanDiv_def, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hrew : (fun z ↦ (glEnergyDensity ε ψ z * ‖gradient ψ z‖⁻¹) •
      matVecMul (pfTangentProj ψ z) (V z)) =
      fun z ↦ glEnergyDensity ε ψ z • matVecMul (Q z) (V z) :=
    funext fun z ↦ by dsimp only [Q]; rw [mul_smul, smul_matVecMul]
  rw [cortexNormalDiv_def, hrew,
    euclideanDiv_smul (hasGradientAt_glEnergyDensity ε hψ).differentiableAt hQV_diff, hQV_div,
    show ⟪gradient (glEnergyDensity ε ψ) x, matVecMul (Q x) (V x)⟫ = ‖gradient ψ x‖⁻¹ *
      ⟪V x, matVecMul (pfTangentProj ψ x) (gradient (glEnergyDensity ε ψ) x)⟫ by
        dsimp only [Q]; rw [smul_matVecMul, real_inner_smul_right, inner_matVecMul_right,
          (pfTangentProj_isSymm ψ x).eq, real_inner_comm],
    show ((ambientJacobianMat V x)ᵀ * Q x).trace = ‖gradient ψ x‖⁻¹ *
      ((ambientJacobianMat V x)ᵀ * pfTangentProj ψ x).trace by
        dsimp only [Q]; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]]; ring

/-- Lower-order annihilation of the projected Ginzburg–Landau density gradient along a normal ray:
$\|\nabla\psi_\varepsilon(x_\varepsilon)\|^{-1}\langle w_\varepsilon,
\mathbb{P}_{\nu_{\psi_\varepsilon}}(x_\varepsilon)
\nabla(g_\varepsilon(\psi_\varepsilon))(x_\varepsilon)\rangle = O(\varepsilon)$. -/
theorem inv_gradNorm_inner_pfTangentProj_grad_glEnergyDensity_isBigO {dC : E3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ} {w : ℝ → E3}
    (hdecomp : ∀ᶠ ε in N0, ∀ u ∈ openTube dC δ,
      ψ ε u = optimalProfile (dC u / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε u) + rem ε u)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hw : w =O[N0] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay dC x (ε * z))‖⁻¹ *
        ⟪w ε, matVecMul (pfTangentProj (ψ ε) (normalRay dC x (ε * z)))
          (gradient (glEnergyDensity ε (ψ ε)) (normalRay dC x (ε * z)))⟫) =O[N0] (fun ε ↦ ε) := by
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  refine (isBigO_inner hw (matVecMul_ambientJacobianMat_pfUnitNormal_normal_isBigO hδ hcont hC3
    heik hx z hψ₂ hdecomp hrem_cd hrem hgrad
    (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hx z hgrad))).congr' ?_
    (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad] with
    ε ⟨hψ_cd, hne⟩
  rw [gradient_glEnergyDensity_eq ε hψ_cd, matVecMul_add, matVecMul_smul, matVecMul_smul,
    matVecMul_smul, matVecMul_pfTangentProj_gradient_eq_zero, smul_zero, add_zero,
    ambientJacobianMat_pfUnitNormal_eq hψ_cd hne, smul_matVecMul, matVecMul_mul,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring

/-- Frobenius inner product identity
$\mathrm{tr}((\nabla V(x))^\top P_d(x)) = \mathrm{div}_{S_d} V(x)$. -/
theorem trace_transpose_ambientJacobianMat_mul_tangentProjMatrix (d : E3 → ℝ)
    {V : E3 → E3} {x : E3} (hV : DifferentiableAt ℝ V x) :
    ((ambientJacobianMat V x)ᵀ * tangentProjMatrix d x).trace = tangentialDiv d V x := by
  have htr_outer : ((ambientJacobianMat V x)ᵀ *
      outerProd (gradient d x) (gradient d x)).trace =
      ⟪fderiv ℝ V x (gradient d x), gradient d x⟫ := by
    rw [fderiv_eq_matVecMul_ambientJacobianMat hV, Matrix.trace, PiLp.inner_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, outerProd_apply,
      matVecMul_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [tangentProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_transpose, trace_ambientJacobianMat hV, htr_outer, tangentialDiv_def]

/-- Exact row-wise matrix divergence of $\mathbb{P}_{\nu_\psi}$ at a $C^2$ point with
$\nabla\psi(x) \ne 0$. -/
theorem matrixDiv_pfTangentProj_eq {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) :
    matrixDiv (pfTangentProj ψ) x =
      -(matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) (pfUnitNormal ψ x) +
        euclideanDiv (pfUnitNormal ψ) x • pfUnitNormal ψ x) := by
  rw [show pfTangentProj ψ = fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      outerProd (pfUnitNormal ψ z) (pfUnitNormal ψ z) from funext fun z ↦ pfTangentProj_def ψ z]
  exact matrixDiv_one_sub_outerProd_eq (differentiableAt_pfUnitNormal hψ hne)

/-- Exact row-wise matrix divergence $\mathrm{div}\,P_d(x) = \bar H_d(x)\,\nabla d(x)$ on an open
$C^2$ eikonal set $U$. -/
theorem matrixDiv_tangentProjMatrix_eq_extMeanCurv {d : E3 → ℝ} {U : Set E3}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 d U) (heik : IsEikonalOn d U)
    {x : E3} (hx : x ∈ U) :
    matrixDiv (tangentProjMatrix d) x = extMeanCurv d x • gradient d x := by
  have hgd := differentiableAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  have hJ_eq : ambientJacobianMat (gradient d) x = euclideanHessian d x := by
    ext i j
    have hgd_i : DifferentiableAt ℝ (fun y ↦ gradient d y i) x :=
      (coordProj i).differentiableAt.comp x hgd
    rw [ambientJacobianMat_apply, euclideanHessian_apply, fderiv_eq_inner_gradient hgd_i,
      ← stdBasisVec_def, inner_stdBasisVec_right]
  rw [show tangentProjMatrix d = fun z ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      outerProd (gradient d z) (gradient d z) from funext fun z ↦ tangentProjMatrix_def d z,
    matrixDiv_one_sub_outerProd_eq hgd, hJ_eq,
    matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx, zero_add,
    ← euclideanLaplacian_def, ← neg_neg (euclideanLaplacian d x),
    ← extMeanCurv_eq_neg_euclideanLaplacian, neg_smul, neg_neg]

/-- Inner asymptotic expansion of $\mathrm{div}\,\mathbb{P}_{\nu_{\psi_\varepsilon}}(x_\varepsilon)$
along a normal ray $x_\varepsilon = x + \varepsilon z \nabla d_C(x)$. -/
theorem matrixDiv_pfTangentProj_normalRay_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ matrixDiv (pfTangentProj (ψ ε)) (normalRay dC x (ε * z)) -
        extMeanCurv dC x • gradient dC x) =O[N0] (fun ε ↦ ε) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  have hU := isOpen_openTube hcont δ; have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hJ := ambientJacobianMat_pfUnitNormal_normalRay_isBigO hδ hcont hC3 heik hx z hψ₂
    hdecomp hrem_cd hrem hgrad
  have hν_sub := pfUnitNormal_sub_base_isBigO hδ hcont hC2 heik hx z hgrad
  have hJν := matVecMul_ambientJacobianMat_pfUnitNormal_normal_isBigO (c := 1) hδ hcont hC3 heik
    hx z hψ₂ hdecomp hrem_cd hrem hgrad (by simpa only [one_smul] using hν_sub)
  have hdiv_ν : (fun ε : ℝ ↦ euclideanDiv (pfUnitNormal (ψ ε)) (xε ε) - (-extMeanCurv dC x))
      =O[N0] (fun ε ↦ ε) := by
    have htr_diff := (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦
        isBigO_matrix_iff.mp hJ i i).congr'
      (Eventually.of_forall fun ε ↦ Finset.sum_apply ε _ _) EventuallyEq.rfl
    have hH_ray := (((extMeanCurv_normalRay_isBigO hδ hcont hC2 heik hx z).trans
      (isBigO_pow_one_le (by decide : 1 ≤ 2))).add ((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left
        (z * (extMeanCurv dC x ^ 2 - 2 * extGaussCurv dC x)))).neg_left
    refine (htr_diff.add hH_ray).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small_mul_lt hδ z,
      psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad] with ε hε_lt ⟨hψ_cd, hne⟩
    have hx_mem := (normalRay_tube_props hδ hcont hC2 heik hx hε_lt).1
    have houter_H : outerProd (gradient dC (xε ε)) (gradient dC (xε ε)) *
        euclideanHessian dC (xε ε) = 0 := by
      ext i j
      have hsymm := euclideanHessian_isSymm ((hC2 (xε ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem))
      have h0 := congrArg (fun v : E3 ↦ v j)
        (matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx_mem)
      simp only [Matrix.mul_apply, outerProd_apply, Matrix.zero_apply]
      rw [show ∑ k : Fin 3, gradient dC (xε ε) i * gradient dC (xε ε) k *
          euclideanHessian dC (xε ε) k j = gradient dC (xε ε) i *
          ∑ k : Fin 3, euclideanHessian dC (xε ε) j k * gradient dC (xε ε) k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsymm.apply k j]; ring]
      simpa only [matVecMul_apply, PiLp.zero_apply, mul_zero] using
        congrArg (gradient dC (xε ε) i * ·) h0
    dsimp only [xε] at houter_H ⊢
    rw [show ∑ c : Fin 3, (ambientJacobianMat (pfUnitNormal (ψ ε)) (normalRay dC x (ε * z)) -
        tangentProjMatrix dC (normalRay dC x (ε * z)) *
          euclideanHessian dC (normalRay dC x (ε * z))) c c =
      (ambientJacobianMat (pfUnitNormal (ψ ε)) (normalRay dC x (ε * z)) -
        tangentProjMatrix dC (normalRay dC x (ε * z)) *
          euclideanHessian dC (normalRay dC x (ε * z))).trace from rfl,
      Matrix.trace_sub, trace_ambientJacobianMat (differentiableAt_pfUnitNormal hψ_cd hne),
      tangentProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, houter_H, sub_zero,
      ← neg_neg (euclideanHessian dC (normalRay dC x (ε * z))).trace, ← extMeanCurv_def]; ring
  have hsm : (fun ε : ℝ ↦ euclideanDiv (pfUnitNormal (ψ ε)) (xε ε) • pfUnitNormal (ψ ε) (xε ε) -
      (-extMeanCurv dC x) • gradient dC x) =O[N0] (fun ε ↦ ε) :=
    isBigO_e3_iff.mpr fun i ↦ (isBigO_prod_eps hdiv_ν (isBigO_e3_iff.mp hν_sub i)).congr'
      (Eventually.of_forall fun _ ↦ by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl) EventuallyEq.rfl
  refine ((hJν.add hsm).neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad] with
    ε ⟨hψ_cd, hne⟩
  dsimp only [xε]; rw [matrixDiv_pfTangentProj_eq hψ_cd hne, neg_smul]; abel

/-- Second-order inner expansion of
$\mathrm{div}(\|\nabla\psi_\varepsilon\|^{-1}\mathbb{P}_{\nu_{\psi_\varepsilon}})(x_\varepsilon)$
along $x_\varepsilon = x + \varepsilon z \nabla d_C(x)$. -/
theorem matrixDiv_inv_gradNorm_smul_pfTangentProj_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ matrixDiv (fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w)
          (normalRay dC x (ε * z)) -
        (ε * (optimalProfileDeriv z)⁻¹ * extMeanCurv dC x) • gradient dC x)
      =O[N0] (fun ε ↦ ε ^ 2) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨hinv3, hinv_O⟩ := inv_gradNorm_optimalProfile_props hδ hcont heik hx z hgrad
  have hν_sub : (fun ε : ℝ ↦ pfUnitNormal (ψ ε) (xε ε) - (1 : ℝ) • gradient dC x)
      =O[N0] (fun ε ↦ ε) := by
    simpa only [one_smul] using pfUnitNormal_sub_base_isBigO hδ hcont hC2 heik hx z hgrad
  have hp1 := (isBigO_smul hinv_O.neg_left (matVecMul_ambientJacobianMat_pfUnitNormal_normal_isBigO
    (u := fun ε ↦ pfUnitNormal (ψ ε) (xε ε)) (c := 1) hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd
    hrem hgrad hν_sub)).congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ (sq ε).symm)
  have hp2a := (isBigO_smul hinv_O (matrixDiv_pfTangentProj_normalRay_isBigO hδ hcont hC3 heik
    hx z hψ₂ hdecomp hrem_cd hrem hgrad)).congr' EventuallyEq.rfl
    (Eventually.of_forall fun ε ↦ (sq ε).symm)
  have hp2b := ((isBigO_smul hinv3 (isBigO_const_one (extMeanCurv dC x • gradient dC x))).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).trans
    (isBigO_pow_le (by decide : 2 ≤ 3))
  refine ((hp1.add hp2a).add hp2b).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad] with
    ε ⟨hψ_cd, hne⟩
  have hdiv_smul : matrixDiv (fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w) (xε ε) =
      matVecMul (pfTangentProj (ψ ε) (xε ε)) (gradient (fun w ↦ ‖gradient (ψ ε) w‖⁻¹) (xε ε)) +
        ‖gradient (ψ ε) (xε ε)‖⁻¹ • matrixDiv (pfTangentProj (ψ ε)) (xε ε) := by
    let toLp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ext i; let row : E3 → E3 := fun w ↦ WithLp.toLp 2 (fun j ↦ pfTangentProj (ψ ε) w i j)
    have hrow_d : DifferentiableAt ℝ row (xε ε) := by
      change DifferentiableAt ℝ (toLp ∘ fun w j ↦ pfTangentProj (ψ ε) w i j) (xε ε)
      exact toLp.differentiableAt.comp (xε ε)
        (differentiableAt_pi.mpr fun j ↦ differentiableAt_pfTangentProj_entry hψ_cd hne i j)
    rw [matrixDiv_apply,
      show (fun w ↦ WithLp.toLp 2 (fun j ↦ (‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w) i j)) =
        fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • row w from by ext w j; simp [row],
      euclideanDiv_smul (differentiableAt_inv_gradNorm hψ_cd hne) hrow_d]
    simp only [PiLp.add_apply, PiLp.smul_apply, matrixDiv_apply, smul_eq_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [PiLp.inner_apply, matVecMul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [row, RCLike.inner_apply, conj_trivial]; ring
  have hterm1 : matVecMul (pfTangentProj (ψ ε) (xε ε))
      (gradient (fun w ↦ ‖gradient (ψ ε) w‖⁻¹) (xε ε)) =
      (-‖gradient (ψ ε) (xε ε)‖⁻¹) •
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) (xε ε)) (pfUnitNormal (ψ ε) (xε ε)) := by
    have hn : ‖gradient (ψ ε) (xε ε)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [gradient_inv_norm_gradient_eq hψ_cd hne, matVecMul_smul,
      ambientJacobianMat_pfUnitNormal_eq hψ_cd hne, smul_matVecMul, matVecMul_mul, smul_smul,
      show -(‖gradient (ψ ε) (xε ε)‖ ^ 2)⁻¹ =
        (-‖gradient (ψ ε) (xε ε)‖⁻¹) * ‖gradient (ψ ε) (xε ε)‖⁻¹ by field_simp [hn]]
  dsimp only [xε] at hdiv_smul hterm1 ⊢
  rw [hdiv_smul, hterm1, smul_sub, sub_smul, smul_smul, smul_smul]; abel

private lemma glEnergyDensity_mul_inner_matrixDiv_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ} {v : ℝ → E3} {v₀ : E3}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hv : (fun ε : ℝ ↦ v ε - v₀) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (normalRay dC x (ε * z)) *
        ⟪v ε, matrixDiv (fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w)
          (normalRay dC x (ε * z))⟫ -
        optimalProfileDeriv z * (extMeanCurv dC x * ⟪v₀, gradient dC x⟫)) =O[N0] (fun ε ↦ ε) := by
  have hqp := optimalProfileDeriv_pos z
  have hdiv_scaled : (fun ε : ℝ ↦ ε⁻¹ • matrixDiv
      (fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w) (normalRay dC x (ε * z)) -
      ((optimalProfileDeriv z)⁻¹ * extMeanCurv dC x) • gradient dC x) =O[N0] (fun ε ↦ ε) :=
    (isBigO_smul (isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _)
      (matrixDiv_inv_gradNorm_smul_pfTangentProj_isBigO hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd
        hrem hgrad)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [smul_sub, smul_smul]; congr 2; field_simp [hε.ne'])
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne'])
  have hεg : (fun ε : ℝ ↦ ε * glEnergyDensity ε (ψ ε) (normalRay dC x (ε * z)) -
      optimalProfileDeriv z ^ 2) =O[N0] (fun ε ↦ ε) :=
    (((isBigO_refl (fun ε : ℝ ↦ ε) _).mul (glEnergyDensity_optimalProfile_isBigO hδ hcont heik hx z
      hval hgrad)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne'])
      (Eventually.of_forall fun ε ↦ (sq ε).symm)).trans (isBigO_pow_one_le (by decide : 1 ≤ 2))
  refine (isBigO_prod_eps hεg (isBigO_inner_eps hv hdiv_scaled)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [real_inner_smul_right, real_inner_smul_right]; field_simp [hε.ne', hqp.ne']

private lemma trace_transpose_mul_pfTangentProj_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ : ℝ → E3 → ℝ} {V₀ : E3 → E3} {J : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hV₀_diff : DifferentiableAt ℝ V₀ x)
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hJ : ∀ i j : Fin 3, (fun ε ↦ J ε i j - ambientJacobianMat V₀ x i j) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ ((J ε)ᵀ * pfTangentProj (ψ ε) (normalRay dC x (ε * z))).trace -
        tangentialDiv dC V₀ x) =O[N0] (fun ε ↦ ε) := by
  have hP := pfTangentProj_sub_base_isBigO hδ hcont hC2 heik hx z hgrad
  rw [← trace_transpose_ambientJacobianMat_mul_tangentProjMatrix dC hV₀_diff]
  exact (Asymptotics.IsBigO.sum (s := Finset.univ) fun i _ ↦
    Asymptotics.IsBigO.sum (s := Finset.univ) fun k _ ↦
      isBigO_prod_eps (hJ k i) (isBigO_matrix_iff.mp hP k i)).congr'
    (Eventually.of_forall fun ε ↦ by
      simp only [Finset.sum_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, ← Finset.sum_sub_distrib]) EventuallyEq.rfl

/-- Combined inner expansion of `cortexNormalDiv` along $x_\varepsilon = x + \varepsilon z \nabla
d_C(x)$ ($x \in \{d_C = 0\}$). -/
theorem cortexNormalDiv_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {c : E3 → E3 → ℝ → E3 → ℝ} {y : E3}
    {ψ rem ρa : ℝ → E3 → ℝ} {V₀ : E3 → E3}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hV_diff : ∀ᶠ ε in N0, DifferentiableAt ℝ
      (fun w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w))
      (normalRay dC x (ε * z)))
    (hV₀_diff : DifferentiableAt ℝ V₀ x)
    (hV_val : (fun ε : ℝ ↦ gradient (fun ν ↦ c (normalRay dC x (ε * z)) y
        (ρa ε (normalRay dC x (ε * z))) ν) (pfUnitNormal (ψ ε) (normalRay dC x (ε * z))) - V₀ x)
      =O[N0] (fun ε ↦ ε))
    (hV_jac : (fun ε : ℝ ↦ ambientJacobianMat
        (fun w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w))
        (normalRay dC x (ε * z)) - ambientJacobianMat V₀ x) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ cortexNormalDiv ε c (ψ ε) (ρa ε) y (normalRay dC x (ε * z)) -
        optimalProfileDeriv z * (tangentialDiv dC V₀ x +
          extMeanCurv dC x * ⟪V₀ x, gradient dC x⟫)) =O[N0] (fun ε ↦ ε) := by
  refine (((inv_gradNorm_inner_pfTangentProj_grad_glEnergyDensity_isBigO hδ hcont hC3 heik hx z hψ₂
    hdecomp hrem_cd hrem hgrad (isBigO_one_of_sub_eps hV_val)).add (isBigO_prod_eps
      (glEnergyDensity_mul_inv_gradNorm_isBigO hδ hcont heik hx z hval hgrad)
      (trace_transpose_mul_pfTangentProj_isBigO hδ hcont (hC3.of_le (by norm_num)) heik hx z
        hV₀_diff hgrad fun i j ↦ isBigO_matrix_iff.mp hV_jac i j))).add
    (glEnergyDensity_mul_inner_matrixDiv_isBigO hδ hcont hC3 heik hx z hψ₂ hval hdecomp hrem_cd
      hrem hgrad hV_val)).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad, hV_diff] with
    ε ⟨hψ_cd, hne⟩ hVd
  rw [cortexNormalDiv_decomp_eq ε hψ_cd hne hVd]; ring

/-- Inner asymptotic expansion of the cortex normal-variation integral $E_\varepsilon$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ ($x \in \{d_C = 0\}$). -/
theorem couplingGradCortexE_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂)
    {S : Set E3} (hS : MeasurableSet S) {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ rem ρa : ℝ → E3 → ℝ}
    {V_lim : E3 → E3}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hV_diff : ∀ᶠ ε in N0, ∀ y ∈ S, DifferentiableAt ℝ
      (fun w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w))
      (normalRay dC x (ε * z)))
    (hV_lim_diff : DifferentiableAt ℝ V_lim x)
    (hint_V : ∀ᶠ ε in N0, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun ν ↦ c (normalRay dC x (ε * z)) y (ρa ε (normalRay dC x (ε * z))) ν)
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) S)
    (hint_J : ∀ᶠ ε in N0, ∀ i j : Fin 3, IntegrableOn
      (fun y ↦ glEnergyDensity ε (φ ε) y * ambientJacobianMat
        (fun w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w))
        (normalRay dC x (ε * z)) i j) S)
    (hV_int : (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y •
        gradient (fun ν ↦ c (normalRay dC x (ε * z)) y (ρa ε (normalRay dC x (ε * z))) ν)
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) - V_lim x) =O[N0] (fun ε ↦ ε))
    (hJ_int : ∀ i j : Fin 3, (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y *
        ambientJacobianMat (fun w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w))
          (normalRay dC x (ε * z)) i j) - ambientJacobianMat V_lim x i j) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ couplingGradCortexE S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        (-optimalProfileDeriv z * (tangentialDiv dC V_lim x +
          extMeanCurv dC x * ⟪V_lim x, gradient dC x⟫))) =O[N0] (fun ε ↦ ε) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  set V : ℝ → E3 → E3 → E3 := fun ε y w ↦ gradient (fun ν ↦ c w y (ρa ε w) ν) (pfUnitNormal (ψ ε) w)
  refine ((((inv_gradNorm_inner_pfTangentProj_grad_glEnergyDensity_isBigO hδ hcont hC3 heik hx z
    hψ₂ hdecomp hrem_cd hrem hgrad (isBigO_one_of_sub_eps hV_int)).add (isBigO_prod_eps
      (glEnergyDensity_mul_inv_gradNorm_isBigO hδ hcont heik hx z hval hgrad)
      (trace_transpose_mul_pfTangentProj_isBigO hδ hcont (hC3.of_le (by norm_num)) heik hx z
        hV_lim_diff hgrad hJ_int))).add (glEnergyDensity_mul_inner_matrixDiv_isBigO hδ hcont hC3
      heik hx z hψ₂ hval hdecomp hrem_cd hrem hgrad hV_int)).neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad,
    hV_diff, hint_V, hint_J] with ε ⟨hψ_cd, hne⟩ hVd hiV hiJ
  set gv : E3 → E3 := fun y ↦ glEnergyDensity ε (φ ε) y • V ε y (xε ε)
  let L₁ : E3 →L[ℝ] ℝ := innerSL ℝ (‖gradient (ψ ε) (xε ε)‖⁻¹ •
    matVecMul (pfTangentProj (ψ ε) (xε ε)) (gradient (glEnergyDensity ε (ψ ε)) (xε ε)))
  let L₃ : E3 →L[ℝ] ℝ := innerSL ℝ (glEnergyDensity ε (ψ ε) (xε ε) •
    matrixDiv (fun w ↦ ‖gradient (ψ ε) w‖⁻¹ • pfTangentProj (ψ ε) w) (xε ε))
  let s₂ : ℝ := glEnergyDensity ε (ψ ε) (xε ε) * ‖gradient (ψ ε) (xε ε)‖⁻¹
  let f₂ : E3 → ℝ := fun y ↦ s₂ * ∑ i : Fin 3, ∑ k : Fin 3,
    (glEnergyDensity ε (φ ε) y * ambientJacobianMat (V ε y) (xε ε) k i) *
      pfTangentProj (ψ ε) (xε ε) k i
  have hpoint : EqOn (fun y ↦ glEnergyDensity ε (φ ε) y * cortexNormalDiv ε c (ψ ε) (ρa ε) y (xε ε))
      (fun y ↦ (L₁ (gv y) + f₂ y) + L₃ (gv y)) S := fun y hy ↦ by
    dsimp only [L₁, L₃, s₂, f₂, gv, xε]
    rw [cortexNormalDiv_decomp_eq ε hψ_cd hne (hVd y hy), innerSL_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm _ (V ε y (normalRay dC x (ε * z))),
      real_inner_comm (matrixDiv _ _) (V ε y (normalRay dC x (ε * z))),
      show ((ambientJacobianMat (V ε y) (normalRay dC x (ε * z)))ᵀ *
          pfTangentProj (ψ ε) (normalRay dC x (ε * z))).trace =
        ∑ i : Fin 3, ∑ k : Fin 3, ambientJacobianMat (V ε y) (normalRay dC x (ε * z)) k i *
          pfTangentProj (ψ ε) (normalRay dC x (ε * z)) k i from by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply],
      mul_add, mul_add, mul_assoc, mul_assoc, Finset.mul_sum]
    simp_rw [Finset.mul_sum]; ring_nf
  have hint_inner : ∀ i : Fin 3, IntegrableOn (fun y ↦ ∑ k : Fin 3,
      (glEnergyDensity ε (φ ε) y * ambientJacobianMat (V ε y) (xε ε) k i) *
        pfTangentProj (ψ ε) (xε ε) k i) S := fun i ↦
    integrable_finsetSum Finset.univ fun k _ ↦ (hiJ k i).mul_const (pfTangentProj (ψ ε) (xε ε) k i)
  have hint2 : IntegrableOn f₂ S :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_inner i).const_mul s₂
  have hf2_int : ∫ y in S, f₂ y = s₂ * (((fun k i ↦ ∫ y in S, glEnergyDensity ε (φ ε) y *
      ambientJacobianMat (V ε y) (xε ε) k i) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      pfTangentProj (ψ ε) (xε ε)).trace := by
    dsimp only [f₂]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
    refine congrArg (s₂ * ·) ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hiJ k i).mul_const _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  have h12 : IntegrableOn (fun y ↦ L₁ (gv y) + f₂ y) S := (L₁.integrable_comp hiV).add hint2
  rw [couplingGradCortexE_def, setIntegral_congr_fun hS hpoint,
    integral_add h12 (L₃.integrable_comp hiV), integral_add (L₁.integrable_comp hiV) hint2,
    L₁.integral_comp_comm hiV, L₃.integral_comp_comm hiV, hf2_int]
  dsimp only [L₁, L₃, s₂, gv, V, xε]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm _ (∫ y in S, _), real_inner_comm (matrixDiv _ _) (∫ y in S, _)]; ring

end CortexNormalDivergence

/-! ### 2. Active linker momentum force terms $G_\varepsilon$ and $H_\varepsilon$ -/

section ActiveLinkerForces

/-- Inner asymptotic expansion of the diffuse mean curvature along a normal ray:
$H_{\psi_\varepsilon}(x_\varepsilon) - \varepsilon^{-1} (q'(z))^2 \bar H_{d_C}(x) = O(1)$. -/
theorem pfMeanCurv_optimalProfile_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ pfMeanCurv ε (ψ ε) (normalRay dC x (ε * z)) -
        ε⁻¹ * (optimalProfileDeriv z ^ 2 * extMeanCurv dC x)) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hnorm : (fun ε : ℝ ↦ ‖gradient (ψ ε) (normalRay dC x (ε * z))‖ -
      ε⁻¹ * optimalProfileDeriv z) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [abs_of_pos (optimalProfileDeriv_pos z)] using
      (norm_grad_ray_sub_isBigO hδ hcont heik hx z hgrad).trans isBigO_id_one
  exact (isBigO_pole_one_mul hnorm
    (glChemPot_optimalProfile_isBigO hδ hcont hC3 heik hx z hψ₂ hval hdecomp hrem_cd hrem)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [pfMeanCurv_def]; ring) EventuallyEq.rfl

/-- Inner asymptotic expansion of the normal active-linker momentum force $G_\varepsilon$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ ($x \in \{d_C = 0\}$). -/
theorem momentumForceG_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂)
    {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ rem ρa : ℝ → E3 → ℝ} {ρa₀ I_r_lim : ℝ}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hρa : (fun ε : ℝ ↦ ρa ε (normalRay dC x (ε * z)) - ρa₀) =O[N0] (fun ε ↦ ε))
    (hIr : (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y *
        deriv (fun r ↦ c (normalRay dC x (ε * z)) y r
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (ρa ε (normalRay dC x (ε * z)))) -
        I_r_lim) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ momentumForceG S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        (-(ε⁻¹ * (ρa₀ * (optimalProfileDeriv z ^ 2 * extMeanCurv dC x) * I_r_lim))) •
          gradient dC x) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hprod : (fun ε : ℝ ↦ -(ρa ε (normalRay dC x (ε * z)) *
      pfMeanCurv ε (ψ ε) (normalRay dC x (ε * z)) * ∫ y in S, glEnergyDensity ε (φ ε) y *
        deriv (fun r ↦ c (normalRay dC x (ε * z)) y r
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (ρa ε (normalRay dC x (ε * z)))) -
      ε⁻¹ * (-(ρa₀ * (optimalProfileDeriv z ^ 2 * extMeanCurv dC x) * I_r_lim)))
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_pole_one_mul
      (pfMeanCurv_optimalProfile_isBigO hδ hcont hC3 heik hx z hψ₂ hval hdecomp hrem_cd hrem hgrad)
      (isBigO_prod_eps hρa hIr)).neg_left.congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  exact (isBigO_pole_one_smul hprod (pfUnitNormal_sub_base_isBigO hδ hcont
    (hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) heik hx z hgrad)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [momentumForceG_def, mul_neg])
    EventuallyEq.rfl

/-- Factoring the cortex energy density, active-linker density, and diffuse tangential projector out
of $H_\varepsilon$ under Bochner integrability. -/
theorem momentumForceH_eq_smul_integral {S : Set E3} {ε : ℝ} {c : E3 → E3 → ℝ → E3 → ℝ}
    {φ ψ ρa : E3 → ℝ} {x : E3}
    (hint : IntegrableOn (fun y ↦ glEnergyDensity ε φ y •
      gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) x) S) :
    momentumForceH S ε c φ ψ ρa x =
      (-(glEnergyDensity ε ψ x * ρa x)) • matVecMul (pfTangentProj ψ x)
        (∫ y in S, glEnergyDensity ε φ y •
          gradient (fun z ↦ deriv (fun r ↦ c z y r (pfUnitNormal ψ z)) (ρa z)) x) := by
  let L : E3 →L[ℝ] E3 := (glEnergyDensity ε ψ x * ρa x) •
    Matrix.toEuclideanCLM (𝕜 := ℝ) (pfTangentProj ψ x)
  rw [momentumForceH_def, neg_smul, ← neg_inj, neg_neg, neg_neg]
  simpa only [L, Function.comp_def, smul_apply, ← matVecMul_def, matVecMul_smul, smul_smul,
    mul_comm (glEnergyDensity ε ψ x * ρa x), mul_assoc] using L.integral_comp_comm hint

/-- Inner asymptotic expansion of the tangential active-linker momentum force $H_\varepsilon$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ ($x \in \{d_C = 0\}$), keeping the cortex profile
factor $(q'(z))^2$ outside and the membrane integral inside. -/
theorem momentumForceH_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ ρa : ℝ → E3 → ℝ} {ρa₀ : ℝ} {G_r_lim : E3}
    (hval : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z) =O[N0] (fun ε ↦ ε ^ 2))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hρa : (fun ε : ℝ ↦ ρa ε (normalRay dC x (ε * z)) - ρa₀) =O[N0] (fun ε ↦ ε))
    (hint : ∀ᶠ ε in N0, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal (ψ ε) w)) (ρa ε w))
        (normalRay dC x (ε * z))) S)
    (hGr : (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y •
        gradient (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal (ψ ε) w)) (ρa ε w))
          (normalRay dC x (ε * z))) - G_r_lim) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ momentumForceH S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        (-(ε⁻¹ * (optimalProfileDeriv z ^ 2 * ρa₀))) •
          matVecMul (tangentProjMatrix dC x) G_r_lim) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  have hsc : (fun ε : ℝ ↦ -(glEnergyDensity ε (ψ ε) (xε ε) * ρa ε (xε ε)) -
      ε⁻¹ * (-(optimalProfileDeriv z ^ 2 * ρa₀))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_pole_one_mul
      ((glEnergyDensity_optimalProfile_isBigO hδ hcont heik hx z hval hgrad).trans isBigO_id_one)
      hρa).neg_left.congr' (Eventually.of_forall fun _ ↦ by dsimp only [xε]; ring) EventuallyEq.rfl
  have hP_sub := pfTangentProj_sub_base_isBigO hδ hcont hC2 heik hx z hgrad
  have hPI : (fun ε : ℝ ↦
      matVecMul (pfTangentProj (ψ ε) (xε ε)) (∫ y in S, glEnergyDensity ε (φ ε) y •
        gradient (fun w ↦ deriv (fun r ↦ c w y r (pfUnitNormal (ψ ε) w)) (ρa ε w)) (xε ε)) -
      matVecMul (tangentProjMatrix dC x) G_r_lim) =O[N0] (fun ε ↦ ε) :=
    (((isBigO_matVecMul (isBigO_one_of_sub_eps hP_sub) hGr).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ one_mul _)).add ((isBigO_matVecMul hP_sub
      (isBigO_const_one G_r_lim)).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _))
    ).congr' (Eventually.of_forall fun _ ↦ by
      dsimp only [xε]; rw [matVecMul_sub, sub_matVecMul]; abel) EventuallyEq.rfl
  exact (isBigO_pole_one_smul hsc hPI).congr' (hint.mono fun ε hintε ↦ by
    dsimp only [xε]; rw [momentumForceH_eq_smul_integral hintε, mul_neg]) EventuallyEq.rfl

end ActiveLinkerForces

/-! ### 3. Curved-sphere intended-domain witnesses -/

section CurvedSphereWitnesses

private lemma sphereSignedDist_contDiffOn {R : ℝ} :
    ContDiffOn ℝ 2 (sphereSignedDist (d := 3) R) ({0}ᶜ) := fun _ hy ↦
  (((contDiffAt_norm ℝ hy).sub contDiffAt_const).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (sphereSignedDist_apply R u).symm)).contDiffWithinAt

private lemma sphereSignedDist_openTube_sub {R : ℝ} (hR : 0 < R) :
    openTube (sphereSignedDist (d := 3) R) (R / 2) ⊆ ({0}ᶜ : Set E3) := fun w hw h0 ↦ by
  rw [mem_openTube_iff, sphereSignedDist_apply, h0, norm_zero, zero_sub, abs_neg,
    abs_of_pos hR] at hw; linarith

/-- Curved-sphere witness for the normal-ray diffuse-normal expansion on $S(0, R)$ ($R > 0$). -/
theorem sphere_pfUnitNormal_normalRay_sub_isBigO {R : ℝ} (hR : 0 < R) {x : E3}
    (hx : x ∈ levelSet (sphereSignedDist (d := 3) R) 0) (z : ℝ) :
    (fun ε : ℝ ↦ pfUnitNormal (fun w : E3 ↦ optimalProfile (sphereSignedDist R w / ε))
          (normalRay (sphereSignedDist R) x (ε * z)) -
        gradient (sphereSignedDist R) (normalRay (sphereSignedDist R) x (ε * z)))
      =O[N0] (fun ε ↦ ε ^ 2) := by
  have hsub := sphereSignedDist_openTube_sub hR
  have hC2 := sphereSignedDist_contDiffOn (R := R).mono hsub
  have heik := (isEikonalOn_sphereSignedDist R).mono hsub
  refine pfUnitNormal_normalRay_sub_isBigO (half_pos hR) (continuous_sphereSignedDist R) heik hx z
    ((Asymptotics.isBigO_zero (fun ε : ℝ ↦ ε) N0).congr' ?_ EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt (half_pos hR) z] with ε hε hε_lt
  obtain ⟨hx_mem, -, hd_eq, -⟩ :=
    normalRay_tube_props (half_pos hR) (continuous_sphereSignedDist R) hC2 heik hx hε_lt
  set xε := normalRay (sphereSignedDist R) x (ε * z)
  have hfd : HasFDerivAt (fun w : E3 ↦ optimalProfile (sphereSignedDist R w / ε))
      (innerSL ℝ ((ε⁻¹ * optimalProfileDeriv (sphereSignedDist R xε / ε)) •
        gradient (sphereSignedDist R) xε)) xε := by
    have hd := hasGradientAt_sphereSignedDist R (hsub hx_mem)
    have hq : HasDerivAt (fun r : ℝ ↦ optimalProfile (r / ε))
        (ε⁻¹ * optimalProfileDeriv (sphereSignedDist R xε / ε)) (sphereSignedDist R xε) :=
      (HasDerivAt.comp (h₂ := optimalProfile) (h := fun r : ℝ ↦ r / ε) (sphereSignedDist R xε)
        (hasDerivAt_optimalProfile (sphereSignedDist R xε / ε))
        ((hasDerivAt_id' (sphereSignedDist R xε)).div_const ε)).congr_deriv (by ring)
    refine (hq.hasFDerivAt.comp xε (hasFDerivAt_innerSL_gradient hd.differentiableAt)).congr_fderiv
      ?_
    ext v; simp; ring
  rw [show gradient (fun w : E3 ↦ optimalProfile (sphereSignedDist R w / ε)) xε =
      (ε⁻¹ * optimalProfileDeriv z) • gradient (sphereSignedDist R) xε by
    rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient, hd_eq, mul_div_cancel_left₀ z hε.ne'],
    sub_self]

/-- Curved-sphere witness for the optimal-profile Euclidean Hessian on the $(R/2)$-tube around
$S(0, R)$ ($R > 0$). -/
theorem sphere_hessian_optimalProfile_scaledDist_eq {R : ℝ} (hR : 0 < R) (ε : ℝ) {x : E3}
    (hx : x ∈ openTube (sphereSignedDist (d := 3) R) (R / 2)) :
    euclideanHessian (fun w : E3 ↦ optimalProfile (sphereSignedDist R w / ε)) x =
      ((ε⁻¹) ^ 2 * optimalProfileDeriv2 (sphereSignedDist R x / ε)) •
          outerProd (gradient (sphereSignedDist R) x) (gradient (sphereSignedDist R) x) +
        (ε⁻¹ * optimalProfileDeriv (sphereSignedDist R x / ε) * ‖x‖⁻¹) •
          tangentProjMatrix (sphereSignedDist R) x := by
  have hsub := sphereSignedDist_openTube_sub hR
  rw [hessian_optimalProfile_scaledDist_eq ε (continuous_sphereSignedDist R)
      (sphereSignedDist_contDiffOn.mono hsub) hx,
    euclideanHessian_sphereSignedDist_eq_inv_norm_smul_tangentProjMatrix R (hsub hx), smul_smul]

/-- Curved-sphere witness for the projector matrix divergence
$\mathrm{div}\,P_{d_R}(x) = (-2 / \|x\|)\,\nabla d_R(x)$ at $x \ne 0$. -/
theorem sphere_matrixDiv_tangentProjMatrix (R : ℝ) {x : E3} (hx : x ≠ 0) :
    matrixDiv (tangentProjMatrix (sphereSignedDist R)) x =
      (-2 / ‖x‖) • gradient (sphereSignedDist R) x := by
  rw [matrixDiv_tangentProjMatrix_eq_extMeanCurv isOpen_compl_singleton
    sphereSignedDist_contDiffOn (isEikonalOn_sphereSignedDist R) hx,
    extMeanCurv_sphereSignedDist R hx]

end CurvedSphereWitnesses

end Papers.arxiv_2302_04612
