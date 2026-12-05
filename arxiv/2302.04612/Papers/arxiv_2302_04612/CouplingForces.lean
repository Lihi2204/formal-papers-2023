module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Nöldner, Martin Burger, Harald Garcke, "Sharp interface analysis of a diffuse interface
model for cell blebbing with linker dynamics", arXiv:2302.04612 (v1),
https://arxiv.org/abs/2302.04612. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.04612/README.md. -/

public import Papers.arxiv_2302_04612.CouplingExpansion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Membrane and Cortex Gradient-Transport Coupling Expansions

Formalization of the membrane and cortex gradient-transport $L^2$-gradient asymptotic expansions
$B_\varepsilon$ and $D_\varepsilon$ in Section 4.1 of Nöldner–Burger–Garcke (`arXiv:2302.04612v1`)
in $\mathbb{R}^3$, proved under standard Lean axioms.

## Main declarations

- **Membrane $B_\varepsilon$**: `couplingGradMembrB_eq_neg_inner`,
  `couplingGradMembrB_inner_isBigO`.
- **Cortex $D_\varepsilon$**: `gradient_couplingDensity_cortex_eq`,
  `matVecMul_pfTangentProj_gradient_eq_zero`,
  `inner_gradient_matVecMul_ambientJacobianMat_pfUnitNormal_eq_zero`,
  `eps_inner_grad_jacobian_pfUnitNormal_isBigO`, `inner_gradient_species_zero_normalRay_eq_zero`,
  `inner_gradient_species_normalRay_isBigO`, `couplingGradCortexD_dirDeriv_isBigO`,
  `couplingGradCortexD_inner_isBigO`.

## Source correspondence

Section 4.1 (`\label{sec:formal asymptotics:expanding the L2 gradient of the coupling energy}`)
and Appendix A of `main_arxive.tex` (`arXiv:2302.04612v1`):
L4877–4953 ($B_\varepsilon$) and L5211–5322 & L8301–8306 ($D_\varepsilon$).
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

private lemma eps_inner_grad_species_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ ρa : ℝ → E3 → ℝ} {dz_ρa₁ : ℝ}
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hρa_bdd : (fun ε : ℝ ↦ gradient (ρa ε) (normalRay dC x (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hρa_norm : (fun ε : ℝ ↦ ⟪gradient dC x, gradient (ρa ε) (normalRay dC x (ε * z))⟫ - dz_ρa₁)
      =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ ⟪ε • gradient (ψ ε) (normalRay dC x (ε * z)),
        gradient (ρa ε) (normalRay dC x (ε * z))⟫ - optimalProfileDeriv z * dz_ρa₁)
      =O[N0] (fun ε ↦ ε) :=
  (((isBigO_inner (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hx z hgrad)
      hρa_bdd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)).add
    (hρa_norm.const_mul_left (optimalProfileDeriv z))).congr'
    (Eventually.of_forall fun _ ↦ by simp only [inner_sub_left, real_inner_smul_left]; ring)
    EventuallyEq.rfl

end PrivateHelpers

/-! ### 1. Membrane gradient-transport term $B_\varepsilon$ -/

section MembraneGradientTransport

/-- Factoring the scaled membrane gradient out of $B_\varepsilon$ under Bochner integrability. -/
theorem couplingGradMembrB_eq_neg_inner {S : Set E3} {ε : ℝ} {c : E3 → E3 → ℝ → E3 → ℝ}
    {φ ψ ρa : E3 → ℝ} {y : E3}
    (hint : IntegrableOn (fun x ↦ glEnergyDensity ε ψ x •
      gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y) S) :
    couplingGradMembrB S ε c φ ψ ρa y =
      -⟪ε • gradient φ y,
        ∫ x in S, glEnergyDensity ε ψ x •
          gradient (fun z ↦ c x z (ρa x) (pfUnitNormal ψ x)) y⟫ := by
  rw [couplingGradMembrB_def]; congr 1
  simpa only [Function.comp_def, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
    mul_left_comm, mul_assoc] using (innerSL ℝ (ε • gradient φ y)).integral_comp_comm hint

/-- Inner asymptotic expansion of $B_\varepsilon$ along a normal ray
$y_\varepsilon = y + \varepsilon z \nabla d_M(y)$ ($y \in \{d_M = 0\}$). -/
theorem couplingGradMembrB_inner_isBigO {dM : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dM) (hC2 : ContDiffOn ℝ 2 dM (openTube dM δ))
    (heik : IsEikonalOn dM (openTube dM δ)) {y : E3} (hy : y ∈ levelSet dM 0) (z : ℝ)
    {S : Set E3} {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ ρa : ℝ → E3 → ℝ} {G_lim : E3}
    (hgrad : (fun ε : ℝ ↦ gradient (φ ε) (normalRay dM y (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dM (normalRay dM y (ε * z))) =O[N0] (fun ε ↦ ε))
    (hint : ∀ᶠ ε in N0, IntegrableOn (fun x ↦ glEnergyDensity ε (ψ ε) x •
      gradient (fun w ↦ c x w (ρa ε x) (pfUnitNormal (ψ ε) x)) (normalRay dM y (ε * z))) S)
    (hG : (fun ε : ℝ ↦ (∫ x in S, glEnergyDensity ε (ψ ε) x •
        gradient (fun w ↦ c x w (ρa ε x) (pfUnitNormal (ψ ε) x)) (normalRay dM y (ε * z))) -
        G_lim) =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ couplingGradMembrB S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dM y (ε * z)) -
        (-optimalProfileDeriv z * ⟪gradient dM y, G_lim⟫)) =O[N0] (fun ε ↦ ε) := by
  refine (isBigO_inner_eps (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hy z hgrad)
    hG).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [hint] with ε hintε
  rw [couplingGradMembrB_eq_neg_inner hintε, real_inner_smul_left, real_inner_smul_left]; ring

end MembraneGradientTransport

/-! ### 2. Cortex gradient-transport term $D_\varepsilon$ -/

section CortexGradientTransport

/-- Chain-rule decomposition of $\nabla_x(z \mapsto c(z, y, \rho_a(z), \nu_\psi(z)))$ at a $C^2$
point with $\nabla\psi(x) \ne 0$. -/
theorem gradient_couplingDensity_cortex_eq {c : E3 → E3 → ℝ → E3 → ℝ} {ψ ρa : E3 → ℝ}
    {x y : E3} (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0)
    (hρa : DifferentiableAt ℝ ρa x)
    (hc : DifferentiableAt ℝ (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2)
      (x, ρa x, pfUnitNormal ψ x)) :
    gradient (fun z ↦ c z y (ρa z) (pfUnitNormal ψ z)) x =
      gradient (fun z ↦ c z y (ρa x) (pfUnitNormal ψ x)) x +
        deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x) • gradient ρa x +
        matVecMul (ambientJacobianMat (pfUnitNormal ψ) x)ᵀ
          (gradient (fun ν ↦ c x y (ρa x) ν) (pfUnitNormal ψ x)) := by
  set F : E3 × ℝ × E3 → ℝ := fun p ↦ c p.1 y p.2.1 p.2.2
  set p₀ : E3 × ℝ × E3 := (x, ρa x, pfUnitNormal ψ x)
  have hν := differentiableAt_pfUnitNormal hψ hne
  have hcomp := hc.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
    (hρa.hasFDerivAt.prodMk hν.hasFDerivAt) :
    HasFDerivAt (fun z : E3 ↦ (z, ρa z, pfUnitNormal ψ z))
      ((ContinuousLinearMap.id ℝ E3).prod
        ((fderiv ℝ ρa x).prod (fderiv ℝ (pfUnitNormal ψ) x))) x)
  have hx_fd := hc.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
    ((hasFDerivAt_const (ρa x) x).prodMk (hasFDerivAt_const (pfUnitNormal ψ x) x)) :
    HasFDerivAt (fun z : E3 ↦ (z, ρa x, pfUnitNormal ψ x))
      ((ContinuousLinearMap.id ℝ E3).prod ((0 : E3 →L[ℝ] ℝ).prod (0 : E3 →L[ℝ] E3))) x)
  have hr_d := hc.hasFDerivAt.comp_hasDerivAt (ρa x) ((hasDerivAt_const (ρa x) x).prodMk
    ((hasDerivAt_id' (ρa x)).prodMk (hasDerivAt_const (ρa x) (pfUnitNormal ψ x))))
  have hν_fd := hc.hasFDerivAt.comp (pfUnitNormal ψ x) ((hasFDerivAt_const x _).prodMk
    ((hasFDerivAt_const (ρa x) _).prodMk (hasFDerivAt_id (pfUnitNormal ψ x))) :
    HasFDerivAt (fun ν : E3 ↦ (x, ρa x, ν))
      ((0 : E3 →L[ℝ] E3).prod ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)))
      (pfUnitNormal ψ x))
  apply ext_inner_right ℝ; intro v
  have hfg : (F ∘ fun z ↦ (id z, ρa z, pfUnitNormal ψ z)) =
      fun z ↦ c z y (ρa z) (pfUnitNormal ψ z) := rfl
  rw [← hfg, ← fderiv_eq_inner_gradient hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderiv_eq_inner_gradient hρa,
    fderiv_eq_matVecMul_ambientJacobianMat hν]
  have hx_in : fderiv ℝ F p₀ (v, 0, 0) =
      ⟪gradient (fun z ↦ c z y (ρa x) (pfUnitNormal ψ x)) x, v⟫ := by
    have h1 : (F ∘ fun z ↦ (id z, ρa x, pfUnitNormal ψ x)) =
        fun z ↦ c z y (ρa x) (pfUnitNormal ψ x) := rfl
    rw [← h1, ← fderiv_eq_inner_gradient hx_fd.differentiableAt, hx_fd.fderiv]; rfl
  have hν_in (u : E3) : fderiv ℝ F p₀ (0, 0, u) =
      ⟪gradient (fun ν ↦ c x y (ρa x) ν) (pfUnitNormal ψ x), u⟫ := by
    have h1 : (F ∘ fun ν ↦ (x, ρa x, ν)) = fun ν ↦ c x y (ρa x) ν := rfl
    rw [← h1, ← fderiv_eq_inner_gradient hν_fd.differentiableAt, hν_fd.fderiv]; rfl
  have hr_eq : fderiv ℝ F p₀ (0, 1, 0) = deriv (fun r ↦ c x y r (pfUnitNormal ψ x)) (ρa x) := by
    simpa only [Function.comp_def, F] using hr_d.deriv.symm
  rw [show (v, ⟪gradient ρa x, v⟫, matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) v) =
      (v, (0 : ℝ), (0 : E3)) + ⟪gradient ρa x, v⟫ • ((0 : E3), (1 : ℝ), (0 : E3)) +
        ((0 : E3), (0 : ℝ), matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) v) from by
      ext <;> simp,
    map_add, map_add, map_smul, smul_eq_mul, hx_in, hr_eq, hν_in, inner_matVecMul_right,
    inner_add_left, inner_add_left, real_inner_smul_left]; ring

/-- The diffuse tangential projection matrix $\mathbb{P}_{\nu_\psi}(x)$ annihilates $\nabla\psi(x)$
identically at every point $x \in \mathbb{R}^3$. -/
theorem matVecMul_pfTangentProj_gradient_eq_zero (ψ : E3 → ℝ) (x : E3) :
    matVecMul (pfTangentProj ψ x) (gradient ψ x) = 0 := by
  by_cases hne : gradient ψ x = 0
  · rw [hne, matVecMul_zero]
  · have hn : ‖gradient ψ x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [matVecMul_pfTangentProj, pfUnitNormal_def, real_inner_smul_left,
      real_inner_self_eq_norm_sq, smul_smul,
      show ‖gradient ψ x‖⁻¹ * ‖gradient ψ x‖ ^ 2 * ‖gradient ψ x‖⁻¹ = 1 by field_simp [hn],
      one_smul, sub_self]

/-- Exact unit-normal orthogonality $\langle \nabla\psi(x), \nabla\nu_\psi(x)\,w\rangle = 0$ at
any $C^2$ point with $\nabla\psi(x) \ne 0$. -/
theorem inner_gradient_matVecMul_ambientJacobianMat_pfUnitNormal_eq_zero {ψ : E3 → ℝ} {x : E3}
    (hψ : ContDiffAt ℝ 2 ψ x) (hne : gradient ψ x ≠ 0) (w : E3) :
    ⟪gradient ψ x, matVecMul (ambientJacobianMat (pfUnitNormal ψ) x) w⟫ = 0 := by
  rw [ambientJacobianMat_pfUnitNormal_eq hψ hne, smul_matVecMul, real_inner_smul_right,
    matVecMul_mul, inner_matVecMul_right, (pfTangentProj_isSymm ψ x).eq,
    matVecMul_pfTangentProj_gradient_eq_zero, inner_zero_left, mul_zero]

/-- Vanishing to order $O(\varepsilon)$ of the scaled diffuse-normal Jacobian projection
$\varepsilon\langle \nabla\psi_\varepsilon(x_\varepsilon),
(\nabla\nu_{\psi_\varepsilon}(x_\varepsilon))^\top w_\varepsilon\rangle$ along a normal ray. -/
theorem eps_inner_grad_jacobian_pfUnitNormal_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {ψ rem : ℝ → E3 → ℝ} {w : ℝ → E3}
    (hdecomp : ∀ᶠ ε in N0, ∀ u ∈ openTube dC δ,
      ψ ε u = optimalProfile (dC u / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε u) + rem ε u)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hw : w =O[N0] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ε * ⟪gradient (ψ ε) (normalRay dC x (ε * z)),
        matVecMul (ambientJacobianMat (pfUnitNormal (ψ ε)) (normalRay dC x (ε * z)))ᵀ (w ε)⟫)
      =O[N0] (fun ε ↦ ε) := by
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hJ := matVecMul_ambientJacobianMat_pfUnitNormal_normal_isBigO hδ hcont hC3 heik hx z hψ₂
    hdecomp hrem_cd hrem hgrad (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hx z hgrad)
  refine (isBigO_inner hJ hw).congr' (Eventually.of_forall fun ε ↦ ?_)
    (Eventually.of_forall fun _ ↦ mul_one _)
  dsimp only; rw [inner_matVecMul_left, real_inner_smul_left]

/-- Exact normal-orthogonality of a closest-point-extended surface species density along a normal
ray: $\langle \nabla d_C(x), \nabla(\rho_0 \circ P_{d_C})(x + t\nabla d_C(x)) \rangle = 0$. -/
theorem inner_gradient_species_zero_normalRay_eq_zero {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0)
    {t : ℝ} (ht : |t| < δ) {ρ₀ : E3 → ℝ} (hρ₀ : DifferentiableAt ℝ ρ₀ x) :
    ⟪gradient dC x, gradient (fun w ↦ ρ₀ (closestPointMap dC w)) (normalRay dC x t)⟫ = 0 := by
  obtain ⟨hx_mem, hgd_eq, -, hcp_eq⟩ := normalRay_tube_props hδ hcont hC2 heik hx ht
  rw [← hgd_eq, real_inner_comm]
  exact inner_gradient_comp_closestPointMap_gradient_eq_zero (isOpen_openTube hcont δ) hC2 heik
    hx_mem (hcp_eq.symm ▸ hρ₀)

/-- Normal-derivative expansion of a linker species density $\rho_{a,\varepsilon}$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ when $\partial_z \rho_{a,0}(x, z) = 0$. -/
theorem inner_gradient_species_normalRay_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ρa₀ ρa₁ : E3 × ℝ → ℝ} {ρa rem : ℝ → E3 → ℝ}
    (hρa₀ : DifferentiableAt ℝ ρa₀ (x, z)) (hρa₁ : DifferentiableAt ℝ ρa₁ (x, z))
    (hdz₀ : deriv (fun s ↦ ρa₀ (x, s)) z = 0)
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ρa ε w = ρa₀ (interfacialCoord dC ε w) + ε * ρa₁ (interfacialCoord dC ε w) + rem ε w)
    (hrem_diff : ∀ᶠ ε in N0, DifferentiableAt ℝ (rem ε) (normalRay dC x (ε * z)))
    (hrem_grad : (fun ε : ℝ ↦ gradient (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε)) :
    ((fun ε : ℝ ↦ ⟪gradient dC x, gradient (ρa ε) (normalRay dC x (ε * z))⟫ -
        deriv (fun s ↦ ρa₁ (x, s)) z) =O[N0] (fun ε ↦ ε)) ∧
    ((fun ε : ℝ ↦ gradient (ρa ε) (normalRay dC x (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ))) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z); have hU := isOpen_openTube hcont δ
  have htan_bdd {q : E3 × ℝ → ℝ} (hq : DifferentiableAt ℝ q (x, z)) :
      (fun ε : ℝ ↦ tangentialGrad dC (fun w ↦ q (closestPointMap dC w, z)) (xε ε))
        =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hW : (fun ε : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        dC (xε ε) • euclideanHessian dC (xε ε)) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [isBigO_matrix_iff]; intro i j
      exact ((isBigO_const_one ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).sub
        (((continuousOn_tube_isBigO_one hδ hcont hx z hcont.continuousOn).mul
          (continuousOn_tube_isBigO_one hδ hcont hx z
            (contDiffOn_euclideanHessian_apply hU hC2 i j).continuousOn)).congr'
          EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _))).congr'
        (Eventually.of_forall fun _ ↦ by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; rfl) EventuallyEq.rfl
    refine (isBigO_matVecMul hW (isBigO_const_one
      (tangentialGrad dC (fun y ↦ q (y, z)) x))).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
    obtain ⟨hx_mem, -, -, hcp_eq⟩ := normalRay_tube_props hδ hcont hC2 heik hx hε_lt
    have hsl : DifferentiableAt ℝ (fun y ↦ q (y, z)) (closestPointMap dC (xε ε)) :=
      hcp_eq.symm ▸ hq.comp (x := x) ((differentiableAt_id : DifferentiableAt ℝ id x).prodMk
        (differentiableAt_const z))
    have horth := inner_gradient_comp_closestPointMap_gradient_eq_zero hU hC2 heik hx_mem hsl
    rw [real_inner_comm] at horth
    change _ = tangentialGrad dC ((fun y ↦ q (y, z)) ∘ closestPointMap dC) (xε ε)
    rw [tangentialGrad_eq_gradient_of_inner_eq_zero horth,
      gradient_comp_closestPointMap hcont hC2 heik hx_mem hsl, hcp_eq]
  have hgrad_formula : ∀ᶠ ε in N0, gradient (ρa ε) (xε ε) =
      tangentialGrad dC (fun w ↦ ρa₀ (closestPointMap dC w, z)) (xε ε) +
        deriv (fun s ↦ ρa₁ (x, s)) z • gradient dC x +
        ε • tangentialGrad dC (fun w ↦ ρa₁ (closestPointMap dC w, z)) (xε ε) +
        gradient (rem ε) (xε ε) := by
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z, hdecomp, hrem_diff] with
      ε hε hε_lt hdec hrd
    obtain ⟨hx_mem, hgd_eq, hd_eq, hcp_eq⟩ := normalRay_tube_props hδ hcont hC2 heik hx hε_lt
    have hcoord : interfacialCoord dC ε (xε ε) = (x, z) := by
      rw [interfacialCoord_def, hcp_eq, hd_eq, mul_div_cancel_left₀ z hε.ne']
    have hdx2 := (hC2 (xε ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)
    have hΦ_d := (differentiableAt_closestPointMap hdx2).prodMk
      ((hdx2.div_const ε).differentiableAt (by norm_num))
    have hev : ρa ε =ᶠ[𝓝 (xε ε)] fun w ↦
        ((ρa₀ ∘ interfacialCoord dC ε) w + ε * (ρa₁ ∘ interfacialCoord dC ε) w) + rem ε w :=
      Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun w hw ↦ hdec w hw
    have hg_sum : gradient (ρa ε) (xε ε) = gradient (ρa₀ ∘ interfacialCoord dC ε) (xε ε) +
        ε • gradient (ρa₁ ∘ interfacialCoord dC ε) (xε ε) + gradient (rem ε) (xε ε) := by
      have hfd : HasFDerivAt (fun w ↦ (ρa₀ ∘ interfacialCoord dC ε) w +
            ε * (ρa₁ ∘ interfacialCoord dC ε) w + rem ε w)
          (innerSL ℝ (gradient (ρa₀ ∘ interfacialCoord dC ε) (xε ε) +
            ε • gradient (ρa₁ ∘ interfacialCoord dC ε) (xε ε) + gradient (rem ε) (xε ε))) (xε ε) :=
        (((hasFDerivAt_innerSL_gradient ((hcoord.symm ▸ hρa₀).comp (xε ε) hΦ_d)).fun_add
          ((hasFDerivAt_innerSL_gradient ((hcoord.symm ▸ hρa₁).comp (xε ε) hΦ_d)).const_mul ε)
          ).fun_add (hasFDerivAt_innerSL_gradient hrd)).congr_fderiv
            (by ext v; dsimp only [xε]; simp)
      rw [hev.gradient_eq, (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]
    have hg₀ := gradient_comp_interfacialCoord hcont hC2 heik hx_mem (hcoord.symm ▸ hρa₀)
    have hg₁ := gradient_comp_interfacialCoord hcont hC2 heik hx_mem (hcoord.symm ▸ hρa₁)
    rw [hcp_eq, hd_eq, mul_div_cancel_left₀ z hε.ne', hgd_eq] at hg₀ hg₁
    rw [hg_sum, hg₀, hg₁, hdz₀, mul_zero, zero_smul, zero_add, smul_add, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]; abel
  refine ⟨(isBigO_inner (isBigO_const_one (gradient dC x)) hrem_grad).congr' ?_
      (Eventually.of_forall fun _ ↦ one_mul _),
    ((((htan_bdd hρa₀).add (isBigO_const_one (deriv (fun s ↦ ρa₁ (x, s)) z •
      gradient dC x))).add ((isBigO_smul isBigO_id_one (htan_bdd hρa₁)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ one_mul _))).add (hrem_grad.trans isBigO_id_one)).congr'
      (hgrad_formula.mono fun _ h ↦ h.symm) EventuallyEq.rfl⟩
  filter_upwards [eventually_small_mul_lt hδ z, hgrad_formula] with ε hε_lt hg_eq
  obtain ⟨hx_mem, hgd_eq, -, -⟩ := normalRay_tube_props hδ hcont hC2 heik hx hε_lt
  have ht (q : E3 × ℝ → ℝ) : ⟪gradient dC x,
      tangentialGrad dC (fun w ↦ q (closestPointMap dC w, z)) (xε ε)⟫ = 0 := by
    rw [← hgd_eq, real_inner_comm]; exact inner_tangentialGrad_gradient_eq_zero (heik.2 _ hx_mem)
  have hself : ⟪gradient dC x, gradient dC x⟫ = 1 := by
    rw [← hgd_eq, real_inner_self_eq_norm_sq, heik.2 _ hx_mem, one_pow]
  dsimp only [xε] at hg_eq ⊢
  rw [hg_eq, inner_add_right, inner_add_right, inner_add_right, ht ρa₀, real_inner_smul_right,
    hself, real_inner_smul_right, ht ρa₁]; ring

/-- Pointwise inner expansion of the cortex directional-derivative integrand inside $D_\varepsilon$
along $x_\varepsilon = x + \varepsilon z \nabla d_C(x)$. -/
theorem couplingGradCortexD_dirDeriv_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂) {c : E3 → E3 → ℝ → E3 → ℝ} {y : E3}
    {ψ rem ρa : ℝ → E3 → ℝ} {g_x₀ : E3} {c_r₀ dz_ρa₁ : ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hρa_diff : ∀ᶠ ε in N0, DifferentiableAt ℝ (ρa ε) (normalRay dC x (ε * z)))
    (hc_diff : ∀ᶠ ε in N0, DifferentiableAt ℝ (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2)
      (normalRay dC x (ε * z), ρa ε (normalRay dC x (ε * z)),
        pfUnitNormal (ψ ε) (normalRay dC x (ε * z))))
    (hgx : (fun ε : ℝ ↦ gradient (fun w ↦ c w y (ρa ε (normalRay dC x (ε * z)))
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (normalRay dC x (ε * z)) - g_x₀)
      =O[N0] (fun ε ↦ ε))
    (hcr : (fun ε : ℝ ↦ deriv (fun r ↦ c (normalRay dC x (ε * z)) y r
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (ρa ε (normalRay dC x (ε * z))) - c_r₀)
      =O[N0] (fun ε ↦ ε))
    (hgν : (fun ε : ℝ ↦ gradient (fun ν ↦ c (normalRay dC x (ε * z)) y
        (ρa ε (normalRay dC x (ε * z))) ν) (pfUnitNormal (ψ ε) (normalRay dC x (ε * z))))
      =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hρa_bdd : (fun ε : ℝ ↦ gradient (ρa ε) (normalRay dC x (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hρa_norm : (fun ε : ℝ ↦ ⟪gradient dC x, gradient (ρa ε) (normalRay dC x (ε * z))⟫ - dz_ρa₁)
      =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ ε * ⟪gradient (fun w ↦ c w y (ρa ε w) (pfUnitNormal (ψ ε) w))
          (normalRay dC x (ε * z)), gradient (ψ ε) (normalRay dC x (ε * z))⟫ -
        optimalProfileDeriv z * (⟪gradient dC x, g_x₀⟫ + c_r₀ * dz_ρa₁)) =O[N0] (fun ε ↦ ε) := by
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  refine (((isBigO_inner_eps (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hx z hgrad)
    hgx).add (isBigO_prod_eps hcr (eps_inner_grad_species_isBigO hδ hcont hC2 heik hx z hgrad
      hρa_bdd hρa_norm))).add (eps_inner_grad_jacobian_pfUnitNormal_isBigO hδ hcont hC3 heik hx z
      hψ₂ hdecomp hrem_cd hrem hgrad hgν)).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad, hρa_diff, hc_diff]
    with ε ⟨hψ_cd, hne⟩ hρd hcd
  rw [gradient_couplingDensity_cortex_eq hψ_cd hne hρd hcd, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (gradient (ψ ε) _), real_inner_comm (gradient (ψ ε) _),
    real_inner_comm (gradient (ψ ε) _)]; ring

/-- Inner asymptotic expansion of the cortex gradient-transport integral $D_\varepsilon$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ ($x \in \{d_C = 0\}$). -/
theorem couplingGradCortexD_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ₂ : E3 × ℝ → ℝ} (hψ₂ : ContDiff ℝ 2 ψ₂)
    {S : Set E3} (hS : MeasurableSet S) {c : E3 → E3 → ℝ → E3 → ℝ} {φ ψ rem ρa : ℝ → E3 → ℝ}
    {G_x_lim : E3} {C_r_lim dz_ρa₁ : ℝ}
    (hdecomp : ∀ᶠ ε in N0, ∀ w ∈ openTube dC δ,
      ψ ε w = optimalProfile (dC w / ε) + ε ^ 2 * ψ₂ (interfacialCoord dC ε w) + rem ε w)
    (hrem_cd : ∀ᶠ ε in N0, ContDiffAt ℝ 2 (rem ε) (normalRay dC x (ε * z)))
    (hrem : (fun ε : ℝ ↦ euclideanHessian (rem ε) (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hgrad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z))) =O[N0] (fun ε ↦ ε))
    (hρa_diff : ∀ᶠ ε in N0, DifferentiableAt ℝ (ρa ε) (normalRay dC x (ε * z)))
    (hc_diff : ∀ᶠ ε in N0, ∀ y ∈ S,
      DifferentiableAt ℝ (fun p : E3 × ℝ × E3 ↦ c p.1 y p.2.1 p.2.2)
        (normalRay dC x (ε * z), ρa ε (normalRay dC x (ε * z)),
          pfUnitNormal (ψ ε) (normalRay dC x (ε * z))))
    (hint_x : ∀ᶠ ε in N0, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun w ↦ c w y (ρa ε (normalRay dC x (ε * z)))
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (normalRay dC x (ε * z))) S)
    (hint_r : ∀ᶠ ε in N0, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y *
      deriv (fun r ↦ c (normalRay dC x (ε * z)) y r
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (ρa ε (normalRay dC x (ε * z)))) S)
    (hint_ν : ∀ᶠ ε in N0, IntegrableOn (fun y ↦ glEnergyDensity ε (φ ε) y •
      gradient (fun ν ↦ c (normalRay dC x (ε * z)) y (ρa ε (normalRay dC x (ε * z))) ν)
        (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) S)
    (hGx : (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y •
        gradient (fun w ↦ c w y (ρa ε (normalRay dC x (ε * z)))
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (normalRay dC x (ε * z))) - G_x_lim)
      =O[N0] (fun ε ↦ ε))
    (hCr : (fun ε : ℝ ↦ (∫ y in S, glEnergyDensity ε (φ ε) y *
        deriv (fun r ↦ c (normalRay dC x (ε * z)) y r
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) (ρa ε (normalRay dC x (ε * z)))) -
        C_r_lim) =O[N0] (fun ε ↦ ε))
    (hGν : (fun ε : ℝ ↦ ∫ y in S, glEnergyDensity ε (φ ε) y •
        gradient (fun ν ↦ c (normalRay dC x (ε * z)) y (ρa ε (normalRay dC x (ε * z))) ν)
          (pfUnitNormal (ψ ε) (normalRay dC x (ε * z)))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hρa_bdd : (fun ε : ℝ ↦ gradient (ρa ε) (normalRay dC x (ε * z))) =O[N0] (fun _ : ℝ ↦ (1 : ℝ)))
    (hρa_norm : (fun ε : ℝ ↦ ⟪gradient dC x, gradient (ρa ε) (normalRay dC x (ε * z))⟫ - dz_ρa₁)
      =O[N0] (fun ε ↦ ε)) :
    (fun ε : ℝ ↦ couplingGradCortexD S ε c (φ ε) (ψ ε) (ρa ε) (normalRay dC x (ε * z)) -
        (-optimalProfileDeriv z * (⟪gradient dC x, G_x_lim⟫ + dz_ρa₁ * C_r_lim)))
      =O[N0] (fun ε ↦ ε) := by
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  refine ((((isBigO_inner_eps (eps_smul_gradient_normalRay_isBigO hδ hcont hC2 heik hx z hgrad)
    hGx).add (isBigO_prod_eps (eps_inner_grad_species_isBigO hδ hcont hC2 heik hx z hgrad
      hρa_bdd hρa_norm) hCr)).add (eps_inner_grad_jacobian_pfUnitNormal_isBigO hδ hcont hC3 heik hx
      z hψ₂ hdecomp hrem_cd hrem hgrad hGν)).neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [psi_ray_reg hδ hcont hC3 heik hx z hψ₂ hdecomp hrem_cd hgrad,
    hρa_diff, hc_diff, hint_x, hint_r, hint_ν] with ε ⟨hψ_cd, hne⟩ hρd hcd hix hir hiν
  set xε := normalRay dC x (ε * z); let Lx : E3 →L[ℝ] ℝ := innerSL ℝ (ε • gradient (ψ ε) xε)
  let Lν : E3 →L[ℝ] ℝ := Lx.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (ambientJacobianMat (pfUnitNormal (ψ ε)) xε)ᵀ)
  set gx : E3 → E3 := fun y ↦ glEnergyDensity ε (φ ε) y •
    gradient (fun w ↦ c w y (ρa ε xε) (pfUnitNormal (ψ ε) xε)) xε
  set gr : E3 → ℝ := fun y ↦ glEnergyDensity ε (φ ε) y *
    deriv (fun r ↦ c xε y r (pfUnitNormal (ψ ε) xε)) (ρa ε xε)
  set gν : E3 → E3 := fun y ↦ glEnergyDensity ε (φ ε) y •
    gradient (fun ν ↦ c xε y (ρa ε xε) ν) (pfUnitNormal (ψ ε) xε)
  have hpoint : EqOn (fun y ↦ ε * glEnergyDensity ε (φ ε) y *
      ⟪gradient (fun w ↦ c w y (ρa ε w) (pfUnitNormal (ψ ε) w)) xε, gradient (ψ ε) xε⟫)
      (fun y ↦ (Lx (gx y) + ⟪ε • gradient (ψ ε) xε, gradient (ρa ε) xε⟫ * gr y) + Lν (gν y))
      S := fun y hy ↦ by
    dsimp only [Lx, Lν, gx, gr, gν]
    rw [gradient_couplingDensity_cortex_eq hψ_cd hne hρd (hcd y hy), ContinuousLinearMap.comp_apply,
      ← matVecMul_def, innerSL_apply_apply, innerSL_apply_apply, matVecMul_smul,
      real_inner_smul_right, real_inner_smul_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (gradient (ψ ε) xε), real_inner_comm (gradient (ψ ε) xε),
      real_inner_comm (gradient (ψ ε) xε)]; ring
  have hgr : IntegrableOn (fun y ↦ ⟪ε • gradient (ψ ε) xε, gradient (ρa ε) xε⟫ * gr y) S :=
    hir.const_mul _
  have hxgr : IntegrableOn
      (fun y ↦ Lx (gx y) + ⟪ε • gradient (ψ ε) xε, gradient (ρa ε) xε⟫ * gr y) S :=
    (Lx.integrable_comp hix).add hgr
  rw [couplingGradCortexD_def, setIntegral_congr_fun hS hpoint,
    integral_add hxgr (Lν.integrable_comp hiν), integral_add (Lx.integrable_comp hix) hgr,
    Lx.integral_comp_comm hix, integral_const_mul, Lν.integral_comp_comm hiν]
  dsimp only [Lx, Lν, gx, gr, gν]
  rw [ContinuousLinearMap.comp_apply, ← matVecMul_def, innerSL_apply_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]; ring

end CortexGradientTransport

end Papers.arxiv_2302_04612
