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
public import Papers.arxiv_2302_04612.PhaseFieldEvolutionLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2302_04612.CouplingExpansion

/-!
# Cortex Species Reaction–Diffusion Sharp-Interface Limit

Formalization of Section 4.4 (`Species subsystem`, L8750–9208) of Nöldner–Burger–Garcke
(`arXiv:2302.04612v1`) in $\mathbb{R}^3$ under standard Lean axioms, together with a
non-degenerate curved-sphere witness.

## Main declarations

- **Species subsystem & cortex PDE limit**: `erratum_doubleWell_optimalProfile_ne_deriv_sq`,
  `species_diffusive_flux_inner_isBigO`, `inner_pfTangentProj_vel_gradient_isBigO`,
  `species_convective_div_inner_isBigO`, `species_diffusive_div_negTwo_isBigO`,
  `innerSpecies_one_deriv_eq_zero`, `innerSpecies_one_deriv_eq_zero_of_polyGrowth`,
  `tangentialDiv_tangentialGrad_eq_of_normal_orthog`, `species_diffusive_div_negOne_isBigO`,
  `species_deriv_time_normalRay_isBigO`, `reaction_inner_isBigO`,
  `sharp_species_evolution_limit`.
- **Curved-sphere intended-domain witness**: `expandingSphere_isSharpSpeciesEvolution`.

## Source correspondence

`main_arxive.tex` (`arXiv:2302.04612v1`):
- Section 4.4 (L8750–9208): diffusive flux inner expansion
  (`\label{equ:formal asymptotics:sharp interface limit:species subsystem:expansion of flux}`,
  L8759–8846), tangential convective flux divergence (`\label{equ:formal asymptotics:sharp
  interface limit:species subsystem:expansion of add flux}`, L8847–8925), order-$\varepsilon^{-2}$
  solvability and $\hat u_1' = 0$ (L8926–9066), order-$\varepsilon^{-1}$ diffusive simplification
  (L9067–9136), reaction expansion (L9185–9207), and sharp species evolution PDE (L9138–9184).

## Formalization notes

- **L7835, L8816, L9148–9180**: The Ginzburg–Landau density along the optimal profile $q$ writes
  $\frac{3}{2}(q')^2$, whereas exact equipartition $\frac{1}{2}(q')^2 = W(q)$ yields $(q')^2$
  (the missing factor `3/2` vs `1` cancels across every term of the species limit once exact
  equipartition is used). Witness: `erratum_doubleWell_optimalProfile_ne_deriv_sq`.
-/

public section

open Asymptotics EuclideanGeometry Filter PhaseField Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_2302_04612

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private asymptotic and calculus helpers -/

section PrivateHelpers

private lemma isBigO_pow_one_le {n : ℕ} (hn : 1 ≤ n) :
    (fun ε : ℝ ↦ ε ^ n) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ pow_one _)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 n),
    abs_of_pos (pow_pos hε.1 1)]
  exact pow_le_pow_of_le_one hε.1.le hε.2.le hn

private lemma isBigO_id_one : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  ((continuousAt_id : ContinuousAt (fun ε : ℝ ↦ ε) 0).tendsto.mono_left
    nhdsWithin_le_nhds).isBigO_one ℝ

private lemma isBigO_const_one {α : Type*} [NormedAddCommGroup α] (a : α) :
    (fun _ : ℝ ↦ a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_const_const a one_ne_zero _

private lemma isBigO_one_inv :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε.1)]
  exact (one_le_inv₀ hε.1).mpr hε.2.le

private lemma isBigO_const_mul_inv (c : ℝ) :
    (fun ε : ℝ ↦ ε⁻¹ * c) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
  ((isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _).const_mul_left c).congr'
    (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl

private lemma isBigO_inv_mul {f : ℝ → ℝ} {c : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)) :
    (fun ε : ℝ ↦ ε⁻¹ * c * f ε) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ((isBigO_const_mul_inv c).mul hf).congr' (Eventually.of_forall fun _ ↦ by ring) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact inv_mul_cancel₀ hε.ne'

private lemma tendsto_zero_of_isBigO_rpow {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ p)) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  hf.trans_tendsto <| by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto.mono_left
        nhdsWithin_le_nhds

private lemma isBigO_inner {l : Filter ℝ} {u v : ℝ → E3} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun ε ↦ ⟪u ε, v ε⟫) =O[l] (fun ε ↦ f ε * g ε) := by
  obtain ⟨C, hC⟩ := (hu.norm_left.mul hv.norm_left).bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun ε hε ↦ ?_⟩
  rw [Real.norm_eq_abs] at hε ⊢
  exact (abs_real_inner_le_norm (u ε) (v ε)).trans
    (by simpa [Real.norm_eq_abs, abs_mul] using hε)

private lemma isBigO_pole_one_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - ε⁻¹ * a) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hg : (fun ε ↦ g ε - b) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε)) :
    (fun ε ↦ f ε * g ε - ε⁻¹ * (a * b)) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hf_pole : f =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
    ((hf.trans isBigO_one_inv).add (isBigO_const_mul_inv a)).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  refine (((hf_pole.mul hg).congr' EventuallyEq.rfl ?_).add (hf.const_mul_left b)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact inv_mul_cancel₀ hε.ne'

private lemma eventually_small_mul_lt {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
    (gt_mem_nhds (by simpa using hδ)))

private lemma normalRay_tube_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) {r : ℝ} (hr : |r| < δ) :
    normalRay d y r ∈ openTube d δ ∧ gradient d (normalRay d y r) = gradient d y ∧
      d (normalRay d y r) = r ∧ closestPointMap d (normalRay d y r) = y := by
  have hy0 : d y = 0 := mem_levelSet_iff.mp hy
  have hseg := normalRay_mem_openTube hcont hC2 heik
    (show y ∈ openTube d δ by simpa [mem_openTube_iff, hy0] using hδ)
    (by rw [hy0, zero_add]; exact hr)
  have hd := signedDist_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  have hg := gradient_normalRay_eq (isOpen_openTube hcont δ) hC2 heik hseg
  rw [hy0, zero_add] at hd
  exact ⟨hseg r right_mem_uIcc, hg, hd, by
    rw [closestPointMap_def, hd, hg, normalRay_def, add_sub_cancel_right]⟩

private lemma normalRay_coord_props {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (openTube d δ)) (heik : IsEikonalOn d (openTube d δ))
    {y : E3} (hy : y ∈ levelSet d 0) (z : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε ∧ normalRay d y (ε * z) ∈ openTube d δ ∧
        gradient d (normalRay d y (ε * z)) = gradient d y ∧
        d (normalRay d y (ε * z)) / ε = z ∧
        closestPointMap d (normalRay d y (ε * z)) = y ∧
        interfacialCoord d ε (normalRay d y (ε * z)) = (y, z) := by
  filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z] with ε (hε : 0 < ε) hlt
  obtain ⟨hmem, hgr, hd, hP⟩ := normalRay_tube_props hδ hcont hC2 heik hy hlt
  have hdz : d (normalRay d y (ε * z)) / ε = z := by rw [hd, mul_div_cancel_left₀ z hε.ne']
  exact ⟨hε, hmem, hgr, hdz, hP, by rw [interfacialCoord_def, hP, hdz]⟩

private lemma differentiableAt_interfacialCoord_of_tube {d : E3 → ℝ} {δ ε : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (openTube d δ))
    {x : E3} (hx : x ∈ openTube d δ) : DifferentiableAt ℝ (interfacialCoord d ε) x := by
  have hd2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt ((isOpen_openTube hcont δ).mem_nhds hx)
  rw [show interfacialCoord d ε = fun w ↦ (closestPointMap d w, d w * ε⁻¹) from
    funext fun w ↦ by rw [interfacialCoord_def, div_eq_mul_inv]]
  exact (differentiableAt_closestPointMap hd2).prodMk
    ((hd2.differentiableAt (by norm_num)).mul_const _)

private lemma contDiffAt_gradient_of_succ {n : ℕ} {f : E3 → ℝ} {x : E3}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ (n : ℕ) (gradient f) x :=
  ((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hf.fderiv_right (m := n) le_rfl)

private lemma differentiableAt_normalRay_sub_isBigO {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (d : E3 → ℝ) {y : E3} (z : ℝ) {f : E3 → α} (hf : DifferentiableAt ℝ f y) :
    (fun ε : ℝ ↦ f (normalRay d y (ε * z)) - f y) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hray : HasDerivAt (fun ε : ℝ ↦ normalRay d y (ε * z)) (z • gradient d y) 0 := by
    rw [show (fun ε : ℝ ↦ normalRay d y (ε * z)) = fun ε ↦ y + (ε * z) • gradient d y from
      funext fun ε ↦ normalRay_def d y (ε * z)]
    simpa [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const z).smul_const (gradient d y)).const_add y
  have hf0 : HasFDerivAt f (fderiv ℝ f y) (normalRay d y (0 * z)) := by
    simpa [normalRay_zero] using hf.hasFDerivAt
  exact ((hf0.comp_hasDerivAt 0 hray).isBigO_sub.mono nhdsWithin_le_nhds).congr'
    (Eventually.of_forall fun _ ↦ by simp [normalRay_zero])
    (Eventually.of_forall fun _ ↦ sub_zero _)

private lemma euclideanDiv_congr_eventuallyEq {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := by
    filter_upwards [h] with y hy; exact congrArg (fun v : E3 ↦ v i) hy
  rw [hi.fderiv_eq]

private lemma euclideanDiv_add_at {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y + G y) x = euclideanDiv F x + euclideanDiv G x := by
  rw [euclideanDiv_eq_sum_inner (hF.fun_add hG), euclideanDiv_eq_sum_inner hF,
    euclideanDiv_eq_sum_inner hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_fun_add hF hG, add_apply, inner_add_right]

private lemma eq_zero_of_inv_mul_isBigO_rpow_add_one {c : ℝ} {p : ℝ} (hp : 0 < p)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-1 + p)))
    (hg₂ : g₂ =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ * c = g₁ ε + g₂ ε) : c = 0 := by
  have h₁ : (fun ε : ℝ ↦ ε * g₁ ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ p) := by
    refine ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hg₁).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    calc ε * ε ^ (-1 + p) = ε ^ (1 : ℝ) * ε ^ (-1 + p) := by rw [Real.rpow_one]
      _ = ε ^ (1 + (-1 + p)) := (Real.rpow_add hε _ _).symm
      _ = ε ^ p := by ring_nf
  have h₂ : (fun ε : ℝ ↦ ε * g₂ ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (1 : ℝ)) :=
    ((isBigO_refl (fun ε : ℝ ↦ ε) _).mul hg₂).congr' EventuallyEq.rfl
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [mul_one, Real.rpow_one])
  have hlim := (tendsto_zero_of_isBigO_rpow hp h₁).add (tendsto_zero_of_isBigO_rpow zero_lt_one h₂)
  rw [add_zero] at hlim
  have hc_ev : (fun ε : ℝ ↦ ε * g₁ ε + ε * g₂ ε) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ c := by
    filter_upwards [self_mem_nhdsWithin, heq] with ε (hε : 0 < ε) h
    rw [← mul_add, ← h, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hc_ev)

end PrivateHelpers

/-! ### 1. Species subsystem sharp-interface reaction–diffusion limit -/

section SpeciesEvolutionLimit

/-- Concrete witness refuting the spurious $3/2$ prefactor in the Ginzburg–Landau equipartition:
$W(q(0)) = 1/4 \ne 1/2 = (q'(0))^2$, and for every $z \in \mathbb{R}$,
$\frac{1}{2}(q'(z))^2 + W(q(z)) = (q'(z))^2 \ne \frac{3}{2}(q'(z))^2$. -/
theorem erratum_doubleWell_optimalProfile_ne_deriv_sq :
    doubleWell (optimalProfile 0) ≠ optimalProfileDeriv 0 ^ 2 ∧
      ∀ z : ℝ, (1 / 2 : ℝ) * optimalProfileDeriv z ^ 2 + doubleWell (optimalProfile z) =
          optimalProfileDeriv z ^ 2 ∧
        (1 / 2 : ℝ) * optimalProfileDeriv z ^ 2 + doubleWell (optimalProfile z) ≠
          (3 / 2 : ℝ) * optimalProfileDeriv z ^ 2 := by
  refine ⟨doubleWell_optimalProfile_zero_ne_deriv_sq, fun z ↦ ?_⟩
  have heq : (1 / 2 : ℝ) * optimalProfileDeriv z ^ 2 + doubleWell (optimalProfile z) =
      optimalProfileDeriv z ^ 2 := by
    simpa [div_eq_mul_inv, mul_comm] using ginzburgLandauProfile_eq_deriv_sq z
  refine ⟨heq, fun hne ↦ ?_⟩
  have hpos := pow_pos (optimalProfileDeriv_pos z) 2; linarith

/-- Inner expansion of the Ginzburg–Landau weighted diffusive flux
$g_\varepsilon(\psi_\varepsilon)(x_\varepsilon)\,D\,\nabla u_\varepsilon(x_\varepsilon)$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$ to $O(\varepsilon)$ and $O(1)$ remainders. -/
theorem species_diffusive_flux_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z D : ℝ)
    {ψ u : ℝ → E3 → ℝ} {u₀ u₁ : E3 → ℝ} {ρ₁' : E3 × ℝ → ℝ}
    (hψ_val : (fun ε : ℝ ↦ ψ ε (normalRay dC x (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hψ_grad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hu_grad : (fun ε : ℝ ↦ gradient (u ε) (normalRay dC x (ε * z)) -
        (tangentialGrad dC u₀ (normalRay dC x (ε * z)) +
          ρ₁' (x, z) • gradient dC (normalRay dC x (ε * z)) +
          ε • tangentialGrad dC u₁ (normalRay dC x (ε * z))))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hu₀_diff : DifferentiableAt ℝ (tangentialGrad dC u₀) x)
    (hu₁_cont : ContinuousOn (tangentialGrad dC u₁) (openTube dC δ)) :
    (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (normalRay dC x (ε * z)) •
          (D • gradient (u ε) (normalRay dC x (ε * z))) -
        (ε⁻¹ * optimalProfileDeriv z ^ 2 * D) •
          (tangentialGrad dC u₀ (normalRay dC x (ε * z)) +
            ρ₁' (x, z) • gradient dC (normalRay dC x (ε * z)) +
            ε • tangentialGrad dC u₁ (normalRay dC x (ε * z))))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) ∧
    (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (normalRay dC x (ε * z)) •
          (D • gradient (u ε) (normalRay dC x (ε * z))) -
        (ε⁻¹ * optimalProfileDeriv z ^ 2 * D) •
          (tangentialGrad dC u₀ x + ρ₁' (x, z) • gradient dC x))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  set G : ℝ → E3 := fun ε ↦
    tangentialGrad dC u₀ (xε ε) + ρ₁' (x, z) • gradient dC (xε ε) +
      ε • tangentialGrad dC u₁ (xε ε)
  have hU := isOpen_openTube hcont δ
  have hx_tube : x ∈ openTube dC δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have hgl := glEnergyDensity_optimalProfile_isBigO hδ hcont heik hx z hψ_val hψ_grad
  have hgl_pole :
      (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (xε ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
    (((hgl.trans isBigO_id_one).trans isBigO_one_inv).add
      (isBigO_const_mul_inv (optimalProfileDeriv z ^ 2))).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hG_diff : (fun ε : ℝ ↦ G ε - (tangentialGrad dC u₀ x + ρ₁' (x, z) • gradient dC x))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hray : Continuous xε := by
      rw [show xε = fun ε ↦ x + (ε * z) • gradient dC x from
        funext fun ε ↦ normalRay_def dC x (ε * z)]
      fun_prop
    have htu1 : (fun ε : ℝ ↦ tangentialGrad dC u₁ (xε ε)) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      ((((hu₁_cont x hx_tube).continuousAt (hU.mem_nhds hx_tube)).comp_of_eq
        hray.continuousAt (by simp [xε, normalRay_zero])).tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ
    refine ((differentiableAt_normalRay_sub_isBigO dC z hu₀_diff).add
      (((isBigO_refl (fun ε : ℝ ↦ ε) _).smul htu1).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
    dsimp only [G]; rw [(normalRay_tube_props hδ hcont hC2 heik hx hε_lt).2.1]; abel
  have hG_O1 : G =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((hG_diff.trans isBigO_id_one).add
      (isBigO_const_one (tangentialGrad dC u₀ x + ρ₁' (x, z) • gradient dC x))).congr'
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl
  have hmain : (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε) (xε ε) • (D • gradient (u ε) (xε ε)) -
        (ε⁻¹ * optimalProfileDeriv z ^ 2 * D) • G ε) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hA : (fun ε : ℝ ↦ (D * glEnergyDensity ε (ψ ε) (xε ε)) • (gradient (u ε) (xε ε) - G ε))
        =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
      refine ((hgl_pole.const_mul_left D).smul hu_grad).congr' EventuallyEq.rfl ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [smul_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    have hB := ((hgl.const_mul_left D).smul hG_O1).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _)
    refine (hA.add hB).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp only [xε]
    rw [smul_sub, mul_sub, sub_smul, sub_add_sub_cancel, smul_smul, mul_comm D]
    congr 1; congr 1; ring
  have hC : (fun ε : ℝ ↦ (ε⁻¹ * optimalProfileDeriv z ^ 2 * D) •
        (G ε - (tangentialGrad dC u₀ x + ρ₁' (x, z) • gradient dC x)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (((isBigO_const_mul_inv (optimalProfileDeriv z ^ 2 * D)).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl).smul hG_diff).congr'
      EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact inv_mul_cancel₀ hε.ne'
  refine ⟨hmain, ((hmain.trans isBigO_id_one).add hC).congr' (Eventually.of_forall fun ε ↦ ?_)
    EventuallyEq.rfl⟩
  dsimp only [xε]; rw [smul_sub]; abel

/-- Orthogonality of $(v_\varepsilon)_\tau = \mathbb{P}_{\nu_{\psi_\varepsilon}} v_\varepsilon$
against $\nabla d_C$ along normal rays to order $O(\varepsilon^2)$. -/
theorem inner_pfTangentProj_vel_gradient_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (heik : IsEikonalOn dC (openTube dC δ))
    {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ) {ψ : ℝ → E3 → ℝ}
    (hψ_grad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    {v : ℝ → E3 → E3}
    (hv_bdd : (fun ε : ℝ ↦ v ε (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ ⟪matVecMul (pfTangentProj (ψ ε) (normalRay dC x (ε * z)))
          (v ε (normalRay dC x (ε * z))),
        gradient dC (normalRay dC x (ε * z))⟫)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) :=
  (isBigO_inner hv_bdd (matVecMul_pfTangentProj_normalRay_isBigO hδ hcont heik hx z hψ_grad)).congr'
    (Eventually.of_forall fun ε ↦
      (inner_matVecMul_of_isSymm (pfTangentProj_isSymm (ψ ε) (normalRay dC x (ε * z))) _ _).symm)
    (Eventually.of_forall fun _ ↦ one_mul _)

private lemma div_profileSq_cp_add_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {F_eps : ℝ → E3 → E3} {W₀ : E3 → E3} {F₁ : E3 × ℝ → E3} {remF : ℝ → E3 → E3}
    (hW₀_cd2 : ContDiffAt ℝ 2 W₀ x)
    (hW₀_orth : ∀ w ∈ openTube dC δ, ⟪W₀ (closestPointMap dC w), gradient dC w⟫ = 0)
    (hdec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube dC δ,
      F_eps ε w =
        (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) • W₀ (closestPointMap dC w) +
          F₁ (interfacialCoord dC ε w) + remF ε w)
    (hF₁ : DifferentiableAt ℝ F₁ (x, z))
    (hF₁_orth : ⟪deriv (fun s ↦ F₁ (x, s)) z, gradient dC x⟫ = 0)
    (hF₁_tan : (fun ε : ℝ ↦ tangentialDiv dC (fun w ↦ F₁ (closestPointMap dC w, z))
        (normalRay dC x (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hrem_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (remF ε) (normalRay dC x (ε * z)))
    (hrem_div : (fun ε : ℝ ↦ euclideanDiv (remF ε) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ euclideanDiv (F_eps ε) (normalRay dC x (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 * tangentialDiv dC W₀ x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hx_tube : x ∈ openTube dC δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have hdx3 : ContDiffAt ℝ 3 dC x := (hC3 x hx_tube).contDiffAt (hU.mem_nhds hx_tube)
  have hdx2 : ContDiffAt ℝ 2 dC x := hdx3.of_le (by norm_num)
  have hW₀_diff : DifferentiableAt ℝ W₀ x := hW₀_cd2.differentiableAt (by norm_num)
  have hW₀_x : ⟪W₀ x, gradient dC x⟫ = 0 := by
    simpa [closestPointMap_of_mem_levelSet_zero hx] using hW₀_orth x hx_tube
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  let G₀ : E3 × ℝ → E3 := fun p ↦ optimalProfileDeriv p.2 ^ 2 • W₀ p.1
  let T₀ : E3 → ℝ := fun w ↦ tangentialDiv dC (fun y ↦ W₀ (closestPointMap dC y)) w
  have hG₀_eq : ∀ ε : ℝ,
      (fun w ↦ (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) • W₀ (closestPointMap dC w)) =
        fun w ↦ ε⁻¹ • (G₀ ∘ interfacialCoord dC ε) w := fun _ ↦
    funext fun _ ↦ by simp only [Function.comp_def, G₀, interfacialCoord_def, smul_smul]
  have hG₀_diff : DifferentiableAt ℝ G₀ (x, z) :=
    (((((contDiff_optimalProfileDeriv (n := 1)).comp contDiff_snd).pow 2).differentiable
      one_ne_zero (x, z)).smul (hW₀_diff.comp (x, z) differentiableAt_fst)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdiv_W₀_eq : T₀ x = tangentialDiv dC W₀ x := by
    have hcomp_diff : DifferentiableAt ℝ (W₀ ∘ closestPointMap dC) x :=
      DifferentiableAt.comp x (by rwa [closestPointMap_of_mem_levelSet_zero hx])
        (differentiableAt_closestPointMap hdx2)
    change tangentialDiv dC (W₀ ∘ closestPointMap dC) x = _
    rw [tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero hU hC2 heik hx_tube hcomp_diff
      (Filter.eventually_of_mem (hU.mem_nhds hx_tube) hW₀_orth),
      euclideanDiv_comp_closestPointMap_eq_tangentialDiv hdx2 hx hW₀_diff]
  have hT₀_diff : DifferentiableAt ℝ T₀ x := by
    have hgd2 := contDiffAt_gradient_of_succ (n := 2) hdx3
    have hWcp : ContDiffAt ℝ 2 (fun y ↦ W₀ (closestPointMap dC y)) x :=
      (by rwa [closestPointMap_of_mem_levelSet_zero hx] :
        ContDiffAt ℝ 2 W₀ (closestPointMap dC x)).comp x
        ((contDiffOn_closestPointMap hU hC3 x hx_tube).contDiffAt (hU.mem_nhds hx_tube))
    have hdiv_d : DifferentiableAt ℝ
        (fun w ↦ euclideanDiv (fun y ↦ W₀ (closestPointMap dC y)) w) x := by
      change DifferentiableAt ℝ
        (fun w ↦ ∑ i : Fin 3, fderiv ℝ (fun y ↦ W₀ (closestPointMap dC y) i) w
          (EuclideanSpace.single i 1)) x
      refine DifferentiableAt.fun_sum fun i _ ↦ ?_
      have hgi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp x hWcp
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt
        |>.comp x (hgi.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    exact hdiv_d.fun_sub ((((hWcp.fderiv_right (m := 1) (by norm_num)).clm_apply
      (hgd2.of_le one_le_two)).differentiableAt one_ne_zero).inner ℝ
      (hgd2.differentiableAt (by norm_num)))
  have hlead : (fun ε : ℝ ↦ ε⁻¹ * optimalProfileDeriv z ^ 2 * T₀ (xε ε) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 * tangentialDiv dC W₀ x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [← hdiv_W₀_eq]
    exact (isBigO_inv_mul (differentiableAt_normalRay_sub_isBigO dC z hT₀_diff)
      (c := optimalProfileDeriv z ^ 2)).congr' (Eventually.of_forall fun _ ↦ by ring)
      EventuallyEq.rfl
  have hF₁_div : (fun ε : ℝ ↦ euclideanDiv (fun w ↦ F₁ (interfacialCoord dC ε w)) (xε ε))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine hF₁_tan.congr' ?_ EventuallyEq.rfl
    filter_upwards [normalRay_coord_props hδ hcont hC2 heik hx z] with ε
      ⟨_, hx_mem, hg_eq, hdz, hP_x, hcoord⟩
    rw [show (fun w ↦ F₁ (interfacialCoord dC ε w)) = F₁ ∘ interfacialCoord dC ε from rfl,
      euclideanDiv_comp_interfacialCoord hcont hC2 heik hx_mem (by rwa [hcoord]), hP_x, hg_eq,
      hdz, hF₁_orth, mul_zero, zero_add]
  refine ((hlead.add hF₁_div).add hrem_div).congr' ?_ EventuallyEq.rfl
  filter_upwards [normalRay_coord_props hδ hcont hC2 heik hx z, hdec, hrem_diff] with
    ε ⟨_, hx_mem, hg_eq, hdz, hP_x, hcoord⟩ hdec_ε hremd
  have hΦ_diff := differentiableAt_interfacialCoord_of_tube (ε := ε) hcont hC2 hx_mem
  have hG₀_x : DifferentiableAt ℝ G₀ (interfacialCoord dC ε (xε ε)) := by rwa [hcoord]
  have hF₁_at : DifferentiableAt ℝ F₁ (interfacialCoord dC ε (xε ε)) := by rwa [hcoord]
  have hG₀_diff' : DifferentiableAt ℝ
      (fun w ↦ (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) • W₀ (closestPointMap dC w))
      (xε ε) := by
    rw [hG₀_eq ε]; exact (hG₀_x.comp (xε ε) hΦ_diff).const_smul ε⁻¹
  have hdiv_G₀ : euclideanDiv (fun w ↦ (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) •
        W₀ (closestPointMap dC w)) (xε ε) = ε⁻¹ * optimalProfileDeriv z ^ 2 * T₀ (xε ε) := by
    have hcurve_G : HasDerivAt (fun s : ℝ ↦ optimalProfileDeriv s ^ 2 • W₀ x)
        (deriv (fun s ↦ optimalProfileDeriv s ^ 2) z • W₀ x) z :=
      ((contDiff_optimalProfileDeriv (n := 1)).pow 2).differentiable one_ne_zero z
        |>.hasDerivAt.smul_const (W₀ x)
    have hG_orth : ⟪deriv (fun s ↦ G₀ (x, s)) z, gradient dC (xε ε)⟫ = 0 := by
      change ⟪deriv (fun s ↦ optimalProfileDeriv s ^ 2 • W₀ x) z, gradient dC (xε ε)⟫ = 0
      rw [hcurve_G.deriv, real_inner_smul_left, hg_eq, hW₀_x, mul_zero]
    rw [hG₀_eq ε, euclideanDiv_smul (g := fun _ ↦ ε⁻¹) (differentiableAt_const _)
        (hG₀_x.comp _ hΦ_diff), show gradient (fun _ : E3 ↦ ε⁻¹) (xε ε) = 0 by simp [gradient],
      inner_zero_left, zero_add, euclideanDiv_comp_interfacialCoord hcont hC2 heik hx_mem hG₀_x,
      hP_x, hdz, hG_orth, mul_zero, zero_add]
    have hWcp_diff : DifferentiableAt ℝ (fun y ↦ W₀ (closestPointMap dC y)) (xε ε) :=
      DifferentiableAt.comp (xε ε) (by rwa [hP_x])
        (differentiableAt_closestPointMap ((hC2 (xε ε) hx_mem).contDiffAt (hU.mem_nhds hx_mem)))
    change ε⁻¹ * tangentialDiv dC (fun y ↦ optimalProfileDeriv z ^ 2 •
        W₀ (closestPointMap dC y)) (xε ε) = _
    rw [tangentialDiv_const_smul (optimalProfileDeriv z ^ 2) hWcp_diff]; ring
  have hev : F_eps ε =ᶠ[𝓝 (xε ε)]
      fun w ↦ ((ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) • W₀ (closestPointMap dC w) +
        F₁ (interfacialCoord dC ε w)) + remF ε w :=
    Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun w hw ↦ hdec_ε w hw
  have hF₁_comp : DifferentiableAt ℝ (fun w ↦ F₁ (interfacialCoord dC ε w)) (xε ε) :=
    hF₁_at.comp (xε ε) hΦ_diff
  have hsum_diff : DifferentiableAt ℝ (fun w ↦
      (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) • W₀ (closestPointMap dC w) +
        F₁ (interfacialCoord dC ε w)) (xε ε) := hG₀_diff'.fun_add hF₁_comp
  rw [euclideanDiv_congr_eventuallyEq hev, euclideanDiv_add_at hsum_diff hremd,
    euclideanDiv_add_at hG₀_diff' hF₁_comp, hdiv_G₀]
  dsimp only [xε]; ring

/-- Order-$\varepsilon^{-1}$ inner expansion of the tangential convective divergence
$\mathrm{div}(g_\varepsilon(\psi_\varepsilon)\,u_\varepsilon\,(v_\varepsilon)_\tau)$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$:
$\varepsilon^{-1}(q'(z))^2\,\mathrm{div}_\Sigma(u_0\,(v_0)_\tau)(x) + O(1)$. -/
theorem species_convective_div_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ψ u : ℝ → E3 → ℝ} {v : ℝ → E3 → E3} {u₀ : E3 → ℝ} {v₀ : E3 → E3}
    {F₁ : E3 × ℝ → E3} {remF : ℝ → E3 → E3}
    (hremF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ openTube dC δ,
      (glEnergyDensity ε (ψ ε) w * u ε w) • matVecMul (pfTangentProj (ψ ε) w) (v ε w) =
        (ε⁻¹ * optimalProfileDeriv (dC w / ε) ^ 2) •
          (u₀ (closestPointMap dC w) •
            matVecMul (tangentProjMatrix dC (closestPointMap dC w))
              (v₀ (closestPointMap dC w))) +
          F₁ (interfacialCoord dC ε w) + remF ε w)
    (hF₁ : DifferentiableAt ℝ F₁ (x, z))
    (hF₁_orth : ⟪deriv (fun s ↦ F₁ (x, s)) z, gradient dC x⟫ = 0)
    (hF₁_tan : (fun ε : ℝ ↦ tangentialDiv dC (fun w ↦ F₁ (closestPointMap dC w, z))
        (normalRay dC x (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hrem_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (remF ε) (normalRay dC x (ε * z)))
    (hrem_div : (fun ε : ℝ ↦ euclideanDiv (remF ε) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hu₀ : ContDiffAt ℝ 2 u₀ x) (hv₀ : ContDiffAt ℝ 2 v₀ x) :
    (fun ε : ℝ ↦ euclideanDiv
          (fun w ↦ (glEnergyDensity ε (ψ ε) w * u ε w) •
            matVecMul (pfTangentProj (ψ ε) w) (v ε w))
          (normalRay dC x (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 *
          tangentialDiv dC (fun y ↦ u₀ y • matVecMul (tangentProjMatrix dC y) (v₀ y)) x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hx_tube : x ∈ openTube dC δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have hgd2 := contDiffAt_gradient_of_succ (n := 2)
    ((hC3 x hx_tube).contDiffAt (hU.mem_nhds hx_tube))
  let V₀ : E3 → E3 := fun y ↦ u₀ y • matVecMul (tangentProjMatrix dC y) (v₀ y)
  have hV₀_cd2 : ContDiffAt ℝ 2 V₀ x := by
    have hcoord : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ gradient dC y k) x := fun k ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp x hgd2
    have hP_cd2 : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ tangentProjMatrix dC y i j) x :=
      fun i j ↦ by
        rw [show (fun y ↦ tangentProjMatrix dC y i j) =
            fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - gradient dC y i * gradient dC y j from
          funext fun y ↦ by rw [tangentProjMatrix_def, Matrix.sub_apply, outerProd_apply]]
        exact contDiffAt_const.sub ((hcoord i).mul (hcoord j))
    refine hu₀.smul (contDiffAt_euclidean.mpr fun i ↦ ?_)
    rw [show (fun y ↦ matVecMul (tangentProjMatrix dC y) (v₀ y) i) =
        fun y ↦ ∑ j : Fin 3, tangentProjMatrix dC y i j * v₀ y j from
      funext fun y ↦ matVecMul_apply _ _ i]
    exact ContDiffAt.sum fun j _ ↦
      (hP_cd2 i j).mul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.contDiffAt.comp x hv₀)
  have hV₀_orth : ∀ w ∈ openTube dC δ,
      ⟪V₀ (closestPointMap dC w), gradient dC w⟫ = 0 := fun w hw ↦ by
    have hc := closestPointMap_mem_levelSet_zero hcont hC2 heik hw
    have hnw := heik.2 _ (show closestPointMap dC w ∈ openTube dC δ by
      simpa [mem_openTube_iff, mem_levelSet_iff.mp hc] using hδ)
    change ⟪u₀ (closestPointMap dC w) • matVecMul (tangentProjMatrix dC (closestPointMap dC w))
        (v₀ (closestPointMap dC w)), gradient dC w⟫ = 0
    rw [real_inner_smul_left, ← gradient_closestPointMap_eq hcont hC2 heik hw,
      inner_matVecMul_tangentProjMatrix_gradient_eq_zero hnw, mul_zero]
  exact div_profileSq_cp_add_isBigO hδ hcont hC3 heik hx z hV₀_cd2 hV₀_orth hremF hF₁
    hF₁_orth hF₁_tan hrem_diff hrem_div

/-- Order-$\varepsilon^{-2}$ inner expansion of
$\mathrm{div}(g_\varepsilon(\psi_\varepsilon)\,D\,\nabla u_\varepsilon)$ along
$x_\varepsilon = x + \varepsilon z \nabla d_C(x)$: equals
$\varepsilon^{-2}\,D\,\partial_z((q'(z))^2\,w(z)) + O(\varepsilon^{-1})$. -/
theorem species_diffusive_div_negTwo_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC2 : ContDiffOn ℝ 2 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z D : ℝ)
    {ψ u : ℝ → E3 → ℝ} {u₀ : E3 → ℝ} {w : ℝ → ℝ} {remF : ℝ → E3 → E3}
    (hw : DifferentiableAt ℝ w z)
    (hflux : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ openTube dC δ,
      glEnergyDensity ε (ψ ε) p • (D • gradient (u ε) p) =
        (ε⁻¹ * D) • (optimalProfileDeriv (dC p / ε) ^ 2 •
          (tangentialGrad dC u₀ (closestPointMap dC p) +
            w (dC p / ε) • gradient dC p)) + remF ε p)
    (hrem_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (remF ε) (normalRay dC x (ε * z)))
    (hrem_div : (fun ε : ℝ ↦ euclideanDiv (remF ε) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹))
    (hu₀ : ContDiffAt ℝ 2 u₀ x)
    (htan_bdd : (fun ε : ℝ ↦ tangentialDiv dC (fun y ↦ optimalProfileDeriv z ^ 2 •
        (tangentialGrad dC u₀ (closestPointMap dC y) +
          w z • gradient dC (closestPointMap dC y))) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ε : ℝ ↦ euclideanDiv
          (fun p ↦ glEnergyDensity ε (ψ ε) p • (D • gradient (u ε) p))
          (normalRay dC x (ε * z)) -
        (ε⁻¹) ^ 2 * D * deriv (fun s ↦ optimalProfileDeriv s ^ 2 * w s) z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
  have hU := isOpen_openTube hcont δ
  have hx_tube : x ∈ openTube dC δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have hgd_cd := contDiffAt_gradient_of_succ (n := 1)
    ((hC2 x hx_tube).contDiffAt (hU.mem_nhds hx_tube))
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  let Φ : E3 × ℝ → E3 := fun p ↦
    optimalProfileDeriv p.2 ^ 2 • (tangentialGrad dC u₀ p.1 + w p.2 • gradient dC p.1)
  have htu₀_diff : DifferentiableAt ℝ (tangentialGrad dC u₀) x := by
    have hgrad_u₀ := contDiffAt_gradient_of_succ (n := 1) hu₀
    rw [show tangentialGrad dC u₀ = fun y ↦
        gradient u₀ y - ⟪gradient dC y, gradient u₀ y⟫ • gradient dC y from
      funext fun y ↦ tangentialGrad_eq_sub dC u₀ y]
    exact (hgrad_u₀.sub ((hgd_cd.inner ℝ hgrad_u₀).smul hgd_cd)).differentiableAt one_ne_zero
  have hq2_diff : DifferentiableAt ℝ (fun s ↦ optimalProfileDeriv s ^ 2) z :=
    ((contDiff_optimalProfileDeriv (n := 1)).pow 2).differentiable one_ne_zero z
  have hΦ_diff : DifferentiableAt ℝ Φ (x, z) := by
    have hq_p : DifferentiableAt ℝ ((fun s ↦ optimalProfileDeriv s ^ 2) ∘ Prod.snd) (x, z) :=
      hq2_diff.comp (x, z) differentiableAt_snd
    have hu_p : DifferentiableAt ℝ (tangentialGrad dC u₀ ∘ Prod.fst) (x, z) :=
      htu₀_diff.comp (x, z) differentiableAt_fst
    have hw_p : DifferentiableAt ℝ (w ∘ Prod.snd) (x, z) :=
      hw.comp (x, z) differentiableAt_snd
    have hg_p : DifferentiableAt ℝ (gradient dC ∘ Prod.fst) (x, z) :=
      (hgd_cd.differentiableAt one_ne_zero).comp (x, z) differentiableAt_fst
    exact (hq_p.smul (hu_p.add (hw_p.smul hg_p))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have htan_O1 : (fun ε : ℝ ↦ (ε⁻¹ * D) *
        tangentialDiv dC (fun y ↦ Φ (closestPointMap dC y, z)) (xε ε))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) :=
    ((isBigO_const_mul_inv D).mul htan_bdd).congr' EventuallyEq.rfl
      (Eventually.of_forall fun _ ↦ mul_one _)
  refine (htan_O1.add hrem_div).congr' ?_ EventuallyEq.rfl
  filter_upwards [normalRay_coord_props hδ hcont hC2 heik hx z, hflux, hrem_diff] with
    ε ⟨_, hx_mem, hg_eq, hdz, hP_x, hcoord⟩ hfl hremd
  have hev_Φ : (fun p ↦ (ε⁻¹ * D) • (Φ ∘ interfacialCoord dC ε) p) =ᶠ[𝓝 (xε ε)]
      fun p ↦ (ε⁻¹ * D) • (optimalProfileDeriv (dC p / ε) ^ 2 •
        (tangentialGrad dC u₀ (closestPointMap dC p) + w (dC p / ε) • gradient dC p)) :=
    Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun p hp ↦ by
      simp only [Function.comp_def, Φ, interfacialCoord_def,
        gradient_closestPointMap_eq hcont hC2 heik hp]
  have hΦ_at : DifferentiableAt ℝ Φ (interfacialCoord dC ε (xε ε)) := by rwa [hcoord]
  have hmain_diff : DifferentiableAt ℝ (fun p ↦ (ε⁻¹ * D) • (optimalProfileDeriv (dC p / ε) ^ 2 •
        (tangentialGrad dC u₀ (closestPointMap dC p) + w (dC p / ε) • gradient dC p))) (xε ε) :=
    ((hΦ_at.comp (xε ε) (differentiableAt_interfacialCoord_of_tube (ε := ε) hcont hC2 hx_mem)
      ).const_smul (ε⁻¹ * D)).congr_of_eventuallyEq hev_Φ.symm
  have hdz' : ⟪deriv (fun s ↦ Φ (x, s)) z, gradient dC (xε ε)⟫ =
      deriv (fun s ↦ optimalProfileDeriv s ^ 2 * w s) z := by
    have hcurve : HasDerivAt (fun s ↦ Φ (x, s))
        (deriv (fun s ↦ optimalProfileDeriv s ^ 2) z • tangentialGrad dC u₀ x +
          deriv (fun s ↦ optimalProfileDeriv s ^ 2 * w s) z • gradient dC x) z :=
      ((hq2_diff.hasDerivAt.smul_const (tangentialGrad dC u₀ x)).add
        ((hq2_diff.mul hw).hasDerivAt.smul_const (gradient dC x))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only [Φ, Pi.add_apply, Pi.mul_apply]; rw [smul_add, smul_smul])
    rw [hcurve.deriv, hg_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_tangentialGrad_gradient_eq_zero (heik.2 x hx_tube), mul_zero, zero_add,
      real_inner_self_eq_norm_sq, heik.2 x hx_tube, one_pow, mul_one]
  have hev : (fun p ↦ glEnergyDensity ε (ψ ε) p • (D • gradient (u ε) p)) =ᶠ[𝓝 (xε ε)]
      fun p ↦ (ε⁻¹ * D) • (optimalProfileDeriv (dC p / ε) ^ 2 •
          (tangentialGrad dC u₀ (closestPointMap dC p) + w (dC p / ε) • gradient dC p)) +
        remF ε p := Filter.eventually_of_mem (hU.mem_nhds hx_mem) fun p hp ↦ hfl p hp
  rw [euclideanDiv_congr_eventuallyEq hev, euclideanDiv_add_at hmain_diff hremd,
    euclideanDiv_congr_eventuallyEq hev_Φ.symm,
    euclideanDiv_smul (g := fun _ ↦ ε⁻¹ * D) (differentiableAt_const _)
      (hΦ_at.comp _ (differentiableAt_interfacialCoord_of_tube (ε := ε) hcont hC2 hx_mem)),
    show gradient (fun _ : E3 ↦ ε⁻¹ * D) (xε ε) = 0 by simp [gradient], inner_zero_left, zero_add,
    euclideanDiv_comp_interfacialCoord hcont hC2 heik hx_mem hΦ_at, hP_x, hdz, hdz']
  dsimp only [xε]; ring

/-- Order-$\varepsilon^{-2}$ inner solvability for the first-order species correction: if
$\partial_z((q'(z))^2\,w(z)) = 0$ everywhere and $(q'(z))^2\,w(z) \to 0$ as
$z \to +\infty$, then $w(z) = 0$ for all $z \in \mathbb{R}$. -/
theorem innerSpecies_one_deriv_eq_zero {w : ℝ → ℝ}
    (hw : Differentiable ℝ w)
    (hode : ∀ z : ℝ, deriv (fun s ↦ optimalProfileDeriv s ^ 2 * w s) z = 0)
    (htop : Tendsto (fun z : ℝ ↦ optimalProfileDeriv z ^ 2 * w z) atTop (𝓝 0)) (z : ℝ) :
    w z = 0 := by
  have hdiff : Differentiable ℝ (fun s ↦ optimalProfileDeriv s ^ 2 * w s) :=
    ((contDiff_optimalProfileDeriv (n := 1)).pow 2 |>.differentiable one_ne_zero).mul hw
  have hprod0 : optimalProfileDeriv z ^ 2 * w z = 0 := tendsto_nhds_unique tendsto_const_nhds
    (htop.congr fun s ↦ is_const_of_deriv_eq_zero hdiff hode s z)
  exact (mul_eq_zero.mp hprod0).resolve_left (pow_pos (optimalProfileDeriv_pos z) 2).ne'

/-- Polynomial matching corollary: if $D \ne 0$, $\partial_z(D (q'(z))^2 w(z)) = 0$, and $w$
grows at most polynomially as $z \to +\infty$, then $w(z) = 0$ identically. -/
theorem innerSpecies_one_deriv_eq_zero_of_polyGrowth {D : ℝ} (hD : D ≠ 0) {w : ℝ → ℝ}
    (hw : Differentiable ℝ w)
    (hode : ∀ z : ℝ, deriv (fun s ↦ D * (optimalProfileDeriv s ^ 2 * w s)) z = 0)
    (hpoly : ∃ C : ℝ, ∃ N : ℕ, ∀ z ≥ 1, |w z| ≤ C * z ^ N) (z : ℝ) :
    w z = 0 := by
  have hode1 : ∀ s : ℝ, deriv (fun u ↦ optimalProfileDeriv u ^ 2 * w u) s = 0 := fun s ↦ by
    have h0 := hode s; rw [deriv_const_mul_field] at h0; exact (mul_eq_zero.mp h0).resolve_left hD
  obtain ⟨C, N, hCN⟩ := hpoly; obtain ⟨C₀, _, hdec⟩ := optimalProfileDeriv_sq_mul_decay N
  refine innerSpecies_one_deriv_eq_zero hw hode1 (squeeze_zero_norm' ?_
    (by simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (C₀ * |C| * 2 ^ N))) z
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h1 := hdec (t / 2) (half_pos ht_pos) t (by rw [abs_of_pos ht_pos]; linarith)
  have hw_le : |w t| ≤ |C| * t ^ N :=
    (hCN t ht1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht_pos.le N))
  rw [Real.norm_eq_abs, show optimalProfileDeriv t ^ 2 * w t =
    (optimalProfileDeriv t ^ 2 * t) * (w t * t⁻¹) by field_simp [ht_pos.ne'], abs_mul,
    abs_mul (w t), abs_of_pos (inv_pos.mpr ht_pos)]
  calc |optimalProfileDeriv t ^ 2 * t| * (|w t| * t⁻¹)
      ≤ (C₀ / (t / 2) ^ N) * ((|C| * t ^ N) * t⁻¹) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hw_le (inv_pos.mpr ht_pos).le)
          (by positivity) (by positivity)
    _ = (C₀ * |C| * 2 ^ N) * t⁻¹ := by rw [div_pow]; field_simp [ht_pos.ne']

/-- If $\langle \nabla d, \nabla u_0 \rangle = 0$ on a neighborhood of $x$, then
$\mathrm{div}_\Sigma(D \nabla_\Sigma u_0)(x) = \mathrm{div}_\Sigma(D \nabla u_0)(x)$. -/
theorem tangentialDiv_tangentialGrad_eq_of_normal_orthog (dC : E3 → ℝ) (x : E3) (D : ℝ)
    {u₀ : E3 → ℝ} (horth : ∀ᶠ y in 𝓝 x, ⟪gradient dC y, gradient u₀ y⟫ = 0) :
    tangentialDiv dC (fun y ↦ D • tangentialGrad dC u₀ y) x =
      tangentialDiv dC (fun y ↦ D • gradient u₀ y) x := by
  have hev : (fun y ↦ D • tangentialGrad dC u₀ y) =ᶠ[𝓝 x] fun y ↦ D • gradient u₀ y :=
    horth.mono fun y hy ↦ by dsimp only; rw [tangentialGrad_eq_gradient_of_inner_eq_zero hy]
  rw [tangentialDiv_def, tangentialDiv_def, euclideanDiv_congr_eventuallyEq hev, hev.fderiv_eq]

/-- Order-$\varepsilon^{-1}$ inner expansion of the diffusive divergence once $\hat\rho_{a,1}' = 0$:
$\mathrm{div}(g_\varepsilon(\psi_\varepsilon)\,D\,\nabla u_\varepsilon)(x_\varepsilon)
= \varepsilon^{-1}\,(q'(z))^2\,\mathrm{div}_\Sigma(D\,\nabla u_0)(x) + O(1)$. -/
theorem species_diffusive_div_negOne_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous dC) (hC3 : ContDiffOn ℝ 3 dC (openTube dC δ))
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z D : ℝ)
    {ψ u : ℝ → E3 → ℝ} {u₀ : E3 → ℝ} {F₁ : E3 × ℝ → E3} {remF : ℝ → E3 → E3}
    (hflux : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ openTube dC δ,
      glEnergyDensity ε (ψ ε) p • (D • gradient (u ε) p) =
        (ε⁻¹ * optimalProfileDeriv (dC p / ε) ^ 2) •
          (D • tangentialGrad dC u₀ (closestPointMap dC p)) +
          F₁ (interfacialCoord dC ε p) + remF ε p)
    (hF₁ : DifferentiableAt ℝ F₁ (x, z))
    (hF₁_orth : ⟪deriv (fun s ↦ F₁ (x, s)) z, gradient dC x⟫ = 0)
    (hF₁_tan : (fun ε : ℝ ↦ tangentialDiv dC (fun w ↦ F₁ (closestPointMap dC w, z))
        (normalRay dC x (ε * z))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hrem_diff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (remF ε) (normalRay dC x (ε * z)))
    (hrem_div : (fun ε : ℝ ↦ euclideanDiv (remF ε) (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hu₀ : ContDiffAt ℝ 3 u₀ x)
    (horth : ∀ᶠ y in 𝓝 x, ⟪gradient dC y, gradient u₀ y⟫ = 0) :
    (fun ε : ℝ ↦ euclideanDiv
          (fun p ↦ glEnergyDensity ε (ψ ε) p • (D • gradient (u ε) p))
          (normalRay dC x (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 *
          tangentialDiv dC (fun y ↦ D • gradient u₀ y) x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hU := isOpen_openTube hcont δ
  have hC2 := hC3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hx_tube : x ∈ openTube dC δ := by simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have hgu₀_2 := contDiffAt_gradient_of_succ (n := 2) hu₀
  have hgd_2 := contDiffAt_gradient_of_succ (n := 2)
    ((hC3 x hx_tube).contDiffAt (hU.mem_nhds hx_tube))
  let W₀ : E3 → E3 := fun y ↦ D • tangentialGrad dC u₀ y
  have hW₀_cd2 : ContDiffAt ℝ 2 W₀ x := by
    rw [show W₀ = fun y ↦ D • (gradient u₀ y - ⟪gradient dC y, gradient u₀ y⟫ • gradient dC y)
        from funext fun y ↦ by dsimp only [W₀]; rw [tangentialGrad_eq_sub]]
    exact (contDiffAt_const (c := D)).smul (hgu₀_2.sub ((hgd_2.inner ℝ hgu₀_2).smul hgd_2))
  have hW₀_orth : ∀ w ∈ openTube dC δ,
      ⟪W₀ (closestPointMap dC w), gradient dC w⟫ = 0 := fun w hw ↦ by
    have hc := closestPointMap_mem_levelSet_zero hcont hC2 heik hw
    have hnw := heik.2 _ (show closestPointMap dC w ∈ openTube dC δ by
      simpa [mem_openTube_iff, mem_levelSet_iff.mp hc] using hδ)
    change ⟪D • tangentialGrad dC u₀ (closestPointMap dC w), gradient dC w⟫ = 0
    rw [real_inner_smul_left, ← gradient_closestPointMap_eq hcont hC2 heik hw,
      inner_tangentialGrad_gradient_eq_zero hnw, mul_zero]
  have hmain := div_profileSq_cp_add_isBigO hδ hcont hC3 heik hx z hW₀_cd2 hW₀_orth hflux hF₁
    hF₁_orth hF₁_tan hrem_diff hrem_div
  rwa [tangentialDiv_tangentialGrad_eq_of_normal_orthog dC x D horth] at hmain

/-- For a normally constant leading-order species density $u_0$, the interfacial time derivative
$\partial_s u_0(s, P_{d_C(s)}(x_\varepsilon))|_{s=t}$ equals $\partial_t u_0(t, x) + O(\varepsilon)$
along $x_\varepsilon = x + \varepsilon z \nabla d_C(t, x)$. -/
theorem species_deriv_time_normalRay_isBigO {dC : ℝ → E3 → ℝ} {δ t : ℝ} (hδ : 0 < δ)
    (hcont : Continuous (dC t)) (hC2 : ContDiffOn ℝ 2 (dC t) (openTube (dC t) δ))
    (heik : IsEikonalOn (dC t) (openTube (dC t) δ)) {x : E3} (hx : x ∈ levelSet (dC t) 0)
    (z : ℝ) (hd_t : ∀ w ∈ openTube (dC t) δ, DifferentiableAt ℝ (fun s ↦ dC s w) t)
    (hgrad_t : ∀ w ∈ openTube (dC t) δ, DifferentiableAt ℝ (fun s ↦ gradient (dC s) w) t)
    (hgt_bdd : (fun ε : ℝ ↦ deriv (fun s ↦ gradient (dC s) (normalRay (dC t) x (ε * z))) t)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    {u₀ : ℝ → E3 → ℝ} (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀))
    (horth : ⟪gradient (u₀ t) x, gradient (dC t) x⟫ = 0) :
    deriv (fun s ↦ u₀ s (closestPointMap (dC s) x)) t = deriv (fun s ↦ u₀ s x) t ∧
      (fun ε : ℝ ↦ deriv (fun s ↦ u₀ s (closestPointMap (dC s) (normalRay (dC t) x (ε * z)))) t -
          deriv (fun s ↦ u₀ s x) t) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  let q : ℝ → E3 × ℝ → ℝ := fun s p ↦ u₀ s p.1
  have hq_diff : ∀ p : E3 × ℝ, DifferentiableAt ℝ (Function.uncurry q) (t, p) := fun p ↦ by
    let hmap : (ℝ × E3 × ℝ) →L[ℝ] (ℝ × E3) :=
      (ContinuousLinearMap.fst ℝ ℝ (E3 × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ E3 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E3 × ℝ)))
    change DifferentiableAt ℝ (Function.uncurry u₀ ∘ hmap) (t, p)
    exact (hu₀.differentiable one_ne_zero (hmap (t, p))).comp (t, p) hmap.differentiableAt
  have hx_tube : x ∈ openTube (dC t) δ := by
    simpa [mem_openTube_iff, mem_levelSet_iff.mp hx] using hδ
  have h0 : deriv (fun s ↦ u₀ s (closestPointMap (dC s) x)) t = deriv (fun s ↦ u₀ s x) t := by
    simpa [q, interfacialCoord_def, closestPointMap_of_mem_levelSet_zero hx] using
      deriv_time_comp_interfacialCoord_of_mem_levelSet_zero (ε := 1) hx
        (hd_t x hx_tube) (hgrad_t x hx_tube) (hq_diff (interfacialCoord (dC t) 1 x)) horth
  refine ⟨h0, ?_⟩
  set xε : ℝ → E3 := fun ε ↦ normalRay (dC t) x (ε * z)
  have hgt_mul : (fun ε : ℝ ↦ dC t (xε ε) • deriv (fun s ↦ gradient (dC s) (xε ε)) t)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hd_O : (fun ε : ℝ ↦ dC t (xε ε)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
      refine ((isBigO_refl (fun ε : ℝ ↦ ε) _).const_mul_left z).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
      rw [(normalRay_tube_props hδ hcont hC2 heik hx hε_lt).2.2.1, mul_comm]
    exact (hd_O.smul hgt_bdd).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have hV_diff : (fun ε : ℝ ↦ ⟪gradient (u₀ t) x,
        normalVelocity dC t (xε ε) • gradient (dC t) (xε ε)⟫)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    refine (Asymptotics.isBigO_zero (fun ε : ℝ ↦ ε) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small_mul_lt hδ z] with ε hε_lt
    rw [(normalRay_tube_props hδ hcont hC2 heik hx hε_lt).2.1, real_inner_smul_right,
      horth, mul_zero]
  refine (hV_diff.sub ((isBigO_inner (isBigO_const_one (gradient (u₀ t) x)) hgt_mul).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _))).congr' ?_ EventuallyEq.rfl
  filter_upwards [normalRay_coord_props hδ hcont hC2 heik hx z] with ε ⟨_, hx_mem, _, _, hP_x, _⟩
  have hP_diff : DifferentiableAt ℝ (fun s ↦ closestPointMap (dC s) (xε ε)) t := by
    rw [show (fun s ↦ closestPointMap (dC s) (xε ε)) =
        fun s ↦ xε ε - dC s (xε ε) • gradient (dC s) (xε ε) from
      funext fun s ↦ closestPointMap_def (dC s) (xε ε)]
    exact (differentiableAt_const _).fun_sub ((hd_t _ hx_mem).fun_smul (hgrad_t _ hx_mem))
  have hdt := deriv_time_comp_interfacialCoord (d := dC) (q := q) (ε := ε) (t := t) (x := xε ε)
    (hd_t _ hx_mem) hP_diff (hq_diff (interfacialCoord (dC t) ε (xε ε)))
  simp only [q, interfacialCoord_def, deriv_const, mul_zero, sub_zero] at hdt
  rw [hdt, hP_x, deriv_time_closestPointMap (hd_t _ hx_mem) (hgrad_t _ hx_mem), inner_sub_right]
  ring

/-- First-order inner expansion of a differentiable species reaction function
$R(\rho_a, \rho_i, \phi, \nu)$ along $x_\varepsilon = x + \varepsilon z \nabla d_C(x)$. -/
theorem reaction_inner_isBigO {dC : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous dC)
    (heik : IsEikonalOn dC (openTube dC δ)) {x : E3} (hx : x ∈ levelSet dC 0) (z : ℝ)
    {ρa ρi φ ψ : ℝ → E3 → ℝ} {ρa₀ ρi₀ φ₀ : ℝ}
    (hρa : (fun ε : ℝ ↦ ρa ε (normalRay dC x (ε * z)) - ρa₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hρi : (fun ε : ℝ ↦ ρi ε (normalRay dC x (ε * z)) - ρi₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hφ : (fun ε : ℝ ↦ φ ε (normalRay dC x (ε * z)) - φ₀) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hψ_grad : (fun ε : ℝ ↦ gradient (ψ ε) (normalRay dC x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient dC (normalRay dC x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hgrad_d_diff : DifferentiableAt ℝ (gradient dC) x)
    {R : ℝ × ℝ × ℝ × E3 → ℝ} (hR : DifferentiableAt ℝ R (ρa₀, ρi₀, φ₀, gradient dC x)) :
    (fun ε : ℝ ↦ R (ρa ε (normalRay dC x (ε * z)), ρi ε (normalRay dC x (ε * z)),
          φ ε (normalRay dC x (ε * z)), pfUnitNormal (ψ ε) (normalRay dC x (ε * z))) -
        R (ρa₀, ρi₀, φ₀, gradient dC x))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  set xε : ℝ → E3 := fun ε ↦ normalRay dC x (ε * z)
  have hν_err : (fun ε : ℝ ↦ pfUnitNormal (ψ ε) (xε ε) - gradient dC x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((pfUnitNormal_normalRay_sub_isBigO hδ hcont heik hx z hψ_grad).trans
      (isBigO_pow_one_le (by decide : 1 ≤ 2))).add
      (differentiableAt_normalRay_sub_isBigO dC z hgrad_d_diff)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [xε]; abel) EventuallyEq.rfl
  have htuple : (fun ε : ℝ ↦
        (ρa ε (xε ε), ρi ε (xε ε), φ ε (xε ε), pfUnitNormal (ψ ε) (xε ε)) -
          (ρa₀, ρi₀, φ₀, gradient dC x)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    hρa.prod_left (hρi.prod_left (hφ.prod_left hν_err))
  exact (hR.isBigO_sub.comp_tendsto (tendsto_sub_nhds_zero_iff.mp
    (htuple.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)))).trans htuple

/-- Leading-order $\varepsilon^{-1}$ sharp-interface limit of the diffuse species subsystem on
$\Sigma = \{d_C(t) = 0\}$: dividing by $(q'(z))^2 > 0$ yields
`IsSharpSpeciesEvolution S D dC v₀ u₀ R₀ t` verbatim for either active or inactive linkers. -/
theorem sharp_species_evolution_limit {S : Set E3} {D t : ℝ} {dC : ℝ → E3 → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hS : S ⊆ levelSet (dC t) 0) (hcont : Continuous (dC t))
    (hC2 : ContDiffOn ℝ 2 (dC t) (openTube (dC t) δ))
    (heik : IsEikonalOn (dC t) (openTube (dC t) δ)) (z : ℝ)
    {ψ u : ℝ → ℝ → E3 → ℝ} {v : ℝ → ℝ → E3 → E3} {v₀ : ℝ → E3 → E3}
    {u₀ : ℝ → E3 → ℝ} {R_eps : ℝ → E3 → ℝ} {R₀ : E3 → ℝ}
    (hpde : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSpeciesEvolution (openTube (dC t) δ) ε D (v ε) (ψ ε) (u ε) (R_eps ε) t)
    (hψ_val : ∀ x ∈ S, (fun ε : ℝ ↦ ψ ε t (normalRay (dC t) x (ε * z)) - optimalProfile z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2))
    (hψ_grad : ∀ x ∈ S, (fun ε : ℝ ↦ gradient (ψ ε t) (normalRay (dC t) x (ε * z)) -
        (ε⁻¹ * optimalProfileDeriv z) • gradient (dC t) (normalRay (dC t) x (ε * z)))
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hψ_chem : ∀ x ∈ S, (fun ε : ℝ ↦ glChemPot ε (ψ ε t) (normalRay (dC t) x (ε * z)) -
        optimalProfileDeriv z * extMeanCurv (dC t) x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hu_dt : ∀ x ∈ S, (fun ε : ℝ ↦ deriv (fun s ↦ u ε s (normalRay (dC t) x (ε * z))) t -
        deriv (fun s ↦ u₀ s x) t) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hu_val : ∀ x ∈ S, (fun ε : ℝ ↦ u ε t (normalRay (dC t) x (ε * z)) - u₀ t x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hv_val : ∀ x ∈ S, (fun ε : ℝ ↦ v ε t (normalRay (dC t) x (ε * z)) - v₀ t x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hdiff_div : ∀ x ∈ S, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * D) • gradient (u ε t) y)
          (normalRay (dC t) x (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 *
          tangentialDiv (dC t) (fun y ↦ D • gradient (u₀ t) y) x)
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hconv_div : ∀ x ∈ S, (fun ε : ℝ ↦ euclideanDiv
          (fun y ↦ (glEnergyDensity ε (ψ ε t) y * u ε t y) •
            matVecMul (pfTangentProj (ψ ε t) y) (v ε t y))
          (normalRay (dC t) x (ε * z)) -
        ε⁻¹ * optimalProfileDeriv z ^ 2 *
          tangentialDiv (dC t) (fun y ↦ u₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y))
            x) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hR : ∀ x ∈ S, (fun ε : ℝ ↦ R_eps ε (normalRay (dC t) x (ε * z)) - R₀ x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε))
    (hgrad_d_diff : ∀ x ∈ S, DifferentiableAt ℝ (gradient (dC t)) x) :
    IsSharpSpeciesEvolution S D dC v₀ u₀ R₀ t := by
  rw [isSharpSpeciesEvolution_iff]; intro x hx
  set xε : ℝ → E3 := fun ε ↦ normalRay (dC t) x (ε * z)
  have hgl_O1 : (fun ε : ℝ ↦ glEnergyDensity ε (ψ ε t) (xε ε) -
      ε⁻¹ * optimalProfileDeriv z ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (glEnergyDensity_optimalProfile_isBigO hδ hcont heik (hS hx) z (hψ_val x hx)
      (hψ_grad x hx)).trans isBigO_id_one
  have hnorm_grad : (fun ε : ℝ ↦ ‖gradient (ψ ε t) (xε ε)‖ - ε⁻¹ * optimalProfileDeriv z)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    obtain ⟨C, hC⟩ := (hψ_grad x hx).bound; refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_small_mul_lt hδ z, hC] with
      ε (hε : 0 < ε) hlt hbd
    have hsc : ‖(ε⁻¹ * optimalProfileDeriv z) • gradient (dC t) (xε ε)‖ =
        ε⁻¹ * optimalProfileDeriv z := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε),
        abs_of_pos (optimalProfileDeriv_pos z),
        heik.2 _ (normalRay_tube_props hδ hcont hC2 heik (hS hx) hlt).1, mul_one]
    rw [← hsc, Real.norm_eq_abs]; exact (abs_norm_sub_norm_le _ _).trans hbd
  have hH_term : (fun ε : ℝ ↦ pfMeanCurv ε (ψ ε t) (xε ε) -
        ε⁻¹ * (optimalProfileDeriv z ^ 2 * extMeanCurv (dC t) x))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [pfMeanCurv_def, mul_assoc, sq] using
      isBigO_pole_one_mul (hnorm_grad.trans isBigO_id_one) (hψ_chem x hx)
  have hν_err : (fun ε : ℝ ↦ pfUnitNormal (ψ ε t) (xε ε) - gradient (dC t) x)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((pfUnitNormal_normalRay_sub_isBigO hδ hcont heik (hS hx) z (hψ_grad x hx)).trans
      (isBigO_pow_one_le (by decide : 1 ≤ 2))).add
      (differentiableAt_normalRay_sub_isBigO (dC t) z (hgrad_d_diff x hx))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [xε]; abel) EventuallyEq.rfl
  have hdot_err : (fun ε : ℝ ↦ ⟪v ε t (xε ε), pfUnitNormal (ψ ε t) (xε ε)⟫ -
        ⟪v₀ t x, gradient (dC t) x⟫) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    (((isBigO_inner (((hv_val x hx).trans isBigO_id_one).add (isBigO_const_one (v₀ t x)) |>.congr'
        (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl) hν_err).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)).add
      ((isBigO_inner (hv_val x hx) (isBigO_const_one (gradient (dC t) x))).congr'
        EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [inner_sub_right, inner_sub_left]; ring)
      EventuallyEq.rfl
  have hprod_err : (fun ε : ℝ ↦ ⟪v ε t (xε ε), pfUnitNormal (ψ ε t) (xε ε)⟫ * u ε t (xε ε) -
        ⟪v₀ t x, gradient (dC t) x⟫ * u₀ t x) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((((((hdot_err.trans isBigO_id_one).add
        (isBigO_const_one ⟪v₀ t x, gradient (dC t) x⟫)).congr'
        (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl).mul
        (hu_val x hx)).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)).add
      (hdot_err.const_mul_left (u₀ t x))).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  have hcurv_term : (fun ε : ℝ ↦
        ⟪v ε t (xε ε), pfUnitNormal (ψ ε t) (xε ε)⟫ * pfMeanCurv ε (ψ ε t) (xε ε) * u ε t (xε ε) -
        ε⁻¹ * (optimalProfileDeriv z ^ 2 *
          (extMeanCurv (dC t) x * ⟪v₀ t x, gradient (dC t) x⟫ * u₀ t x)))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (isBigO_pole_one_mul hH_term hprod_err).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [xε]; ring) (Eventually.of_forall fun _ ↦ by ring)
  set bal : ℝ := (deriv (fun s ↦ u₀ s x) t -
      extMeanCurv (dC t) x * ⟪v₀ t x, gradient (dC t) x⟫ * u₀ t x -
      tangentialDiv (dC t) (fun y ↦ D • gradient (u₀ t) y) x +
      tangentialDiv (dC t)
        (fun y ↦ u₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y)) x) - R₀ x
  have hbal_O1 : (fun ε : ℝ ↦ ε⁻¹ * (optimalProfileDeriv z ^ 2 * bal))
      =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (((((isBigO_pole_one_mul hgl_O1 (hu_dt x hx)).sub hcurv_term).sub
      (hdiff_div x hx)).add (hconv_div x hx)).sub
      (isBigO_pole_one_mul hgl_O1 (hR x hx))).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_small_mul_lt hδ z, hpde] with ε hε_lt hpde_ε
    have hspec := (isSpeciesEvolution_iff _ _ _ _ _ _ _ _).mp hpde_ε (xε ε)
      (normalRay_tube_props hδ hcont hC2 heik (hS hx) hε_lt).1
    dsimp only [xε, bal] at hspec ⊢; linarith
  have hc0 : optimalProfileDeriv z ^ 2 * bal = 0 :=
    eq_zero_of_inv_mul_isBigO_rpow_add_one (c := optimalProfileDeriv z ^ 2 * bal) (p := 1)
      zero_lt_one (Asymptotics.isBigO_zero _ _) hbal_O1
      (Eventually.of_forall fun _ ↦ by rw [zero_add])
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hc0).resolve_left (pow_pos (optimalProfileDeriv_pos z) 2).ne')

end SpeciesEvolutionLimit

/-! ### 2. Non-degenerate curved-surface witness on evolving 3D spheres -/

section CurvedSphereWitness

/-- Non-degenerate curved 3D sphere witness for `IsSharpSpeciesEvolution`: area dilution
$-H\,\langle v, \nu \rangle\,u = (2c/R(t))\,u$ on $S(0, R_0 + c t)$ balances
$\partial_t u = -(2c/R(t))\,u$ for $u(t, x) = \rho_0 R_0^2 / (R_0 + c t)^2$. -/
theorem expandingSphere_isSharpSpeciesEvolution {R₀ c ρ₀ D t : ℝ} (hR : 0 < R₀ + c * t) :
    let dC : ℝ → E3 → ℝ := fun s x ↦ sphereSignedDist (R₀ + c * s) x
    let v₀ : ℝ → E3 → E3 := fun _ x ↦ c • (‖x‖⁻¹ • x)
    let u₀ : ℝ → E3 → ℝ := fun s _ ↦ ρ₀ * R₀ ^ 2 / (R₀ + c * s) ^ 2
    IsSharpSpeciesEvolution (levelSet (dC t) 0) D dC v₀ u₀ (fun _ ↦ 0) t := by
  dsimp only
  let dC : ℝ → E3 → ℝ := fun s x ↦ sphereSignedDist (R₀ + c * s) x
  let v₀ : ℝ → E3 → E3 := fun _ x ↦ c • (‖x‖⁻¹ • x)
  let u₀ : ℝ → E3 → ℝ := fun s _ ↦ ρ₀ * R₀ ^ 2 / (R₀ + c * s) ^ 2
  rw [isSharpSpeciesEvolution_iff]; intro x hx
  have hx_norm : ‖x‖ = R₀ + c * t := mem_sphere_zero_iff_norm.mp <| by
    change x ∈ levelSet (sphereSignedDist (R₀ + c * t)) 0 at hx
    rwa [levelSet_zero_sphereSignedDist] at hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have hdt : deriv (fun s ↦ u₀ s x) t = -(2 * c * ρ₀ * R₀ ^ 2) / (R₀ + c * t) ^ 3 := by
    have hl : HasDerivAt (fun s : ℝ ↦ R₀ + c * s) c t := by
      simpa only [zero_add, mul_one] using
        (hasDerivAt_const t R₀).fun_add ((hasDerivAt_id' t).const_mul c)
    have hsq : HasDerivAt (fun s : ℝ ↦ (R₀ + c * s) ^ 2) (2 * (R₀ + c * t) * c) t := by
      simpa [mul_comm] using hl.fun_pow 2
    refine ((hasDerivAt_const t (ρ₀ * R₀ ^ 2)).fun_div hsq (pow_ne_zero 2 hR.ne')).deriv.trans ?_
    field_simp [hR.ne']; ring
  have hH_sph : extMeanCurv (dC t) x = -2 / (R₀ + c * t) := by
    change extMeanCurv (sphereSignedDist (R₀ + c * t)) x = _
    rw [extMeanCurv_sphereSignedDist (R₀ + c * t) hx0, hx_norm]
  have hvn : ⟪v₀ t x, gradient (dC t) x⟫ = c := by
    have ⟨hev, hprops⟩ := expandingSphere_isNormalVelocityEvolution hR
    rw [(isNormalVelocityEvolution_iff _ _ _ _).mp hev x hx, (hprops x hx).1]
  have hdiff0 : tangentialDiv (dC t) (fun y ↦ D • gradient (u₀ t) y) x = 0 := by
    have hc : (fun y ↦ D • gradient (u₀ t) y) = fun _ ↦ (0 : E3) := funext fun y ↦ by
      change D • gradient (fun _ : E3 ↦ ρ₀ * R₀ ^ 2 / (R₀ + c * t) ^ 2) y = 0; simp [gradient]
    rw [hc, tangentialDiv_const]
  have hconv0 : tangentialDiv (dC t)
      (fun y ↦ u₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y)) x = 0 := by
    have hev : (fun y ↦ u₀ t y • matVecMul (tangentProjMatrix (dC t) y) (v₀ t y)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : E3) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      change u₀ t y • matVecMul (tangentProjMatrix (sphereSignedDist (R₀ + c * t)) y)
        (c • (‖y‖⁻¹ • y)) = 0
      rw [← gradient_sphereSignedDist (R₀ + c * t) hy, matVecMul_smul,
        matVecMul_tangentProjMatrix_gradient_eq_zero
          ((isEikonalOn_sphereSignedDist (d := 3) (R₀ + c * t)).2 y hy), smul_zero, smul_zero]
    rw [tangentialDiv_def, euclideanDiv_congr_eventuallyEq hev, euclideanDiv_const, hev.fderiv_eq,
      show fderiv ℝ (fun _ : E3 ↦ (0 : E3)) x = 0 from fderiv_const_apply 0,
      zero_apply, inner_zero_left, sub_zero]
  rw [hdt, hH_sph, hvn, hdiff0, hconv0]
  change -(2 * c * ρ₀ * R₀ ^ 2) / (R₀ + c * t) ^ 3 -
      (-2 / (R₀ + c * t)) * c * (ρ₀ * R₀ ^ 2 / (R₀ + c * t) ^ 2) - 0 + 0 = 0
  field_simp [hR.ne']; ring

end CurvedSphereWitness

end Papers.arxiv_2302_04612
