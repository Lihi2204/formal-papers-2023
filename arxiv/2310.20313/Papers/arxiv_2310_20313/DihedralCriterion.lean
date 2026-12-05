module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang and Shuqiang Zhu,
"Perturbing Masses: A Study of Centered Co-Circular Configurations in Power-Law n-Body Problems",
arXiv:2310.20313 (v1), https://arxiv.org/abs/2310.20313.
Original paper copyright (c) 2023 Zhengyang Tang and Shuqiang Zhu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2310.20313/README.md.
-/

public import PaperLib.Dynamics.NBody.PowerLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_20313.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Planar Co-Circular Reduction, Cors–Hall–Roberts Minimizer, and Wang's Dihedral Criterion

This module formalizes the geometric equivalence between planar centered cospherical power-law
central configurations and the rotation-reduced set $\mathcal{CC}_0$, the strict convexity and
global minimizer theorem for the co-circular potential on $\mathcal{K}_0$ (`\label{lem:Cors}`),
the dihedral symmetry properties of the angular minimizer $\theta_{\mathbf{m}}$, the repaired
quadratic perturbation identity (`\label{equ:UandHm2}`), and Wang's dihedral quadratic-form
exclusion criterion (`\label{lemma:key1}`) from Section 2 of Zhengyang Tang and Shuqiang Zhu,
*Perturbing Masses: A Study of Centered Co-Circular Configurations in Power-Law n-Body Problems*
(`arXiv:2310.20313v1`), under standard Lean axioms.

## Main declarations

- Planar circle bridge and reduction to $\mathcal{CC}_0$:
  `Papers.arxiv_2310_20313.coCircularPotential_eq_powerLawPotential`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_iff_zero_one`,
  `isCenteredCosphericalPowerLawCentralConfig_of_mem_centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_iff_complex`,
  `Papers.arxiv_2310_20313.euclideanPlaneToComplex`,
  `Papers.arxiv_2310_20313.exists_perm_mem_centeredCoCircularConfigSet_of_complex`,
  `Papers.arxiv_2310_20313.exists_perm_mem_centeredCoCircularConfigSet_of_euclideanPlane`,
  `Papers.arxiv_2310_20313.isCenteredCosphericalPowerLawCentralConfig_regularPolygon_complex`,
  `Papers.arxiv_2310_20313.isCenteredCosphericalPowerLawCentralConfig_regularPolygon_plane`.
- Strict convexity and unique angular minimizer $\theta_{\mathbf{m}}$ (`\label{lem:Cors}`):
  `Papers.arxiv_2310_20313.convex_angularSimplex`,
  `Papers.arxiv_2310_20313.strictConvexOn_coCircularPotential`,
  `Papers.arxiv_2310_20313.existsUnique_angularSimplex_criticalPoint`,
  `Papers.arxiv_2310_20313.coCircularMinAngles`,
  `Papers.arxiv_2310_20313.coCircularMinAngles_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.coCircularAngularPartial_coCircularMinAngles`,
  `Papers.arxiv_2310_20313.eq_coCircularMinAngles_of_angularPartial_eq_zero`,
  `Papers.arxiv_2310_20313.eq_coCircularMinAngles_of_mem_centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_le`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_lt_of_ne`.
- Dihedral equivariance of $\theta_{\mathbf{m}}$, quadratic expansion (`\label{equ:UandHm2}`),
  and Wang's criterion (`\label{lemma:key1}`):
  `Papers.arxiv_2310_20313.dihedral_mem_centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_coCircularMinAngles`,
  `coCircularPotential_dihedralMassAction_dihedralAngleAction_coCircularMinAngles`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_le_dihedralMassAction`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_coCircularMinAngles_of_eq`,
  `Papers.arxiv_2310_20313.coCircularPotential_dihedralMassAction_eq_add_half`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_coCircularMinAngles_of_quadForm_neg`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg`,
  `not_mem_centeredCoCircularConfigSet_of_forall_angularSimplex_quadForm_neg`.

## Source correspondence

Corresponds to `CC0-with_Tang-4.tex` (`arXiv:2310.20313v1`),
Section 2 (`\label{sec:basic}`, lines 150–278):

- Reduction from centered co-circular central configurations in $\mathbb{C}$ / $\mathbb{R}^2$ to
  $\mathcal{CC}_0$ and regular $n$-gon existence (lines 111, 150–177):
  `Papers.arxiv_2310_20313.coCircularPotential_eq_powerLawPotential`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_iff_zero_one`,
  `Papers.arxiv_2310_20313.mem_centeredCoCircularConfigSet_iff_complex`,
  `Papers.arxiv_2310_20313.exists_perm_mem_centeredCoCircularConfigSet_of_complex`,
  `Papers.arxiv_2310_20313.exists_perm_mem_centeredCoCircularConfigSet_of_euclideanPlane`,
  `Papers.arxiv_2310_20313.isCenteredCosphericalPowerLawCentralConfig_regularPolygon_complex`,
  `Papers.arxiv_2310_20313.isCenteredCosphericalPowerLawCentralConfig_regularPolygon_plane`.
- `\label{lem:Cors}` (Cors–Hall–Roberts unique critical point / minimum $\theta_{\mathbf{m}} \in
  \mathcal{K}_0$, lines 179–183): `Papers.arxiv_2310_20313.strictConvexOn_coCircularPotential`,
  `Papers.arxiv_2310_20313.existsUnique_angularSimplex_criticalPoint`,
  `Papers.arxiv_2310_20313.coCircularMinAngles`,
  `Papers.arxiv_2310_20313.coCircularMinAngles_mem_angularSimplex`,
  `Papers.arxiv_2310_20313.coCircularAngularPartial_coCircularMinAngles`,
  `Papers.arxiv_2310_20313.eq_coCircularMinAngles_of_angularPartial_eq_zero`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_le`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_lt_of_ne`.
- Unlabelled dihedral symmetry lemma for $\theta_{\mathbf{m}}$ (lines 232–249):
  `Papers.arxiv_2310_20313.dihedral_mem_centeredCoCircularConfigSet`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_coCircularMinAngles`,
  `coCircularPotential_dihedralMassAction_dihedralAngleAction_coCircularMinAngles`,
  `Papers.arxiv_2310_20313.coCircularPotential_coCircularMinAngles_le_dihedralMassAction`,
  `Papers.arxiv_2310_20313.dihedralAngleAction_coCircularMinAngles_of_eq`.
- `\label{equ:UandHm2}` (lines 265–267) and `\label{lemma:key1}` (Wang's criterion, lines
  269–273): `Papers.arxiv_2310_20313.coCircularPotential_dihedralMassAction_eq_add_half`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_coCircularMinAngles_of_quadForm_neg`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg`.
-/

public section

namespace Papers.arxiv_2310_20313

open Dynamics
open scoped Matrix

/-! ### Planar circle bridge and reduction to $\mathcal{CC}_0$ -/

/-- For angles $\theta : \mathrm{Fin}\, n \to \mathbb{R}$, `coCircularPotential` agrees
with `Dynamics.powerLawPotential` evaluated at `unitCirclePoint ∘ θ` in $\mathbb{C}$. -/
theorem coCircularPotential_eq_powerLawPotential {n : ℕ} (α : ℝ) (m θ : Fin n → ℝ) :
    coCircularPotential α m θ = powerLawPotential α m (unitCirclePoint ∘ θ) := by
  rw [coCircularPotential_def, powerLawPotential_def]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Function.comp_apply, Function.comp_apply, chordDist_eq_norm_sub]

/-- For $n \ge 2$ and $\alpha > 0$, membership $(m, \theta) \in \mathcal{CC}_0$ is equivalent to
positivity of $m$, $\theta \in \mathcal{K}_0$, and unit-circle centered cospherical
$\alpha$-power-law centrality of `unitCirclePoint ∘ θ` with center $0$ and radius $1$. -/
theorem mem_centeredCoCircularConfigSet_iff_zero_one {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α)
    {m θ : Fin n → ℝ} :
    (m, θ) ∈ centeredCoCircularConfigSet α n ↔
      (∀ k, 0 < m k) ∧ θ ∈ angularSimplex n ∧
        ∃ lam, IsCenteredCosphericalPowerLawCentralConfigWith α m
          (unitCirclePoint ∘ θ) 0 1 lam := by
  rw [mem_centeredCoCircularConfigSet_iff]
  refine and_congr_right fun hm ↦ and_congr_right fun hθ ↦ ?_
  have hcf : IsCollisionFree (unitCirclePoint ∘ θ) :=
    isCollisionFree_iff.mpr fun a b hab ↦
      (injective_unitCirclePoint_comp_of_mem_angularSimplex hθ).ne hab
  have hnorm : ∀ k, ‖(unitCirclePoint ∘ θ) k‖ = 1 := fun k ↦ norm_unitCirclePoint (θ k)
  constructor
  · rintro ⟨hang, lam, hmass⟩
    refine ⟨lam, (isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff hα hn hm hnorm).mpr
      ⟨hcf, ?_⟩⟩
    have hc := (coCircular_complex_eq_iff_partials hα hm hθ lam).mpr ⟨hang, hmass⟩
    intro k
    simpa only [Function.comp_apply, ← chordDist_eq_norm_sub] using hc k
  · rintro ⟨lam, hcc⟩
    have hc :=
      ((isCenteredCosphericalPowerLawCentralConfigWith_zero_one_iff hα hn hm hnorm).mp hcc).2
    have hc' : ∀ k, (∑ j ∈ Finset.univ.erase k,
        (m j / chordDist (θ j) (θ k) ^ (α + 2)) • (unitCirclePoint (θ j) - unitCirclePoint (θ k))) +
        (lam / α) • unitCirclePoint (θ k) = 0 := fun k ↦ by
      simpa only [Function.comp_apply, chordDist_eq_norm_sub] using hc k
    obtain ⟨hang, hmass⟩ := (coCircular_complex_eq_iff_partials hα hm hθ lam).mp hc'
    exact ⟨hang, lam, hmass⟩

/-- Every pair $(m, \theta) \in \mathcal{CC}_0$ with $n \ge 2$ and $\alpha > 0$ embeds via
`unitCirclePoint` as a centered cospherical $\alpha$-power-law central configuration in
$\mathbb{C}$. -/
theorem isCenteredCosphericalPowerLawCentralConfig_of_mem_centeredCoCircularConfigSet {n : ℕ}
    {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α) {m θ : Fin n → ℝ}
    (hmem : (m, θ) ∈ centeredCoCircularConfigSet α n) :
    IsCenteredCosphericalPowerLawCentralConfig α m (unitCirclePoint ∘ θ) := by
  obtain ⟨_, _, lam, hcc⟩ := (mem_centeredCoCircularConfigSet_iff_zero_one hn hα).mp hmem
  exact hcc.isCenteredCosphericalPowerLawCentralConfig

private lemma unitCircle_circumcircle_unique {z₀ z₁ z₂ c₀ : ℂ} {R : ℝ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (hn0 : ‖z₀‖ = 1) (hn1 : ‖z₁‖ = 1) (hn2 : ‖z₂‖ = 1)
    (hd0 : dist z₀ c₀ = R) (hd1 : dist z₁ c₀ = R) (hd2 : dist z₂ c₀ = R) :
    c₀ = 0 ∧ R = 1 := by
  let a : ℂ := starRingEnd ℂ c₀
  let b : ℂ := (R ^ 2 : ℂ) - 1 - c₀ * a
  have hmul_conj : ∀ {w : ℂ} {r : ℝ}, ‖w‖ = r → w * starRingEnd ℂ w = (r ^ 2 : ℂ) := fun h ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, Complex.ofReal_pow]
  have hquad : ∀ {z : ℂ}, ‖z‖ = 1 → dist z c₀ = R → a * z ^ 2 + b * z + c₀ = 0 := by
    intro z hz hdz
    have hz1 : z * starRingEnd ℂ z = 1 := by simpa using hmul_conj hz
    have hzr : (z - c₀) * (starRingEnd ℂ z - a) = (R ^ 2 : ℂ) := by
      rw [← map_sub]; exact hmul_conj (by rwa [← dist_eq_norm])
    linear_combination (z - c₀) * hz1 - z * hzr
  have hq0 := hquad hn0 hd0
  have hq1 := hquad hn1 hd1
  have hq2 := hquad hn2 hd2
  have hvand : ((z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁)) * a = 0 := by
    linear_combination (z₂ - z₁) * hq0 + (z₀ - z₂) * hq1 + (z₁ - z₀) * hq2
  have hprod_ne : (z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01.symm)
      (sub_ne_zero.mpr h02.symm)) (sub_ne_zero.mpr h12.symm)
  have ha0 : starRingEnd ℂ c₀ = 0 := (mul_eq_zero.mp hvand).resolve_left hprod_ne
  have hc0 : c₀ = 0 := by simpa using congrArg (starRingEnd ℂ) ha0
  exact ⟨hc0, by rw [← hd0, hc0, dist_zero_right, hn0]⟩

/-- For $n \ge 3$ and $\alpha > 0$, $(m, \theta) \in \mathcal{CC}_0$ if and only if $m > 0$,
$\theta \in \mathcal{K}_0$, and `unitCirclePoint ∘ θ` is a centered cospherical $\alpha$-power-law
central configuration in $\mathbb{C}$ (three distinct points on the unit circle uniquely force the
circumcenter $c_0 = 0$ and radius $R = 1$). -/
theorem mem_centeredCoCircularConfigSet_iff_complex {n : ℕ} {α : ℝ} (hn : 3 ≤ n) (hα : 0 < α)
    {m θ : Fin n → ℝ} :
    (m, θ) ∈ centeredCoCircularConfigSet α n ↔
      (∀ k, 0 < m k) ∧ θ ∈ angularSimplex n ∧
        IsCenteredCosphericalPowerLawCentralConfig α m (unitCirclePoint ∘ θ) := by
  rw [mem_centeredCoCircularConfigSet_iff_zero_one (by omega) hα,
    isCenteredCosphericalPowerLawCentralConfig_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hθ ↦ ?_
  refine ⟨fun ⟨lam, hcc⟩ ↦ ⟨0, 1, lam, hcc⟩, fun ⟨c₀, R, lam, hcc⟩ ↦ ⟨lam, ?_⟩⟩
  have hinj := injective_unitCirclePoint_comp_of_mem_angularSimplex hθ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  obtain ⟨rfl, rfl⟩ := unitCircle_circumcircle_unique
    (hinj.ne (by simp [i₀, i₁, Fin.ext_iff]))
    (hinj.ne (by simp [i₀, i₂, Fin.ext_iff]))
    (hinj.ne (by simp [i₁, i₂, Fin.ext_iff]))
    (norm_unitCirclePoint _) (norm_unitCirclePoint _) (norm_unitCirclePoint _)
    (hcc.dist_eq i₀) (hcc.dist_eq i₁) (hcc.dist_eq i₂)
  exact hcc

/-- Standard real linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` identifying
$(x_0, x_1) \in \mathbb{R}^2$ with $x_0 + i x_1 \in \mathbb{C}$. -/
noncomputable def euclideanPlaneToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq]

theorem euclideanPlaneToComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneToComplex x = ⟨x 0, x 1⟩ := by rfl

@[simp, grind =]
theorem euclideanPlaneToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanPlaneToComplex x).re = x 0 := by rfl

@[simp, grind =]
theorem euclideanPlaneToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (euclideanPlaneToComplex x).im = x 1 := by rfl

@[simp, grind =]
theorem euclideanPlaneToComplex_symm_apply_zero (z : ℂ) :
    euclideanPlaneToComplex.symm z 0 = z.re := by rfl

@[simp, grind =]
theorem euclideanPlaneToComplex_symm_apply_one (z : ℂ) :
    euclideanPlaneToComplex.symm z 1 = z.im := by rfl

private noncomputable def circleAngle (z : ℂ) : ℝ :=
  if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

private lemma circleAngle_pos (z : ℂ) : 0 < circleAngle z := by
  dsimp only [circleAngle]
  split_ifs with h
  · exact h
  · linarith [(Complex.arg_mem_Ioc z).1, Real.pi_pos]

private lemma circleAngle_le_two_pi (z : ℂ) : circleAngle z ≤ 2 * Real.pi := by
  dsimp only [circleAngle]
  split_ifs with h
  · linarith [(Complex.arg_mem_Ioc z).2, Real.pi_pos]
  · linarith

private lemma unitCirclePoint_circleAngle {z : ℂ} (hz : ‖z‖ = 1) :
    unitCirclePoint (circleAngle z) = z := by
  have harg : unitCirclePoint (Complex.arg z) = z := by
    rw [unitCirclePoint_def]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  dsimp only [circleAngle]
  split_ifs
  · exact harg
  · rw [unitCirclePoint_add, harg, unitCirclePoint_two_pi, mul_one]

private lemma circleAngle_one : circleAngle 1 = 2 * Real.pi := by
  simp [circleAngle]

/-- **Full planar reduction on $\mathbb{C}$**: for $n \ge 2$, $\alpha > 0$, and positive masses $m$,
every centered cospherical $\alpha$-power-law central configuration $q : \mathrm{Fin}\, n \to
\mathbb{C}$ reduces via translation, dilation, rotation, and a particle permutation $\sigma$ to an
element $(m \circ \sigma, \theta) \in \mathcal{CC}_0$. -/
theorem exists_perm_mem_centeredCoCircularConfigSet_of_complex {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {q : Fin n → ℂ}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) :
    ∃ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ),
      (m ∘ σ, θ) ∈ centeredCoCircularConfigSet α n := by
  obtain ⟨c₀, R, lam, hcc⟩ := isCenteredCosphericalPowerLawCentralConfig_iff.mp hq
  let u : Fin n → ℂ := fun k ↦ R⁻¹ • (q k - c₀)
  have hu_cc : IsCenteredCosphericalPowerLawCentralConfigWith α m u 0 1 (R ^ (α + 2) * lam) :=
    hcc.inv_smul_sub
  let k₀ : Fin n := ⟨0, by omega⟩
  have hu₀ : ‖u k₀‖ = 1 := by simpa using hu_cc.dist_eq k₀
  let rot : ℂ →ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ starRingEnd ℂ (u k₀) * z
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm]
      norm_map' := fun x ↦ by
        change ‖starRingEnd ℂ (u k₀) * x‖ = ‖x‖
        rw [norm_mul, RCLike.norm_conj, hu₀, one_mul] }
  let v : Fin n → ℂ := rot ∘ u
  have hv_cc : IsCenteredCosphericalPowerLawCentralConfigWith α m v 0 1 (R ^ (α + 2) * lam) := by
    rw [show (0 : ℂ) = rot 0 from (map_zero rot).symm]
    exact (isCenteredCosphericalPowerLawCentralConfigWith_comp_linearIsometry_iff rot).mpr hu_cc
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by simpa using hv_cc.dist_eq k
  have hv₀ : v k₀ = 1 := by
    change starRingEnd ℂ (u k₀) * u k₀ = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀, one_pow, Complex.ofReal_one]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    by_contra hne
    exact hv_cc.isCollisionFree.ne hne hij
  let φ : Fin n → ℝ := circleAngle ∘ v
  have hφ_ucp : ∀ k, unitCirclePoint (φ k) = v k := fun k ↦
    unitCirclePoint_circleAngle (hv_norm k)
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    hv_inj (by rw [← hφ_ucp i, ← hφ_ucp j, hij])
  let σ : Equiv.Perm (Fin n) := Tuple.sort φ
  let θ : Fin n → ℝ := φ ∘ σ
  have hθ_mono : Monotone θ := Tuple.monotone_sort φ
  have hθ_strict : StrictMono θ := hθ_mono.strictMono_of_injective (hφ_inj.comp σ.injective)
  have hθ_mem : θ ∈ angularSimplex n := by
    rw [mem_angularSimplex_iff]
    refine ⟨fun k ↦ circleAngle_pos (v (σ k)), hθ_strict, fun hpos ↦ ?_⟩
    let last : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt hpos⟩
    have hle : θ last ≤ 2 * Real.pi := circleAngle_le_two_pi (v (σ last))
    have hge : 2 * Real.pi ≤ θ last := by
      have hk₀_val : θ (σ.symm k₀) = 2 * Real.pi := by
        simp [θ, φ, hv₀, circleAngle_one]
      rw [← hk₀_val]
      exact hθ_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (σ.symm k₀).isLt))
    exact le_antisymm hle hge
  have hucp_θ : unitCirclePoint ∘ θ = v ∘ σ := funext fun k ↦ hφ_ucp (σ k)
  refine ⟨σ, θ, (mem_centeredCoCircularConfigSet_iff_zero_one hn hα).mpr
    ⟨fun k ↦ hm (σ k), hθ_mem, R ^ (α + 2) * lam, ?_⟩⟩
  rw [hucp_θ]
  exact (isCenteredCosphericalPowerLawCentralConfigWith_comp_equiv_iff σ).mpr hv_cc

/-- **Full planar reduction on `EuclideanSpace ℝ (Fin 2)`**: for $n \ge 2$, $\alpha > 0$, and
positive masses $m$, every centered cospherical $\alpha$-power-law central configuration in the
Euclidean plane reduces via a permutation $\sigma$ to an element $(m \circ \sigma, \theta) \in
\mathcal{CC}_0$. -/
theorem exists_perm_mem_centeredCoCircularConfigSet_of_euclideanPlane {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) :
    ∃ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ),
      (m ∘ σ, θ) ∈ centeredCoCircularConfigSet α n :=
  exists_perm_mem_centeredCoCircularConfigSet_of_complex hn hα hm
    ((isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
      euclideanPlaneToComplex.toLinearIsometry).mpr hq)

/-- Equal positive masses $m_0 > 0$ at the regular $n$-gon vertices ($n \ge 2$) form a centered
cospherical $\alpha$-power-law central configuration in $\mathbb{C}$ for every $\alpha > 0$. -/
theorem isCenteredCosphericalPowerLawCentralConfig_regularPolygon_complex {n : ℕ} (hn : 2 ≤ n)
    {α m₀ : ℝ} (hα : 0 < α) (hm₀ : 0 < m₀) :
    IsCenteredCosphericalPowerLawCentralConfig α (fun _ : Fin n ↦ m₀)
      (unitCirclePoint ∘ regularSimplexAngles n) :=
  isCenteredCosphericalPowerLawCentralConfig_of_mem_centeredCoCircularConfigSet hn hα
    (regularSimplexAngles_mem_centeredCoCircularConfigSet hn hα hm₀)

/-- Equal positive masses $m_0 > 0$ at the regular $n$-gon vertices ($n \ge 2$) form a centered
cospherical $\alpha$-power-law central configuration in `EuclideanSpace ℝ (Fin 2)` for every
$\alpha > 0$. -/
theorem isCenteredCosphericalPowerLawCentralConfig_regularPolygon_plane {n : ℕ} (hn : 2 ≤ n)
    {α m₀ : ℝ} (hα : 0 < α) (hm₀ : 0 < m₀) :
    IsCenteredCosphericalPowerLawCentralConfig α (fun _ : Fin n ↦ m₀)
      (euclideanPlaneToComplex.symm ∘ unitCirclePoint ∘ regularSimplexAngles n) :=
  (isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
    euclideanPlaneToComplex.symm.toLinearIsometry).mpr
    (isCenteredCosphericalPowerLawCentralConfig_regularPolygon_complex hn hα hm₀)

/-! ### Lemma 1: Strict convexity and the Cors–Hall–Roberts minimizer $\theta_{\mathbf{m}}$ -/

private noncomputable def invChordKernel (α φ : ℝ) : ℝ :=
  (2 * Real.sin (φ / 2)) ^ (-α)

private noncomputable def invChordKernelDeriv (α φ : ℝ) : ℝ :=
  -α * (2 * Real.sin (φ / 2)) ^ (-α - 1) * Real.cos (φ / 2)

private lemma two_mul_sin_div_two_pos {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < 2 * Real.sin (φ / 2) :=
  mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2]))

private lemma hasDerivAt_two_mul_sin_div_two (φ : ℝ) :
    HasDerivAt (fun x ↦ 2 * Real.sin (x / 2)) (Real.cos (φ / 2)) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) φ := by
    simpa using (hasDerivAt_id' φ).div_const 2
  exact ((h1.sin).const_mul 2).congr_deriv (by ring)

private lemma hasDerivAt_invChordKernel (α : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (invChordKernel α) (invChordKernelDeriv α φ) φ := by
  have hg_pos := two_mul_sin_div_two_pos hφ
  exact ((hasDerivAt_two_mul_sin_div_two φ).rpow_const (Or.inl hg_pos.ne')).congr_deriv (by
    dsimp only [invChordKernelDeriv]; ring)

private lemma hasDerivAt_invChordKernelDeriv (α : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (invChordKernelDeriv α)
      (α * (2 * Real.sin (φ / 2)) ^ (-α - 2) * (1 + α * Real.cos (φ / 2) ^ 2)) φ := by
  let s : ℝ := 2 * Real.sin (φ / 2)
  have hs_pos : 0 < s := two_mul_sin_div_two_pos hφ
  have hd_rpow : HasDerivAt (fun x ↦ (2 * Real.sin (x / 2)) ^ (-α - 1))
      ((-α - 1) * s ^ (-α - 2) * Real.cos (φ / 2)) φ :=
    ((hasDerivAt_two_mul_sin_div_two φ).rpow_const (Or.inl hs_pos.ne')).congr_deriv (by
      dsimp only [s]; rw [show -α - 1 - 1 = -α - 2 by ring]; ring)
  have hd_cos : HasDerivAt (fun x ↦ Real.cos (x / 2)) (-Real.sin (φ / 2) * (1 / 2)) φ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) φ := by
      simpa using (hasDerivAt_id' φ).div_const 2
    exact h1.cos
  have hprod := (hd_rpow.const_mul (-α)).mul hd_cos
  refine hprod.congr_deriv ?_
  have hs_pow : s ^ (-α - 1) = s ^ (-α - 2) * s := by
    rw [← Real.rpow_add_one hs_pos.ne']
    congr 1; ring
  rw [hs_pow]
  dsimp only [s]
  linear_combination α * (2 * Real.sin (φ / 2)) ^ (-α - 2) * Real.sin_sq_add_cos_sq (φ / 2)

/-- Strict convexity of $\varphi \mapsto (2 \sin(\varphi / 2))^{-\alpha}$ on $(0, 2\pi)$ for
$\alpha > 0$. -/
theorem strictConvexOn_two_mul_sin_div_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Ioo 0 (2 * Real.pi)) (fun φ ↦ (2 * Real.sin (φ / 2)) ^ (-α)) := by
  let D : Set ℝ := Set.Ioo 0 (2 * Real.pi)
  have hD_conv : Convex ℝ D := convex_Ioo 0 (2 * Real.pi)
  have hf_cont : ContinuousOn (invChordKernel α) D := fun φ hφ ↦
    (hasDerivAt_invChordKernel α hφ).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn (invChordKernelDeriv α) D := fun φ hφ ↦
    (hasDerivAt_invChordKernelDeriv α hφ).continuousAt.continuousWithinAt
  have hf'_strict : StrictMonoOn (invChordKernelDeriv α) D := by
    refine strictMonoOn_of_deriv_pos hD_conv hf'_cont fun φ hφ ↦ ?_
    have hφ' : φ ∈ D := interior_subset hφ
    rw [(hasDerivAt_invChordKernelDeriv α hφ').deriv]
    exact mul_pos (mul_pos hα (Real.rpow_pos_of_pos (two_mul_sin_div_two_pos hφ') _))
      (by positivity)
  have hderiv_eq : Set.EqOn (invChordKernelDeriv α) (deriv (invChordKernel α)) D :=
    fun φ hφ ↦ (hasDerivAt_invChordKernel α hφ).deriv.symm
  have hf'_int : StrictMonoOn (deriv (invChordKernel α)) (interior D) := by
    rw [isOpen_Ioo.interior_eq]
    exact hf'_strict.congr hderiv_eq
  exact hf'_int.strictConvexOn_of_deriv hD_conv hf_cont

/-- The angular simplex $\mathcal{K}_0$ is convex in $\mathbb{R}^n$. -/
theorem convex_angularSimplex (n : ℕ) : Convex ℝ (angularSimplex n) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hθ₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hθ₁
  rw [mem_angularSimplex_iff] at hθ₁ hθ₂ ⊢
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun hn ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos (mul_pos ha_pos (hθ₁.1 k)) (mul_pos hb_pos (hθ₂.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add (mul_lt_mul_of_pos_left (hθ₁.2.1 hij) ha_pos)
      (mul_lt_mul_of_pos_left (hθ₂.2.1 hij) hb_pos)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ₁.2.2 hn, hθ₂.2.2 hn]
    linear_combination 2 * Real.pi * hab

private lemma sub_mem_Ioo_of_mem_angularSimplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    {i j : Fin n} (hij : i < j) : θ j - θ i ∈ Set.Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (strictMono_of_mem_angularSimplex hθ hij),
    by linarith [pos_of_mem_angularSimplex hθ i, le_two_pi_of_mem_angularSimplex hθ j]⟩

private lemma coCircularPotential_eq_sum_invChordKernel {n : ℕ} (α : ℝ) (m : Fin n → ℝ)
    {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) :
    coCircularPotential α m θ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        m p.1 * m p.2 * invChordKernel α (θ p.2 - θ p.1) := by
  rw [coCircularPotential_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hmem := sub_mem_Ioo_of_mem_angularSimplex hθ hp
  have hcd : chordDist (θ p.1) (θ p.2) = 2 * Real.sin ((θ p.2 - θ p.1) / 2) :=
    chordDist_eq_two_mul_sin_of_le (by linarith [hmem.1]) hmem.2.le
  rw [hcd, div_eq_mul_inv, ← Real.rpow_neg (two_mul_sin_div_two_pos hmem).le]
  rfl

/-- **Strict convexity of `coCircularPotential`** on `angularSimplex` for $n \ge
1$, $\alpha > 0$, and positive masses. -/
theorem strictConvexOn_coCircularPotential {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) :
    StrictConvexOn ℝ (angularSimplex n) (coCircularPotential α m) := by
  refine ⟨convex_angularSimplex n, fun θ₁ hθ₁ θ₂ hθ₂ hne a b ha hb hab ↦ ?_⟩
  have hθ : a • θ₁ + b • θ₂ ∈ angularSimplex n :=
    (convex_angularSimplex n) hθ₁ hθ₂ ha.le hb.le hab
  have hsc := strictConvexOn_two_mul_sin_div_two_rpow_neg hα
  obtain ⟨j, hj_ne⟩ := Function.ne_iff.mp hne
  let last : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
  have hlast_eq : θ₁ last = θ₂ last := by
    rw [(mem_angularSimplex_iff.mp hθ₁).2.2 hn, (mem_angularSimplex_iff.mp hθ₂).2.2 hn]
  have hj_lt : j < last :=
    Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt)
      (Fin.val_ne_of_ne fun (h : j = last) ↦ hj_ne (by rw [h, hlast_eq])))
  rw [coCircularPotential_eq_sum_invChordKernel α m hθ,
    coCircularPotential_eq_sum_invChordKernel α m hθ₁,
    coCircularPotential_eq_sum_invChordKernel α m hθ₂,
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p hp ↦ ?_) ⟨(j, last), by simp [hj_lt], ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 := sub_mem_Ioo_of_mem_angularSimplex hθ₁ hp
    have h2 := sub_mem_Ioo_of_mem_angularSimplex hθ₂ hp
    have hlin : (a • θ₁ + b • θ₂) p.2 - (a • θ₁ + b • θ₂) p.1 =
        a * (θ₁ p.2 - θ₁ p.1) + b * (θ₂ p.2 - θ₂ p.1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hle := hsc.convexOn.2 h1 h2 ha.le hb.le hab
    have hpos : 0 < m p.1 * m p.2 := mul_pos (hm p.1) (hm p.2)
    rw [hlin]
    calc m p.1 * m p.2 * invChordKernel α (a * (θ₁ p.2 - θ₁ p.1) + b * (θ₂ p.2 - θ₂ p.1))
        ≤ m p.1 * m p.2 * (a * invChordKernel α (θ₁ p.2 - θ₁ p.1) +
            b * invChordKernel α (θ₂ p.2 - θ₂ p.1)) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = a * (m p.1 * m p.2 * invChordKernel α (θ₁ p.2 - θ₁ p.1)) +
            b * (m p.1 * m p.2 * invChordKernel α (θ₂ p.2 - θ₂ p.1)) := by ring
  · have h1 := sub_mem_Ioo_of_mem_angularSimplex hθ₁ hj_lt
    have h2 := sub_mem_Ioo_of_mem_angularSimplex hθ₂ hj_lt
    have hlin : (a • θ₁ + b • θ₂) last - (a • θ₁ + b • θ₂) j =
        a * (θ₁ last - θ₁ j) + b * (θ₂ last - θ₂ j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdiff_ne : θ₁ last - θ₁ j ≠ θ₂ last - θ₂ j := by
      rw [hlast_eq]; exact fun h ↦ hj_ne (by linarith)
    have hlt := hsc.2 h1 h2 hdiff_ne ha hb hab
    have hpos : 0 < m j * m last := mul_pos (hm j) (hm last)
    rw [hlin]
    calc m j * m last * invChordKernel α (a * (θ₁ last - θ₁ j) + b * (θ₂ last - θ₂ j))
        < m j * m last * (a * invChordKernel α (θ₁ last - θ₁ j) +
            b * invChordKernel α (θ₂ last - θ₂ j)) :=
          mul_lt_mul_of_pos_left hlt hpos
      _ = a * (m j * m last * invChordKernel α (θ₁ last - θ₁ j)) +
            b * (m j * m last * invChordKernel α (θ₂ last - θ₂ j)) := by ring

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.sin hx_pos
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hc
  calc Real.sin x = Real.cos c * x := hc.symm
    _ ≤ 1 * x := mul_le_mul_of_nonneg_right (Real.cos_le_one c) hx
    _ = x := one_mul x

private lemma exists_isMinOn_coCircularPotential {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) :
    ∃ θ₀ ∈ angularSimplex n, ∀ θ ∈ angularSimplex n,
      coCircularPotential α m θ₀ ≤ coCircularPotential α m θ := by
  by_cases hn2 : n = 1
  · subst hn2
    refine ⟨regularSimplexAngles 1, regularSimplexAngles_mem_angularSimplex le_rfl, fun θ hθ ↦ ?_⟩
    have heq : θ = regularSimplexAngles 1 := by
      ext i; fin_cases i
      rw [(mem_angularSimplex_iff.mp hθ).2.2 zero_lt_one, regularSimplexAngles_apply]
      norm_num
    rw [heq]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hm'_pos : 1 ≤ m' := by omega
  have hn_pos_real : (0 : ℝ) < (m' + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  let θ_reg := regularSimplexAngles (m' + 1)
  have hθ_reg : θ_reg ∈ angularSimplex (m' + 1) := regularSimplexAngles_mem_angularSimplex hn
  have hU_nonneg : ∀ θ, 0 ≤ coCircularPotential α m θ := fun θ ↦ by
    rw [coCircularPotential_def]
    exact Finset.sum_nonneg fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le)
      (Real.rpow_nonneg (chordDist_nonneg _ _) α)
  let B : ℝ := coCircularPotential α m θ_reg + 1
  have hB_pos : 0 < B := by linarith [hU_nonneg θ_reg]
  have hne_fin : (Finset.univ : Finset (Fin (m' + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  let m_min : ℝ := Finset.univ.inf' hne_fin m
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff hne_fin).mpr fun k _ ↦ hm k
  have hm_min_le : ∀ k, m_min ≤ m k := fun k ↦ Finset.inf'_le m (Finset.mem_univ k)
  let δ : ℝ := min (2 * Real.pi / (m' + 1 : ℕ)) ((m_min ^ 2 / B) ^ (1 / α))
  have hδ_pos : 0 < δ := lt_min (div_pos Real.two_pi_pos hn_pos_real)
    (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hm_min_pos) hB_pos) _)
  have hB_le_δ : B ≤ m_min ^ 2 / δ ^ α := by
    have hle : δ ^ α ≤ ((m_min ^ 2 / B) ^ (1 / α)) ^ α :=
      Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα.le
    rw [← Real.rpow_mul (div_pos (sq_pos_of_pos hm_min_pos) hB_pos).le, one_div_mul_cancel hα.ne',
      Real.rpow_one] at hle
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos α)).mpr
      ((mul_le_mul_of_nonneg_left hle hB_pos.le).trans_eq
        (mul_div_cancel₀ _ hB_pos.ne'))
  let K : Set (Fin (m' + 1) → ℝ) :=
    {θ | δ ≤ θ 0 ∧
      (∀ i : Fin m', δ ≤ θ i.succ - θ i.castSucc) ∧
      θ (Fin.last m') = 2 * Real.pi}
  have hK_sub : K ⊆ angularSimplex (m' + 1) := by
    intro θ ⟨h0, hstep, hlast⟩
    have hstrict : StrictMono θ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      linarith [hstep i]
    rw [mem_angularSimplex_iff]
    refine ⟨fun k ↦ lt_of_lt_of_le (by linarith) (hstrict.monotone (Fin.zero_le k)),
      hstrict, fun _ ↦ hlast⟩
  have hK_compact : IsCompact K := by
    have hK_eq : K =
        {θ : Fin (m' + 1) → ℝ | δ ≤ θ 0} ∩
          ((⋂ i : Fin m', {θ : Fin (m' + 1) → ℝ | δ ≤ θ i.succ - θ i.castSucc}) ∩
            {θ : Fin (m' + 1) → ℝ | θ (Fin.last m') = 2 * Real.pi}) := by
      ext θ; simp [K]
    have hclosed : IsClosed K := by
      rw [hK_eq]
      exact (isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_iInter fun i : Fin m' ↦ isClosed_le continuous_const
          ((continuous_apply i.succ).sub (continuous_apply i.castSucc))).inter
          (isClosed_eq (continuous_apply (Fin.last m')) continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ))
      (b := 2 * Real.pi)) hclosed fun θ hθ k _ ↦ ?_
    exact ⟨(pos_of_mem_angularSimplex (hK_sub hθ) k).le,
      le_two_pi_of_mem_angularSimplex (hK_sub hθ) k⟩
  have hreg_K : θ_reg ∈ K := by
    have hδ_le : δ ≤ 2 * Real.pi / (m' + 1 : ℕ) := min_le_left _ _
    refine ⟨?_, fun i ↦ ?_, (mem_angularSimplex_iff.mp hθ_reg).2.2 (by omega)⟩
    · simp only [θ_reg, regularSimplexAngles_apply, Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
      exact hδ_le
    · have hgap : θ_reg i.succ - θ_reg i.castSucc = 2 * Real.pi / (m' + 1 : ℕ) := by
        simp only [θ_reg, regularSimplexAngles_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one]
        ring
      linarith
  have hU_cont : ContinuousOn (coCircularPotential α m) K := by
    let S := Finset.univ.filter (fun p : Fin (m' + 1) × Fin (m' + 1) ↦ p.1 < p.2)
    have hcont_sum : ∀ T : Finset (Fin (m' + 1) × Fin (m' + 1)), T ⊆ S →
        ContinuousOn (fun θ : Fin (m' + 1) → ℝ ↦
          ∑ p ∈ T, m p.1 * m p.2 * invChordKernel α (θ p.2 - θ p.1)) K := by
      intro T
      classical
      refine Finset.induction_on T (fun _ ↦ continuousOn_const) fun p T hp_not ih hTS ↦ ?_
      have hp_S : p ∈ S := hTS (Finset.mem_insert_self p T)
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_S).2
      have hterm : ContinuousOn
          (fun θ : Fin (m' + 1) → ℝ ↦ m p.1 * m p.2 * invChordKernel α (θ p.2 - θ p.1)) K := by
        refine continuousOn_const.mul fun θ hθ ↦ ?_
        have hg : ContinuousAt (invChordKernel α) (θ p.2 - θ p.1) :=
          (hasDerivAt_invChordKernel α
            (sub_mem_Ioo_of_mem_angularSimplex (hK_sub hθ) hp_lt)).continuousAt
        have hf : ContinuousAt (fun y : Fin (m' + 1) → ℝ ↦ y p.2 - y p.1) θ :=
          ((continuous_apply p.2).sub (continuous_apply p.1)).continuousAt
        exact (ContinuousAt.comp (g := invChordKernel α)
          (f := fun y : Fin (m' + 1) → ℝ ↦ y p.2 - y p.1) hg hf).continuousWithinAt
      have heq_ins : (fun θ : Fin (m' + 1) → ℝ ↦
          ∑ q ∈ insert p T, m q.1 * m q.2 * invChordKernel α (θ q.2 - θ q.1)) =
          fun θ ↦ m p.1 * m p.2 * invChordKernel α (θ p.2 - θ p.1) +
            ∑ q ∈ T, m q.1 * m q.2 * invChordKernel α (θ q.2 - θ q.1) :=
        funext fun _ ↦ Finset.sum_insert hp_not
      rw [heq_ins]
      exact hterm.add (ih (Finset.Subset.trans (Finset.subset_insert p T) hTS))
    exact (hcont_sum S Finset.Subset.rfl).congr fun θ hθ ↦
      coCircularPotential_eq_sum_invChordKernel α m (hK_sub hθ)
  obtain ⟨θ₀, hθ₀_K, hθ₀_min⟩ := hK_compact.exists_isMinOn ⟨θ_reg, hreg_K⟩ hU_cont
  refine ⟨θ₀, hK_sub hθ₀_K, fun θ hθ ↦ ?_⟩
  by_cases hθ_K : θ ∈ K
  · exact hθ₀_min hθ_K
  · have hθ₀_lt_B : coCircularPotential α m θ₀ < B :=
      lt_of_le_of_lt (hθ₀_min hreg_K) (by dsimp only [B]; linarith)
    suffices hB_le : B ≤ coCircularPotential α m θ from le_of_lt (hθ₀_lt_B.trans_le hB_le)
    have hex_pair : ∃ a b : Fin (m' + 1), a < b ∧ chordDist (θ a) (θ b) < δ := by
      have hlast : θ (Fin.last m') = 2 * Real.pi :=
        (mem_angularSimplex_iff.mp hθ).2.2 (by omega)
      by_cases h0 : δ ≤ θ 0
      · have hnot_step : ¬ ∀ i : Fin m', δ ≤ θ i.succ - θ i.castSucc :=
          fun hs ↦ hθ_K ⟨h0, hs, hlast⟩
        push Not at hnot_step
        obtain ⟨i, hi⟩ := hnot_step
        refine ⟨i.castSucc, i.succ, Fin.castSucc_lt_succ, ?_⟩
        have hmem := sub_mem_Ioo_of_mem_angularSimplex hθ (Fin.castSucc_lt_succ (i := i))
        rw [chordDist_eq_two_mul_sin_of_le (by linarith [hmem.1]) hmem.2.le]
        have hsin := sin_le_self_of_nonneg (x := (θ i.succ - θ i.castSucc) / 2)
          (by linarith [hmem.1])
        linarith
      · push Not at h0
        have hab : (0 : Fin (m' + 1)) < Fin.last m' := Fin.mk_lt_mk.mpr hm'_pos
        refine ⟨0, Fin.last m', hab, ?_⟩
        have ha_pos := pos_of_mem_angularSimplex hθ 0
        have hmem := sub_mem_Ioo_of_mem_angularSimplex hθ hab
        rw [chordDist_eq_two_mul_sin_of_le (by linarith [hmem.1]) hmem.2.le, hlast,
          show (2 * Real.pi - θ 0) / 2 = Real.pi - θ 0 / 2 by ring, Real.sin_pi_sub]
        have hsin := sin_le_self_of_nonneg (x := θ 0 / 2) (by linarith)
        linarith
    obtain ⟨a, b, hab, hd_lt⟩ := hex_pair
    have hd_pos := chordDist_pos_of_mem_angularSimplex hθ hab.ne
    have hrpow_lt : chordDist (θ a) (θ b) ^ α < δ ^ α :=
      Real.rpow_lt_rpow hd_pos.le hd_lt hα
    have hterm_ge : B ≤ m a * m b / chordDist (θ a) (θ b) ^ α := calc
      B ≤ m_min ^ 2 / δ ^ α := hB_le_δ
      _ ≤ m_min ^ 2 / chordDist (θ a) (θ b) ^ α :=
        div_le_div_of_nonneg_left (sq_nonneg m_min) (Real.rpow_pos_of_pos hd_pos α) hrpow_lt.le
      _ ≤ m a * m b / chordDist (θ a) (θ b) ^ α := by
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le α)
        rw [sq]
        exact mul_le_mul (hm_min_le a) (hm_min_le b) hm_min_pos.le (hm a).le
    rw [coCircularPotential_def]
    exact hterm_ge.trans (Finset.single_le_sum
      (f := fun p : Fin (m' + 1) × Fin (m' + 1) ↦ m p.1 * m p.2 / chordDist (θ p.1) (θ p.2) ^ α)
      (fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le)
        (Real.rpow_nonneg (chordDist_nonneg _ _) α))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))

private lemma update_mem_angularSimplex_of_mem_Ioo {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ angularSimplex n) {k : Fin n} (hk : k.val + 1 < n) {t : ℝ}
    (ht_lo : (if h0 : k.val = 0 then 0 else θ ⟨k.val - 1, by omega⟩) < t)
    (ht_hi : t < θ ⟨k.val + 1, hk⟩) :
    Function.update θ k t ∈ angularSimplex n := by
  have ht_pos : 0 < t := by
    split_ifs at ht_lo with h0
    · exact ht_lo
    · exact (pos_of_mem_angularSimplex hθ ⟨k.val - 1, by omega⟩).trans ht_lo
  rw [mem_angularSimplex_iff]
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun hn ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp [ht_pos]
    · simp [Function.update_of_ne hjk, pos_of_mem_angularSimplex hθ j]
  · by_cases hik : i = k
    · subst hik
      have hj_ne : j ≠ i := hij.ne'
      simp only [Function.update_self, Function.update_of_ne hj_ne]
      exact ht_hi.trans_le ((strictMono_of_mem_angularSimplex hθ).monotone
        (Fin.mk_le_mk.mpr (by omega)))
    · by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_of_ne hik, Function.update_self]
        have hj_nz : j.val ≠ 0 := by omega
        rw [dite_eq_right hj_nz] at ht_lo
        exact ((strictMono_of_mem_angularSimplex hθ).monotone
          (Fin.mk_le_mk.mpr (by omega))).trans_lt ht_lo
      · simp only [Function.update_of_ne hik, Function.update_of_ne hjk]
        exact strictMono_of_mem_angularSimplex hθ hij
  · have hlast_ne : (⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ : Fin n) ≠ k :=
      Fin.ne_of_val_ne (by simp; omega)
    rw [Function.update_of_ne hlast_ne, (mem_angularSimplex_iff.mp hθ).2.2 hn]

private lemma angularPartial_eq_zero_of_isMinOn {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (m : Fin n → ℝ)
    {θ₀ : Fin n → ℝ} (hθ₀ : θ₀ ∈ angularSimplex n)
    (hmin : ∀ θ ∈ angularSimplex n, coCircularPotential α m θ₀ ≤ coCircularPotential α m θ) :
    ∀ k, coCircularAngularPartial α m θ₀ k = 0 := by
  have hnonlast : ∀ (k : Fin n), k.val + 1 < n → coCircularAngularPartial α m θ₀ k = 0 := by
    intro k hk
    let L : ℝ := if h0 : k.val = 0 then 0 else θ₀ ⟨k.val - 1, by omega⟩
    let U : ℝ := θ₀ ⟨k.val + 1, hk⟩
    have hL : L < θ₀ k := by
      dsimp only [L]; split_ifs with h0
      · exact pos_of_mem_angularSimplex hθ₀ k
      · exact strictMono_of_mem_angularSimplex hθ₀ (Fin.mk_lt_mk.mpr (by omega))
    have hU : θ₀ k < U := strictMono_of_mem_angularSimplex hθ₀ (Fin.mk_lt_mk.mpr (by omega))
    have hloc : IsLocalMin (fun t ↦ coCircularPotential α m (Function.update θ₀ k t)) (θ₀ k) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hL hU) fun t ht ↦ ?_
      simpa only [Function.update_eq_self] using
        hmin (Function.update θ₀ k t) (update_mem_angularSimplex_of_mem_Ioo hθ₀ hk ht.1 ht.2)
    exact hloc.hasDerivAt_eq_zero
      (hasDerivAt_coCircularPotential_angle_of_mem_angularSimplex α m hθ₀ k)
  let last : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
  have hlast : coCircularAngularPartial α m θ₀ last = 0 := by
    have hsum := sum_coCircularAngularPartial_eq_zero α m θ₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at hsum
    have herase : ∑ j ∈ Finset.univ.erase last, coCircularAngularPartial α m θ₀ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_val : j.val ≠ n - 1 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        exact hnonlast j (by omega)
    linarith
  intro k
  by_cases hk : k.val + 1 < n
  · exact hnonlast k hk
  · rw [show k = last from Fin.ext (by simp [last]; omega)]
    exact hlast

private lemma sum_add_swap_filter_lt_crit {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (F p.1 p.2 + F p.2 p.1) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, F a b := by
  rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin n × Fin n, if p.1 < p.2 then F p.2 p.1 else 0) =
      ∑ p : Fin n × Fin n, if p.2 < p.1 then F p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  have htrich : (∑ x : Fin n × Fin n,
      ((if x.1 < x.2 then F x.1 x.2 else 0) + if x.2 < x.1 then F x.1 x.2 else 0)) =
      ∑ x : Fin n × Fin n, if x.1 ≠ x.2 then F x.1 x.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
    · simp [heq]
    · simp [hgt, lt_asymm hgt, ne_of_gt hgt]
  rw [htrich, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp [ne_comm]) (fun _ _ ↦ rfl)

private lemma hasDerivAt_coCircularPotential_line {n : ℕ} (α : ℝ) (m : Fin n → ℝ)
    {θ₁ : Fin n → ℝ} (hθ₁ : θ₁ ∈ angularSimplex n) (δ : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ coCircularPotential α m (θ₁ + t • δ))
      (∑ k, coCircularAngularPartial α m θ₁ k * δ k) 0 := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let U : Set (Fin n → ℝ) :=
    ⋂ p ∈ S, {y : Fin n → ℝ | y p.2 - y p.1 ∈ Set.Ioo 0 (2 * Real.pi)}
  have hU_open : IsOpen U := isOpen_biInter_finset fun p _ ↦
    isOpen_Ioo.preimage ((continuous_apply p.2).sub (continuous_apply p.1))
  have hθ₁_U : θ₁ ∈ U := Set.mem_iInter₂.mpr fun p hp ↦
    sub_mem_Ioo_of_mem_angularSimplex hθ₁ (Finset.mem_filter.mp hp).2
  have hγ_cont : Continuous (fun t : ℝ ↦ θ₁ + t • δ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun t : ℝ ↦ coCircularPotential α m (θ₁ + t • δ)) =ᶠ[nhds 0]
      fun t : ℝ ↦ ∑ p ∈ S,
        m p.1 * m p.2 * invChordKernel α ((θ₁ p.2 - θ₁ p.1) + t * (δ p.2 - δ p.1)) := by
    have hmem_ev : ∀ᶠ t : ℝ in nhds 0, θ₁ + t • δ ∈ U :=
      hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by simpa using hθ₁_U))
    refine hmem_ev.mono fun t ht ↦ ?_
    dsimp only
    rw [coCircularPotential_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem : (θ₁ + t • δ) p.2 - (θ₁ + t • δ) p.1 ∈ Set.Ioo 0 (2 * Real.pi) :=
      (Set.mem_iInter₂.mp ht) p hp
    have hcd : chordDist ((θ₁ + t • δ) p.1) ((θ₁ + t • δ) p.2) =
        2 * Real.sin (((θ₁ + t • δ) p.2 - (θ₁ + t • δ) p.1) / 2) :=
      chordDist_eq_two_mul_sin_of_le (by linarith [hp_mem.1]) hp_mem.2.le
    have hlin : (θ₁ + t • δ) p.2 - (θ₁ + t • δ) p.1 =
        (θ₁ p.2 - θ₁ p.1) + t * (δ p.2 - δ p.1) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcd, div_eq_mul_inv, ← Real.rpow_neg (two_mul_sin_div_two_pos hp_mem).le, hlin]
    rfl
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ p ∈ S,
        m p.1 * m p.2 * invChordKernel α ((θ₁ p.2 - θ₁ p.1) + t * (δ p.2 - δ p.1)))
      (∑ p ∈ S, m p.1 * m p.2 *
        (invChordKernelDeriv α (θ₁ p.2 - θ₁ p.1) * (δ p.2 - δ p.1))) 0 := by
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmem := sub_mem_Ioo_of_mem_angularSimplex hθ₁ hp_lt
    have haff : HasDerivAt (fun t : ℝ ↦ (θ₁ p.2 - θ₁ p.1) + t * (δ p.2 - δ p.1))
        (δ p.2 - δ p.1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (δ p.2 - δ p.1)).const_add (θ₁ p.2 - θ₁ p.1)
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ invChordKernel α ((θ₁ p.2 - θ₁ p.1) + t * (δ p.2 - δ p.1)))
        (invChordKernelDeriv α (θ₁ p.2 - θ₁ p.1) * (δ p.2 - δ p.1)) 0 := by
      simpa [Function.comp_def] using
        (hasDerivAt_invChordKernel α (by simpa using hmem)).comp (0 : ℝ) haff
    exact hcomp.const_mul (m p.1 * m p.2)
  refine (hd_sum.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsum_target : (∑ k, coCircularAngularPartial α m θ₁ k * δ k) =
      ∑ k, ∑ j ∈ Finset.univ.erase k,
        α * m k * (m j * Real.sin (θ₁ j - θ₁ k) / chordDist (θ₁ j) (θ₁ k) ^ (α + 2)) * δ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coCircularAngularPartial_def, Finset.mul_sum, Finset.sum_mul]
  rw [hsum_target, ← sum_add_swap_filter_lt_crit
    (fun k j ↦ α * m k * (m j * Real.sin (θ₁ j - θ₁ k) / chordDist (θ₁ j) (θ₁ k) ^ (α + 2)) * δ k)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hmem := sub_mem_Ioo_of_mem_angularSimplex hθ₁ hp_lt
  set φ := θ₁ p.2 - θ₁ p.1
  set s := 2 * Real.sin (φ / 2)
  have hs_pos : 0 < s := two_mul_sin_div_two_pos hmem
  have hcd1 : chordDist (θ₁ p.2) (θ₁ p.1) = s := by
    rw [chordDist_comm]
    exact chordDist_eq_two_mul_sin_of_le (by linarith [hmem.1]) hmem.2.le
  have hcd2 : chordDist (θ₁ p.1) (θ₁ p.2) = s := by rw [chordDist_comm, hcd1]
  have hsin_rev : Real.sin (θ₁ p.1 - θ₁ p.2) = -Real.sin φ := by
    rw [show θ₁ p.1 - θ₁ p.2 = -φ by dsimp [φ]; ring, Real.sin_neg]
  have hsin_two : Real.sin φ = s * Real.cos (φ / 2) := by
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
  have hrpow_rel : s ^ (-α - 1) = s / s ^ (α + 2) := by
    have h1 : s ^ (-α - 1) = s ^ (-(α + 2)) * s := by
      rw [show -α - 1 = -(α + 2) + 1 by ring, Real.rpow_add_one hs_pos.ne']
    rw [h1, Real.rpow_neg hs_pos.le, mul_comm, div_eq_mul_inv]
  have hkern : invChordKernelDeriv α φ = -α * Real.sin φ / s ^ (α + 2) := by
    change -α * s ^ (-α - 1) * Real.cos (φ / 2) = -α * Real.sin φ / s ^ (α + 2)
    rw [hrpow_rel, hsin_two]; ring
  rw [hkern, hcd1, hcd2, hsin_rev]
  ring

private lemma potential_lt_of_angularPartial_eq_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ₁ θ₂ : Fin n → ℝ}
    (hθ₁ : θ₁ ∈ angularSimplex n) (hcrit : ∀ k, coCircularAngularPartial α m θ₁ k = 0)
    (hθ₂ : θ₂ ∈ angularSimplex n) (hne : θ₂ ≠ θ₁) :
    coCircularPotential α m θ₁ < coCircularPotential α m θ₂ := by
  by_contra hle
  push Not at hle
  let Φ : ℝ → ℝ := fun t ↦ coCircularPotential α m ((1 - t) • θ₁ + t • θ₂)
  have hΦ_eq : Φ = fun t ↦ coCircularPotential α m (θ₁ + t • (θ₂ - θ₁)) :=
    funext fun t ↦ congrArg (coCircularPotential α m) (funext fun k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)
  have hd0 : HasDerivAt Φ 0 0 := by
    rw [hΦ_eq]
    refine (hasDerivAt_coCircularPotential_line α m hθ₁ (θ₂ - θ₁)).congr_deriv ?_
    simp [hcrit]
  have hΦ0 : Φ 0 = coCircularPotential α m θ₁ := by simp [Φ]
  have hΦ1 : Φ 1 = coCircularPotential α m θ₂ := by simp [Φ]
  have hsc := strictConvexOn_coCircularPotential hn hα hm
  have hhalf_lt : Φ (1 / 2) < Φ 0 := by
    have hmid : Φ (1 / 2) < (1 / 2) * Φ 0 + (1 / 2) * Φ 1 := by
      rw [hΦ0, hΦ1]
      have hconv_half : coCircularPotential α m ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) <
          (1 / 2) * coCircularPotential α m θ₁ + (1 / 2) * coCircularPotential α m θ₂ :=
        hsc.2 hθ₁ hθ₂ hne.symm (by norm_num) (by norm_num) (by norm_num)
      dsimp only [Φ]
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    linarith
  have hslope_le : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      slope Φ 0 t ≤ 2 * (Φ (1 / 2) - Φ 0) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ ?_
    have hmid_mem : (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ ∈ angularSimplex n :=
      (convex_angularSimplex n) hθ₁ hθ₂ (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 - t) • θ₁ + t • θ₂ =
        (1 - 2 * t) • θ₁ + (2 * t) • ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hconv_t : Φ t ≤ (1 - 2 * t) * Φ 0 + (2 * t) * Φ (1 / 2) := by
      dsimp only [Φ]
      rw [hcomb, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, zero_smul, add_zero, sub_zero,
        one_smul]
      exact hsc.convexOn.2 hθ₁ hmid_mem (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
    rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
    linarith
  have htend : Filter.Tendsto (slope Φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hd0.hasDerivWithinAt
  have h0_le : 0 ≤ 2 * (Φ (1 / 2) - Φ 0) := le_of_tendsto htend hslope_le
  linarith

/-- **Cors–Hall–Roberts angular critical-point uniqueness**: for any $n \ge 1$, $\alpha > 0$, and
positive mass vector $m : \mathrm{Fin}\, n \to \mathbb{R}$, there exists a unique angle vector
$\theta \in \mathcal{K}_0$ satisfying $\frac{\partial U_\alpha}{\partial \theta_k} = 0$ for all
$k$. -/
theorem existsUnique_angularSimplex_criticalPoint {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) :
    ∃! θ : Fin n → ℝ, θ ∈ angularSimplex n ∧ ∀ k, coCircularAngularPartial α m θ k = 0 := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_isMinOn_coCircularPotential hn hα hm
  have hcrit₀ := angularPartial_eq_zero_of_isMinOn hn α m hθ₀ hmin
  refine ⟨θ₀, ⟨hθ₀, hcrit₀⟩, fun θ ⟨hθ, hcrit⟩ ↦ ?_⟩
  by_contra hne
  have hlt1 := potential_lt_of_angularPartial_eq_zero hn hα hm hθ₀ hcrit₀ hθ hne
  have hlt2 := potential_lt_of_angularPartial_eq_zero hn hα hm hθ hcrit hθ₀ (Ne.symm hne)
  exact lt_asymm hlt1 hlt2

/-- The unique Cors–Hall–Roberts angular minimizer $\theta_{\mathbf{m}} \in \mathcal{K}_0$
satisfying $\frac{\partial U_\alpha}{\partial \theta_k}(\mathbf{m}, \theta_{\mathbf{m}}) = 0$ for
all $k$. -/
noncomputable def coCircularMinAngles {n : ℕ} (α : ℝ) (m : Fin n → ℝ) : Fin n → ℝ :=
  Classical.epsilon fun θ ↦ θ ∈ angularSimplex n ∧ ∀ k, coCircularAngularPartial α m θ k = 0

theorem coCircularMinAngles_def {n : ℕ} (α : ℝ) (m : Fin n → ℝ) :
    coCircularMinAngles α m =
      Classical.epsilon fun θ ↦
        θ ∈ angularSimplex n ∧ ∀ k, coCircularAngularPartial α m θ k = 0 := by rfl

/-- For $n \ge 1$, $\alpha > 0$, and positive masses $m$, `coCircularMinAngles α m` lies in
`angularSimplex n`. -/
theorem coCircularMinAngles_mem_angularSimplex {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) :
    coCircularMinAngles α m ∈ angularSimplex n :=
  (Classical.epsilon_spec (existsUnique_angularSimplex_criticalPoint hn hα hm).exists).1

/-- For $n \ge 1$, $\alpha > 0$, and positive masses $m$, all angular partial derivatives vanish at
`coCircularMinAngles α m`. -/
@[simp, grind =]
theorem coCircularAngularPartial_coCircularMinAngles {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (k : Fin n) :
    coCircularAngularPartial α m (coCircularMinAngles α m) k = 0 :=
  (Classical.epsilon_spec (existsUnique_angularSimplex_criticalPoint hn hα hm).exists).2 k

/-- Uniqueness of `coCircularMinAngles α m` among angular critical points in `angularSimplex n`. -/
theorem eq_coCircularMinAngles_of_angularPartial_eq_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    (hcrit : ∀ k, coCircularAngularPartial α m θ k = 0) :
    θ = coCircularMinAngles α m :=
  (existsUnique_angularSimplex_criticalPoint hn hα hm).unique ⟨hθ, hcrit⟩
    ⟨coCircularMinAngles_mem_angularSimplex hn hα hm,
      coCircularAngularPartial_coCircularMinAngles hn hα hm⟩

/-- Every pair $(m, \theta) \in \mathcal{CC}_0$ ($n \ge 1$, $\alpha > 0$) has $\theta =
\theta_{\mathbf{m}}$. -/
theorem eq_coCircularMinAngles_of_mem_centeredCoCircularConfigSet {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) {m θ : Fin n → ℝ}
    (hmem : (m, θ) ∈ centeredCoCircularConfigSet α n) :
    θ = coCircularMinAngles α m := by
  obtain ⟨hm, hθ, hang, _⟩ := mem_centeredCoCircularConfigSet_iff.mp hmem
  exact eq_coCircularMinAngles_of_angularPartial_eq_zero hn hα hm hθ hang

/-- Global minimality of `coCircularMinAngles α m` on `angularSimplex n`:
$U_\alpha(\mathbf{m}, \theta_{\mathbf{m}}) \le U_\alpha(\mathbf{m}, \theta)$ for every $\theta \in
\mathcal{K}_0$. -/
theorem coCircularPotential_coCircularMinAngles_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) :
    coCircularPotential α m (coCircularMinAngles α m) ≤ coCircularPotential α m θ := by
  by_cases hne : θ = coCircularMinAngles α m
  · rw [hne]
  · exact (potential_lt_of_angularPartial_eq_zero hn hα hm
      (coCircularMinAngles_mem_angularSimplex hn hα hm)
      (coCircularAngularPartial_coCircularMinAngles hn hα hm) hθ hne).le

/-- Strict global minimality of `coCircularMinAngles α m` on `angularSimplex n` away from
$\theta_{\mathbf{m}}$. -/
theorem coCircularPotential_coCircularMinAngles_lt_of_ne {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n)
    (hne : θ ≠ coCircularMinAngles α m) :
    coCircularPotential α m (coCircularMinAngles α m) < coCircularPotential α m θ :=
  potential_lt_of_angularPartial_eq_zero hn hα hm
    (coCircularMinAngles_mem_angularSimplex hn hα hm)
    (coCircularAngularPartial_coCircularMinAngles hn hα hm) hθ hne

/-! ### Dihedral symmetry of $\theta_{\mathbf{m}}$, quadratic expansion, and Wang's criterion -/

/-- **Dihedral symmetry of $\mathcal{CC}_0$ at $\theta_{\mathbf{m}}$**: if
$(\mathbf{m}, \theta_{\mathbf{m}}) \in \mathcal{CC}_0$ and $\alpha > 0$, then
$(g \mathbf{m}, \hat{g} \theta_{\mathbf{m}}) \in \mathcal{CC}_0$ for every $g \in D_n$. -/
theorem dihedral_mem_centeredCoCircularConfigSet {n : ℕ} {α : ℝ} {m : Fin n → ℝ}
    (hmem : (m, coCircularMinAngles α m) ∈ centeredCoCircularConfigSet α n) (hα : 0 < α)
    (g : DihedralGroup n) :
    (dihedralMassAction g m, dihedralAngleAction g (coCircularMinAngles α m)) ∈
      centeredCoCircularConfigSet α n :=
  (mem_centeredCoCircularConfigSet_dihedral_iff hα g m (coCircularMinAngles α m)).mpr hmem

/-- **Dihedral equivariance of $\theta_{\mathbf{m}}$**: for $n \ge 1$, $\alpha > 0$,
positive masses $m$, and $g \in D_n$, $\hat{g} \theta_{\mathbf{m}} = \theta_{g \mathbf{m}}$. -/
theorem dihedralAngleAction_coCircularMinAngles {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    dihedralAngleAction g (coCircularMinAngles α m) =
      coCircularMinAngles α (dihedralMassAction g m) := by
  have hm' : ∀ k, 0 < dihedralMassAction g m k := fun k ↦ by
    rw [dihedralMassAction_apply]; exact hm _
  have hθ_m : coCircularMinAngles α m ∈ angularSimplex n :=
    coCircularMinAngles_mem_angularSimplex hn hα hm
  have hgθ_m : dihedralAngleAction g (coCircularMinAngles α m) ∈ angularSimplex n :=
    dihedralAngleAction_mem_angularSimplex g hθ_m
  have hθ_gm : coCircularMinAngles α (dihedralMassAction g m) ∈ angularSimplex n :=
    coCircularMinAngles_mem_angularSimplex hn hα hm'
  have hle : coCircularPotential α (dihedralMassAction g m)
      (dihedralAngleAction g (coCircularMinAngles α m)) ≤
      coCircularPotential α (dihedralMassAction g m)
        (coCircularMinAngles α (dihedralMassAction g m)) := by
    let θ_pull := dihedralAngleAction g⁻¹ (coCircularMinAngles α (dihedralMassAction g m))
    have hθ_pull : θ_pull ∈ angularSimplex n := dihedralAngleAction_mem_angularSimplex g⁻¹ hθ_gm
    have hpush : dihedralAngleAction g θ_pull =
        coCircularMinAngles α (dihedralMassAction g m) := by
      simp [θ_pull, ← dihedralAngleAction_mul]
    calc coCircularPotential α (dihedralMassAction g m)
          (dihedralAngleAction g (coCircularMinAngles α m))
        = coCircularPotential α m (coCircularMinAngles α m) :=
          coCircularPotential_dihedral α g m hθ_m
      _ ≤ coCircularPotential α m θ_pull :=
          coCircularPotential_coCircularMinAngles_le hn hα hm hθ_pull
      _ = coCircularPotential α (dihedralMassAction g m) (dihedralAngleAction g θ_pull) :=
          (coCircularPotential_dihedral α g m hθ_pull).symm
      _ = coCircularPotential α (dihedralMassAction g m)
          (coCircularMinAngles α (dihedralMassAction g m)) := by rw [hpush]
  by_contra hne
  exact not_lt_of_ge hle
    (coCircularPotential_coCircularMinAngles_lt_of_ne hn hα hm' hgθ_m hne)

/-- **Potential invariance at $\theta_{\mathbf{m}}$**:
$U_\alpha(\mathbf{m}, \theta_{\mathbf{m}}) = U_\alpha(g \mathbf{m}, \hat{g} \theta_{\mathbf{m}})$.
-/
theorem coCircularPotential_dihedralMassAction_dihedralAngleAction_coCircularMinAngles {n : ℕ}
    (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    coCircularPotential α m (coCircularMinAngles α m) =
      coCircularPotential α (dihedralMassAction g m)
        (dihedralAngleAction g (coCircularMinAngles α m)) :=
  (coCircularPotential_dihedral α g m (coCircularMinAngles_mem_angularSimplex hn hα hm)).symm

/-- **Variational dihedral inequality**: for $n \ge 1$, $\alpha > 0$, positive masses $m$, and
$g \in D_n$, $U_\alpha(\mathbf{m}, \theta_{\mathbf{m}}) \le U_\alpha(g \mathbf{m},
\theta_{\mathbf{m}})$. -/
theorem coCircularPotential_coCircularMinAngles_le_dihedralMassAction {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) (g : DihedralGroup n) :
    coCircularPotential α m (coCircularMinAngles α m) ≤
      coCircularPotential α (dihedralMassAction g m) (coCircularMinAngles α m) := by
  have hm' : ∀ k, 0 < dihedralMassAction g m k := fun k ↦ by
    rw [dihedralMassAction_apply]; exact hm _
  have hθ_m : coCircularMinAngles α m ∈ angularSimplex n :=
    coCircularMinAngles_mem_angularSimplex hn hα hm
  rw [coCircularPotential_dihedralMassAction_dihedralAngleAction_coCircularMinAngles hn hα hm g,
    dihedralAngleAction_coCircularMinAngles hn hα hm g]
  exact coCircularPotential_coCircularMinAngles_le hn hα hm' hθ_m

/-- **Isotropy inheritance of $\theta_{\mathbf{m}}$**: if $\mathbf{m} = g \mathbf{m}$, then
$\hat{g} \theta_{\mathbf{m}} = \theta_{\mathbf{m}}$. -/
theorem dihedralAngleAction_coCircularMinAngles_of_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {g : DihedralGroup n}
    (heq : m = dihedralMassAction g m) :
    dihedralAngleAction g (coCircularMinAngles α m) = coCircularMinAngles α m := by
  rw [dihedralAngleAction_coCircularMinAngles hn hα hm g, ← heq]

/-- **Quadratic dihedral perturbation identity**: whenever $(m, \theta) \in \mathcal{CC}_0$, every
$g \in D_n$ satisfies $U_\alpha(g \mathbf{m}, \theta) = U_\alpha(\mathbf{m}, \theta) + \frac{1}{2}
(g \mathbf{m} - \mathbf{m})^T H_{\mathbf{m}} (g \mathbf{m} - \mathbf{m})$. -/
theorem coCircularPotential_dihedralMassAction_eq_add_half {n : ℕ} {α : ℝ}
    (g : DihedralGroup n) {m θ : Fin n → ℝ}
    (hmem : (m, θ) ∈ centeredCoCircularConfigSet α n) :
    coCircularPotential α (dihedralMassAction g m) θ =
      coCircularPotential α m θ +
        (1 / 2) * invDistPowQuadForm α θ (dihedralMassAction g m - m) := by
  obtain ⟨_, _, _, lam, hmass⟩ := mem_centeredCoCircularConfigSet_iff.mp hmem
  dsimp only at hmass
  have hadd := coCircularPotential_add_eq α m (dihedralMassAction g m - m) θ
  rw [add_sub_cancel] at hadd
  have hlin_zero : dotProduct (dihedralMassAction g m - m) (invDistPowMatrix α θ *ᵥ m) = 0 := by
    simp only [dotProduct, Pi.sub_apply, invDistPowMatrix_mulVec_apply, hmass]
    rw [← Finset.sum_mul, sum_dihedralMassAction_sub_eq_zero, zero_mul]
  rw [hadd, hlin_zero, add_zero]

/-- **Wang's dihedral criterion at $\theta_{\mathbf{m}}$**: for $n \ge 1$, $\alpha > 0$, and
positive masses $m$, if $(g \mathbf{m} - \mathbf{m})^T H_{\mathbf{m}} (g \mathbf{m} - \mathbf{m}) <
0$ at $\theta_{\mathbf{m}}$ for some $g \in D_n$, then $(\mathbf{m}, \theta_{\mathbf{m}}) \notin
\mathcal{CC}_0$. -/
theorem not_mem_centeredCoCircularConfigSet_coCircularMinAngles_of_quadForm_neg {n : ℕ}
    (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (g : DihedralGroup n)
    (hneg : invDistPowQuadForm α (coCircularMinAngles α m) (dihedralMassAction g m - m) < 0) :
    (m, coCircularMinAngles α m) ∉ centeredCoCircularConfigSet α n := by
  intro hmem
  have hle := coCircularPotential_coCircularMinAngles_le_dihedralMassAction hn hα hm g
  have heq := coCircularPotential_dihedralMassAction_eq_add_half g hmem
  linarith

/-- **Wang's dihedral criterion for arbitrary $\theta$**: for $\alpha > 0$, if there exists
$g \in D_n$ with $(g \mathbf{m} - \mathbf{m})^T H_\theta (g \mathbf{m} - \mathbf{m}) < 0$, then
$(m, \theta) \notin \mathcal{CC}_0$. -/
theorem not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg {n : ℕ} {α : ℝ}
    (hα : 0 < α) {m θ : Fin n → ℝ}
    (hneg : ∃ g : DihedralGroup n, invDistPowQuadForm α θ (dihedralMassAction g m - m) < 0) :
    (m, θ) ∉ centeredCoCircularConfigSet α n := by
  intro hmem
  obtain ⟨g, hg⟩ := hneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invDistPowQuadForm_def, dotProduct] at hg
  · obtain ⟨hm, _, _, _⟩ := mem_centeredCoCircularConfigSet_iff.mp hmem
    have hθ_eq := eq_coCircularMinAngles_of_mem_centeredCoCircularConfigSet hn hα hmem
    subst hθ_eq
    exact not_mem_centeredCoCircularConfigSet_coCircularMinAngles_of_quadForm_neg hn hα hm g hg
      hmem

/-- **Uniform angular-simplex Wang criterion**: if $\alpha > 0$ and for every $\theta \in
\mathcal{K}_0$ there exists $g \in D_n$ such that $(g \mathbf{m} - \mathbf{m})^T H_\theta
(g \mathbf{m} - \mathbf{m}) < 0$, then $(m, \theta) \notin \mathcal{CC}_0$ for every $\theta$. -/
theorem not_mem_centeredCoCircularConfigSet_of_forall_angularSimplex_quadForm_neg {n : ℕ} {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ}
    (hneg : ∀ θ ∈ angularSimplex n, ∃ g : DihedralGroup n,
      invDistPowQuadForm α θ (dihedralMassAction g m - m) < 0)
    (θ : Fin n → ℝ) :
    (m, θ) ∉ centeredCoCircularConfigSet α n := fun hmem ↦
  not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg hα
    (hneg θ (mem_centeredCoCircularConfigSet_iff.mp hmem).2.1) hmem

end Papers.arxiv_2310_20313
