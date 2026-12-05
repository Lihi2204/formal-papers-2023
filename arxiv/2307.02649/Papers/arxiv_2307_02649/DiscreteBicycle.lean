module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02649.DiscreteCircleResonance
public import Papers.arxiv_2307_02649.SmoothDarboux

/-!
# Discrete Bicycle Correspondences and Smooth-to-Discrete Gauge Bridge

Smooth-to-discrete Darboux gauge bridge, discrete arc-length polarisations, quaternionic
cross-ratio transposition, trivial hyperplane-reflection Darboux transforms, the integrable
reduction to discrete bicycle correspondences, and the planar discrete circle in
$\mathbb{C} \subseteq \mathbb{H}$ under standard Lean axioms, formalizing §3.1
and the first part of §3.4 of
Cho, Leschke, and Ogata, *Periodic discrete Darboux transforms* (`arXiv:2307.02649v1`,
lines 940–974 and 1256–1404).

## Main declarations

- `discConnMap_eq_smoothGaugeMap`, `discConnEquiv_eq_smoothGaugeEquiv`.
- `IsDiscreteArcLengthPolarised`, `discDualForm_of_isDiscreteArcLengthPolarised`,
  `quatCrossRatio_swap_middle`, `isDiscreteArcLengthPolarised_of_isHyperplaneReflection`,
  `exists_trivial_discrete_arcLength_darboux`.
- `norm_sub_sq_mul_and_dichotomy_of_arcLength_darboux`, `arcLength_and_norm_of_exists_eq_inv`,
  `norm_sub_sq_eq_inv_of_discrete_bicycle`, `discrete_bicycle_iff`.
- `discComplexCircle`, `discComplexCircle_periodic`,
  `isDiscreteArcLengthPolarised_discComplexCircle`, `discComplexCircle_secondOrderRec_iff`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §3.1
and §3.4: `\label{prop:discFlat}`, and `\label{exam:disc2}` (lines 940–974 and 1256–1404).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Complex MulOpposite Set
open Quaternion (quatI quatJ norm_quatI norm_quatJ star_quatI)
open SimpleGraph (intLineGraph)
open scoped LinearAlgebra.Projectivization Quaternion Real RealInnerProductSpace RightActions

/-! ### 1. Smooth-to-discrete Darboux gauge bridge -/

/-- The discrete gauge-transformed connection operator $\mathrm{d}^\lambda_{ji}$ along an edge with
$m_{ij} \neq 0$ and $x_i \neq x_j$ coincides with the smooth Darboux gauge map $r_\lambda$ of
spectral parameter $m_{ij}$ relating $(x_i, x_j)$. -/
theorem discConnMap_eq_smoothGaugeMap {ι : Type*} (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ])
    {i j : ι} (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j) :
    discConnMap m lam x j i = smoothGaugeMap (m i j) lam (fun _ ↦ x i) (fun _ ↦ x j) 0 := by
  rw [discConnMap_eq_lineProj_add lam hm_ne hx_ne, smoothGaugeMap_def]

/-- Automorphism-level identification of `discConnEquiv` with `smoothGaugeEquiv` at parameter
$\mu = m_{ij}$. -/
theorem discConnEquiv_eq_smoothGaugeEquiv {ι : Type*} {m : ι → ι → ℝ} {lam : ℝ} {x : ι → ℍ[ℝ]}
    {i j : ι} (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) :
    discConnEquiv hm_symm hm_ne hx_ne hlam =
      smoothGaugeEquiv (x := fun _ ↦ x i) (xHat := fun _ ↦ x j) (t := 0) hm_ne hlam hx_ne :=
  LinearEquiv.ext fun v ↦ by
    simpa using LinearMap.congr_fun (discConnMap_eq_smoothGaugeMap m lam x hm_ne hx_ne) v

/-! ### 2. Discrete arc-length polarisation and bicycle correspondence -/

section DiscreteBicycle
variable {ι : Type*} {G : SimpleGraph ι} {m : ι → ι → ℝ} {μ : ℝ} {x xHat : ι → ℍ[ℝ]} {i j : ι}

/-- A discrete polarised curve $x : (I, m^{-1}) \to \mathbb{H}$ is arc-length polarised if
$\|\mathrm{d}x_{ij}\|^2 = m_{ij}^{-1}$ on every edge $(ij)$ of $G$. -/
def IsDiscreteArcLengthPolarised (G : SimpleGraph ι) (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) : Prop :=
  IsDiscretePolarisedCurve G m x ∧ ∀ i j, G.Adj i j → ‖discDiff x i j‖ ^ 2 = (m i j)⁻¹
theorem isDiscreteArcLengthPolarised_def (G : SimpleGraph ι) (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) :
    IsDiscreteArcLengthPolarised G m x =
      (IsDiscretePolarisedCurve G m x ∧ ∀ i j, G.Adj i j → ‖discDiff x i j‖ ^ 2 = (m i j)⁻¹) := by
  rfl
@[simp, grind =] theorem isDiscreteArcLengthPolarised_iff :
    IsDiscreteArcLengthPolarised G m x ↔
      IsDiscretePolarisedCurve G m x ∧ ∀ i j, G.Adj i j → ‖discDiff x i j‖ ^ 2 = (m i j)⁻¹ := by
  rfl
/-- Underlying discrete polarised curve of an arc-length polarised curve. -/
theorem IsDiscreteArcLengthPolarised.isDiscretePolarisedCurve
    (hx : IsDiscreteArcLengthPolarised G m x) : IsDiscretePolarisedCurve G m x := hx.1
/-- Edgewise squared chord-length law $\|\mathrm{d}x_{ij}\|^2 = m_{ij}^{-1}$. -/
theorem IsDiscreteArcLengthPolarised.norm_discDiff_sq
    (hx : IsDiscreteArcLengthPolarised G m x) (hadj : G.Adj i j) :
    ‖discDiff x i j‖ ^ 2 = (m i j)⁻¹ := hx.2 i j hadj
/-- Every edge weight $m_{ij}$ of a discrete arc-length polarised curve is strictly positive. -/
theorem IsDiscreteArcLengthPolarised.weight_pos
    (hx : IsDiscreteArcLengthPolarised G m x) (hadj : G.Adj i j) : 0 < m i j := by
  have hpos : 0 < ‖discDiff x i j‖ ^ 2 := by
    rw [discDiff_apply]; exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx.1.ne_of_adj hadj)))
  exact inv_pos.1 (hx.2 i j hadj ▸ hpos)
/-- On every edge of a discrete arc-length polarised curve, $\mathrm{d}x^d_{ij} =
\overline{\mathrm{d}x_{ij}}$. -/
theorem discDualForm_of_isDiscreteArcLengthPolarised
    (hx : IsDiscreteArcLengthPolarised G m x) (hadj : G.Adj i j) :
    discDualForm m x i j = star (discDiff x i j) := by
  rw [discDualForm_def, inv_eq_norm_sq_inv_smul_star, hx.2 i j hadj, smul_smul,
    mul_inv_cancel₀ (inv_ne_zero (hx.1.weight_ne_zero hadj)), one_smul]

/-- Quaternionic cross-ratio transposition identity
$\mathrm{cr}(a, b, c, d) + \mathrm{cr}(a, c, b, d) = 1$ for $b \neq c$ and $d \neq a$. -/
theorem quatCrossRatio_swap_middle (a b c d : ℍ[ℝ]) (hbc : b ≠ c) (hda : d ≠ a) :
    quatCrossRatio a b c d + quatCrossRatio a c b d = 1 := by
  have hV : b - c ≠ 0 := sub_ne_zero.2 hbc
  rw [quatCrossRatio_def, quatCrossRatio_def, ← add_mul]
  have hnum : (a - b) * (b - c)⁻¹ * (c - d) + (a - c) * (c - b)⁻¹ * (b - d) = d - a := by
    rw [show c - b = -(b - c) by abel, inv_neg, mul_neg, neg_mul,
      show a - c = (a - b) + (b - c) by abel, show b - d = (b - c) + (c - d) by abel,
      add_mul, mul_inv_cancel₀ hV, add_mul, mul_add, one_mul, mul_assoc (a - b) (b - c)⁻¹ (b - c),
      inv_mul_cancel₀ hV, mul_one]; abel
  rw [hnum, mul_inv_cancel₀ (sub_ne_zero.2 hda)]

/-- Any affine Euclidean hyperplane reflection $\hat{x}$ of an arc-length polarised curve $x$
forming a discrete Darboux pair with $\mu \neq 0$ is also arc-length polarised. -/
theorem isDiscreteArcLengthPolarised_of_isHyperplaneReflection
    (hpair : IsDiscreteDarbouxPair G m μ x xHat) (hμ : μ ≠ 0)
    (hx_arc : IsDiscreteArcLengthPolarised G m x) (hrefl : IsHyperplaneReflection x xHat univ) :
    IsDiscreteArcLengthPolarised G m xHat :=
  ⟨hpair.isDiscretePolarisedCurve_right hμ, fun i j hadj ↦ by
    rw [discDiff_apply, norm_sub_eq_of_isHyperplaneReflection hrefl (mem_univ i) (mem_univ j),
      ← discDiff_apply, hx_arc.2 i j hadj]⟩

/-- For $M \ge 2$, `discJkCircle M` is discrete arc-length polarised with constant weight
`discCircleWeight M`. -/
theorem isDiscreteArcLengthPolarised_discJkCircle {M : ℕ} (hM : 2 ≤ M) :
    IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight M) (discJkCircle M) := by
  refine ⟨isDiscretePolarisedCurve_discJkCircle hM, fun i j hadj ↦ ?_⟩
  have hsucc (n : ℤ) : ‖discDiff (discJkCircle M) n (n + 1)‖ ^ 2 = (discCircleWeight M)⁻¹ := by
    have hdiff : discDiff (discJkCircle M) n (n + 1) =
        quatJ * complexToQuat (discCircleRoot M ^ n * (1 - discCircleRoot M)) := by
      rw [discDiff_apply, discJkCircle_def, discJkCircle_def,
        zpow_add_one₀ (discCircleRoot_ne_zero M), ← mul_sub, ← map_sub]; congr 2; ring
    rw [hdiff, norm_mul, norm_quatJ, one_mul, norm_complexToQuat, norm_mul, norm_zpow,
      norm_discCircleRoot, one_zpow, one_mul, discCircleWeight_def, inv_inv]
  rcases (intLineGraph_adj_iff i j).1 hadj with rfl | rfl
  · exact hsucc i
  · rw [discDiff_swap, norm_neg, hsucc j]

/-- Concrete $3$-space trivial reflection witness: `discJkCircle 3` and its reflection
$\hat{x}_n = x_n + \mathbf{i}$ across $\langle q, \mathbf{i}\rangle = \frac{1}{2}$ in
$\mathrm{Im}\,\mathbb{H}$ are both arc-length polarised and form a discrete Darboux pair at
$\mu = -1$, while $\|\hat{x}_n - x_n\|^2 = 1 \neq \mu^{-1}$. -/
theorem exists_trivial_discrete_arcLength_darboux :
    let x := discJkCircle 3
    let xHat := fun n ↦ discJkCircle 3 n + quatI
    let m : ℤ → ℤ → ℝ := fun _ _ ↦ discCircleWeight 3
    (∀ n, x n ∈ pureQuat) ∧ (∀ n, xHat n ∈ pureQuat) ∧
      IsDiscreteArcLengthPolarised intLineGraph m x ∧
      IsDiscreteArcLengthPolarised intLineGraph m xHat ∧
      IsDiscreteDarbouxPair intLineGraph m (-1) x xHat ∧
      IsHyperplaneReflection x xHat univ ∧
      ∀ n, ‖xHat n - x n‖ ^ 2 ≠ (-1 : ℝ)⁻¹ := by
  intro x xHat m; have hM2 : 2 ≤ 3 := by decide
  have hx_jk (n : ℤ) : x n ∈ jkPlane := (discJkCircle_mem_jkPlane_and_norm 3 n).1
  have hx_pure (n : ℤ) : x n ∈ pureQuat := jkPlane_le_pureQuat (hx_jk n)
  have hxHat_pure (n : ℤ) : xHat n ∈ pureQuat :=
    Submodule.add_mem pureQuat (hx_pure n) quatI_mem_pureQuat
  have hx_arc : IsDiscreteArcLengthPolarised intLineGraph m x :=
    isDiscreteArcLengthPolarised_discJkCircle hM2
  have horth_jk {q : ℍ[ℝ]} (hq : q ∈ jkPlane) : ⟪q, quatI⟫ = 0 := by
    obtain ⟨hre, himI⟩ := (mem_jkPlane_iff q).1 hq
    rw [inner_eq_re_mul_star, star_quatI, mul_neg, Quaternion.re_neg, Quaternion.re_mul]
    simp [hre, himI]
  have hrefl : IsHyperplaneReflection x xHat univ :=
    isHyperplaneReflection_iff.2 ⟨quatI, 1 / 2, norm_quatI, fun n _ ↦ by
      rw [horth_jk (hx_jk n), show (2 * (0 - (1 / 2 : ℝ)) : ℝ) = -1 by norm_num, neg_one_smul,
        sub_neg_eq_add]⟩
  have hpair : IsDiscreteDarbouxPair intLineGraph m (-1) x xHat := by
    refine isDiscreteDarbouxPair_iff_riccati.2 ⟨hx_arc.1, fun n ↦ by simp [xHat, x],
      fun _ _ _ ↦ by linarith [discCircleWeight_pos hM2], fun i j hadj ↦ ?_⟩
    have hd_jk : discDiff x i j ∈ jkPlane := by
      rw [discDiff_apply]; exact Submodule.sub_mem jkPlane (hx_jk i) (hx_jk j)
    have hdin : ⟪quatI, discDiff x i j⟫ = 0 := by rw [real_inner_comm, horth_jk hd_jk]
    rw [discDualForm_of_isDiscreteArcLengthPolarised hx_arc hadj,
      show xHat j - x j = quatI by simp [xHat, x], show xHat i - x i = quatI by simp [xHat, x],
      mul_star_mul_self quatI (discDiff x i j), hdin, mul_zero, zero_smul, zero_sub, norm_quatI,
      one_pow, one_smul, neg_one_smul, neg_neg]
    simp [discDiff_apply, xHat, x]
  exact ⟨hx_pure, hxHat_pure, hx_arc,
    isDiscreteArcLengthPolarised_of_isHyperplaneReflection hpair (by norm_num) hx_arc hrefl,
    hpair, hrefl, fun n ↦ by simp [xHat, x]; norm_num⟩

private lemma norm_one_add_smul_star_mul_sq (μ : ℝ) (d T : ℍ[ℝ]) :
    ‖(1 : ℍ[ℝ]) + μ • (star d * T)‖ ^ 2 = 1 + 2 * μ * ⟪T, d⟫ + μ ^ 2 * ‖d‖ ^ 2 * ‖T‖ ^ 2 := by
  have hin : ⟪(1 : ℍ[ℝ]), μ • (star d * T)⟫ = μ * ⟪T, d⟫ := by
    rw [real_inner_smul_right, inner_eq_re_mul_star, one_mul, star_mul, star_star,
      re_star_mul_eq_inner]
  rw [norm_add_sq_real, norm_one, one_pow, hin, norm_smul, Real.norm_eq_abs, norm_mul, norm_star,
    mul_pow, mul_pow, sq_abs]; ring

private lemma riccati_factor_adj (hpair : IsDiscreteDarbouxPair G m μ x xHat)
    (hx_arc : IsDiscreteArcLengthPolarised G m x) (hadj : G.Adj i j) :
    (xHat j - x j) * ((1 : ℍ[ℝ]) + μ • (star (discDiff x i j) * (xHat i - x i))) =
      (xHat i - x i) + discDiff x i j := by
  have hric := hpair.discDiff_eq hadj
  rw [discDualForm_of_isDiscreteArcLengthPolarised hx_arc hadj, discDiff_apply xHat] at hric
  rw [mul_add, mul_one, Algebra.mul_smul_comm, ← mul_assoc, ← hric, discDiff_apply]; abel

private lemma edge_arcLength_darboux_core (hpair : IsDiscreteDarbouxPair G m μ x xHat)
    (hx_arc : IsDiscreteArcLengthPolarised G m x)
    (hxHat_arc : IsDiscreteArcLengthPolarised G m xHat) (hadj : G.Adj i j) :
    μ ≠ 0 ∧ μ ^ 2 * (‖xHat i - x i‖ ^ 2 * ‖xHat j - x j‖ ^ 2) = 1 ∧
      ‖xHat j - x j‖ ^ 2 - ‖xHat i - x i‖ ^ 2 =
        2 * (1 - μ * ‖xHat j - x j‖ ^ 2) * ⟪xHat i - x i, discDiff x i j⟫ := by
  set Ti := xHat i - x i; set Tj := xHat j - x j; set d := discDiff x i j
  have hm_inv_pos : 0 < (m i j)⁻¹ := inv_pos.2 (hx_arc.weight_pos hadj)
  have hric := hpair.discDiff_eq hadj
  rw [discDualForm_of_isDiscreteArcLengthPolarised hx_arc hadj] at hric
  have hsq : (m i j)⁻¹ = μ ^ 2 * (‖Ti‖ ^ 2 * ‖Tj‖ ^ 2) * (m i j)⁻¹ := by
    calc (m i j)⁻¹ = ‖discDiff xHat i j‖ ^ 2 := (hxHat_arc.2 i j hadj).symm
      _ = ‖μ • (Tj * star d * Ti)‖ ^ 2 := by rw [hric]
      _ = μ ^ 2 * (‖Tj‖ ^ 2 * ‖d‖ ^ 2 * ‖Ti‖ ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_mul, norm_star, mul_pow, mul_pow,
            mul_pow, sq_abs]
      _ = μ ^ 2 * (‖Ti‖ ^ 2 * ‖Tj‖ ^ 2) * (m i j)⁻¹ := by rw [hx_arc.2 i j hadj]; ring
  have hprod : μ ^ 2 * (‖Ti‖ ^ 2 * ‖Tj‖ ^ 2) = 1 :=
    mul_right_cancel₀ hm_inv_pos.ne' (by linarith)
  have hμ : μ ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hfac := congrArg (fun q ↦ ‖q‖ ^ 2) (riccati_factor_adj hpair hx_arc hadj)
  rw [norm_mul, mul_pow, norm_one_add_smul_star_mul_sq, norm_add_sq_real] at hfac
  exact ⟨hμ, hprod, by linear_combination hfac - ‖d‖ ^ 2 * hprod⟩

/-- Edgewise isosceles-trapezoid identities for a discrete Darboux pair of arc-length polarised
curves: $\mu \neq 0$, $\|T_i\|^2 \|T_j\|^2 = \mu^{-2}$, and either $\|T_i\|^2 = \|T_j\|^2$ or
$\|\hat{x}_i - x_j\|^2 = \|\hat{x}_j - x_i\|^2$. -/
theorem norm_sub_sq_mul_and_dichotomy_of_arcLength_darboux
    (hpair : IsDiscreteDarbouxPair G m μ x xHat)
    (hx_arc : IsDiscreteArcLengthPolarised G m x)
    (hxHat_arc : IsDiscreteArcLengthPolarised G m xHat) (hadj : G.Adj i j) :
    μ ≠ 0 ∧ ‖xHat i - x i‖ ^ 2 * ‖xHat j - x j‖ ^ 2 = (μ ^ 2)⁻¹ ∧
      (‖xHat i - x i‖ ^ 2 = ‖xHat j - x j‖ ^ 2 ∨
        ‖xHat i - x j‖ ^ 2 = ‖xHat j - x i‖ ^ 2) := by
  obtain ⟨hμ, hprod, _⟩ := edge_arcLength_darboux_core hpair hx_arc hxHat_arc hadj
  refine ⟨hμ, eq_inv_of_mul_eq_one_right hprod, ?_⟩
  by_cases heq : ‖xHat i - x i‖ ^ 2 = ‖xHat j - x j‖ ^ 2
  · exact Or.inl heq
  · right
    have hdiag {a b : ι} (hab : G.Adj a b) (hne : ‖xHat a - x a‖ ^ 2 ≠ ‖xHat b - x b‖ ^ 2) :
        ‖xHat a - x b‖ ^ 2 = ‖discDiff x a b‖ ^ 2 - μ⁻¹ := by
      obtain ⟨_, hp, hd⟩ := edge_arcLength_darboux_core hpair hx_arc hxHat_arc hab
      have h1mb : 1 - μ * ‖xHat b - x b‖ ^ 2 ≠ 0 := fun hz ↦ hne <| by
        rw [hz, mul_zero, zero_mul] at hd; linarith
      have hlin : (1 - μ * ‖xHat b - x b‖ ^ 2) *
          (2 * μ * ⟪xHat a - x a, discDiff x a b⟫ + 1 + μ * ‖xHat a - x a‖ ^ 2) = 0 := by
        linear_combination μ * hd.symm - hp
      have hin : 2 * ⟪xHat a - x a, discDiff x a b⟫ = -‖xHat a - x a‖ ^ 2 - μ⁻¹ := by
        have h0 := (mul_eq_zero.1 hlin).resolve_left h1mb
        refine mul_left_cancel₀ hμ ?_
        calc μ * (2 * ⟪xHat a - x a, discDiff x a b⟫)
            = -(1 + μ * ‖xHat a - x a‖ ^ 2) := by linarith
          _ = μ * (-‖xHat a - x a‖ ^ 2 - μ⁻¹) := by field_simp [hμ]; ring
      rw [show xHat a - x b = (xHat a - x a) + discDiff x a b by simp [discDiff_apply],
        norm_add_sq_real, hin]; ring
    rw [hdiag hadj heq, hdiag hadj.symm (Ne.symm heq), discDiff_swap x i j, norm_neg]

private lemma propagate_connected (hG : G.Connected) {P : ι → Prop}
    (hstep : ∀ {a b}, G.Adj a b → P a → P b) {i₀ : ι} (hi₀ : P i₀) (i : ι) : P i := by
  induction (G.reachable_iff_reflTransGen i₀ i).1 (hG i₀ i) with
  | refl => exact hi₀
  | tail _ hadj ih => exact hstep hadj ih

/-- Converse direction of Theorem 3.13: if a discrete Darboux pair
$(x, \hat{x})$ on a connected graph $G$ with arc-length polarised $x$ satisfies
$\|\hat{x}_{i_0} - x_{i_0}\|^2 = \mu^{-1}$ at some vertex $i_0$, then $\mu > 0$,
$\|\hat{x}_i - x_i\|^2 = \mu^{-1}$ everywhere, and $\hat{x}$ is discrete arc-length polarised. -/
theorem arcLength_and_norm_of_exists_eq_inv (hG : G.Connected)
    (hpair : IsDiscreteDarbouxPair G m μ x xHat) (hx_arc : IsDiscreteArcLengthPolarised G m x)
    (hex : ∃ i₀ : ι, ‖xHat i₀ - x i₀‖ ^ 2 = μ⁻¹) :
    0 < μ ∧ (∀ i : ι, ‖xHat i - x i‖ ^ 2 = μ⁻¹) ∧ IsDiscreteArcLengthPolarised G m xHat := by
  rcases hex with ⟨i₀, hi₀⟩
  have hμ_pos : 0 < μ := inv_pos.1 <| hi₀ ▸
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hpair.ne_self i₀)))
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hall : ∀ i : ι, ‖xHat i - x i‖ ^ 2 = μ⁻¹ :=
    propagate_connected hG (fun {a b} hadj ha ↦ by
      set d := discDiff x a b
      have hfac := congrArg (fun q ↦ ‖q‖ ^ 2) (riccati_factor_adj hpair hx_arc hadj)
      have hmu_ta : μ * ‖xHat a - x a‖ ^ 2 = 1 := by rw [ha, mul_inv_cancel₀ hμ_ne]
      have hW_sq : ‖(1 : ℍ[ℝ]) + μ • (star d * (xHat a - x a))‖ ^ 2 =
          μ * ‖xHat a - x b‖ ^ 2 := by
        rw [norm_one_add_smul_star_mul_sq, show xHat a - x b = (xHat a - x a) + d by
          simp [d, discDiff_apply], norm_add_sq_real]
        linear_combination (1 - μ * ‖d‖ ^ 2) * hmu_ta.symm
      rw [norm_mul, mul_pow, hW_sq, show (xHat a - x a) + d = xHat a - x b by
        simp [d, discDiff_apply]] at hfac
      have hne_ab : ‖xHat a - x b‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2
        (xHat_ne_x_adj_of_isDiscreteDarbouxPair hpair hadj)))).ne'
      exact eq_inv_of_mul_eq_one_left
        (mul_right_cancel₀ hne_ab (by linear_combination hfac))) hi₀
  refine ⟨hμ_pos, hall, hpair.isDiscretePolarisedCurve_right hμ_ne, fun a b hadj ↦ ?_⟩
  rw [hpair.discDiff_eq hadj, discDualForm_of_isDiscreteArcLengthPolarised hx_arc hadj, norm_smul,
    Real.norm_eq_abs, norm_mul, norm_mul, norm_star, mul_pow, mul_pow, mul_pow, sq_abs,
    hall a, hall b, hx_arc.2 a b hadj]
  field_simp [hμ_ne]

/-- Every non-trivial discrete Darboux pair $(x, \hat{x})$ on a connected graph $G$ in which both
$x$ and $\hat{x}$ are arc-length polarised has $\mu > 0$ and constant chord distance
$\|\hat{x}_i - x_i\|^2 = \mu^{-1}$ at every vertex $i$. -/
theorem norm_sub_sq_eq_inv_of_discrete_bicycle (hG : G.Connected)
    (hpair : IsDiscreteDarbouxPair G m μ x xHat)
    (hx_arc : IsDiscreteArcLengthPolarised G m x)
    (h_nontriv : ¬ IsHyperplaneReflection x xHat univ)
    (hxHat_arc : IsDiscreteArcLengthPolarised G m xHat) :
    0 < μ ∧ ∀ i : ι, ‖xHat i - x i‖ ^ 2 = μ⁻¹ := by
  suffices hex : ∃ i₀ : ι, ‖xHat i₀ - x i₀‖ ^ 2 = μ⁻¹ by
    obtain ⟨hμ, hall, -⟩ := arcLength_and_norm_of_exists_eq_inv hG hpair hx_arc hex
    exact ⟨hμ, hall⟩
  by_contra hno; push Not at hno; obtain ⟨i₀⟩ := hG.nonempty
  set T : ι → ℍ[ℝ] := fun k ↦ xHat k - x k
  have hT_ne (k : ι) : T k ≠ 0 := sub_ne_zero.2 (hpair.ne_self k)
  set u : ℍ[ℝ] := ‖T i₀‖⁻¹ • T i₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hT_ne i₀))]
  have hu_in : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  set h : ℝ := ⟪x i₀, u⟫ + ⟪T i₀, u⟫ / 2
  have hbase : T i₀ = ⟪T i₀, u⟫ • u ∧ ⟪x i₀, u⟫ + ⟪T i₀, u⟫ / 2 = h := by
    have hTu : T i₀ = ‖T i₀‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hT_ne i₀))]
    have hin0 : ⟪T i₀, u⟫ = ‖T i₀‖ := by
      conv_lhs => rw [hTu]
      rw [real_inner_smul_left, hu_in, mul_one]
    exact ⟨by rw [hin0, ← hTu], rfl⟩
  have hstep {a b : ι} (hadj : G.Adj a b)
      (ha : T a = ⟪T a, u⟫ • u ∧ ⟪x a, u⟫ + ⟪T a, u⟫ / 2 = h) :
      T b = ⟪T b, u⟫ • u ∧ ⟪x b, u⟫ + ⟪T b, u⟫ / 2 = h := by
    obtain ⟨hμ, hprod, hdiff⟩ := edge_arcLength_darboux_core hpair hx_arc hxHat_arc hadj
    set d := discDiff x a b
    have h1mb : 1 - μ * ‖T b‖ ^ 2 ≠ 0 := fun hz ↦ hno b <|
      eq_inv_of_mul_eq_one_right (by linarith)
    have hlin : (1 - μ * ‖T b‖ ^ 2) * (2 * μ * ⟪T a, d⟫ + 1 + μ * ‖T a‖ ^ 2) = 0 := by
      linear_combination μ * hdiff.symm - hprod
    have he1 : 2 * μ * ⟪T a, d⟫ = -(1 + μ * ‖T a‖ ^ 2) := by
      have h0 := (mul_eq_zero.1 hlin).resolve_left h1mb; linarith
    set W : ℍ[ℝ] := (1 : ℍ[ℝ]) + μ • (star d * T a)
    have hW_norm : ‖W‖ ^ 2 = -(μ * ‖T a‖ ^ 2) * (1 - μ * ‖d‖ ^ 2) := by
      rw [norm_one_add_smul_star_mul_sq]; linear_combination he1
    have hW_mul : T b * (W * star W) = (T a + d) * star W := by
      rw [← mul_assoc, riccati_factor_adj hpair hx_arc hadj]
    have hWW : W * star W = ((‖W‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      simpa [Quaternion.normSq_eq_norm_mul_self, sq] using Quaternion.star_mul_self (star W)
    have hTaTa : T a * star (T a) = ((‖T a‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      simpa [Quaternion.normSq_eq_norm_mul_self, sq] using Quaternion.star_mul_self (star (T a))
    have hRHS : (T a + d) * star W = (1 - μ * ‖d‖ ^ 2) • T a := by
      have hstarW : star W = 1 + μ • (star (T a) * d) := by simp [W, star_add, star_mul]
      rw [hstarW, add_mul, mul_add, mul_add, mul_one, mul_one, Algebra.mul_smul_comm,
        Algebra.mul_smul_comm, ← mul_assoc (T a), hTaTa, Quaternion.coe_mul_eq_smul,
        ← mul_assoc d, mul_star_mul_self d (T a), real_inner_comm (T a) d, smul_sub, smul_smul,
        smul_smul, smul_smul]
      have hd_zero : (1 + μ * ‖T a‖ ^ 2 + μ * (2 * ⟪T a, d⟫)) • d = 0 := by
        rw [show 1 + μ * ‖T a‖ ^ 2 + μ * (2 * ⟪T a, d⟫) = 0 by linarith [he1], zero_smul]
      calc T a + (μ * ‖T a‖ ^ 2) • d + (d + ((μ * (2 * ⟪T a, d⟫)) • d - (μ * ‖d‖ ^ 2) • T a))
          = (1 - μ * ‖d‖ ^ 2) • T a + (1 + μ * ‖T a‖ ^ 2 + μ * (2 * ⟪T a, d⟫)) • d := by module
        _ = (1 - μ * ‖d‖ ^ 2) • T a := by rw [hd_zero, add_zero]
    rw [hWW, Quaternion.mul_coe_eq_smul, hW_norm, hRHS] at hW_mul
    have h1md : 1 - μ * ‖d‖ ^ 2 ≠ 0 := by
      rw [hx_arc.2 a b hadj, ← div_eq_mul_inv]; intro hz
      exact hpair.param_ne_weight hadj
        ((div_eq_iff (hx_arc.1.weight_ne_zero hadj)).1 (by linarith) |>.trans (one_mul _))
    have hTb_scale : (-(μ * ‖T a‖ ^ 2)) • T b = T a := by
      have hcancel : (1 - μ * ‖d‖ ^ 2) • ((-(μ * ‖T a‖ ^ 2)) • T b - T a) = 0 := by
        rw [smul_sub, smul_smul, mul_comm (1 - μ * ‖d‖ ^ 2), hW_mul, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 hcancel).resolve_left h1md)
    have hmTa_ne : -(μ * ‖T a‖ ^ 2) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero hμ (sq_pos_of_pos (norm_pos_iff.2 (hT_ne a))).ne')
    have hTb_eq : T b = (-(μ * ‖T a‖ ^ 2))⁻¹ • T a := by
      calc T b = (-(μ * ‖T a‖ ^ 2))⁻¹ • ((-(μ * ‖T a‖ ^ 2)) • T b) := by
            rw [smul_smul, inv_mul_cancel₀ hmTa_ne, one_smul]
        _ = (-(μ * ‖T a‖ ^ 2))⁻¹ • T a := by rw [hTb_scale]
    set ca : ℝ := ⟪T a, u⟫
    have hca_sq : ‖T a‖ ^ 2 = ca ^ 2 := by
      conv_lhs => rw [ha.1]
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hca_ne : ca ≠ 0 := fun hz ↦ (norm_ne_zero_iff.2 (hT_ne a))
      (sq_eq_zero_iff.1 (by rw [hca_sq, hz, zero_pow two_ne_zero]))
    have hTb_u : T b = (-(μ * ca)⁻¹) • u := by
      rw [hTb_eq, hca_sq, ha.1, smul_smul]; congr 1; field_simp [hμ, hca_ne]
    have hcb : ⟪T b, u⟫ = -(μ * ca)⁻¹ := by rw [hTb_u, real_inner_smul_left, hu_in, mul_one]
    refine ⟨by rw [hcb, ← hTb_u], ?_⟩
    have hdu : 2 * ⟪d, u⟫ = -(μ * ca)⁻¹ - ca := by
      have hin_Ta : ⟪T a, d⟫ = ca * ⟪d, u⟫ := by
        conv_lhs => rw [ha.1]
        rw [real_inner_smul_left, real_inner_comm u d]
      rw [hin_Ta, hca_sq] at he1
      refine mul_left_cancel₀ (mul_ne_zero hμ hca_ne) ?_
      calc μ * ca * (2 * ⟪d, u⟫) = 2 * μ * (ca * ⟪d, u⟫) := by ring
        _ = -(1 + μ * ca ^ 2) := he1
        _ = μ * ca * (-(μ * ca)⁻¹ - ca) := by field_simp [hμ, hca_ne]; ring
    have hxb : ⟪x b, u⟫ = ⟪x a, u⟫ - ⟪d, u⟫ := by
      rw [show x b = x a - d by simp [d, discDiff_apply], inner_sub_left]
    rw [hxb, hcb]; linarith [ha.2, hdu]
  have hall := propagate_connected hG hstep hbase
  refine h_nontriv (isHyperplaneReflection_iff.2 ⟨u, h, hu_norm, fun i _ ↦ ?_⟩)
  obtain ⟨hTi, hhi⟩ := hall i
  have hci : ⟪T i, u⟫ = -(2 * (⟪x i, u⟫ - h)) := by linarith
  calc xHat i = x i + T i := by simp [T]
    _ = x i - (2 * (⟪x i, u⟫ - h)) • u := by rw [hTi, hci, neg_smul]; abel

/-- Discrete bicycle correspondence reduction: on a connected graph $G$, a
non-trivial discrete Darboux transform $\hat{x}$ of an arc-length polarised curve $x$ with
parameter $\mu$ is also arc-length polarised iff $\|\hat{x}_{i_0} - x_{i_0}\|^2 = \mu^{-1}$ at
some vertex $i_0$. -/
theorem discrete_bicycle_iff (hG : G.Connected) (hpair : IsDiscreteDarbouxPair G m μ x xHat)
    (hx_arc : IsDiscreteArcLengthPolarised G m x)
    (h_nontriv : ¬ IsHyperplaneReflection x xHat univ) :
    IsDiscreteArcLengthPolarised G m xHat ↔ ∃ i₀ : ι, ‖xHat i₀ - x i₀‖ ^ 2 = μ⁻¹ := by
  refine ⟨fun hxHat_arc ↦ ?_, fun hex ↦ (arcLength_and_norm_of_exists_eq_inv hG hpair hx_arc
    hex).2.2⟩
  obtain ⟨i₀⟩ := hG.nonempty
  exact ⟨i₀, (norm_sub_sq_eq_inv_of_discrete_bicycle hG hpair hx_arc h_nontriv hxHat_arc).2 i₀⟩
end DiscreteBicycle

/-! ### 3. Planar discrete bicycle transformations and discrete circletons -/

/-- Planar discrete circle $x_n = e^{2\pi i n / M}$ in $\mathbb{C} \hookrightarrow \mathbb{H}$. -/
def discComplexCircle (M : ℕ) (n : ℤ) : ℍ[ℝ] := complexToQuat (discCircleRoot M ^ n)
theorem discComplexCircle_def (M : ℕ) (n : ℤ) :
    discComplexCircle M n = complexToQuat (discCircleRoot M ^ n) := by rfl

/-- `discComplexCircle M` is $M$-periodic. -/
theorem discComplexCircle_periodic (M : ℕ) :
    Function.Periodic (discComplexCircle M) (M : ℤ) := fun n ↦ by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · rw [discComplexCircle_def, discComplexCircle_def, zpow_add₀ (discCircleRoot_ne_zero M),
      discCircleRoot_zpow_period (Nat.pos_of_ne_zero hM), mul_one]

/-- For $M \ge 2$, `discComplexCircle M` is discrete arc-length polarised with constant weight
`discCircleWeight M`. -/
theorem isDiscreteArcLengthPolarised_discComplexCircle {M : ℕ} (hM : 2 ≤ M) :
    IsDiscreteArcLengthPolarised intLineGraph (fun _ _ ↦ discCircleWeight M)
      (discComplexCircle M) := by
  have hnorm_adj {i j : ℤ} (hadj : intLineGraph.Adj i j) :
      ‖discDiff (discComplexCircle M) i j‖ ^ 2 = (discCircleWeight M)⁻¹ := by
    have hsucc (n : ℤ) :
        ‖discDiff (discComplexCircle M) n (n + 1)‖ ^ 2 = (discCircleWeight M)⁻¹ := by
      have hdiff : discDiff (discComplexCircle M) n (n + 1) =
          complexToQuat (discCircleRoot M ^ n * (1 - discCircleRoot M)) := by
        rw [discDiff_apply, discComplexCircle_def, discComplexCircle_def,
          zpow_add_one₀ (discCircleRoot_ne_zero M), ← map_sub]; congr 1; ring
      rw [hdiff, norm_complexToQuat, norm_mul, norm_zpow, norm_discCircleRoot, one_zpow, one_mul,
        discCircleWeight_def, inv_inv]
    rcases (intLineGraph_adj_iff i j).1 hadj with rfl | rfl
    · exact hsucc i
    · rw [discDiff_swap, norm_neg, hsucc j]
  refine ⟨isDiscretePolarisedCurve_iff.2 ⟨fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ (discCircleWeight_pos hM).ne', fun i j hadj heq ↦ ?_⟩,
    fun _ _ hadj ↦ hnorm_adj hadj⟩
  have h0 : ‖discDiff (discComplexCircle M) i j‖ ^ 2 = 0 := by simp [discDiff_apply, heq]
  linarith [hnorm_adj hadj, inv_pos.2 (discCircleWeight_pos hM)]

/-- Second-order linear recurrence for complex-valued $\mathcal{D}^\mu$-parallel lifts along
`discComplexCircle M`:
$\omega_M^{-1} a_{n+2} - (1 + \omega_M^{-1}) a_{n+1} + (1 - \mu |1 - \omega_M|^2) a_n = 0$. -/
theorem discComplexCircle_secondOrderRec_iff {M : ℕ} (hM : 2 ≤ M) (μ : ℝ) (a : ℤ → ℂ) :
    IsDiscSecondOrderRec (fun _ _ ↦ discCircleWeight M) μ (discComplexCircle M)
        (fun n ↦ complexToQuat (a n)) ↔
      ∀ n : ℤ, (discCircleRoot M)⁻¹ * a (n + 2) - (1 + (discCircleRoot M)⁻¹) * a (n + 1) +
        ((1 - μ * ‖1 - discCircleRoot M‖ ^ 2 : ℝ) : ℂ) * a n = 0 := by
  set ω := discCircleRoot M; have hω : ω ≠ 0 := discCircleRoot_ne_zero M
  have h1mω : 1 - ω ≠ 0 := sub_ne_zero.2 (discCircleRoot_ne_one hM).symm
  have hdiff (k : ℤ) : discDiff (discComplexCircle M) k (k + 1) =
      complexToQuat (ω ^ k * (1 - ω)) := by
    rw [discDiff_apply, discComplexCircle_def, discComplexCircle_def, zpow_add_one₀ hω, ← map_sub]
    congr 1; ring
  refine isDiscSecondOrderRec_iff.trans <| forall_congr' fun n ↦ ?_
  set q : ℂ := (ω ^ n * (1 - ω))⁻¹
  have hq_ne : q ≠ 0 := inv_ne_zero (mul_ne_zero (zpow_ne_zero n hω) h1mω)
  have hdiff1 : discDiff (discComplexCircle M) (n + 1) (n + 2) =
      complexToQuat (ω * (ω ^ n * (1 - ω))) := by
    simpa [show (n + 1) + 1 = n + 2 by ring, zpow_add_one₀ hω, mul_assoc, mul_left_comm] using
      hdiff (n + 1)
  have hinv1 : (ω * (ω ^ n * (1 - ω)))⁻¹ = ω⁻¹ * q := by dsimp only [q]; rw [mul_inv_rev, mul_comm]
  have hsmul (r : ℝ) (z : ℂ) : r • complexToQuat z = complexToQuat ((r : ℂ) * z) := by
    rw [← Quaternion.coe_mul_eq_smul, ← complexToQuat_ofReal, map_mul]
  rw [discDualForm_def, hdiff n, hdiff1, ← complexToQuat_inv, ← complexToQuat_inv,
    discCircleWeight_def, inv_inv, discDiff_apply (fun k ↦ complexToQuat (a k)) n (n + 1),
    discDiff_apply (fun k ↦ complexToQuat (a k)) (n + 1) (n + 2), ← map_sub, ← map_sub,
    hsmul, ← map_mul, hsmul, ← map_mul, ← map_mul, ← map_sub, ← map_add,
    ← map_zero complexToQuat, complexToQuat_inj, hinv1,
    show (ω ^ n * (1 - ω))⁻¹ = q from rfl, show discCircleRoot M = ω from rfl]
  have hkey : (μ : ℂ) * (((‖1 - ω‖ ^ 2 : ℝ) : ℂ) * q * a n) - q * (a n - a (n + 1)) +
      ω⁻¹ * q * (a (n + 1) - a (n + 2)) =
      -q * (ω⁻¹ * a (n + 2) - (1 + ω⁻¹) * a (n + 1) +
        ((1 - μ * ‖1 - ω‖ ^ 2 : ℝ) : ℂ) * a n) := by push_cast; ring
  rw [hkey, mul_eq_zero, neg_eq_zero]; simp [hq_ne]

end Papers.arxiv_2307_02649
