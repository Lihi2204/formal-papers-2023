module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_01753.Setup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Minimal Valid Contours in Two Dimensions: Side-Length LP Equivalence and Circumference

Formalization of Section 7 of Sande and Wind, *"Minimal Convex Environmental Contours"*
(`arXiv:2308.01753`), covering the two-dimensional specialization of the linear program on an
ordered unit-circle direction mesh:

- **Planar unit frame and ordered meshes**: `planarUnitDir`, `planarTangentDir`, inner-product
  and orthonormal expansion identities, cyclic indexing (`cyclicSucc`, `cyclicPred`, `cyclicNext`,
  `cyclicPrev`, `cyclicGapNext`, `cyclicGapPrev`), `IsOrderedPlanarMesh`, and the positive
  spanning property `positiveSpan_of_isOrderedPlanarMesh`.
- **Side lengths and crossing points**: `sideLength` and `crossingPoint`, hyperplane incidence
  (`crossingPoint_mem_hyperplane_self`, `crossingPoint_mem_hyperplane_next`), edge-vector
  identity `crossingPoint_sub_crossingPoint_pred`, and Euclidean edge length
  `norm_crossingPoint_sub_eq`.
- **Non-looping equivalence and loop witness**: `mem_BPrime_crossingPoint_of_sideLength_nonneg`,
  `BPrime_inter_hyperplane_eq_segment`, `sideLength_nonneg_of_innerSupportFun_eq`,
  `forall_sideLength_nonneg_iff_innerSupportFun_eq`, `forall_sideLength_nonneg_iff_outreach_eq`,
  and the looping witness `exists_sideLength_neg_not_mem_hyperplane`.
- **2D linear program equivalence**: `IsLP2DFeasible`, `IsLP2DOptimal`, the bidirectional
  feasibility correspondences `lpFeasible_crossingPoint_of_isLP2DFeasible` and
  `isLP2DFeasible_of_isLPFeasible_tight`, optimal-value equality `discOptVal_eq_sInf_lp2DObj`,
  existence `exists_isLP2DOptimal`, containment `BStar_crossingPoint_le_BPrimeBody`, and optimal
  contour membership (`BPrimeBody_mem_discNearOpt_of_isLP2DOptimal`,
  `BStar_crossingPoint_mem_discNearOpt_of_isLP2DOptimal`).
- **Uniform planar circumference identity**: `uniformPlanarAngles`,
  `sum_sideLength_uniformPlanarAngles`, strict positivity of the perimeter-to-width factor
  `uniformPerimeterCoeff_pos`, equivalence between circumference minimization and uniform-weight
  mean-width LP optimality (`isLP2DOptimal_uniform_iff_min_perimeter`), and anisotropic rectangle
  benchmarks (`uniformPlanarAngles_rect_benchmark`, `isLP2DOptimal_rect_benchmark`).

## Main declarations

- `planarUnitDir`, `planarTangentDir`, `cyclicSucc`, `cyclicPred`, `cyclicGap`,
  `IsOrderedPlanarMesh`, `positiveSpan_of_isOrderedPlanarMesh`.
- `sideLength`, `crossingPoint`, `crossingPoint_sub_crossingPoint_pred`,
  `norm_crossingPoint_sub_eq`.
- `mem_BPrime_crossingPoint_of_sideLength_nonneg`, `BPrime_inter_hyperplane_eq_segment`,
  `forall_sideLength_nonneg_iff_innerSupportFun_eq`, `forall_sideLength_nonneg_iff_outreach_eq`,
  `exists_sideLength_neg_not_mem_hyperplane`.
- `IsLP2DFeasible`, `IsLP2DOptimal`, `exists_lpFeasible_of_isLP2DFeasible`,
  `isLP2DFeasible_of_isLPFeasible_tight`, `discOptVal_eq_sInf_lp2DObj`, `exists_isLP2DOptimal`,
  `BStar_crossingPoint_le_BPrimeBody`, `BPrimeBody_mem_discNearOpt_of_isLP2DOptimal`,
  `BStar_crossingPoint_mem_discNearOpt_of_isLP2DOptimal`.
- `uniformPlanarAngles`, `sum_sideLength_uniformPlanarAngles`, `uniformPerimeterCoeff_pos`,
  `isLP2DOptimal_uniform_iff_min_perimeter`, `isLP2DOptimal_rect_benchmark` (all in
  `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Section 7, lines 1237–1245: `planarUnitDir`, `planarTangentDir`, `cyclicSucc`, `cyclicPred`,
  `cyclicNext`, `cyclicPrev`, `cyclicGap`, `IsOrderedPlanarMesh`, `crossingPoint` (following the
  index convention of line 1248 and Figure 7, where $X_i = \Pi_i \cap \Pi_{i+1}$
  and $X_{i-1} = \Pi_{i-1} \cap \Pi_i$ bound $\mathcal{B} \cap \Pi_i$).
- Equation (7.2) (lines 1248–1259) and Figure 7 (Figures 7a and 7b):
  `sideLength`, `crossingPoint_sub_crossingPoint_pred`,
  `norm_crossingPoint_sub_eq`, `mem_BPrime_crossingPoint_of_sideLength_nonneg`,
  `BPrime_inter_hyperplane_eq_segment`, `forall_sideLength_nonneg_iff_innerSupportFun_eq`,
  `exists_sideLength_neg_not_mem_hyperplane`.
- Problem (7.3) (lines 1368–1379): `IsLP2DFeasible`, `IsLP2DOptimal`,
  `exists_lpFeasible_of_isLP2DFeasible`, `isLP2DFeasible_of_isLPFeasible_tight`,
  `discOptVal_eq_sInf_lp2DObj`, `exists_isLP2DOptimal`, `BStar_crossingPoint_le_BPrimeBody`,
  `BPrimeBody_mem_discNearOpt_of_isLP2DOptimal`,
  `BStar_crossingPoint_mem_discNearOpt_of_isLP2DOptimal`.
- Section 7, lines 1381–1393: `uniformPlanarAngles`, `sum_sideLength_uniformPlanarAngles`,
  `uniformPerimeterCoeff_pos`, `isLP2DOptimal_uniform_iff_min_perimeter`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2308_01753

/-! ### 1. Planar Unit Frame, Cyclic Mesh, and Positive Spanning -/

section PlanarDirections

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclideanFinTwo]; ring

/-- The unit radial vector $(\cos \theta, \sin \theta) \in S^1 \subset \mathbb{R}^2$. -/
def planarUnitDir (θ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [norm_sq_euclideanFinTwo]
      change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (WithLp.toLp 2 (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ))]⟩

/-- Definitional unfolding of `(planarUnitDir θ).1`. -/
theorem planarUnitDir_def (θ : ℝ) :
    (planarUnitDir θ).1 = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

/-- First coordinate of `planarUnitDir θ`. -/
@[simp, grind =]
theorem planarUnitDir_zero_coord (θ : ℝ) : (planarUnitDir θ).1 0 = Real.cos θ := rfl

/-- Second coordinate of `planarUnitDir θ`. -/
@[simp, grind =]
theorem planarUnitDir_one_coord (θ : ℝ) : (planarUnitDir θ).1 1 = Real.sin θ := rfl

/-- The unit tangent vector $(-\sin \theta, \cos \theta) \in \mathbb{R}^2$. -/
def planarTangentDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `planarTangentDir`. -/
theorem planarTangentDir_def (θ : ℝ) :
    planarTangentDir θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] := rfl

/-- First coordinate of `planarTangentDir θ`. -/
@[simp, grind =]
theorem planarTangentDir_zero_coord (θ : ℝ) : planarTangentDir θ 0 = -Real.sin θ := rfl

/-- Second coordinate of `planarTangentDir θ`. -/
@[simp, grind =]
theorem planarTangentDir_one_coord (θ : ℝ) : planarTangentDir θ 1 = Real.cos θ := rfl

/-- Euclidean norm of `planarTangentDir θ` is `1`. -/
@[simp, grind =]
theorem norm_planarTangentDir (θ : ℝ) : ‖planarTangentDir θ‖ = 1 := by
  have hsq : ‖planarTangentDir θ‖ ^ 2 = 1 := by
    rw [norm_sq_euclideanFinTwo, planarTangentDir_zero_coord, planarTangentDir_one_coord, neg_sq,
      Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (planarTangentDir θ)]

/-- Inner product of two unit radial vectors: $\langle u(\theta), u(\eta) \rangle = \cos(\theta -
\eta)$. -/
@[simp, grind =]
theorem inner_planarUnitDir_self (θ η : ℝ) :
    ⟪(planarUnitDir θ).1, (planarUnitDir η).1⟫_ℝ = Real.cos (θ - η) := by
  rw [inner_euclideanFinTwo, Real.cos_sub]
  simp only [planarUnitDir_zero_coord, planarUnitDir_one_coord]

/-- Inner product of a tangent direction with a radial direction:
$\langle t(\theta), u(\eta) \rangle = \sin(\eta - \theta)$. -/
@[simp, grind =]
theorem inner_planarTangentDir_planarUnitDir (θ η : ℝ) :
    ⟪planarTangentDir θ, (planarUnitDir η).1⟫_ℝ = Real.sin (η - θ) := by
  rw [inner_euclideanFinTwo, Real.sin_sub]
  simp only [planarTangentDir_zero_coord, planarTangentDir_one_coord, planarUnitDir_zero_coord,
    planarUnitDir_one_coord]
  ring

/-- The radial and tangent vectors at the same angle are orthogonal. -/
@[simp, grind =]
theorem inner_planarUnitDir_planarTangentDir (θ : ℝ) :
    ⟪(planarUnitDir θ).1, planarTangentDir θ⟫_ℝ = 0 := by
  rw [inner_euclideanFinTwo]
  simp only [planarUnitDir_zero_coord, planarUnitDir_one_coord, planarTangentDir_zero_coord,
    planarTangentDir_one_coord]
  ring

/-- Inner product of two unit tangent vectors:
$\langle t(\theta), t(\eta) \rangle = \cos(\theta - \eta)$. -/
@[simp, grind =]
theorem inner_planarTangentDir_planarTangentDir (θ η : ℝ) :
    ⟪planarTangentDir θ, planarTangentDir η⟫_ℝ = Real.cos (θ - η) := by
  rw [inner_euclideanFinTwo, Real.cos_sub]
  simp only [planarTangentDir_zero_coord, planarTangentDir_one_coord]
  ring

/-- Periodicity of `planarUnitDir` by integer multiples of $2\pi$. -/
theorem planarUnitDir_add_int_mul_two_pi (k : ℤ) (θ : ℝ) :
    planarUnitDir (θ + (k : ℝ) * (2 * Real.pi)) = planarUnitDir θ := by
  ext i; fin_cases i
  · change Real.cos (θ + (k : ℝ) * (2 * Real.pi)) = Real.cos θ
    simpa [mul_comm] using Real.cos_periodic.int_mul k θ
  · change Real.sin (θ + (k : ℝ) * (2 * Real.pi)) = Real.sin θ
    simpa [mul_comm] using Real.sin_periodic.int_mul k θ

/-- Periodicity of `planarTangentDir` by integer multiples of $2\pi$. -/
theorem planarTangentDir_add_int_mul_two_pi (k : ℤ) (θ : ℝ) :
    planarTangentDir (θ + (k : ℝ) * (2 * Real.pi)) = planarTangentDir θ := by
  ext i; fin_cases i
  · change -Real.sin (θ + (k : ℝ) * (2 * Real.pi)) = -Real.sin θ
    rw [show Real.sin (θ + (k : ℝ) * (2 * Real.pi)) = Real.sin θ by
      simpa [mul_comm] using Real.sin_periodic.int_mul k θ]
  · change Real.cos (θ + (k : ℝ) * (2 * Real.pi)) = Real.cos θ
    simpa [mul_comm] using Real.cos_periodic.int_mul k θ

/-- $2\pi$-periodicity of `planarUnitDir`. -/
@[simp, grind =]
theorem planarUnitDir_add_two_pi (θ : ℝ) :
    planarUnitDir (θ + 2 * Real.pi) = planarUnitDir θ := by
  simpa using planarUnitDir_add_int_mul_two_pi 1 θ

/-- $2\pi$-periodicity of `planarTangentDir`. -/
@[simp, grind =]
theorem planarTangentDir_add_two_pi (θ : ℝ) :
    planarTangentDir (θ + 2 * Real.pi) = planarTangentDir θ := by
  simpa using planarTangentDir_add_int_mul_two_pi 1 θ

/-- Orthonormal frame decomposition of any vector in $\mathbb{R}^2$ with respect to
`(planarUnitDir θ).1` and `planarTangentDir θ`. -/
theorem eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    x = ⟪x, (planarUnitDir θ).1⟫_ℝ • (planarUnitDir θ).1 +
      ⟪x, planarTangentDir θ⟫_ℝ • planarTangentDir θ := by
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_euclideanFinTwo]
    change x 0 = (x 0 * Real.cos θ + x 1 * Real.sin θ) * Real.cos θ +
      (x 0 * (-Real.sin θ) + x 1 * Real.cos θ) * (-Real.sin θ)
    linear_combination -(x 0) * Real.cos_sq_add_sin_sq θ
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_euclideanFinTwo]
    change x 1 = (x 0 * Real.cos θ + x 1 * Real.sin θ) * Real.sin θ +
      (x 0 * (-Real.sin θ) + x 1 * Real.cos θ) * Real.cos θ
    linear_combination -(x 1) * Real.cos_sq_add_sin_sq θ

private lemma exists_planarUnitDir_of_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ α : ℝ, planarUnitDir α = v := by
  have hv_sq : v.1 0 ^ 2 + v.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euclideanFinTwo, norm_eq_of_mem_sphere v, one_pow]
  have hv0_le : |v.1 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (v.1 1)]
  have hv0_mem := abs_le.mp hv0_le
  have hcos : Real.cos (Real.arccos (v.1 0)) = v.1 0 := Real.cos_arccos hv0_mem.1 hv0_mem.2
  have hsin_sq : Real.sin (Real.arccos (v.1 0)) ^ 2 = v.1 1 ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (Real.arccos (v.1 0))
    rw [hcos] at h; linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos (v.1 0)) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  by_cases hv1 : 0 ≤ v.1 1
  · refine ⟨Real.arccos (v.1 0), Subtype.ext ?_⟩
    ext i; fin_cases i
    · simpa using hcos
    · change Real.sin (Real.arccos (v.1 0)) = v.1 1; nlinarith
  · push Not at hv1
    refine ⟨-Real.arccos (v.1 0), Subtype.ext ?_⟩
    ext i; fin_cases i
    · change Real.cos (-Real.arccos (v.1 0)) = v.1 0; rw [Real.cos_neg, hcos]
    · change Real.sin (-Real.arccos (v.1 0)) = v.1 1; rw [Real.sin_neg]; nlinarith

end PlanarDirections

section CyclicMesh

/-- Cyclic successor on `Fin m`. -/
def cyclicSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩

/-- Cyclic predecessor on `Fin m`. -/
def cyclicPred {m : ℕ} (i : Fin m) : Fin m :=
  if _ : i.1 = 0 then ⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩
  else ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Definitional unfolding of `cyclicSucc`. -/
theorem cyclicSucc_def {m : ℕ} (i : Fin m) :
    cyclicSucc i = ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := rfl

/-- Definitional unfolding of `cyclicPred`. -/
theorem cyclicPred_def {m : ℕ} (i : Fin m) :
    cyclicPred i =
      if _ : i.1 = 0 then ⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩
      else ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := rfl

/-- `cyclicSucc` and `cyclicPred` are mutual left inverses. -/
@[simp, grind =]
theorem cyclicPred_cyclicSucc {m : ℕ} (i : Fin m) : cyclicPred (cyclicSucc i) = i := by
  dsimp only [cyclicPred, cyclicSucc]
  split_ifs with h
  · have hdvd : m ∣ i.1 + 1 := Nat.dvd_of_mod_eq_zero h
    have hle : m ≤ i.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have hlt : i.1 + 1 ≤ m := Nat.succ_le_of_lt i.isLt
    ext; change m - 1 = i.1; omega
  · have hlt : i.1 + 1 < m := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with hlt | heq
      · exact hlt
      · rw [Nat.succ_eq_add_one] at heq; exact absurd (by rw [heq, Nat.mod_self]) h
    ext; change (i.1 + 1) % m - 1 = i.1; rw [Nat.mod_eq_of_lt hlt]; omega

/-- `cyclicPred` and `cyclicSucc` are mutual right inverses. -/
@[simp, grind =]
theorem cyclicSucc_cyclicPred {m : ℕ} (i : Fin m) : cyclicSucc (cyclicPred i) = i := by
  dsimp only [cyclicSucc, cyclicPred]
  split_ifs with h0
  · have hm : 0 < m := i.pos
    ext; change (m - 1 + 1) % m = i.1
    rw [show m - 1 + 1 = m by omega, Nat.mod_self, h0]
  · ext; change (i.1 - 1 + 1) % m = i.1
    rw [show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]

/-- Equivalence `Fin m ≃ Fin m` given by `cyclicSucc` and `cyclicPred`. -/
def cyclicSuccEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := cyclicSucc
  invFun := cyclicPred
  left_inv := cyclicPred_cyclicSucc
  right_inv := cyclicSucc_cyclicPred

/-- Next angle in a cyclic planar mesh, wrapping by $+2\pi$ across $m - 1 \mapsto 0$. -/
def cyclicNext {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 + 1 = m then θ (cyclicSucc i) + 2 * Real.pi else θ (cyclicSucc i)

/-- Previous angle in a cyclic planar mesh, wrapping by $-2\pi$ across $0 \mapsto m - 1$. -/
def cyclicPrev {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 = 0 then θ (cyclicPred i) - 2 * Real.pi else θ (cyclicPred i)

/-- Forward cyclic angular gap $\theta_{i+1} - \theta_i$ (with $+2\pi$ wrap at $i = m - 1$). -/
def cyclicGap {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  cyclicNext θ i - θ i

/-- Forward cyclic angular gap at index `i`. -/
def cyclicGapNext {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  cyclicNext θ i - θ i

/-- Backward cyclic angular gap $\theta_i - \theta_{i-1}$ (with $-2\pi$ wrap at $i = 0$). -/
def cyclicGapPrev {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  θ i - cyclicPrev θ i

/-- `cyclicGapNext θ i` equals `cyclicGap θ i`. -/
theorem cyclicGapNext_eq_cyclicGap {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    cyclicGapNext θ i = cyclicGap θ i := rfl

/-- `cyclicGapPrev θ i` equals `cyclicGap θ (cyclicPred i)`. -/
theorem cyclicGapPrev_eq_cyclicGap_pred {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    cyclicGapPrev θ i = cyclicGap θ (cyclicPred i) := by
  dsimp only [cyclicGapPrev, cyclicGap, cyclicPrev, cyclicNext]
  rw [cyclicSucc_cyclicPred]
  by_cases h0 : i.1 = 0
  · have hcp : (cyclicPred i).1 = m - 1 := by simp [cyclicPred, h0]
    have h1 : (cyclicPred i).1 + 1 = m := by rw [hcp]; have := i.pos; omega
    split_ifs; ring
  · have hcp : (cyclicPred i).1 = i.1 - 1 := by simp [cyclicPred, h0]
    have h1 : (cyclicPred i).1 + 1 ≠ m := by rw [hcp]; have := i.isLt; omega
    split_ifs; rfl

/-- `cyclicGapNext θ (cyclicPred i)` equals `cyclicGapPrev θ i`. -/
theorem cyclicGapNext_pred_eq_cyclicGapPrev {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    cyclicGapNext θ (cyclicPred i) = cyclicGapPrev θ i :=
  (cyclicGapPrev_eq_cyclicGap_pred θ i).symm

/-- Cosine of `cyclicGapNext θ i` equals $\langle u_{i+1}, u_i \rangle$. -/
theorem cos_cyclicGapNext {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    Real.cos (cyclicGapNext θ i) =
      ⟪(planarUnitDir (θ (cyclicSucc i))).1, (planarUnitDir (θ i)).1⟫_ℝ := by
  rw [inner_planarUnitDir_self]; dsimp only [cyclicGapNext, cyclicNext]; split_ifs
  · rw [show θ (cyclicSucc i) + 2 * Real.pi - θ i = (θ (cyclicSucc i) - θ i) + 2 * Real.pi by
      ring, Real.cos_add_two_pi]
  · rfl

/-- Sine of `cyclicGapNext θ i` equals $\langle t(\theta_i), u_{i+1} \rangle$. -/
theorem sin_cyclicGapNext {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    Real.sin (cyclicGapNext θ i) =
      ⟪planarTangentDir (θ i), (planarUnitDir (θ (cyclicSucc i))).1⟫_ℝ := by
  rw [inner_planarTangentDir_planarUnitDir]; dsimp only [cyclicGapNext, cyclicNext]; split_ifs
  · rw [show θ (cyclicSucc i) + 2 * Real.pi - θ i = (θ (cyclicSucc i) - θ i) + 2 * Real.pi by
      ring, Real.sin_add_two_pi]
  · rfl

/-- Cosine of `cyclicGapPrev θ i` equals $\langle u_{i-1}, u_i \rangle$. -/
theorem cos_cyclicGapPrev {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    Real.cos (cyclicGapPrev θ i) =
      ⟪(planarUnitDir (θ (cyclicPred i))).1, (planarUnitDir (θ i)).1⟫_ℝ := by
  rw [inner_planarUnitDir_self]; dsimp only [cyclicGapPrev, cyclicPrev]; split_ifs
  · rw [show θ i - (θ (cyclicPred i) - 2 * Real.pi) =
        -(θ (cyclicPred i) - θ i) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  · rw [show θ i - θ (cyclicPred i) = -(θ (cyclicPred i) - θ i) by ring, Real.cos_neg]

/-- Negative sine of `cyclicGapPrev θ i` equals $\langle t(\theta_i), u_{i-1} \rangle$. -/
theorem sin_cyclicGapPrev {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    Real.sin (cyclicGapPrev θ i) =
      -⟪planarTangentDir (θ i), (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ := by
  rw [inner_planarTangentDir_planarUnitDir]; dsimp only [cyclicGapPrev, cyclicPrev]; split_ifs
  · rw [show θ i - (θ (cyclicPred i) - 2 * Real.pi) =
        -(θ (cyclicPred i) - θ i) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
  · rw [show θ i - θ (cyclicPred i) = -(θ (cyclicPred i) - θ i) by ring, Real.sin_neg]

/-- Predicate expressing that `θ : Fin m → ℝ` ($m \ge 3$) is a strictly ordered planar mesh in
$[0, 2\pi)$ whose cyclic angular gaps are all strictly less than $\pi$. -/
def IsOrderedPlanarMesh {m : ℕ} (θ : Fin m → ℝ) : Prop :=
  ∃ hm : 3 ≤ m,
    0 ≤ θ ⟨0, lt_of_lt_of_le (by decide) hm⟩ ∧
    StrictMono θ ∧
    θ ⟨m - 1, Nat.sub_lt (lt_of_lt_of_le (by decide) hm) zero_lt_one⟩ < 2 * Real.pi ∧
    ∀ i : Fin m, cyclicGap θ i < Real.pi

/-- Definitional characterization of `IsOrderedPlanarMesh`. -/
theorem isOrderedPlanarMesh_iff {m : ℕ} (θ : Fin m → ℝ) :
    IsOrderedPlanarMesh θ ↔
      ∃ hm : 3 ≤ m,
        0 ≤ θ ⟨0, lt_of_lt_of_le (by decide) hm⟩ ∧
        StrictMono θ ∧
        θ ⟨m - 1, Nat.sub_lt (lt_of_lt_of_le (by decide) hm) zero_lt_one⟩ < 2 * Real.pi ∧
        ∀ i : Fin m, cyclicGap θ i < Real.pi := Iff.rfl

namespace IsOrderedPlanarMesh

variable {m : ℕ} {θ : Fin m → ℝ}

/-- Every ordered planar mesh has $m \ge 3$. -/
theorem three_le (hθ : IsOrderedPlanarMesh θ) : 3 ≤ m := hθ.1

/-- Every ordered planar mesh has $0 < m$. -/
theorem pos (hθ : IsOrderedPlanarMesh θ) : 0 < m := lt_of_lt_of_le (by decide) hθ.1

/-- Every ordered planar mesh satisfies `[NeZero m]`. -/
theorem neZero (hθ : IsOrderedPlanarMesh θ) : NeZero m := ⟨hθ.pos.ne'⟩

/-- The initial angle of an ordered planar mesh is nonnegative. -/
theorem zero_le (hθ : IsOrderedPlanarMesh θ) : 0 ≤ θ ⟨0, hθ.pos⟩ := hθ.2.1

/-- The angle map of an ordered planar mesh is strictly increasing. -/
theorem strictMono (hθ : IsOrderedPlanarMesh θ) : StrictMono θ := hθ.2.2.1

/-- The final angle of an ordered planar mesh is strictly below $2\pi$. -/
theorem last_lt_two_pi (hθ : IsOrderedPlanarMesh θ) :
    θ ⟨m - 1, Nat.sub_lt hθ.pos zero_lt_one⟩ < 2 * Real.pi := hθ.2.2.2.1

/-- Every cyclic angular gap of an ordered planar mesh is strictly less than $\pi$. -/
theorem cyclicGap_lt_pi (hθ : IsOrderedPlanarMesh θ) (i : Fin m) :
    cyclicGap θ i < Real.pi := hθ.2.2.2.2 i

/-- Every cyclic angular gap of an ordered planar mesh is strictly positive. -/
theorem cyclicGap_pos (hθ : IsOrderedPlanarMesh θ) (i : Fin m) : 0 < cyclicGap θ i := by
  dsimp only [cyclicGap, cyclicNext]; split_ifs with hwrap
  · have hsucc0 : cyclicSucc i = ⟨0, hθ.pos⟩ := by
      ext; change (i.1 + 1) % m = 0; rw [hwrap, Nat.mod_self]
    have hi_last : i = ⟨m - 1, Nat.sub_lt hθ.pos zero_lt_one⟩ := by
      ext; change i.1 = m - 1; omega
    rw [hsucc0, hi_last]; linarith [hθ.zero_le, hθ.last_lt_two_pi]
  · have hlt : i < cyclicSucc i := by
      change i.1 < (i.1 + 1) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
    linarith [hθ.strictMono hlt]

/-- Every forward angular gap has strictly positive sine. -/
theorem sin_cyclicGapNext_pos (hθ : IsOrderedPlanarMesh θ) (i : Fin m) :
    0 < Real.sin (cyclicGapNext θ i) :=
  Real.sin_pos_of_pos_of_lt_pi (hθ.cyclicGap_pos i) (hθ.cyclicGap_lt_pi i)

/-- Every backward angular gap has strictly positive sine. -/
theorem sin_cyclicGapPrev_pos (hθ : IsOrderedPlanarMesh θ) (i : Fin m) :
    0 < Real.sin (cyclicGapPrev θ i) := by
  rw [cyclicGapPrev_eq_cyclicGap_pred]
  exact Real.sin_pos_of_pos_of_lt_pi (hθ.cyclicGap_pos _) (hθ.cyclicGap_lt_pi _)

/-- The sum of all cyclic angular gaps around the circle equals $2\pi$. -/
theorem sum_cyclicGap_eq_two_pi (hθ : IsOrderedPlanarMesh θ) :
    ∑ i : Fin m, cyclicGap θ i = 2 * Real.pi := by
  have hterm : ∀ i : Fin m, cyclicGap θ i =
      (θ (cyclicSucc i) - θ i) + (if i.1 + 1 = m then 2 * Real.pi else 0) := by
    intro i; dsimp only [cyclicGap, cyclicNext]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsucc_sum : ∑ i : Fin m, θ (cyclicSucc i) = ∑ i : Fin m, θ i :=
    Equiv.sum_comp (cyclicSuccEquiv m) θ
  have hlast : (∑ i : Fin m, if i.1 + 1 = m then 2 * Real.pi else 0) = 2 * Real.pi := by
    let last : Fin m := ⟨m - 1, Nat.sub_lt hθ.pos zero_lt_one⟩
    rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ last)]
    · have hl : last.1 + 1 = m := by have := hθ.pos; dsimp only [last]; omega
      simp [hl]
    · intro i _ hi
      have hne : i.1 + 1 ≠ m := fun heq ↦ hi (by ext; dsimp only [last]; omega)
      simp [hne]
  rw [hsucc_sum, sub_self, zero_add, hlast]

end IsOrderedPlanarMesh

/-- Every ordered planar mesh positively spans $\mathbb{R}^2$: for every $v \in S^1$, some mesh
direction $u_i$ satisfies $\langle v, u_i \rangle > 0$. -/
theorem positiveSpan_of_isOrderedPlanarMesh {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ i : Fin m, 0 < ⟪v.1, (planarUnitDir (θ i)).1⟫_ℝ := by
  classical
  obtain ⟨α, hα⟩ := exists_planarUnitDir_of_sphere v
  let i0 : Fin m := ⟨0, hθ.pos⟩
  let k : ℤ := ⌊(α - θ i0) / (2 * Real.pi)⌋
  let η : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have hvη : v.1 = (planarUnitDir η).1 := by
    rw [← hα]
    have hper := planarUnitDir_add_int_mul_two_pi (-k) α
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hper
    exact congrArg Subtype.val hper.symm
  have hη_ge : θ i0 ≤ η := by
    have hle := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((α - θ i0) / (2 * Real.pi)))
    dsimp only [η, k]; linarith
  have hη_lt : η < θ i0 + 2 * Real.pi := by
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((α - θ i0) / (2 * Real.pi)))
    dsimp only [η, k]; linarith
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ θ i ≤ η)
  have hS_ne : S.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hη_ge⟩⟩
  let i : Fin m := S.max' hS_ne
  have hi_le : θ i ≤ η := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hlt_next : η < cyclicNext θ i := by
    dsimp only [cyclicNext]; split_ifs with hwrap
    · have hsucc0 : cyclicSucc i = i0 := by ext; simp [cyclicSucc, i0, hwrap]
      rwa [hsucc0]
    · by_contra hle; push Not at hle
      have hle_max := Finset.le_max' S (cyclicSucc i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hlt_succ : i < cyclicSucc i := by
        change i.1 < (i.1 + 1) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact absurd (lt_of_lt_of_le hlt_succ hle_max) (lt_irrefl i)
  have hgap_lt : cyclicGap θ i < Real.pi := hθ.cyclicGap_lt_pi i
  rcases lt_or_ge (η - θ i) (Real.pi / 2) with hleft | hright
  · refine ⟨i, ?_⟩
    rw [hvη, inner_planarUnitDir_self]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hleft⟩
  · refine ⟨cyclicSucc i, ?_⟩
    have hdiff_lt : cyclicNext θ i - η < Real.pi / 2 := by
      have : cyclicNext θ i - η = cyclicGap θ i - (η - θ i) := by dsimp only [cyclicGap]; ring
      linarith
    have hcos_eq : Real.cos (η - θ (cyclicSucc i)) = Real.cos (cyclicNext θ i - η) := by
      dsimp only [cyclicNext]; split_ifs
      · rw [show η - θ (cyclicSucc i) = -(θ (cyclicSucc i) + 2 * Real.pi - η) + 2 * Real.pi by
          ring, Real.cos_add_two_pi, Real.cos_neg]
      · rw [show η - θ (cyclicSucc i) = -(θ (cyclicSucc i) - η) by ring, Real.cos_neg]
    rw [hvη, inner_planarUnitDir_self, hcos_eq]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdiff_lt⟩

end CyclicMesh

/-! ### 2. Side-Length Formula and Crossing Points -/

section SideLengthAndCrossing

variable {m : ℕ}

/-- The signed edge length $L_i$ along the $i$-th hyperplane $\Pi(u_i, B_i)$:
$L_i = \frac{B_{i+1} - \langle u_{i+1}, u_i \rangle B_i}{\sin(\theta_{i+1} - \theta_i)} +
\frac{B_{i-1} - \langle u_{i-1}, u_i \rangle B_i}{\sin(\theta_i - \theta_{i-1})}$. -/
def sideLength (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) : ℝ :=
  (B (cyclicSucc i) -
      ⟪(planarUnitDir (θ (cyclicSucc i))).1, (planarUnitDir (θ i)).1⟫_ℝ * B i) /
    Real.sin (cyclicGapNext θ i) +
  (B (cyclicPred i) -
      ⟪(planarUnitDir (θ (cyclicPred i))).1, (planarUnitDir (θ i)).1⟫_ℝ * B i) /
    Real.sin (cyclicGapPrev θ i)

/-- Definitional unfolding of `sideLength`. -/
theorem sideLength_def (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    sideLength θ B i =
      (B (cyclicSucc i) -
          ⟪(planarUnitDir (θ (cyclicSucc i))).1, (planarUnitDir (θ i)).1⟫_ℝ * B i) /
        Real.sin (cyclicGapNext θ i) +
      (B (cyclicPred i) -
          ⟪(planarUnitDir (θ (cyclicPred i))).1, (planarUnitDir (θ i)).1⟫_ℝ * B i) /
        Real.sin (cyclicGapPrev θ i) := rfl

/-- Cosine form of `sideLength`. -/
theorem sideLength_eq_cos (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    sideLength θ B i =
      (B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) / Real.sin (cyclicGapNext θ i) +
      (B (cyclicPred i) - Real.cos (cyclicGapPrev θ i) * B i) / Real.sin (cyclicGapPrev θ i) := by
  rw [sideLength_def, cos_cyclicGapNext, cos_cyclicGapPrev]

/-- The crossing point $X_i = \Pi(u_i, B_i) \cap \Pi(u_{i+1}, B_{i+1})$. -/
def crossingPoint (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  B i • (planarUnitDir (θ i)).1 +
    ((B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) / Real.sin (cyclicGapNext θ i)) •
      planarTangentDir (θ i)

/-- Definitional unfolding of `crossingPoint`. -/
theorem crossingPoint_def (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    crossingPoint θ B i =
      B i • (planarUnitDir (θ i)).1 +
        ((B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) /
          Real.sin (cyclicGapNext θ i)) • planarTangentDir (θ i) := rfl

/-- Projection of `crossingPoint θ B i` onto `planarTangentDir (θ i)`. -/
theorem inner_crossingPoint_planarTangentDir (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    ⟪crossingPoint θ B i, planarTangentDir (θ i)⟫_ℝ =
      (B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) / Real.sin (cyclicGapNext θ i) := by
  rw [crossingPoint_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarUnitDir_planarTangentDir, real_inner_self_eq_norm_sq, norm_planarTangentDir]
  ring

/-- `crossingPoint θ B i` lies on `hyperplane (planarUnitDir (θ i)).1 (B i)`. -/
theorem crossingPoint_mem_hyperplane_self (θ : Fin m → ℝ) (B : Fin m → ℝ) (i : Fin m) :
    crossingPoint θ B i ∈ hyperplane (planarUnitDir (θ i)).1 (B i) := by
  rw [mem_hyperplane, real_inner_comm, crossingPoint_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
    inner_planarTangentDir_planarUnitDir, sub_self, Real.sin_zero]
  ring

/-- `crossingPoint θ B i` lies on `hyperplane (planarUnitDir (θ (cyclicSucc i))).1
(B (cyclicSucc i))`. -/
theorem crossingPoint_mem_hyperplane_next {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (i : Fin m) :
    crossingPoint θ B i ∈
      hyperplane (planarUnitDir (θ (cyclicSucc i))).1 (B (cyclicSucc i)) := by
  have hsin_ne : Real.sin (cyclicGapNext θ i) ≠ 0 := (hθ.sin_cyclicGapNext_pos i).ne'
  rw [mem_hyperplane, real_inner_comm, crossingPoint_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_planarUnitDir_self, inner_planarTangentDir_planarUnitDir,
    show Real.cos (θ i - θ (cyclicSucc i)) = Real.cos (cyclicGapNext θ i) by
      rw [← Real.cos_neg, neg_sub, ← inner_planarUnitDir_self, cos_cyclicGapNext],
    show Real.sin (θ (cyclicSucc i) - θ i) = Real.sin (cyclicGapNext θ i) by
      rw [← inner_planarTangentDir_planarUnitDir, sin_cyclicGapNext]]
  field_simp [hsin_ne]
  ring

/-- `crossingPoint θ B (cyclicPred i)` lies on `hyperplane (planarUnitDir (θ i)).1 (B i)`. -/
theorem crossingPoint_pred_mem_hyperplane_self {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (i : Fin m) :
    crossingPoint θ B (cyclicPred i) ∈ hyperplane (planarUnitDir (θ i)).1 (B i) := by
  simpa [cyclicSucc_cyclicPred] using crossingPoint_mem_hyperplane_next hθ B (cyclicPred i)

private lemma inner_crossingPoint_pred_planarTangentDir {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) (B : Fin m → ℝ) (i : Fin m) :
    ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ =
      -((B (cyclicPred i) - Real.cos (cyclicGapPrev θ i) * B i) /
        Real.sin (cyclicGapPrev θ i)) := by
  have hsin_ne : Real.sin (cyclicGapPrev θ i) ≠ 0 := (hθ.sin_cyclicGapPrev_pos i).ne'
  have hself : ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ i)).1⟫_ℝ = B i := by
    rw [real_inner_comm]; exact crossingPoint_pred_mem_hyperplane_self hθ B i
  have hpred : ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ =
      B (cyclicPred i) := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B (cyclicPred i)
  have hdecomp :
      ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ =
        ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ i)).1⟫_ℝ *
          ⟪(planarUnitDir (θ i)).1, (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ +
        ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ *
          ⟪planarTangentDir (θ i), (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ := by
    conv_lhs =>
      rw [eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir
        (crossingPoint θ B (cyclicPred i)) (θ i)]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hpred, hself, inner_planarUnitDir_self,
    show Real.cos (θ i - θ (cyclicPred i)) = Real.cos (cyclicGapPrev θ i) by
      rw [← Real.cos_neg, neg_sub, ← inner_planarUnitDir_self, cos_cyclicGapPrev],
    show ⟪planarTangentDir (θ i), (planarUnitDir (θ (cyclicPred i))).1⟫_ℝ =
      -Real.sin (cyclicGapPrev θ i) by rw [sin_cyclicGapPrev, neg_neg]] at hdecomp
  have hmul : ⟪crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ *
      Real.sin (cyclicGapPrev θ i) =
      -(B (cyclicPred i) - Real.cos (cyclicGapPrev θ i) * B i) := by linarith
  rw [eq_neg_iff_add_eq_zero]
  field_simp [hsin_ne]
  linarith

/-- Difference between adjacent crossing points equals `sideLength θ B i • planarTangentDir (θ i)`.
-/
theorem crossingPoint_sub_crossingPoint_pred {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (i : Fin m) :
    crossingPoint θ B i - crossingPoint θ B (cyclicPred i) =
      sideLength θ B i • planarTangentDir (θ i) := by
  have hself1 : ⟪crossingPoint θ B i, (planarUnitDir (θ i)).1⟫_ℝ = B i := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B i
  have hself2 : ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ i)).1⟫_ℝ = B i := by
    rw [real_inner_comm]; exact crossingPoint_pred_mem_hyperplane_self hθ B i
  calc crossingPoint θ B i - crossingPoint θ B (cyclicPred i)
      = ⟪crossingPoint θ B i - crossingPoint θ B (cyclicPred i), (planarUnitDir (θ i)).1⟫_ℝ •
          (planarUnitDir (θ i)).1 +
        ⟪crossingPoint θ B i - crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ •
          planarTangentDir (θ i) :=
        eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir _ (θ i)
    _ = (0 : ℝ) • (planarUnitDir (θ i)).1 + sideLength θ B i • planarTangentDir (θ i) := by
        rw [inner_sub_left, hself1, hself2, sub_self, inner_sub_left,
          inner_crossingPoint_planarTangentDir, inner_crossingPoint_pred_planarTangentDir hθ,
          sideLength_eq_cos]
        ring_nf
    _ = sideLength θ B i • planarTangentDir (θ i) := by rw [zero_smul, zero_add]

/-- Tangent inner product of the difference between adjacent crossing points equals `sideLength`. -/
theorem inner_crossingPoint_sub_tangentDir {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (i : Fin m) :
    ⟪crossingPoint θ B i - crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ =
      sideLength θ B i := by
  rw [crossingPoint_sub_crossingPoint_pred hθ B i, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_planarTangentDir, one_pow, mul_one]

/-- Euclidean distance between adjacent crossing points equals `|sideLength θ B i|`. -/
theorem norm_crossingPoint_sub {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (i : Fin m) :
    ‖crossingPoint θ B i - crossingPoint θ B (cyclicPred i)‖ = |sideLength θ B i| := by
  rw [crossingPoint_sub_crossingPoint_pred hθ B i, norm_smul, Real.norm_eq_abs,
    norm_planarTangentDir, mul_one]

/-- When $L_i \ge 0$, the Euclidean distance between $X_i$ and $X_{i-1}$ equals `sideLength θ B i`.
-/
theorem norm_crossingPoint_sub_eq {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    {B : Fin m → ℝ} {i : Fin m} (hL : 0 ≤ sideLength θ B i) :
    ‖crossingPoint θ B i - crossingPoint θ B (cyclicPred i)‖ = sideLength θ B i := by
  rw [norm_crossingPoint_sub hθ B i, abs_of_nonneg hL]

end SideLengthAndCrossing

/-! ### 3. 2D Non-Looping Equivalence and Loop Witness -/

section NonLoopingEquivalence

private def angSum {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d : ℕ) : ℝ :=
  ∑ s ∈ Finset.range d, cyclicGap θ (cyclicSucc^[s] a)

private lemma angSum_zero {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) : angSum θ a 0 = 0 := by simp [angSum]

private lemma angSum_succ {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d : ℕ) :
    angSum θ a (d + 1) = angSum θ a d + cyclicGap θ (cyclicSucc^[d] a) := by
  simp [angSum, Finset.sum_range_succ]

private lemma angSum_nonneg {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ) (a : Fin m)
    (d : ℕ) : 0 ≤ angSum θ a d := Finset.sum_nonneg fun _ _ ↦ (hθ.cyclicGap_pos _).le

private lemma angSum_mono {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ) (a : Fin m)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : angSum θ a d₁ ≤ angSum θ a d₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) fun _ _ _ ↦ (hθ.cyclicGap_pos _).le

private lemma cyclicSucc_iterate_val {m : ℕ} (a : Fin m) (d : ℕ) :
    (cyclicSucc^[d] a).1 = (a.1 + d) % m := by
  induction d with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change ((cyclicSucc^[d] a).1 + 1) % m = (a.1 + (d + 1)) % m
    rw [ih, Nat.mod_add_mod, add_assoc]

private lemma cyclicSucc_iterate_m {m : ℕ} (a : Fin m) : cyclicSucc^[m] a = a := by
  ext; rw [cyclicSucc_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma exists_cyclicSucc_iterate {m : ℕ} (a b : Fin m) :
    ∃ d < m, cyclicSucc^[d] a = b := by
  refine ⟨(b.1 + m - a.1) % m, Nat.mod_lt _ a.pos, ?_⟩
  ext; rw [cyclicSucc_iterate_val, Nat.add_mod_mod,
    show a.1 + (b.1 + m - a.1) = b.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

private lemma angSum_m_eq_two_pi {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (a : Fin m) : angSum θ a m = 2 * Real.pi := by
  let f : Fin m → Fin m := fun s ↦ cyclicSucc^[s.1] a
  have hf_inj : Function.Injective f := by
    intro s t hst
    have hm1 : (a.1 + s.1) % m = (a.1 + t.1) % m := by
      simpa [f, cyclicSucc_iterate_val] using congrArg Fin.val hst
    have hmodeq : s.1 ≡ t.1 [MOD m] := Nat.ModEq.add_left_cancel' a.1 hm1
    ext; simpa [Nat.ModEq, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] using hmodeq
  let e : Fin m ≃ Fin m := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  calc angSum θ a m
      = ∑ s : Fin m, cyclicGap θ (f s) := by
          dsimp only [angSum, f]; rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ i : Fin m, cyclicGap θ i := Equiv.sum_comp e (cyclicGap θ)
    _ = 2 * Real.pi := hθ.sum_cyclicGap_eq_two_pi

private lemma angSum_add {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d₁ d₂ : ℕ) :
    angSum θ a (d₁ + d₂) = angSum θ a d₁ + angSum θ (cyclicSucc^[d₁] a) d₂ := by
  dsimp only [angSum]; rw [Finset.sum_range_add]; congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [add_comm d₁ s, Function.iterate_add_apply]

private lemma theta_add_angSum_mod {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d : ℕ) :
    ∃ k : ℤ, θ a + angSum θ a d = θ (cyclicSucc^[d] a) + (k : ℝ) * (2 * Real.pi) := by
  induction d with
  | zero => exact ⟨0, by simp [angSum_zero]⟩
  | succ d ih =>
    obtain ⟨k, hk⟩ := ih
    rw [angSum_succ, ← add_assoc, hk, Function.iterate_succ_apply']
    dsimp only [cyclicGap, cyclicNext]; split_ifs
    · exact ⟨k + 1, by push_cast; ring⟩
    · exact ⟨k, by ring⟩

private lemma planarUnitDir_theta_iterate {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d : ℕ) :
    planarUnitDir (θ (cyclicSucc^[d] a)) = planarUnitDir (θ a + angSum θ a d) := by
  obtain ⟨k, hk⟩ := theta_add_angSum_mod θ a d; rw [hk, planarUnitDir_add_int_mul_two_pi]

private lemma planarTangentDir_theta_iterate {m : ℕ} (θ : Fin m → ℝ) (a : Fin m) (d : ℕ) :
    planarTangentDir (θ (cyclicSucc^[d] a)) = planarTangentDir (θ a + angSum θ a d) := by
  obtain ⟨k, hk⟩ := theta_add_angSum_mod θ a d; rw [hk, planarTangentDir_add_int_mul_two_pi]

private lemma crossingPoint_iterate_sub {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    (B : Fin m → ℝ) (a : Fin m) (d : ℕ) :
    crossingPoint θ B (cyclicSucc^[d] a) - crossingPoint θ B a =
      ∑ s ∈ Finset.range d,
        sideLength θ B (cyclicSucc^[s + 1] a) • planarTangentDir (θ (cyclicSucc^[s + 1] a)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]; simp only [Function.iterate_succ_apply']
    have hstep := crossingPoint_sub_crossingPoint_pred hθ B (cyclicSucc (cyclicSucc^[d] a))
    rw [cyclicPred_cyclicSucc] at hstep; rw [← hstep]; abel

private lemma crossingPoint_mem_halfspace_of_angSum_le_pi {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k)
    {a : Fin m} {d : ℕ} (hd : angSum θ a d ≤ Real.pi) :
    ⟪(planarUnitDir (θ (cyclicSucc^[d] a))).1, crossingPoint θ B a⟫_ℝ ≤ B (cyclicSucc^[d] a) ∧
      ⟪(planarUnitDir (θ a)).1, crossingPoint θ B (cyclicSucc^[d] a)⟫_ℝ ≤ B a := by
  let b := cyclicSucc^[d] a
  have hdiff := crossingPoint_iterate_sub hθ B a d
  have hb_mem : ⟪crossingPoint θ B b, (planarUnitDir (θ b)).1⟫_ℝ = B b := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B b
  have ha_mem : ⟪crossingPoint θ B a, (planarUnitDir (θ a)).1⟫_ℝ = B a := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B a
  have h1 : 0 ≤ ⟪crossingPoint θ B b - crossingPoint θ B a, (planarUnitDir (θ b)).1⟫_ℝ := by
    change 0 ≤ ⟪crossingPoint θ B (cyclicSucc^[d] a) - crossingPoint θ B a,
      (planarUnitDir (θ (cyclicSucc^[d] a))).1⟫_ℝ
    rw [hdiff, sum_inner]
    refine Finset.sum_nonneg fun s hs ↦ ?_
    have hs_lt : s + 1 ≤ d := Finset.mem_range.mp hs
    rw [real_inner_smul_left, planarTangentDir_theta_iterate, planarUnitDir_theta_iterate,
      inner_planarTangentDir_planarUnitDir]
    have harg : angSum θ a (s + 1) ≤ angSum θ a d := angSum_mono hθ a hs_lt
    have hsin : 0 ≤ Real.sin ((θ a + angSum θ a d) - (θ a + angSum θ a (s + 1))) := by
      rw [show (θ a + angSum θ a d) - (θ a + angSum θ a (s + 1)) =
        angSum θ a d - angSum θ a (s + 1) by ring]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [angSum_nonneg hθ a (s + 1)])
    exact mul_nonneg (hL _) hsin
  have h2 : ⟪crossingPoint θ B b - crossingPoint θ B a, (planarUnitDir (θ a)).1⟫_ℝ ≤ 0 := by
    change ⟪crossingPoint θ B (cyclicSucc^[d] a) - crossingPoint θ B a,
      (planarUnitDir (θ a)).1⟫_ℝ ≤ 0
    rw [hdiff, sum_inner]
    refine Finset.sum_nonpos fun s hs ↦ ?_
    have hs_lt : s + 1 ≤ d := Finset.mem_range.mp hs
    rw [real_inner_smul_left, planarTangentDir_theta_iterate, inner_planarTangentDir_planarUnitDir]
    have harg1 : 0 ≤ angSum θ a (s + 1) := angSum_nonneg hθ a (s + 1)
    have harg2 : angSum θ a (s + 1) ≤ Real.pi := (angSum_mono hθ a hs_lt).trans hd
    have hsin : Real.sin (θ a - (θ a + angSum θ a (s + 1))) ≤ 0 := by
      rw [show θ a - (θ a + angSum θ a (s + 1)) = -angSum θ a (s + 1) by ring, Real.sin_neg]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi harg1 harg2]
    exact mul_nonpos_of_nonneg_of_nonpos (hL _) hsin
  rw [inner_sub_left, hb_mem] at h1
  rw [inner_sub_left, ha_mem] at h2
  dsimp only [b] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm]; linarith
  · rw [real_inner_comm]; linarith

/-- Forward non-looping theorem: if `sideLength θ B k ≥ 0` for all `k`, then every crossing point
`crossingPoint θ B i` belongs to `BPrime (fun j ↦ planarUnitDir (θ j)) B`. -/
theorem mem_BPrime_crossingPoint_of_sideLength_nonneg {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k) (i : Fin m) :
    crossingPoint θ B i ∈ BPrime (fun j ↦ planarUnitDir (θ j)) B := by
  rw [mem_BPrime]
  intro j
  obtain ⟨d, hd_lt, hd_eq⟩ := exists_cyclicSucc_iterate i j
  have hsum : angSum θ i d + angSum θ j (m - d) = 2 * Real.pi := by
    rw [← hd_eq, ← angSum_add θ i d (m - d), Nat.add_sub_of_le hd_lt.le, angSum_m_eq_two_pi hθ i]
  rcases le_or_gt (angSum θ i d) Real.pi with hle | hgt
  · have hpair := crossingPoint_mem_halfspace_of_angSum_le_pi hθ hL hle
    simpa [hd_eq] using hpair.1
  · have hle' : angSum θ j (m - d) ≤ Real.pi := by linarith
    have hpair := crossingPoint_mem_halfspace_of_angSum_le_pi hθ hL hle'
    have hback : cyclicSucc^[m - d] j = i := by
      rw [← hd_eq, ← Function.iterate_add_apply, add_comm (m - d) d,
        Nat.add_sub_of_le hd_lt.le, cyclicSucc_iterate_m]
    simpa [hback] using hpair.2

/-- If `sideLength θ B k ≥ 0` for all `k`, then `BPrime (fun j ↦ planarUnitDir (θ j)) B` is
nonempty. -/
theorem BPrime_nonempty_of_sideLength_nonneg {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k) :
    (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty :=
  ⟨crossingPoint θ B ⟨0, hθ.pos⟩,
    mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL ⟨0, hθ.pos⟩⟩

/-- If `sideLength θ B k ≥ 0` for all `k`, then `BPrimeBody` attains exact outreach $B_i$ along
every mesh direction $u_i$. -/
theorem innerSupportFun_BPrimeBody_eq_of_sideLength_nonneg {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k)
    (hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty)
    (hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin m, 0 < ⟪v.1, (planarUnitDir (θ i)).1⟫_ℝ) (i : Fin m) :
    (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan).innerSupportFun
        (planarUnitDir (θ i)).1 = B i := by
  refine le_antisymm (innerSupportFun_BPrimeBody_le i) ?_
  have hinner : ⟪crossingPoint θ B i, (planarUnitDir (θ i)).1⟫_ℝ = B i := by
    rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B i
  rw [← hinner]
  exact (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan).inner_le_innerSupportFun
    (planarUnitDir (θ i)).1 (mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL i)

/-- When `sideLength θ B k ≥ 0` for all `k`, the supporting face `BPrime u B ∩ hyperplane (u i).1
(B i)` equals the closed segment between `crossingPoint θ B (cyclicPred i)` and
`crossingPoint θ B i`. -/
theorem BPrime_inter_hyperplane_eq_segment {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ} (hL : ∀ k, 0 ≤ sideLength θ B k) (i : Fin m) :
    BPrime (fun j ↦ planarUnitDir (θ j)) B ∩ hyperplane (planarUnitDir (θ i)).1 (B i) =
      segment ℝ (crossingPoint θ B (cyclicPred i)) (crossingPoint θ B i) := by
  apply Subset.antisymm
  · intro x ⟨hx_BPrime, hx_hyp⟩
    rw [mem_hyperplane, real_inner_comm] at hx_hyp
    rw [mem_BPrime] at hx_BPrime
    set t := planarTangentDir (θ i)
    set c : ℝ := ⟪x, t⟫_ℝ
    set cNext : ℝ :=
      (B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) / Real.sin (cyclicGapNext θ i)
    set cPrev : ℝ :=
      -((B (cyclicPred i) - Real.cos (cyclicGapPrev θ i) * B i) / Real.sin (cyclicGapPrev θ i))
    have hx_decomp : x = B i • (planarUnitDir (θ i)).1 + c • t := by
      conv_lhs => rw [eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir x (θ i), hx_hyp]
    have hXcurr : crossingPoint θ B i = B i • (planarUnitDir (θ i)).1 + cNext • t := rfl
    have hXprev : crossingPoint θ B (cyclicPred i) = B i • (planarUnitDir (θ i)).1 + cPrev • t := by
      conv_lhs =>
        rw [eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir
          (crossingPoint θ B (cyclicPred i)) (θ i)]
      have h1 : ⟪crossingPoint θ B (cyclicPred i), (planarUnitDir (θ i)).1⟫_ℝ = B i := by
        rw [real_inner_comm]; exact crossingPoint_pred_mem_hyperplane_self hθ B i
      rw [h1, inner_crossingPoint_pred_planarTangentDir hθ B i]
    have h_le_cNext : c ≤ cNext := by
      have hsucc := hx_BPrime (cyclicSucc i)
      rw [hx_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_planarUnitDir_self,
        show ⟪(planarUnitDir (θ (cyclicSucc i))).1, t⟫_ℝ = Real.sin (cyclicGapNext θ i) by
          rw [real_inner_comm, sin_cyclicGapNext],
        show Real.cos (θ (cyclicSucc i) - θ i) = Real.cos (cyclicGapNext θ i) by
          rw [← inner_planarUnitDir_self, cos_cyclicGapNext]] at hsucc
      exact (le_div_iff₀ (hθ.sin_cyclicGapNext_pos i)).mpr (by linarith)
    have hcPrev_le : cPrev ≤ c := by
      have hpred := hx_BPrime (cyclicPred i)
      rw [hx_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_planarUnitDir_self,
        show ⟪(planarUnitDir (θ (cyclicPred i))).1, t⟫_ℝ = -Real.sin (cyclicGapPrev θ i) by
          rw [real_inner_comm, sin_cyclicGapPrev, neg_neg],
        show Real.cos (θ (cyclicPred i) - θ i) = Real.cos (cyclicGapPrev θ i) by
          rw [← inner_planarUnitDir_self, cos_cyclicGapPrev]] at hpred
      dsimp only [cPrev]
      rw [neg_le, le_div_iff₀ (hθ.sin_cyclicGapPrev_pos i)]
      linarith
    have hdiff_eq : cNext - cPrev = sideLength θ B i := by
      rw [sideLength_eq_cos]; dsimp only [cNext, cPrev]; ring
    rcases eq_or_lt_of_le (hdiff_eq.symm ▸ hL i : 0 ≤ cNext - cPrev) with hzero | hpos
    · have hc_eq : c = cPrev := by linarith
      rw [show x = crossingPoint θ B (cyclicPred i) by rw [hx_decomp, hXprev, hc_eq]]
      exact left_mem_segment ℝ _ _
    · let s : ℝ := (c - cPrev) / (cNext - cPrev)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      rw [hXprev, hXcurr, hx_decomp]
      have hcoeff : (1 - s) * cPrev + s * cNext = c := by
        dsimp only [s]; field_simp [hpos.ne']; ring
      simp only [smul_add, smul_smul]
      rw [show ((1 - s) * B i) • (planarUnitDir (θ i)).1 + ((1 - s) * cPrev) • t +
          ((s * B i) • (planarUnitDir (θ i)).1 + (s * cNext) • t) =
          ((1 - s) * B i + s * B i) • (planarUnitDir (θ i)).1 +
          ((1 - s) * cPrev + s * cNext) • t by
        rw [add_smul, add_smul]; abel]
      rw [show (1 - s) * B i + s * B i = B i by ring, hcoeff]
  · have hconv : Convex ℝ
        (BPrime (fun j ↦ planarUnitDir (θ j)) B ∩ hyperplane (planarUnitDir (θ i)).1 (B i)) :=
      (convex_BPrime _ _).inter (convex_hyperplane _ _)
    exact hconv.segment_subset
      ⟨mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL (cyclicPred i),
        crossingPoint_pred_mem_hyperplane_self hθ B i⟩
      ⟨mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hL i,
        crossingPoint_mem_hyperplane_self θ B i⟩

/-- Converse non-looping lemma from support points: if each hyperplane $\Pi(u_i, B_i)$ contains a
point $p_i \in \mathcal{B}'$, then `0 ≤ sideLength θ B i` for all `i`. -/
theorem sideLength_nonneg_of_inner_eq {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    {B : Fin m → ℝ} {p : Fin m → EuclideanSpace ℝ (Fin 2)}
    (heq : ∀ i, ⟪p i, (planarUnitDir (θ i)).1⟫_ℝ = B i)
    (hle : ∀ i j, ⟪p i, (planarUnitDir (θ j)).1⟫_ℝ ≤ B j) (i : Fin m) :
    0 ≤ sideLength θ B i := by
  let c : ℝ := ⟪p i, planarTangentDir (θ i)⟫_ℝ
  have hp_decomp : p i = B i • (planarUnitDir (θ i)).1 + c • planarTangentDir (θ i) := by
    conv_lhs => rw [eq_inner_smul_planarUnitDir_add_inner_smul_planarTangentDir (p i) (θ i), heq i]
  have hsucc := hle i (cyclicSucc i)
  rw [hp_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarUnitDir_self, inner_planarTangentDir_planarUnitDir,
    show Real.cos (θ i - θ (cyclicSucc i)) = Real.cos (cyclicGapNext θ i) by
      rw [← Real.cos_neg, neg_sub, ← inner_planarUnitDir_self, cos_cyclicGapNext],
    show Real.sin (θ (cyclicSucc i) - θ i) = Real.sin (cyclicGapNext θ i) by
      rw [← inner_planarTangentDir_planarUnitDir, sin_cyclicGapNext]] at hsucc
  have hpred := hle i (cyclicPred i)
  rw [hp_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_planarUnitDir_self, inner_planarTangentDir_planarUnitDir,
    show Real.cos (θ i - θ (cyclicPred i)) = Real.cos (cyclicGapPrev θ i) by
      rw [← Real.cos_neg, neg_sub, ← inner_planarUnitDir_self, cos_cyclicGapPrev],
    show Real.sin (θ (cyclicPred i) - θ i) = -Real.sin (cyclicGapPrev θ i) by
      rw [← inner_planarTangentDir_planarUnitDir, sin_cyclicGapPrev, neg_neg]] at hpred
  have hc_upper : c ≤
      (B (cyclicSucc i) - Real.cos (cyclicGapNext θ i) * B i) / Real.sin (cyclicGapNext θ i) :=
    (le_div_iff₀ (hθ.sin_cyclicGapNext_pos i)).mpr (by linarith)
  have hc_lower :
      -((B (cyclicPred i) - Real.cos (cyclicGapPrev θ i) * B i) / Real.sin (cyclicGapPrev θ i)) ≤
        c := by
    rw [neg_le, le_div_iff₀ (hθ.sin_cyclicGapPrev_pos i)]; linarith
  rw [sideLength_eq_cos]
  linarith

/-- Converse non-looping lemma from `BPrimeBody`: if `BPrimeBody` attains outreach `B i` at every
mesh direction `u i`, then `0 ≤ sideLength θ B i` for all `i`. -/
theorem sideLength_nonneg_of_innerSupportFun_eq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) {B : Fin m → ℝ}
    {hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty}
    {hspan : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ i : Fin m, 0 < ⟪v.1, (planarUnitDir (θ i)).1⟫_ℝ}
    (heq : ∀ i, (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan).innerSupportFun
      (planarUnitDir (θ i)).1 = B i) (i : Fin m) :
    0 ≤ sideLength θ B i := by
  let K := BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne hspan
  let p : Fin m → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Classical.choose (K.exists_mem_inner_eq_innerSupportFun (planarUnitDir (θ k)).1)
  have hp : ∀ k, p k ∈ K ∧ ⟪p k, (planarUnitDir (θ k)).1⟫_ℝ =
      K.innerSupportFun (planarUnitDir (θ k)).1 := fun k ↦
    Classical.choose_spec (K.exists_mem_inner_eq_innerSupportFun (planarUnitDir (θ k)).1)
  exact sideLength_nonneg_of_inner_eq hθ
    (fun k ↦ (hp k).2.trans (heq k))
    (fun a b ↦ by rw [real_inner_comm]; exact (mem_BPrimeBody.mp (hp a).1) b) i

/-- Converse non-looping lemma from `outreach`: if `outreach (BPrime u B) (u i).1 = B i` for all
`i`, then `0 ≤ sideLength θ B i` for all `i`. -/
theorem sideLength_nonneg_of_outreach_eq {m : ℕ} {θ : Fin m → ℝ} (hθ : IsOrderedPlanarMesh θ)
    {B : Fin m → ℝ}
    (heq : ∀ i, outreach (BPrime (fun j ↦ planarUnitDir (θ j)) B) (planarUnitDir (θ i)).1 = B i)
    (i : Fin m) : 0 ≤ sideLength θ B i := by
  have hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty := by
    by_contra hemp
    have hemp' := Set.not_nonempty_iff_eq_empty.mp hemp
    have hB0 : ∀ j, B j = 0 := fun j ↦ by
      have h := heq j
      rw [hemp', outreach_def, Set.image_empty, Real.sSup_empty] at h
      exact h.symm
    exact hemp ⟨0, mem_BPrime.mpr fun j ↦ by simp [hB0 j]⟩
  have hspan := positiveSpan_of_isOrderedPlanarMesh hθ
  refine sideLength_nonneg_of_innerSupportFun_eq hθ (hne := hne) (hspan := hspan) (fun j ↦ ?_) i
  rw [← outreach_convexBody]
  exact heq j

/-- Exact 2D non-looping equivalence in terms of `BPrimeBody.innerSupportFun`:
$L_i \ge 0$ for all $i$ if and only if $\mathcal{B}'$ is nonempty and
$B(\mathcal{B}', u_i) = B_i$ for all $i$. -/
theorem forall_sideLength_nonneg_iff_innerSupportFun_eq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) (B : Fin m → ℝ) :
    (∀ i, 0 ≤ sideLength θ B i) ↔
      ∃ hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty,
        ∀ i, (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne
          (positiveSpan_of_isOrderedPlanarMesh hθ)).innerSupportFun
            (planarUnitDir (θ i)).1 = B i := by
  refine ⟨fun hL ↦ ⟨BPrime_nonempty_of_sideLength_nonneg hθ hL, ?_⟩, fun ⟨_, heq⟩ ↦ ?_⟩
  · exact innerSupportFun_BPrimeBody_eq_of_sideLength_nonneg hθ hL
      (BPrime_nonempty_of_sideLength_nonneg hθ hL) (positiveSpan_of_isOrderedPlanarMesh hθ)
  · exact sideLength_nonneg_of_innerSupportFun_eq hθ heq

/-- Exact 2D non-looping equivalence in terms of `outreach (BPrime u B)`:
$L_i \ge 0$ for all $i$ if and only if $\mathrm{outreach}(\mathcal{B}', u_i) = B_i$ for all $i$.
-/
theorem forall_sideLength_nonneg_iff_outreach_eq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : IsOrderedPlanarMesh θ) (B : Fin m → ℝ) :
    (∀ i, 0 ≤ sideLength θ B i) ↔
      ∀ i, outreach (BPrime (fun j ↦ planarUnitDir (θ j)) B) (planarUnitDir (θ i)).1 = B i := by
  refine ⟨fun hL i ↦ ?_, fun heq i ↦ sideLength_nonneg_of_outreach_eq hθ heq i⟩
  have hne := BPrime_nonempty_of_sideLength_nonneg hθ hL
  have hspan := positiveSpan_of_isOrderedPlanarMesh hθ
  rw [← coe_BPrimeBody (hne := hne) (hspan := hspan), outreach_convexBody]
  exact innerSupportFun_BPrimeBody_eq_of_sideLength_nonneg hθ hL hne hspan i

/-- Concrete planar looping witness: for an ordered 4-direction mesh and non-empty half-space
intersection `BPrime u B`, a negative side length `sideLength θ B i < 0` flips the crossing
points and produces $\mathcal{B}' \cap \Pi_i = \emptyset$ and $B(\mathcal{B}', u_i) < B_i$. -/
theorem exists_sideLength_neg_not_mem_hyperplane :
    ∃ (θ : Fin 4 → ℝ) (B : Fin 4 → ℝ) (i : Fin 4)
      (hθ : IsOrderedPlanarMesh θ)
      (hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty),
      sideLength θ B i < 0 ∧
      ⟪crossingPoint θ B i - crossingPoint θ B (cyclicPred i), planarTangentDir (θ i)⟫_ℝ < 0 ∧
      BPrime (fun j ↦ planarUnitDir (θ j)) B ∩ hyperplane (planarUnitDir (θ i)).1 (B i) = ∅ ∧
      (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne
        (positiveSpan_of_isOrderedPlanarMesh hθ)).innerSupportFun
          (planarUnitDir (θ i)).1 < B i := by
  let θ : Fin 4 → ℝ := fun k ↦
    if k.1 = 0 then Real.pi / 4
    else if k.1 = 1 then Real.pi / 2
    else if k.1 = 2 then 3 * Real.pi / 4
    else 3 * Real.pi / 2
  let B : Fin 4 → ℝ := fun k ↦ if k.1 = 1 then 2 else 1
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hθ : IsOrderedPlanarMesh θ := by
    refine ⟨by decide, by change 0 ≤ Real.pi / 4; positivity, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        (simp [θ]; linarith [Real.pi_pos])
    · change 3 * Real.pi / 2 < 2 * Real.pi; linarith [Real.pi_pos]
    · intro j
      fin_cases j <;> simp [cyclicGap, cyclicNext, cyclicSucc, θ] <;> linarith [Real.pi_pos]
  have hne : (BPrime (fun j ↦ planarUnitDir (θ j)) B).Nonempty :=
    ⟨0, mem_BPrime.mpr fun j ↦ by rw [inner_zero_right]; fin_cases j <;> norm_num [B]⟩
  have hL1_neg : sideLength θ B 1 < 0 := by
    have hgap1_next : cyclicGapNext θ 1 = Real.pi / 4 := by
      simp [cyclicGapNext, cyclicNext, cyclicSucc, θ]; ring
    have hgap1_prev : cyclicGapPrev θ 1 = Real.pi / 4 := by
      simp [cyclicGapPrev, cyclicPrev, cyclicPred, θ]; ring
    have hsucc1 : cyclicSucc (1 : Fin 4) = 2 := by decide
    have hpred1 : cyclicPred (1 : Fin 4) = 0 := by decide
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hL1 : sideLength θ B 1 = 2 * (Real.sqrt 2 - 2) := by
      rw [sideLength_eq_cos, hgap1_next, hgap1_prev, Real.cos_pi_div_four, Real.sin_pi_div_four,
        hsucc1, hpred1]
      dsimp [B]; field_simp [hsq2]; nlinarith
    linarith
  have hx1_le : ∀ x ∈ BPrime (fun j ↦ planarUnitDir (θ j)) B, x 1 ≤ Real.sqrt 2 := by
    intro x hx; rw [mem_BPrime] at hx
    have h0 := hx 0; have h2 := hx 2; rw [inner_euclideanFinTwo] at h0 h2
    have h0_val : (planarUnitDir (θ 0)).1 0 = Real.sqrt 2 / 2 ∧
        (planarUnitDir (θ 0)).1 1 = Real.sqrt 2 / 2 := by
      simp [θ, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2_val : (planarUnitDir (θ 2)).1 0 = -(Real.sqrt 2 / 2) ∧
        (planarUnitDir (θ 2)).1 1 = Real.sqrt 2 / 2 := by
      change Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
        Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      exact ⟨rfl, rfl⟩
    rw [h0_val.1, h0_val.2, show B 0 = 1 from rfl] at h0
    rw [h2_val.1, h2_val.2, show B 2 = 1 from rfl] at h2
    have hsum : Real.sqrt 2 * x 1 ≤ 2 := by linarith
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hinter_empty :
      BPrime (fun j ↦ planarUnitDir (θ j)) B ∩ hyperplane (planarUnitDir (θ 1)).1 (B 1) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_hyperplane, mem_empty_iff_false, iff_false, not_and]
    intro hx_bp hx_hyp
    have hx1 := hx1_le x hx_bp
    have hu1 : ⟪(planarUnitDir (θ 1)).1, x⟫_ℝ = x 1 := by
      rw [inner_euclideanFinTwo]; simp [θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hu1, show B 1 = 2 from rfl] at hx_hyp; linarith
  have hsup_lt :
      (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne
        (positiveSpan_of_isOrderedPlanarMesh hθ)).innerSupportFun
          (planarUnitDir (θ 1)).1 < B 1 := by
    have hle : (BPrimeBody (fun j ↦ planarUnitDir (θ j)) B hne
        (positiveSpan_of_isOrderedPlanarMesh hθ)).innerSupportFun
          (planarUnitDir (θ 1)).1 ≤ Real.sqrt 2 := by
      rw [ConvexBody.innerSupportFun_le_iff]; intro x hx; rw [inner_euclideanFinTwo]
      have hu1 : (planarUnitDir (θ 1)).1 0 = 0 ∧ (planarUnitDir (θ 1)).1 1 = 1 := by
        simp [θ, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hu1.1, hu1.2]; simpa using hx1_le x hx
    rw [show B 1 = 2 from rfl]; linarith
  refine ⟨θ, B, 1, hθ, hne, hL1_neg, ?_, hinter_empty, hsup_lt⟩
  rwa [inner_crossingPoint_sub_tangentDir hθ B 1]

end NonLoopingEquivalence

/-! ### 4. Two-Dimensional Linear Program Equivalence -/

section PlanarLinearProgram

variable {m : ℕ} {C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
variable {θ : Fin m → ℝ} {w : Fin m → ℝ} {B : Fin m → ℝ}

/-- Feasibility predicate for the simplified two-dimensional linear program:
$L_i \ge 0$ and $B_i \ge C(u_i)$ for all $i$. -/
def IsLP2DFeasible (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (θ : Fin m → ℝ)
    (B : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ sideLength θ B i) ∧ ∀ i, C (planarUnitDir (θ i)) ≤ B i

/-- Definitional unfolding of `IsLP2DFeasible`. -/
theorem isLP2DFeasible_def (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (θ : Fin m → ℝ)
    (B : Fin m → ℝ) : IsLP2DFeasible C θ B =
      ((∀ i, 0 ≤ sideLength θ B i) ∧ ∀ i, C (planarUnitDir (θ i)) ≤ B i) := rfl

/-- Characterization of `IsLP2DFeasible`. -/
@[simp, grind =]
theorem isLP2DFeasible_iff : IsLP2DFeasible C θ B ↔
    (∀ i, 0 ≤ sideLength θ B i) ∧ ∀ i, C (planarUnitDir (θ i)) ≤ B i := Iff.rfl

/-- Optimality predicate for the two-dimensional linear program. -/
def IsLP2DOptimal (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (θ : Fin m → ℝ)
    (w : Fin m → ℝ) (B : Fin m → ℝ) : Prop :=
  IsLP2DFeasible C θ B ∧ ∀ B', IsLP2DFeasible C θ B' → lpObj w B ≤ lpObj w B'

/-- Definitional unfolding of `IsLP2DOptimal`. -/
theorem isLP2DOptimal_def (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (θ : Fin m → ℝ)
    (w : Fin m → ℝ) (B : Fin m → ℝ) : IsLP2DOptimal C θ w B =
      (IsLP2DFeasible C θ B ∧ ∀ B', IsLP2DFeasible C θ B' → lpObj w B ≤ lpObj w B') := rfl

/-- Characterization of `IsLP2DOptimal`. -/
@[simp, grind =]
theorem isLP2DOptimal_iff : IsLP2DOptimal C θ w B ↔
    IsLP2DFeasible C θ B ∧ ∀ B', IsLP2DFeasible C θ B' → lpObj w B ≤ lpObj w B' := Iff.rfl

/-- Every feasible 2D LP vector `B` yields an explicit general-LP feasible pair
`(crossingPoint θ B, B)`. -/
theorem lpFeasible_crossingPoint_of_isLP2DFeasible (hθ : IsOrderedPlanarMesh θ)
    (hB : IsLP2DFeasible C θ B) :
    IsLPFeasible C (fun i ↦ planarUnitDir (θ i)) (crossingPoint θ B) B := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hmem : ⟪crossingPoint θ B i, (planarUnitDir (θ i)).1⟫_ℝ = B i := by
      rw [real_inner_comm]; exact crossingPoint_mem_hyperplane_self θ B i
    exact (hB.2 i).trans_eq hmem.symm
  · rw [real_inner_comm]
    exact mem_BPrime.mp (mem_BPrime_crossingPoint_of_sideLength_nonneg hθ hB.1 i) j

/-- Every feasible 2D LP vector `B` produces an `IsLPFeasible` pair `(p, B)`. -/
theorem exists_lpFeasible_of_isLP2DFeasible (hθ : IsOrderedPlanarMesh θ)
    (hB : IsLP2DFeasible C θ B) :
    ∃ p, IsLPFeasible C (fun i ↦ planarUnitDir (θ i)) p B :=
  ⟨crossingPoint θ B, lpFeasible_crossingPoint_of_isLP2DFeasible hθ hB⟩

/-- Tightening an `IsLPFeasible` solution `(p, B)` to `B' i := (BStar p).innerSupportFun (u i).1`
yields a 2D LP feasible vector `B'` with `B' i ≤ B i` and `lpObj w B' ≤ lpObj w B`. -/
theorem isLP2DFeasible_of_isLPFeasible_tight (hθ : IsOrderedPlanarMesh θ)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hpB : IsLPFeasible C (fun i ↦ planarUnitDir (θ i)) p B)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ B' : Fin m → ℝ, IsLP2DFeasible C θ B' ∧ (∀ i, B' i ≤ B i) ∧
      lpObj w B' ≤ lpObj w B := by
  let _ : NeZero m := hθ.neZero
  let u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i ↦ planarUnitDir (θ i)
  let K := BStar p
  let B' : Fin m → ℝ := fun i ↦ K.innerSupportFun (u i).1
  have hB'_le : ∀ i, B' i ≤ B i := fun i ↦ innerSupportFun_BStar_le_of_isLPFeasible hpB i
  have hB'_geC : ∀ i, C (u i) ≤ B' i := fun i ↦ BStar_mem_discFeasible hpB (u i) ⟨i, rfl⟩
  let q : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦
    Classical.choose (K.exists_mem_inner_eq_innerSupportFun (u i).1)
  have hq : ∀ i, q i ∈ K ∧ ⟪q i, (u i).1⟫_ℝ = B' i := fun i ↦
    Classical.choose_spec (K.exists_mem_inner_eq_innerSupportFun (u i).1)
  have hL : ∀ i, 0 ≤ sideLength θ B' i := fun i ↦
    sideLength_nonneg_of_inner_eq hθ (fun k ↦ (hq k).2)
      (fun a b ↦ K.inner_le_innerSupportFun (u b).1 (hq a).1) i
  refine ⟨B', ⟨hL, hB'_geC⟩, hB'_le, ?_⟩
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hB'_le i) (hw i)

/-- Unconditional existence of an optimal 2D LP solution whenever all weights are nonnegative. -/
theorem exists_isLP2DOptimal (hθ : IsOrderedPlanarMesh θ) (hw : ∀ i, 0 ≤ w i) :
    ∃ B : Fin m → ℝ, IsLP2DOptimal C θ w B := by
  let u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i ↦ planarUnitDir (θ i)
  obtain ⟨p, B₀, hpB₀⟩ := exists_isLPOptimal C u hw
  obtain ⟨B', hB'feas, _, hobj_le⟩ := isLP2DFeasible_of_isLPFeasible_tight hθ hpB₀.1 hw
  refine ⟨B', hB'feas, fun B'' hB'' ↦ ?_⟩
  obtain ⟨p'', hp''⟩ := exists_lpFeasible_of_isLP2DFeasible hθ hB''
  exact hobj_le.trans (hpB₀.2 p'' B'' hp'')

/-- The discrete optimal value equals the infimum of `lpObj w B` over `IsLP2DFeasible` vectors
when weights are nonnegative. -/
theorem discOptVal_eq_sInf_lp2DObj (hθ : IsOrderedPlanarMesh θ) (hw : ∀ i, 0 ≤ w i) :
    discOptVal C (fun i ↦ planarUnitDir (θ i)) w =
      sInf {r : ℝ | ∃ B, IsLP2DFeasible C θ B ∧ lpObj w B = r} := by
  let u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i ↦ planarUnitDir (θ i)
  rw [discOptVal_eq_sInf_lpObj C u hw]
  have hne2d : {r : ℝ | ∃ B, IsLP2DFeasible C θ B ∧ lpObj w B = r}.Nonempty := by
    obtain ⟨B, hopt⟩ := exists_isLP2DOptimal hθ (C := C) hw
    exact ⟨lpObj w B, B, hopt.1, rfl⟩
  have hbdd1 : BddBelow {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r} :=
    ⟨∑ i, w i * C (u i), fun _ ⟨_, _, hpB, hr⟩ ↦ hr ▸ lpObj_bddBelow hw hpB⟩
  have hbdd2 : BddBelow {r : ℝ | ∃ B, IsLP2DFeasible C θ B ∧ lpObj w B = r} := by
    refine ⟨∑ i, w i * C (u i), ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    exact lpObj_bddBelow hw (lpFeasible_crossingPoint_of_isLP2DFeasible hθ hB)
  refine le_antisymm (le_csInf hne2d ?_) ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact csInf_le hbdd1
      ⟨crossingPoint θ B, B, lpFeasible_crossingPoint_of_isLP2DFeasible hθ hB, rfl⟩
  · obtain ⟨B₀, hB₀⟩ := hne2d
    have hne1 : {r : ℝ | ∃ p B, IsLPFeasible C u p B ∧ lpObj w B = r}.Nonempty := by
      rcases hB₀ with ⟨B, hB, rfl⟩
      exact ⟨lpObj w B, crossingPoint θ B, B, lpFeasible_crossingPoint_of_isLP2DFeasible hθ hB, rfl⟩
    refine le_csInf hne1 ?_
    rintro _ ⟨p, B, hpB, rfl⟩
    obtain ⟨B', hB'feas, _, hobj_le⟩ := isLP2DFeasible_of_isLPFeasible_tight hθ hpB hw
    exact (csInf_le hbdd2 ⟨B', hB'feas, rfl⟩).trans hobj_le

/-- For an optimal 2D LP solution `B`, `lpObj w B` equals `discOptVal`. -/
theorem IsLP2DOptimal.lpObj_eq_discOptVal (hθ : IsOrderedPlanarMesh θ) (hw : ∀ i, 0 ≤ w i)
    (hopt : IsLP2DOptimal C θ w B) :
    lpObj w B = discOptVal C (fun i ↦ planarUnitDir (θ i)) w := by
  rw [discOptVal_eq_sInf_lp2DObj hθ hw]
  exact le_antisymm
    (le_csInf ⟨lpObj w B, B, hopt.1, rfl⟩ fun _ ⟨B', hB', hr⟩ ↦ hr ▸ hopt.2 B' hB')
    (csInf_le ⟨lpObj w B, fun _ ⟨B', hB', hr⟩ ↦ hr ▸ hopt.2 B' hB'⟩ ⟨B, hopt.1, rfl⟩)

/-- The outer polyhedral contour `BPrimeBody` constructed from any optimal 2D LP solution `B`
belongs to the discrete zero-near-optimal set `discNearOpt C (fun i ↦ planarUnitDir (θ i)) w 0`. -/
theorem BPrimeBody_mem_discNearOpt_of_isLP2DOptimal (hθ : IsOrderedPlanarMesh θ)
    (hw : ∀ i, 0 ≤ w i) (hopt : IsLP2DOptimal C θ w B) :
    BPrimeBody (fun i ↦ planarUnitDir (θ i)) B
      (BPrime_nonempty_of_sideLength_nonneg hθ hopt.1.1)
      (positiveSpan_of_isOrderedPlanarMesh hθ) ∈
        discNearOpt C (fun i ↦ planarUnitDir (θ i)) w 0 := by
  let _ : NeZero m := hθ.neZero
  let hne := BPrime_nonempty_of_sideLength_nonneg hθ hopt.1.1
  let hspan := positiveSpan_of_isOrderedPlanarMesh hθ
  have hpB := lpFeasible_crossingPoint_of_isLP2DFeasible hθ hopt.1
  refine ⟨BPrimeBody_mem_discFeasible hpB, ?_⟩
  have hobj : discObj (fun i ↦ planarUnitDir (θ i)) w
      (BPrimeBody (fun i ↦ planarUnitDir (θ i)) B hne hspan) = lpObj w B :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [innerSupportFun_BPrimeBody_eq_of_sideLength_nonneg hθ hopt.1.1 hne hspan i]
  rw [hobj, hopt.lpObj_eq_discOptVal hθ hw, sub_self]

/-- For any 2D LP feasible vector `B`, the inner polyhedral contour `BStar (crossingPoint θ B)`
is contained in the outer polyhedral contour `BPrimeBody`. -/
theorem BStar_crossingPoint_le_BPrimeBody [NeZero m] (hθ : IsOrderedPlanarMesh θ)
    (hB : IsLP2DFeasible C θ B) :
    BStar (crossingPoint θ B) ≤
      BPrimeBody (fun i ↦ planarUnitDir (θ i)) B
        (BPrime_nonempty_of_sideLength_nonneg hθ hB.1)
        (positiveSpan_of_isOrderedPlanarMesh hθ) :=
  BStar_le_BPrimeBody (lpFeasible_crossingPoint_of_isLP2DFeasible hθ hB)

/-- The inner polyhedral contour `BStar (crossingPoint θ B)` constructed from any optimal 2D LP
solution `B` belongs to `discNearOpt C (fun i ↦ planarUnitDir (θ i)) w 0`. -/
theorem BStar_crossingPoint_mem_discNearOpt_of_isLP2DOptimal [NeZero m]
    (hθ : IsOrderedPlanarMesh θ) (hw : ∀ i, 0 ≤ w i) (hopt : IsLP2DOptimal C θ w B) :
    BStar (crossingPoint θ B) ∈ discNearOpt C (fun i ↦ planarUnitDir (θ i)) w 0 := by
  have hpB := lpFeasible_crossingPoint_of_isLP2DFeasible hθ hopt.1
  refine ⟨BStar_mem_discFeasible hpB, ?_⟩
  have hobj : discObj (fun i ↦ planarUnitDir (θ i)) w (BStar (crossingPoint θ B)) ≤ lpObj w B :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (innerSupportFun_BStar_le_of_isLPFeasible hpB i) (hw i)
  linarith [hopt.lpObj_eq_discOptVal hθ hw]

end PlanarLinearProgram

/-! ### 5. Perimeter Formula for Uniform Planar Grids -/

section UniformPlanarPerimeter

/-- Uniformly spaced planar mesh angles $\theta_i = 2\pi i / m$ on $[0, 2\pi)$. -/
def uniformPlanarAngles (m : ℕ) (i : Fin m) : ℝ := 2 * Real.pi * (i.1 : ℝ) / (m : ℝ)

/-- Definitional unfolding of `uniformPlanarAngles`. -/
theorem uniformPlanarAngles_def (m : ℕ) (i : Fin m) :
    uniformPlanarAngles m i = 2 * Real.pi * (i.1 : ℝ) / (m : ℝ) := rfl

/-- Every forward gap of `uniformPlanarAngles m` ($m \ge 3$) equals $2\pi / m$. -/
@[simp, grind =]
theorem cyclicGapNext_uniformPlanarAngles {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cyclicGapNext (uniformPlanarAngles m) i = 2 * Real.pi / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  dsimp only [cyclicGapNext, cyclicNext, uniformPlanarAngles, cyclicSucc]
  by_cases hwrap : i.1 + 1 = m
  · have hmod : (i.1 + 1) % m = 0 := by rw [hwrap, Nat.mod_self]
    have hwrap_cast : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hwrap
    split_ifs; rw [hmod, Nat.cast_zero, mul_zero, zero_div, zero_add]
    field_simp [hm_pos.ne']; linarith
  · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    split_ifs; rw [hmod, Nat.cast_add, Nat.cast_one]; field_simp [hm_pos.ne']; ring

/-- Every backward gap of `uniformPlanarAngles m` ($m \ge 3$) equals $2\pi / m$. -/
@[simp, grind =]
theorem cyclicGapPrev_uniformPlanarAngles {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cyclicGapPrev (uniformPlanarAngles m) i = 2 * Real.pi / (m : ℝ) := by
  rw [← cyclicGapNext_pred_eq_cyclicGapPrev]; exact cyclicGapNext_uniformPlanarAngles hm _

/-- For every $m \ge 3$, `uniformPlanarAngles m` forms an ordered planar mesh. -/
theorem isOrderedPlanarMesh_uniformPlanarAngles {m : ℕ} (hm : 3 ≤ m) :
    IsOrderedPlanarMesh (uniformPlanarAngles m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine ⟨hm, by simp [uniformPlanarAngles], fun a b hab ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [uniformPlanarAngles]; have hcast : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    gcongr
  · dsimp only [uniformPlanarAngles]; rw [div_lt_iff₀ hm_pos]
    have hcast : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
    nlinarith [Real.pi_pos]
  · rw [← cyclicGapNext_eq_cyclicGap, cyclicGapNext_uniformPlanarAngles hm i, div_lt_iff₀ hm_pos]
    have hm_gt : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    nlinarith [Real.pi_pos]

/-- Exact perimeter formula on a uniform 2D grid ($m \ge 3$):
$\sum_{i} L_i = 2m \frac{1 - \cos(2\pi / m)}{\sin(2\pi / m)} \cdot \frac{1}{m}\sum_i B_i$. -/
theorem sum_sideLength_uniformPlanarAngles {m : ℕ} (hm : 3 ≤ m) (B : Fin m → ℝ) :
    ∑ i : Fin m, sideLength (uniformPlanarAngles m) B i =
      (2 * (m : ℝ) * ((1 - Real.cos (2 * Real.pi / (m : ℝ))) /
        Real.sin (2 * Real.pi / (m : ℝ)))) * ((∑ i : Fin m, B i) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hθ := isOrderedPlanarMesh_uniformPlanarAngles hm
  have hsin_pos : 0 < Real.sin (2 * Real.pi / (m : ℝ)) := by
    simpa [cyclicGapNext_uniformPlanarAngles hm] using hθ.sin_cyclicGapNext_pos ⟨0, by omega⟩
  have hterm : ∀ i : Fin m, sideLength (uniformPlanarAngles m) B i =
      (B (cyclicSucc i) + B (cyclicPred i) -
        2 * Real.cos (2 * Real.pi / (m : ℝ)) * B i) / Real.sin (2 * Real.pi / (m : ℝ)) := fun i ↦ by
    rw [sideLength_eq_cos, cyclicGapNext_uniformPlanarAngles hm i,
      cyclicGapPrev_uniformPlanarAngles hm i]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hsucc : ∑ i : Fin m, B (cyclicSucc i) = ∑ i : Fin m, B i :=
    Equiv.sum_comp (cyclicSuccEquiv m) B
  have hpred : ∑ i : Fin m, B (cyclicPred i) = ∑ i : Fin m, B i :=
    Equiv.sum_comp (cyclicSuccEquiv m).symm B
  rw [hsucc, hpred]; field_simp [hm_pos.ne', hsin_pos.ne']; ring

/-- For $m \ge 3$, the uniform perimeter-to-mean-width coefficient
$2m \frac{1 - \cos(2\pi / m)}{\sin(2\pi / m)}$ is strictly positive. -/
theorem uniformPerimeterCoeff_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < 2 * (m : ℝ) * ((1 - Real.cos (2 * Real.pi / (m : ℝ))) /
      Real.sin (2 * Real.pi / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_gt : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
  have hα_pos : 0 < 2 * Real.pi / (m : ℝ) := by positivity
  have hα_lt : 2 * Real.pi / (m : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (2 * Real.pi / (m : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hcos : Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_lt.le⟩ hα_pos
  have hnum : 0 < 1 - Real.cos (2 * Real.pi / (m : ℝ)) := by linarith
  positivity

/-- Comparing uniform-grid perimeters is equivalent to comparing the uniform-weight LP objective
$\frac{1}{m} \sum_i B_i$. -/
theorem sum_sideLength_uniformPlanarAngles_le_iff {m : ℕ} (hm : 3 ≤ m) (B B' : Fin m → ℝ) :
    ∑ i : Fin m, sideLength (uniformPlanarAngles m) B i ≤
      ∑ i : Fin m, sideLength (uniformPlanarAngles m) B' i ↔
      lpObj (fun _ ↦ 1 / (m : ℝ)) B ≤ lpObj (fun _ ↦ 1 / (m : ℝ)) B' := by
  have hc := uniformPerimeterCoeff_pos hm
  have hobj : ∀ v : Fin m → ℝ,
      lpObj (fun _ ↦ 1 / (m : ℝ)) v = (∑ i : Fin m, v i) / (m : ℝ) := fun v ↦ by
    simp only [lpObj_def, one_div, inv_mul_eq_div, ← Finset.sum_div]
  rw [sum_sideLength_uniformPlanarAngles hm B, sum_sideLength_uniformPlanarAngles hm B',
    hobj B, hobj B', mul_le_mul_iff_right₀ hc]

/-- On a uniform 2D grid ($m \ge 3$), minimizing total perimeter $\sum_i L_i$ over 2D LP feasible
vectors is equivalent to solving `IsLP2DOptimal` with uniform weights $w_i = 1/m$. -/
theorem isLP2DOptimal_uniform_iff_min_perimeter {m : ℕ} (hm : 3 ≤ m)
    (C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (B : Fin m → ℝ) :
    (IsLP2DFeasible C (uniformPlanarAngles m) B ∧
      ∀ B', IsLP2DFeasible C (uniformPlanarAngles m) B' →
        ∑ i : Fin m, sideLength (uniformPlanarAngles m) B i ≤
          ∑ i : Fin m, sideLength (uniformPlanarAngles m) B' i) ↔
      IsLP2DOptimal C (uniformPlanarAngles m) (fun _ ↦ 1 / (m : ℝ)) B := by
  rw [isLP2DOptimal_iff]
  exact and_congr Iff.rfl
    (forall₂_congr fun B' _ ↦ sum_sideLength_uniformPlanarAngles_le_iff hm B B')

/-- Benchmark check on the 4-direction uniform mesh ($[-1, 1] \times [-2, 2]$ rectangle):
every side length is nonnegative and total perimeter equals `12`, matching the uniform formula. -/
theorem uniformPlanarAngles_rect_benchmark :
    let B : Fin 4 → ℝ := fun k ↦ if k.1 % 2 = 0 then 1 else 2
    (∀ i, 0 ≤ sideLength (uniformPlanarAngles 4) B i) ∧
      ∑ i : Fin 4, sideLength (uniformPlanarAngles 4) B i = 12 := by
  intro B
  have hside : ∀ i : Fin 4,
      sideLength (uniformPlanarAngles 4) B i = if i.1 % 2 = 0 then 4 else 2 := by
    intro i
    rw [sideLength_eq_cos, cyclicGapNext_uniformPlanarAngles (by decide) i,
      cyclicGapPrev_uniformPlanarAngles (by decide) i,
      show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    fin_cases i <;> norm_num [cyclicSucc, cyclicPred, B]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hside i]; split_ifs <;> norm_num
  · simp_rw [hside, Fin.sum_univ_four]; norm_num

/-- Non-vacuity benchmark for `IsLP2DOptimal` on the anisotropic rectangle $[-1, 1] \times [-2, 2]$:
for $C(u) = |u_0| + 2|u_1|$ and the 4-direction uniform grid, $B = (1, 2, 1, 2)$ is optimal. -/
theorem isLP2DOptimal_rect_benchmark :
    let C : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦ |u.1 0| + 2 * |u.1 1|
    let B : Fin 4 → ℝ := fun k ↦ if k.1 % 2 = 0 then 1 else 2
    IsLP2DOptimal C (uniformPlanarAngles 4) (fun _ ↦ 1 / 4) B := by
  intro C B
  have hC : ∀ i : Fin 4, C (planarUnitDir (uniformPlanarAngles 4 i)) = B i := by
    intro i; fin_cases i
    · simp [C, B, uniformPlanarAngles]
    · change C (planarUnitDir (uniformPlanarAngles 4 1)) = B 1
      rw [show uniformPlanarAngles 4 1 = Real.pi / 2 by simp [uniformPlanarAngles]; ring]
      simp [C, B, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · change C (planarUnitDir (uniformPlanarAngles 4 2)) = B 2
      rw [show uniformPlanarAngles 4 2 = Real.pi by simp [uniformPlanarAngles]; ring]
      simp [C, B]
    · change C (planarUnitDir (uniformPlanarAngles 4 3)) = B 3
      rw [show uniformPlanarAngles 4 3 = Real.pi / 2 + Real.pi by simp [uniformPlanarAngles]; ring]
      simp [C, B, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨⟨uniformPlanarAngles_rect_benchmark.1, fun i ↦ (hC i).le⟩, fun B' hB' ↦ ?_⟩
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left ((hC i).symm.trans_le (hB'.2 i)) (by norm_num)

end UniformPlanarPerimeter

end Papers.arxiv_2308_01753

end
