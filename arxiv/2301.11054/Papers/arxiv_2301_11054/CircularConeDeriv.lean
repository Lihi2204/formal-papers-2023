module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Analysis.OperatorSystem.Polyhedral
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Analysis.OperatorSystem.PolyhedralSystem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular Polyhedral Cones and Sanyal's Determinantal Realization
Regular $r$-gonal cones $P_r \subseteq D$ and Sanyal's LMI (`arXiv:2301.11054v1`), proved under
standard Lean axioms.
## Main declarations
- `Papers.«arxiv-2301.11054».regPolyCone`,
  `Papers.«arxiv-2301.11054».pderiv_regPolyProd_factorization`.
- `Papers.«arxiv-2301.11054».sanyalLmi`, `Papers.«arxiv-2301.11054».spectrahedralCone_sanyalLmi`,
  `Papers.«arxiv-2301.11054».largestOver_regPolyCone_le_freeSpectrahedron_sanyalLmi`.
## Source correspondence
- `OSaNRfinal.tex:268-280` (`\label{prop:deriv}`, `\label{fig:ren}`): odd-$r$ derivative
  factorization and Sanyal's $(r - 1) \times (r - 1)$ Hermitian LMI realization of $D$.
## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Elementary Polar and Trigonometric Helpers -/

private lemma polar_coords_two {x₁ x₂ : ℝ} (h : ¬(x₁ = 0 ∧ x₂ = 0)) :
    ∃ (ρ φ : ℝ), 0 < ρ ∧ ρ ^ 2 = x₁ ^ 2 + x₂ ^ 2 ∧
      x₁ = ρ * Real.cos φ ∧ x₂ = ρ * Real.sin φ := by
  let z : ℂ := (x₁ : ℂ) + (x₂ : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro hzeq
    apply h
    have hre : x₁ = 0 := by
      have := congrArg Complex.re hzeq
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.zero_re] at this
      linarith
    have him : x₂ = 0 := by
      have := congrArg Complex.im hzeq
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.zero_im] at this
      linarith
    exact ⟨hre, him⟩
  have hρ_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨‖z‖, z.arg, hρ_pos, ?_, ?_, ?_⟩
  · rw [← Complex.normSq_eq_norm_sq]
    simp only [z, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  · have hcos := Complex.cos_arg hz
    rw [show z.re = x₁ by simp [z]] at hcos; rw [hcos, mul_div_cancel₀ _ hρ_pos.ne']
  · have hsin := Complex.sin_arg z
    rw [show z.im = x₂ by simp [z]] at hsin; rw [hsin, mul_div_cancel₀ _ hρ_pos.ne']

private lemma exp_add_exp_neg_eq_two_cos (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ two_ne_zero, neg_mul]

private lemma exp_sub_exp_neg_eq_two_I_sin (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hi]; ring_nf; simp [Complex.I_sq]; ring

/-! ### Regular `r`-gonal Polyhedral Cone `P_r ⊆ D` -/

/-- Radial scaling factor $c_r = (\cos(\pi / r))^{-1}$ for the facet normals of the regular
$r$-gonal polyhedral cone inscribed in the circular cone. -/
def regPolyScale (r : ℕ) : ℝ :=
  (Real.cos (Real.pi / r))⁻¹

lemma regPolyScale_def (r : ℕ) : regPolyScale r = (Real.cos (Real.pi / r))⁻¹ := by
  rw [regPolyScale]

lemma cos_pi_div_pos {r : ℕ} (hr : 3 ≤ r) : 0 < Real.cos (Real.pi / r) := by
  apply Real.cos_pos_of_mem_Ioo
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hr_pos],
    by rw [div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]⟩

lemma regPolyScale_pos {r : ℕ} (hr : 3 ≤ r) : 0 < regPolyScale r := by
  rw [regPolyScale_def]; exact inv_pos.mpr (cos_pi_div_pos hr)

lemma one_lt_regPolyScale {r : ℕ} (hr : 3 ≤ r) : 1 < regPolyScale r := by
  rw [regPolyScale_def, one_lt_inv₀ (cos_pi_div_pos hr)]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlt : Real.pi / r < Real.pi := by
    rw [div_lt_iff₀ hr_pos]; nlinarith [show (3 : ℝ) ≤ r from by exact_mod_cast hr, Real.pi_pos]
  simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
    ⟨(div_pos Real.pi_pos hr_pos).le, hlt.le⟩ (div_pos Real.pi_pos hr_pos)

/-- Facet normal vector $(1, -c_r \cos(2\pi j / r), -c_r \sin(2\pi j / r)) \in \mathbb{R}^3$
defining the $j$-th linear form $\ell_j$ of the regular $r$-gonal cone $P_r$. -/
def regPolyFacetNormal (r : ℕ) (j : Fin r) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1,
    -regPolyScale r * Real.cos (2 * Real.pi * (j : ℕ) / r),
    -regPolyScale r * Real.sin (2 * Real.pi * (j : ℕ) / r)]

lemma regPolyFacetNormal_def (r : ℕ) (j : Fin r) :
    regPolyFacetNormal r j = WithLp.toLp 2 ![1,
      -regPolyScale r * Real.cos (2 * Real.pi * (j : ℕ) / r),
      -regPolyScale r * Real.sin (2 * Real.pi * (j : ℕ) / r)] := by
  rw [regPolyFacetNormal]

@[simp, grind =] lemma regPolyFacetNormal_zero (r : ℕ) (j : Fin r) :
    (regPolyFacetNormal r j).ofLp 0 = 1 := by rw [regPolyFacetNormal_def]; rfl

@[simp, grind =] lemma regPolyFacetNormal_one (r : ℕ) (j : Fin r) :
    (regPolyFacetNormal r j).ofLp 1 =
      -regPolyScale r * Real.cos (2 * Real.pi * (j : ℕ) / r) := by rw [regPolyFacetNormal_def]; rfl

@[simp, grind =] lemma regPolyFacetNormal_two (r : ℕ) (j : Fin r) :
    (regPolyFacetNormal r j).ofLp 2 =
      -regPolyScale r * Real.sin (2 * Real.pi * (j : ℕ) / r) := by rw [regPolyFacetNormal_def]; rfl

lemma inner_regPolyFacetNormal (r : ℕ) (j : Fin r) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (regPolyFacetNormal r j) x =
      x.ofLp 0 -
        regPolyScale r * (Real.cos (2 * Real.pi * (j : ℕ) / r) * x.ofLp 1 +
          Real.sin (2 * Real.pi * (j : ℕ) / r) * x.ofLp 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, regPolyFacetNormal_zero,
    regPolyFacetNormal_one, regPolyFacetNormal_two]
  ring

/-- The regular $r$-gonal polyhedral cone $P_r = \{x \in \mathbb{R}^3 : \forall j,\;
\langle f_j, x \rangle \ge 0\}$. -/
def regPolyCone (r : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | ∀ j : Fin r, 0 ≤ inner ℝ (regPolyFacetNormal r j) x}
  zero_mem' j := by simp
  add_mem' {x y} hx hy j := by
    rw [inner_add_right]
    exact add_nonneg (hx j) (hy j)
  smul_mem' c {x} hx j := by
    change 0 ≤ inner ℝ (regPolyFacetNormal r j) ((c : ℝ) • x)
    rw [real_inner_smul_right]
    exact mul_nonneg c.2 (hx j)
  isClosed' := by
    have heq : {x : EuclideanSpace ℝ (Fin 3) |
        ∀ j : Fin r, 0 ≤ inner ℝ (regPolyFacetNormal r j) x} =
        ⋂ j : Fin r, {x | 0 ≤ inner ℝ (regPolyFacetNormal r j) x} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_const.inner continuous_id)

@[simp, grind =] lemma mem_regPolyCone_iff {r : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ regPolyCone r ↔ ∀ j : Fin r, 0 ≤ inner ℝ (regPolyFacetNormal r j) x :=
  Iff.rfl

/-- `regPolyCone r` is a polyhedral cone. -/
theorem isPolyhedralCone_regPolyCone (r : ℕ) : (regPolyCone r).IsPolyhedralCone :=
  (ProperCone.isPolyhedralCone_iff _).mpr ⟨r, regPolyFacetNormal r, fun _ ↦ mem_regPolyCone_iff⟩

private lemma exists_angle_close {r : ℕ} (hr : 0 < r) (φ : ℝ) :
    ∃ j : Fin r, Real.cos (Real.pi / r) ≤ Real.cos (φ - 2 * Real.pi * (j : ℕ) / r) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  let t : ℝ := r * φ / (2 * Real.pi)
  let n : ℤ := round t
  have hr_int : (0 : ℤ) < r := by exact_mod_cast hr
  have hmod_nonneg : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n hr_int.ne'
  have hj_lt : (n % (r : ℤ)).toNat < r := by
    have : ((n % (r : ℤ)).toNat : ℤ) < r := by
      rw [Int.toNat_of_nonneg hmod_nonneg]; exact Int.emod_lt_of_pos n hr_int
    exact_mod_cast this
  let j : Fin r := ⟨(n % (r : ℤ)).toNat, hj_lt⟩
  let k : ℤ := n / (r : ℤ)
  have hn_eq : (n : ℝ) = (k : ℝ) * r + (j : ℕ) := by
    have hint : n = r * k + n % (r : ℤ) := (Int.mul_ediv_add_emod n r).symm
    have hj_int : ((j : ℕ) : ℤ) = n % (r : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    exact_mod_cast (by linarith : n = k * r + (j : ℕ))
  have hdiff : φ - 2 * Real.pi * (j : ℕ) / r - (k : ℝ) * (2 * Real.pi) =
      (2 * Real.pi / r) * (t - n) := by
    dsimp only [t]; rw [hn_eq]; field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
  have hα_le : |φ - 2 * Real.pi * (j : ℕ) / r - (k : ℝ) * (2 * Real.pi)| ≤ Real.pi / r := by
    rw [hdiff, abs_mul, abs_of_pos (div_pos (by positivity) hr_pos)]
    have hmul := mul_le_mul_of_nonneg_left (abs_sub_round t)
      (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hr_pos).le
    calc (2 * Real.pi / r) * |t - n| ≤ (2 * Real.pi / r) * (1 / 2) := hmul
      _ = Real.pi / r := by ring
  have hcos_eq : Real.cos (φ - 2 * Real.pi * (j : ℕ) / r) =
      Real.cos |φ - 2 * Real.pi * (j : ℕ) / r - (k : ℝ) * (2 * Real.pi)| := by
    rw [Real.cos_abs, show φ - 2 * Real.pi * (j : ℕ) / r - (k : ℝ) * (2 * Real.pi) =
      (φ - 2 * Real.pi * (j : ℕ) / r) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  refine ⟨j, ?_⟩
  rw [hcos_eq]
  have hpi_div_le : Real.pi / r ≤ Real.pi := by
    rw [div_le_iff₀ hr_pos]
    nlinarith [show (1 : ℝ) ≤ r from by exact_mod_cast hr, Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi_div_le hα_le

/-- For every $r \ge 3$, the regular $r$-gonal polyhedral cone is contained in the circular cone. -/
theorem regPolyCone_le_circularCone {r : ℕ} (hr : 3 ≤ r) : regPolyCone r ≤ circularCone := by
  intro x hx
  rw [mem_regPolyCone_iff] at hx
  rw [mem_circularCone_iff]
  by_cases h0 : x.ofLp 1 = 0 ∧ x.ofLp 2 = 0
  · have h := hx ⟨0, by omega⟩
    rw [inner_regPolyFacetNormal, h0.1, h0.2] at h
    simp only [mul_zero, add_zero, sub_zero] at h
    exact ⟨h, by rw [h0.1, h0.2]; nlinarith⟩
  · obtain ⟨ρ, φ, hρ_pos, hρ_sq, hx1, hx2⟩ := polar_coords_two h0
    obtain ⟨j, hj⟩ := exists_angle_close (by omega : 0 < r) φ
    have hxj := hx j
    rw [inner_regPolyFacetNormal] at hxj
    have hcomb : Real.cos (2 * Real.pi * (j : ℕ) / r) * x.ofLp 1 +
        Real.sin (2 * Real.pi * (j : ℕ) / r) * x.ofLp 2 =
        ρ * Real.cos (φ - 2 * Real.pi * (j : ℕ) / r) := by
      rw [hx1, hx2, Real.cos_sub]; ring
    rw [hcomb] at hxj
    have hle1 : ρ = regPolyScale r * (ρ * Real.cos (Real.pi / r)) := by
      rw [regPolyScale_def]; field_simp [(cos_pi_div_pos hr).ne']
    have hle2 : regPolyScale r * (ρ * Real.cos (Real.pi / r)) ≤
        regPolyScale r * (ρ * Real.cos (φ - 2 * Real.pi * (j : ℕ) / r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hρ_pos.le) (regPolyScale_pos hr).le
    have hρ_le_x0 : ρ ≤ x.ofLp 0 := by linarith
    refine ⟨le_trans hρ_pos.le hρ_le_x0, ?_⟩
    rw [← hρ_sq]; nlinarith

/-- The $k$-th extreme ray $(1, \cos((2k+1)\pi/r), \sin((2k+1)\pi/r))$ of `regPolyCone r`. -/
def regPolyExtremeRay (r : ℕ) (k : Fin r) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1,
    Real.cos ((2 * (k : ℕ) + 1) * Real.pi / r),
    Real.sin ((2 * (k : ℕ) + 1) * Real.pi / r)]

lemma regPolyExtremeRay_def (r : ℕ) (k : Fin r) :
    regPolyExtremeRay r k = WithLp.toLp 2 ![1,
      Real.cos ((2 * (k : ℕ) + 1) * Real.pi / r),
      Real.sin ((2 * (k : ℕ) + 1) * Real.pi / r)] := by
  rw [regPolyExtremeRay]

/-- Every extreme ray of `regPolyCone r` lies on the boundary of `circularCone`. -/
theorem regPolyExtremeRay_mem_frontier_circularCone (r : ℕ) (k : Fin r) :
    regPolyExtremeRay r k ∈ frontier (circularCone : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [frontier_circularCone]
  refine ⟨by rw [regPolyExtremeRay_def]; simp, ?_⟩
  rw [regPolyExtremeRay_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one_pow]
  exact Real.cos_sq_add_sin_sq _

/-- Every extreme ray of `regPolyCone r` belongs to `regPolyCone r`. -/
theorem regPolyExtremeRay_mem_regPolyCone {r : ℕ} (hr : 3 ≤ r) (k : Fin r) :
    regPolyExtremeRay r k ∈ regPolyCone r := by
  rw [mem_regPolyCone_iff]
  intro j
  rw [inner_regPolyFacetNormal]
  let m : ℤ := (2 * (k : ℕ) + 1 : ℤ) - 2 * (j : ℕ)
  have htrig : Real.cos (2 * Real.pi * (j : ℕ) / r) *
        Real.cos ((2 * (k : ℕ) + 1) * Real.pi / r) +
      Real.sin (2 * Real.pi * (j : ℕ) / r) *
        Real.sin ((2 * (k : ℕ) + 1) * Real.pi / r) =
      Real.cos ((m : ℝ) * Real.pi / r) := by
    rw [← Real.cos_sub, ← Real.cos_neg]; congr 1; dsimp only [m]; push_cast; ring
  have hx0 : (regPolyExtremeRay r k).ofLp 0 = 1 := by rw [regPolyExtremeRay_def]; rfl
  have hx1 : (regPolyExtremeRay r k).ofLp 1 = Real.cos ((2 * (k : ℕ) + 1) * Real.pi / r) := by
    rw [regPolyExtremeRay_def]; rfl
  have hx2 : (regPolyExtremeRay r k).ofLp 2 = Real.sin ((2 * (k : ℕ) + 1) * Real.pi / r) := by
    rw [regPolyExtremeRay_def]; rfl
  rw [hx0, hx1, hx2, htrig]
  have hcos_le : Real.cos ((m : ℝ) * Real.pi / r) ≤ Real.cos (Real.pi / r) := by
    let M : ℤ := 2 * (r : ℤ)
    have hM_pos : 0 < M := by dsimp [M]; omega
    let q : ℤ := m % M
    let d : ℤ := m / M
    have hm_eq : m = M * d + q := (Int.mul_ediv_add_emod m M).symm
    have hq_nonneg : 0 ≤ q := Int.emod_nonneg m hM_pos.ne'
    have hq_lt : q < M := Int.emod_lt_of_pos m hM_pos
    have hq_odd : q % 2 = 1 := by
      have hm_odd : m % 2 = 1 := by dsimp [m]; omega
      have hMd : (M * d) % 2 = 0 := by
        dsimp [M]; rw [mul_assoc]; exact Int.mul_emod_right 2 _
      have hmod : (M * d + q) % 2 = q % 2 := by rw [Int.add_emod, hMd, zero_add, Int.emod_emod]
      omega
    have hq_ge1 : 1 ≤ q := by omega
    have hr_pos : (0 : ℝ) < r := by positivity
    have hcos_shift : Real.cos ((m : ℝ) * Real.pi / r) = Real.cos ((q : ℝ) * Real.pi / r) := by
      have harg : (m : ℝ) * Real.pi / r = (q : ℝ) * Real.pi / r + (d : ℝ) * (2 * Real.pi) := by
        have hmr : (m : ℝ) = (2 * (r : ℝ)) * (d : ℝ) + (q : ℝ) := by exact_mod_cast hm_eq
        rw [hmr]; field_simp [hr_pos.ne']; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hcos_shift]
    by_cases hqr : q ≤ r
    · refine Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hr_pos).le ?_ ?_
      · rw [div_le_iff₀ hr_pos]
        nlinarith [show (q : ℝ) ≤ r from by exact_mod_cast hqr, Real.pi_pos]
      · exact div_le_div_of_nonneg_right
          (by nlinarith [show (1 : ℝ) ≤ q from by exact_mod_cast hq_ge1, Real.pi_pos]) hr_pos.le
    · have hqr' : 1 ≤ 2 * (r : ℤ) - q ∧ 2 * (r : ℤ) - q ≤ r := by omega
      have hcos_sym : Real.cos ((q : ℝ) * Real.pi / r) =
          Real.cos (((2 * (r : ℤ) - q : ℤ) : ℝ) * Real.pi / r) := by
        have harg : (q : ℝ) * Real.pi / r =
            2 * Real.pi - (((2 * (r : ℤ) - q : ℤ) : ℝ) * Real.pi / r) := by
          push_cast; field_simp [hr_pos.ne']; ring
        rw [harg, Real.cos_two_pi_sub]
      rw [hcos_sym]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hr_pos).le ?_ ?_
      · rw [div_le_iff₀ hr_pos]
        have hle' : ((2 * (r : ℤ) - q : ℤ) : ℝ) ≤ r := by exact_mod_cast hqr'.2
        nlinarith [Real.pi_pos]
      · have hge' : (1 : ℝ) ≤ ((2 * (r : ℤ) - q : ℤ) : ℝ) := by exact_mod_cast hqr'.1
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hr_pos.le
  have hmul : regPolyScale r * Real.cos ((m : ℝ) * Real.pi / r) ≤
      regPolyScale r * Real.cos (Real.pi / r) :=
    mul_le_mul_of_nonneg_left hcos_le (regPolyScale_pos hr).le
  have hprod : regPolyScale r * Real.cos (Real.pi / r) = 1 := by
    rw [regPolyScale_def, inv_mul_cancel₀ (cos_pi_div_pos hr).ne']
  linarith

/-- For every $r \ge 3$, `regPolyCone r` is a regular cone (salient and solid). -/
theorem isRegular_regPolyCone {r : ℕ} (hr : 3 ≤ r) : (regPolyCone r).IsRegular := by
  refine ⟨isRegular_circularCone.isSalient.anti (regPolyCone_le_circularCone hr), ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋂ j : Fin r, {x | 0 < inner ℝ (regPolyFacetNormal r j) x}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hU_sub : U ⊆ (regPolyCone r : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun _ hx j ↦ (Set.mem_iInter.mp hx j).le
  refine ⟨WithLp.toLp 2 ![1, 0, 0], interior_maximal hU_sub hU_open ?_⟩
  refine Set.mem_iInter.mpr fun j ↦ ?_
  change 0 < inner ℝ (regPolyFacetNormal r j) (WithLp.toLp 2 ![1, 0, 0])
  rw [inner_regPolyFacetNormal]
  simp

/-- Any vector $x \in \mathbb{R}^3$ satisfying $c_r \sqrt{x_1^2 + x_2^2} \le x_0$ lies in
`regPolyCone r`. -/
theorem mem_regPolyCone_of_scale_mul_sqrt_le {r : ℕ} (hr : 3 ≤ r)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : regPolyScale r * Real.sqrt (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) ≤ x.ofLp 0) :
    x ∈ regPolyCone r := by
  rw [mem_regPolyCone_iff]
  intro j
  rw [inner_regPolyFacetNormal]
  have hcs : Real.cos (2 * Real.pi * (j : ℕ) / r) * x.ofLp 1 +
      Real.sin (2 * Real.pi * (j : ℕ) / r) * x.ofLp 2 ≤
      Real.sqrt (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hid := Real.cos_sq_add_sin_sq (2 * Real.pi * (j : ℕ) / r)
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * (j : ℕ) / r) * x.ofLp 1 -
      Real.cos (2 * Real.pi * (j : ℕ) / r) * x.ofLp 2)]
  have hmul := mul_le_mul_of_nonneg_left hcs (regPolyScale_pos hr).le
  linarith

/-- For any $\varepsilon > 0$, there exists an odd integer $r \ge 3$ with
`regPolyScale r ≤ 1 + ε`. -/
theorem exists_odd_regPolyScale_le {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 3 ≤ r ∧ Odd r ∧ regPolyScale r ≤ 1 + ε := by
  have htend_div : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (2 * (n : ℝ) + 3))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 3
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have htend_cos : Filter.Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / (2 * (n : ℝ) + 3)))
      Filter.atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp htend_div
    rw [Real.cos_zero] at h
    exact h
  have htend_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.cos (Real.pi / (2 * (n : ℝ) + 3)))⁻¹)
      Filter.atTop (𝓝 1) := by
    simpa [inv_one] using htend_cos.inv₀ one_ne_zero
  obtain ⟨n, hn⟩ := (htend_inv.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).exists
  refine ⟨2 * n + 3, by omega, ⟨n + 1, by omega⟩, ?_⟩
  rw [regPolyScale_def, show ((2 * n + 3 : ℕ) : ℝ) = 2 * (n : ℝ) + 3 by push_cast; ring]
  exact hn.le

/-! ### Proposition 3.7: Factorization of $\partial_{x_0} h_r$ -/

/-- The $j$-th defining linear form $\ell_j \in \mathbb{R}[x_0, x_1, x_2]$ of `regPolyCone r`. -/
def regPolyFacetForm (r : ℕ) (j : Fin r) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 -
    MvPolynomial.C (regPolyScale r * Real.cos (2 * Real.pi * (j : ℕ) / r)) * MvPolynomial.X 1 -
    MvPolynomial.C (regPolyScale r * Real.sin (2 * Real.pi * (j : ℕ) / r)) * MvPolynomial.X 2

lemma regPolyFacetForm_def (r : ℕ) (j : Fin r) :
    regPolyFacetForm r j =
      MvPolynomial.X 0 -
        MvPolynomial.C (regPolyScale r * Real.cos (2 * Real.pi * (j : ℕ) / r)) *
          MvPolynomial.X 1 -
        MvPolynomial.C (regPolyScale r * Real.sin (2 * Real.pi * (j : ℕ) / r)) *
          MvPolynomial.X 2 := by
  rw [regPolyFacetForm]

@[simp] lemma eval_regPolyFacetForm (r : ℕ) (j : Fin r) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (regPolyFacetForm r j) =
      x 0 - regPolyScale r * (Real.cos (2 * Real.pi * (j : ℕ) / r) * x 1 +
        Real.sin (2 * Real.pi * (j : ℕ) / r) * x 2) := by
  rw [regPolyFacetForm_def]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring

/-- Product $h_r = \prod_{j=0}^{r-1} \ell_j \in \mathbb{R}[x_0, x_1, x_2]$ of the facet linear
forms of `regPolyCone r`. -/
def regPolyProd (r : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∏ j : Fin r, regPolyFacetForm r j

lemma regPolyProd_def (r : ℕ) : regPolyProd r = ∏ j : Fin r, regPolyFacetForm r j := by
  rw [regPolyProd]

private lemma pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv 0 (∏ j ∈ s, f j) =
      ∑ j ∈ s, MvPolynomial.pderiv 0 (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm,
      mul_comm (∏ x ∈ s, f x)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
    have hnot : a ∉ s.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot]; ring

lemma eval_pderiv_regPolyProd (r : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (MvPolynomial.pderiv 0 (regPolyProd r)) =
      ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, MvPolynomial.eval x (regPolyFacetForm r k) := by
  rw [regPolyProd_def, pderiv_finset_prod, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : MvPolynomial.pderiv 0 (regPolyFacetForm r j) = 1 := by
    rw [regPolyFacetForm_def]; simp [MvPolynomial.pderiv_X]
  rw [hp, one_mul, map_prod]

private lemma prod_sub_rootOfUnity {r : ℕ} (hr : 0 < r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (w z : ℂ) :
    ∏ j : Fin r, (w - z * ζ ^ (j : ℕ)) = w ^ r - z ^ r := by
  by_cases hz : z = 0
  · subst hz; simp [zero_pow hr.ne']
  · have hinj : Function.Injective (fun j : Fin r ↦ ζ ^ (j : ℕ)) := fun a b hab ↦
      Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)
    have himg : Finset.univ.image (fun j : Fin r ↦ ζ ^ (j : ℕ)) =
        Polynomial.nthRootsFinset r (1 : ℂ) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [Polynomial.mem_nthRootsFinset hr, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots r (1 : ℂ))
    have hpoly : ∏ j : Fin r, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ))) =
        Polynomial.X ^ r - 1 := by
      rw [Polynomial.X_pow_sub_one_eq_prod hr hζ, ← himg,
        Finset.prod_image (fun _ _ _ _ hab ↦ hinj hab)]
    have heval := congrArg (fun p ↦ Polynomial.eval (w / z) p * z ^ r) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] at heval
    calc ∏ j : Fin r, (w - z * ζ ^ (j : ℕ))
        = ∏ j : Fin r, ((w / z - ζ ^ (j : ℕ)) * z) :=
          Finset.prod_congr rfl fun j _ ↦ by field_simp [hz]
      _ = (∏ j : Fin r, (w / z - ζ ^ (j : ℕ))) * z ^ r := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((w / z) ^ r - 1) * z ^ r := heval
      _ = w ^ r - z ^ r := by
          rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero r hz), one_mul]

private lemma prod_cos_sub_cos_shift {r : ℕ} (hr : 1 ≤ r) (θ φ : ℝ) :
    ∏ j : Fin r, (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r)) =
      (1 / (2 : ℝ) ^ (r - 1)) * (Real.cos ((r : ℝ) * θ) - Real.cos ((r : ℝ) * φ)) := by
  have hr_pos : 0 < r := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr_pos.ne'
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hw_cos : w + w⁻¹ = 2 * (Real.cos θ : ℂ) := by
    dsimp [w]; rw [← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos θ
  have hterm (j : Fin r) :
      ((2 * (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r)) : ℝ) : ℂ) =
        w⁻¹ * (w - z * ζ⁻¹ ^ (j : ℕ)) * (w - z⁻¹ * ζ ^ (j : ℕ)) := by
    let u : ℂ := z * ζ⁻¹ ^ (j : ℕ)
    have hu_eq : u = Complex.exp (((φ - 2 * Real.pi * (j : ℕ) / r : ℝ) : ℂ) * Complex.I) := by
      dsimp [u, z, ζ]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hu_inv : u⁻¹ = z⁻¹ * ζ ^ (j : ℕ) := by dsimp [u]; rw [mul_inv, inv_pow, inv_inv]
    have hu_cos : u + u⁻¹ = 2 * (Real.cos (φ - 2 * Real.pi * (j : ℕ) / r) : ℂ) := by
      rw [hu_eq, ← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos _
    have hu_ne : u ≠ 0 := by rw [hu_eq]; exact Complex.exp_ne_zero _
    rw [← hu_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub]
    calc (2 : ℂ) * ((Real.cos θ : ℂ) - (Real.cos (φ - 2 * Real.pi * (j : ℕ) / r) : ℂ))
        = (w + w⁻¹) - (u + u⁻¹) := by rw [hw_cos, hu_cos]; ring
      _ = w⁻¹ * (w - u) * (w - u⁻¹) := by field_simp [hw_ne, hu_ne]; ring
  have hprod_c :
      ((∏ j : Fin r, (2 * (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r))) : ℝ) : ℂ) =
        ((2 * (Real.cos ((r : ℝ) * θ) - Real.cos ((r : ℝ) * φ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_sub_rootOfUnity hr_pos hζ.inv w z,
      prod_sub_rootOfUnity hr_pos hζ w z⁻¹]
    have hwr : w ^ r = Complex.exp (((r : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzr : z ^ r = Complex.exp (((r : ℝ) * φ : ℝ) * Complex.I) := by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hwr_cos : w ^ r + (w⁻¹) ^ r = 2 * (Real.cos ((r : ℝ) * θ) : ℂ) := by
      rw [inv_pow, hwr, ← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos _
    have hzr_cos : z ^ r + (z⁻¹) ^ r = 2 * (Real.cos ((r : ℝ) * φ) : ℂ) := by
      rw [inv_pow, hzr, ← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos _
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub]
    calc (w⁻¹) ^ r * (w ^ r - z ^ r) * (w ^ r - (z⁻¹) ^ r)
        = (w ^ r + (w⁻¹) ^ r) - (z ^ r + (z⁻¹) ^ r) := by
          rw [inv_pow, inv_pow]; field_simp [pow_ne_zero r hw_ne, pow_ne_zero r hz_ne]; ring
      _ = 2 * ((Real.cos ((r : ℝ) * θ) : ℂ) - (Real.cos ((r : ℝ) * φ) : ℂ)) := by
          rw [hwr_cos, hzr_cos]; ring
  have hprod_r :
      ∏ j : Fin r, (2 * (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r))) =
        2 * (Real.cos ((r : ℝ) * θ) - Real.cos ((r : ℝ) * φ)) :=
    Complex.ofReal_injective hprod_c
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_r
  have h2pow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [h2pow] at hprod_r
  rw [one_div, eq_inv_mul_iff_mul_eq₀ (by positivity : (2 : ℝ) ^ (r - 1) ≠ 0)]
  linarith

private lemma sin_odd_mul_eq_prod {m : ℕ} (θ : ℝ) :
    Real.sin (((2 * m + 1 : ℕ) : ℝ) * θ) =
      Real.sin θ * (2 : ℝ) ^ (2 * m) *
        ∏ k : Fin m, (Real.cos θ ^ 2 - Real.cos (((k : ℕ) + 1) * Real.pi / (2 * m + 1)) ^ 2) := by
  let r : ℕ := 2 * m + 1
  have hr_pos : 0 < r := by dsimp [r]; omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr_pos.ne'
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hroot := prod_sub_rootOfUnity hr_pos hζ w w⁻¹
  have hsplit :
      ∏ j : Fin r, (w - w⁻¹ * ζ ^ (j : ℕ)) =
        (w - w⁻¹) * ∏ k : Fin m,
          ((w - w⁻¹ * ζ ^ ((k : ℕ) + 1)) * (w - w⁻¹ * ζ ^ (r - ((k : ℕ) + 1)))) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin r))]
    simp only [Fin.val_zero, pow_zero, mul_one]
    congr 1
    let f₁ : Fin m → Fin r := fun k ↦ ⟨(k : ℕ) + 1, by dsimp [r]; omega⟩
    let f₂ : Fin m → Fin r := fun k ↦ ⟨r - ((k : ℕ) + 1), by dsimp [r]; omega⟩
    have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f₁] at this; omega)
    have hf₂_inj : Function.Injective f₂ := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f₂] at this; omega)
    have hdisj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₂) := by
      rw [Finset.disjoint_left]
      intro _ hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, hab⟩
      have := congrArg Fin.val hab; dsimp [f₁, f₂, r] at this; omega
    have hunion : Finset.univ.erase (0 : Fin r) = Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image,
        true_and]
      constructor
      · intro hx
        have hxv : 0 < (x : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h))
        by_cases hle : (x : ℕ) ≤ m
        · exact Or.inl ⟨⟨(x : ℕ) - 1, by omega⟩, Fin.ext (by dsimp [f₁]; omega)⟩
        · exact Or.inr ⟨⟨r - (x : ℕ) - 1, by dsimp [r]; omega⟩, Fin.ext (by dsimp [f₂, r]; omega)⟩
      · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
        · exact Fin.ne_of_val_ne (by dsimp [f₁]; omega)
        · exact Fin.ne_of_val_ne (by dsimp [f₂, r]; omega)
    rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ hf₁_inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hf₂_inj h), ← Finset.prod_mul_distrib]
  have hpair (k : Fin m) :
      (w - w⁻¹ * ζ ^ ((k : ℕ) + 1)) * (w - w⁻¹ * ζ ^ (r - ((k : ℕ) + 1))) =
        ((4 * (Real.cos θ ^ 2 - Real.cos (((k : ℕ) + 1) * Real.pi / r) ^ 2) : ℝ) : ℂ) := by
    have hζ_comp : ζ ^ (r - ((k : ℕ) + 1)) = (ζ ^ ((k : ℕ) + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← pow_add, Nat.sub_add_cancel (by dsimp [r]; omega), hζ.pow_eq_one])
    rw [hζ_comp]
    let u : ℂ := ζ ^ ((k : ℕ) + 1)
    have hu_ne : u ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hu_eq : u = Complex.exp (((2 * (((k : ℕ) + 1) * Real.pi / r) : ℝ) : ℂ) * Complex.I) := by
      dsimp [u, ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hu_cos : u + u⁻¹ = 2 * (Real.cos (2 * (((k : ℕ) + 1) * Real.pi / r)) : ℂ) := by
      rw [hu_eq, ← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos _
    have hw2_cos : w ^ 2 + (w⁻¹) ^ 2 = 2 * (Real.cos (2 * θ) : ℂ) := by
      have hw2 : w ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [inv_pow, hw2, ← Complex.exp_neg]; exact exp_add_exp_neg_eq_two_cos _
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow]
    calc (w - w⁻¹ * u) * (w - w⁻¹ * u⁻¹)
        = (w ^ 2 + (w⁻¹) ^ 2) - (u + u⁻¹) := by field_simp [hw_ne, hu_ne]; ring
      _ = 2 * (Real.cos (2 * θ) : ℂ) -
            2 * (Real.cos (2 * (((k : ℕ) + 1) * Real.pi / r)) : ℂ) := by rw [hw2_cos, hu_cos]
      _ = 4 * ((Real.cos θ : ℂ) ^ 2 - (Real.cos (((k : ℕ) + 1) * Real.pi / r) : ℂ) ^ 2) := by
          rw [Real.cos_two_mul θ, Real.cos_two_mul (((k : ℕ) + 1) * Real.pi / r)]
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_pow, Complex.ofReal_one]
          ring
  rw [hsplit] at hroot
  simp_rw [hpair] at hroot
  rw [← Complex.ofReal_prod] at hroot
  have hwr_sin : w ^ r - (w⁻¹) ^ r = 2 * Complex.I * (Real.sin ((r : ℝ) * θ) : ℂ) := by
    have hwr : w ^ r = Complex.exp (((r : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [inv_pow, hwr, ← Complex.exp_neg]; exact exp_sub_exp_neg_eq_two_I_sin _
  have hw_sin : w - w⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
    dsimp [w]; rw [← Complex.exp_neg]; exact exp_sub_exp_neg_eq_two_I_sin θ
  rw [hwr_sin, hw_sin] at hroot
  have hcancel : ((Real.sin ((r : ℝ) * θ) : ℝ) : ℂ) =
      ((Real.sin θ * ∏ k : Fin m,
        (4 * (Real.cos θ ^ 2 - Real.cos (((k : ℕ) + 1) * Real.pi / r) ^ 2)) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [Complex.ofReal_mul, ← mul_assoc]
    exact hroot.symm
  have hreal := Complex.ofReal_injective hcancel
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hreal
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  rw [h4] at hreal
  have hr_cast : (r : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := rfl
  have hr_cast' : (r : ℝ) = 2 * (m : ℝ) + 1 := by dsimp [r]; push_cast; ring
  rw [hr_cast', ← mul_assoc] at hreal
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hreal

/-- For every odd $r = 2m + 1 \ge 3$, the partial derivative
$\frac{\partial}{\partial x_0} \prod_{j=0}^{r-1} \ell_j$ factors as a positive scalar multiple of a
product of $m$ quadratic forms $\lambda_k x_0^2 - x_1^2 - x_2^2$ with $\lambda_k \ge 1$ for all
$k$ and $\lambda_{k_0} = 1$ for some index $k_0$. -/
theorem pderiv_regPolyProd_factorization {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    ∃ (C₀ : ℝ) (lam : Fin ((r - 1) / 2) → ℝ),
      0 < C₀ ∧ (∀ k, 1 ≤ lam k) ∧ (∃ k₀, lam k₀ = 1) ∧
      MvPolynomial.pderiv 0 (regPolyProd r) =
        MvPolynomial.C C₀ *
          ∏ k : Fin ((r - 1) / 2),
            (MvPolynomial.C (lam k) * MvPolynomial.X 0 ^ 2 -
              MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2) := by
  let m : ℕ := (r - 1) / 2
  have hr_eq : r = 2 * m + 1 := by rcases hodd with ⟨t, ht⟩; dsimp [m]; omega
  have hm_pos : 0 < m := by omega
  let lam : Fin m → ℝ := fun k ↦
    (Real.cos (Real.pi / r) / Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2
  have hcos_k_pos (k : Fin m) : 0 < Real.cos (((k : ℕ) + 1) * Real.pi / r) := by
    apply Real.cos_pos_of_mem_Ioo
    have hr_pos : (0 : ℝ) < r := by positivity
    have hk_le : ((k : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast k.isLt
    have hrm : (r : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hr_eq
    constructor
    · linarith [Real.pi_pos,
        div_pos (mul_pos (by positivity : (0 : ℝ) < (k : ℕ) + 1) Real.pi_pos) hr_pos]
    · rw [div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
  have hlam_ge_one (k : Fin m) : 1 ≤ lam k := by
    dsimp [lam]
    have hle : Real.cos (((k : ℕ) + 1) * Real.pi / r) ≤ Real.cos (Real.pi / r) := by
      have hr_pos : (0 : ℝ) < r := by positivity
      have hk_ge : (1 : ℝ) ≤ (k : ℕ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      have hk_le : ((k : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast k.isLt
      have hrm : (r : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hr_eq
      refine Real.cos_le_cos_of_nonneg_of_le_pi (div_pos Real.pi_pos hr_pos).le ?_ ?_
      · rw [div_le_iff₀ hr_pos]; nlinarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hr_pos.le
    have hdiv : 1 ≤ Real.cos (Real.pi / r) / Real.cos (((k : ℕ) + 1) * Real.pi / r) :=
      (one_le_div (hcos_k_pos k)).mpr hle
    nlinarith
  have hlam_pos (k : Fin m) : 0 < lam k := lt_of_lt_of_le zero_lt_one (hlam_ge_one k)
  have hlam_zero : lam ⟨0, hm_pos⟩ = 1 := by
    dsimp [lam]; simp only [Nat.cast_zero, zero_add, one_mul]
    rw [div_self (cos_pi_div_pos hr).ne', one_pow]
  let C₀ : ℝ := (r : ℝ) * ∏ k : Fin m, (lam k)⁻¹
  have hC₀_pos : 0 < C₀ :=
    mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ inv_pos.mpr (hlam_pos k))
  refine ⟨C₀, lam, hC₀_pos, hlam_ge_one, ⟨⟨0, hm_pos⟩, hlam_zero⟩, ?_⟩
  apply MvPolynomial.funext
  intro x
  rw [eval_pderiv_regPolyProd]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_sub, map_pow, MvPolynomial.eval_X]
  have hrhs_simp :
      C₀ * ∏ k : Fin m, (lam k * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) =
        (r : ℝ) * ∏ k : Fin m,
          (x 0 ^ 2 - (regPolyScale r * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2 *
            (x 1 ^ 2 + x 2 ^ 2)) := by
    dsimp only [C₀]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hlam_inv : (lam k)⁻¹ =
        (regPolyScale r * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2 := by
      dsimp only [lam]
      rw [regPolyScale_def, ← inv_pow, inv_div, div_eq_inv_mul, mul_pow]
    have hne : lam k ≠ 0 := (hlam_pos k).ne'
    calc (lam k)⁻¹ * (lam k * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2)
        = x 0 ^ 2 - (lam k)⁻¹ * (x 1 ^ 2 + x 2 ^ 2) := by field_simp [hne]; ring
      _ = x 0 ^ 2 - (regPolyScale r * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2 *
            (x 1 ^ 2 + x 2 ^ 2) := by rw [hlam_inv]
  rw [hrhs_simp]
  by_cases h12 : x 1 = 0 ∧ x 2 = 0
  · rcases h12 with ⟨hx1, hx2⟩
    simp only [eval_regPolyFacetForm, hx1, hx2, mul_zero, add_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.prod_const, Finset.card_erase_of_mem,
      Finset.mem_univ, Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
    rw [← pow_mul, show r - 1 = 2 * m by omega]
  · obtain ⟨ρ, φ, hρ_pos, hρ_sq, hx1, hx2⟩ := polar_coords_two h12
    let R : ℝ := regPolyScale r * ρ
    have hR_pos : 0 < R := mul_pos (regPolyScale_pos hr) hρ_pos
    let a : Fin r → ℝ := fun j ↦ R * Real.cos (φ - 2 * Real.pi * (j : ℕ) / r)
    have heval_j (j : Fin r) : MvPolynomial.eval x (regPolyFacetForm r j) = x 0 - a j := by
      rw [eval_regPolyFacetForm]; dsimp only [a, R]; rw [hx1, hx2, Real.cos_sub]; ring
    simp_rw [heval_j]
    let Q : Polynomial ℝ := ∏ j : Fin r, (Polynomial.X - Polynomial.C (a j))
    let P₂ : Polynomial ℝ := Polynomial.C (r : ℝ) *
      ∏ k : Fin m, (Polynomial.X ^ 2 -
        Polynomial.C ((R * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2))
    have hQ_deriv (t : ℝ) : Polynomial.eval t (Polynomial.derivative Q) =
        ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, (t - a k) := by
      dsimp only [Q]
      rw [Polynomial.derivative_prod_finset]
      change Polynomial.evalRingHom t (∑ j : Fin r, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Polynomial.eval t _ = _
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hd : Polynomial.derivative (Polynomial.X - Polynomial.C (a j)) = 1 := by simp
      rw [hd, Polynomial.eval_one, mul_one]
      exact Finset.prod_congr rfl fun k _ ↦ by simp
    have hP₂_eval (t : ℝ) : Polynomial.eval t P₂ =
        (r : ℝ) * ∏ k : Fin m,
          (t ^ 2 - (R * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2) := by
      dsimp only [P₂]; simp [Polynomial.eval_prod]
    have hQ_eq (θ : ℝ) : Polynomial.eval (R * Real.cos θ) Q =
        (R ^ r / (2 : ℝ) ^ (r - 1)) * (Real.cos ((r : ℝ) * θ) - Real.cos ((r : ℝ) * φ)) := by
      dsimp only [Q]; rw [Polynomial.eval_prod]
      calc ∏ j : Fin r, Polynomial.eval (R * Real.cos θ) (Polynomial.X - Polynomial.C (a j))
          = ∏ j : Fin r, (R * (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r))) :=
            Finset.prod_congr rfl fun j _ ↦ by simp [a]; ring
        _ = R ^ r * ∏ j : Fin r, (Real.cos θ - Real.cos (φ - 2 * Real.pi * (j : ℕ) / r)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (R ^ r / (2 : ℝ) ^ (r - 1)) *
              (Real.cos ((r : ℝ) * θ) - Real.cos ((r : ℝ) * φ)) := by
            rw [prod_cos_sub_cos_shift (by omega : 1 ≤ r) θ φ]; ring
    have hagree : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) =
          Polynomial.eval (R * Real.cos θ) P₂ := by
      intro θ hθ
      have hQ_hd : HasDerivAt (fun u : ℝ ↦ Polynomial.eval u Q)
          (Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q)) (R * Real.cos θ) := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] using
          (Polynomial.hasDerivAt_aeval (q := Q) (R * Real.cos θ))
      have hd1 : HasDerivAt (fun t ↦ Polynomial.eval (R * Real.cos t) Q)
          (Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) * (R * (-Real.sin θ))) θ := by
        simpa [Function.comp_def] using hQ_hd.comp θ ((Real.hasDerivAt_cos θ).const_mul R)
      have hd2 : HasDerivAt
          (fun t ↦ (R ^ r / (2 : ℝ) ^ (r - 1)) *
            (Real.cos ((r : ℝ) * t) - Real.cos ((r : ℝ) * φ)))
          ((R ^ r / (2 : ℝ) ^ (r - 1)) * (-(Real.sin ((r : ℝ) * θ) * (r : ℝ)))) θ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (r : ℝ) * t) (r : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (r : ℝ)
        have hcos := (Real.hasDerivAt_cos ((r : ℝ) * θ)).comp θ hlin
        have hsub := hcos.sub_const (Real.cos ((r : ℝ) * φ))
        simpa [neg_mul] using hsub.const_mul (R ^ r / (2 : ℝ) ^ (r - 1))
      have huniq := (hd1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (hQ_eq t).symm)).unique hd2
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hsin_eq := sin_odd_mul_eq_prod (m := m) θ
      have hrm_cast : (((2 * m + 1 : ℕ) : ℝ)) = (r : ℝ) := by exact_mod_cast hr_eq.symm
      have hrm_cast' : (2 * (m : ℝ) + 1) = (r : ℝ) := by exact_mod_cast hr_eq.symm
      rw [hrm_cast, hrm_cast'] at hsin_eq
      rw [hsin_eq, show r - 1 = 2 * m by omega,
        show R ^ r = R * R ^ (2 * m) by rw [hr_eq, pow_succ']] at huniq
      let Pprod : ℝ :=
        ∏ k : Fin m, (Real.cos θ ^ 2 - Real.cos (((k : ℕ) + 1) * Real.pi / r) ^ 2)
      change Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) * (R * -Real.sin θ) =
        R * R ^ (2 * m) / (2 : ℝ) ^ (2 * m) *
          -(Real.sin θ * (2 : ℝ) ^ (2 * m) * Pprod * (r : ℝ)) at huniq
      have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      have hfac_ne : -(R * Real.sin θ) ≠ 0 := neg_ne_zero.mpr (mul_pos hR_pos hsin_pos).ne'
      have hderiv_val : Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) =
          (r : ℝ) * R ^ (2 * m) * Pprod := by
        apply mul_right_cancel₀ hfac_ne
        calc Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) * -(R * Real.sin θ)
            = Polynomial.eval (R * Real.cos θ) (Polynomial.derivative Q) * (R * -Real.sin θ) := by
              ring
          _ = R * R ^ (2 * m) / (2 : ℝ) ^ (2 * m) *
                -(Real.sin θ * (2 : ℝ) ^ (2 * m) * Pprod * (r : ℝ)) := huniq
          _ = (r : ℝ) * R ^ (2 * m) * Pprod * -(R * Real.sin θ) := by field_simp [h2ne]
      rw [hderiv_val, hP₂_eval]
      dsimp only [Pprod]
      have hR2 : R ^ (2 * m) = ∏ _k : Fin m, R ^ 2 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [mul_assoc, hR2, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hpoly_eq : Polynomial.derivative Q = P₂ := by
      by_contra hne
      have hsub_ne : Polynomial.derivative Q - P₂ ≠ 0 := sub_ne_zero.mpr hne
      have hinj : Set.InjOn (fun θ : ℝ ↦ R * Real.cos θ) (Set.Ioo (0 : ℝ) Real.pi) :=
        fun a ha b hb hab ↦ Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
          (mul_left_cancel₀ hR_pos.ne' hab)
      have hsub : (fun θ : ℝ ↦ R * Real.cos θ) '' Set.Ioo (0 : ℝ) Real.pi ⊆
          ((Polynomial.derivative Q - P₂).roots.toFinset : Set ℝ) := by
        rintro _ ⟨θ, hθ, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne,
          Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
        exact hagree θ hθ
      exact ((Set.Ioo_infinite Real.pi_pos).image hinj)
        ((Finset.finite_toSet _).subset hsub)
    have hval := congrArg (Polynomial.eval (x 0)) hpoly_eq
    rw [hQ_deriv, hP₂_eval] at hval
    rw [hval]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show (R * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2 =
      (regPolyScale r * Real.cos (((k : ℕ) + 1) * Real.pi / r)) ^ 2 * (x 1 ^ 2 + x 2 ^ 2) by
        dsimp only [R]; rw [← hρ_sq]; ring]

/-! ### Sanyal's Rank-One Determinant Identity and Sanyal LMI Realization of `D` -/

private lemma det_one_add_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n → ℂ) :
    (1 + Matrix.vecMulVec v w).det = 1 + w ⬝ᵥ v := by
  let cv : Matrix n Unit ℂ := Matrix.of fun i _ ↦ v i
  let rw' : Matrix Unit n ℂ := Matrix.of fun _ j ↦ w j
  let B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := Matrix.fromBlocks 1 (-cv) rw' 1
  have h1 : B.det = (1 + rw' * cv).det := by
    dsimp only [B]; rw [Matrix.det_fromBlocks_one₁₁]; simp [Matrix.mul_neg, sub_neg_eq_add]
  have h2 : B.det = (1 + cv * rw').det := by
    dsimp only [B]; rw [Matrix.det_fromBlocks_one₂₂]; simp [Matrix.neg_mul, sub_neg_eq_add]
  have hcr : cv * rw' = Matrix.vecMulVec v w := by
    ext i j; simp [cv, rw', Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hrc : (1 + rw' * cv).det = 1 + w ⬝ᵥ v := by
    rw [Matrix.det_unique]; simp [cv, rw', Matrix.mul_apply, dotProduct]
  rw [← hcr, ← h2, h1, hrc]

private lemma det_fromBlocks_add_topLeft {m : Type*} [Fintype m] [DecidableEq m]
    (a : ℂ) (b : Matrix Unit m ℂ) (c : Matrix m Unit ℂ) (M : Matrix m m ℂ) (t : ℂ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a + t) b c M).det =
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) b c M).det + t * M.det := by
  let X : Matrix (Unit ⊕ m) (Unit ⊕ m) ℂ := Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) b c M
  let row₀ : Unit ⊕ m → ℂ := X (Sum.inl ())
  let e₀ : Unit ⊕ m → ℂ := Pi.single (Sum.inl ()) 1
  have hupd : Matrix.fromBlocks (Matrix.of fun _ _ ↦ a + t) b c M =
      X.updateRow (Sum.inl ()) (row₀ + t • e₀) := by
    ext i j; cases i with
    | inl u => cases u; cases j with
      | inl v => cases v; simp [X, row₀, e₀, Matrix.updateRow_self]
      | inr j => simp [X, row₀, e₀, Matrix.updateRow_self]
    | inr i => cases j with
      | inl v => cases v; simp [X, Matrix.updateRow_ne]
      | inr j => simp [X, Matrix.updateRow_ne]
  have hupd0 : X.updateRow (Sum.inl ()) row₀ = X := by
    ext i j; by_cases hi : i = Sum.inl ()
    · subst hi; simp [row₀, Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne hi]
  have hupd1 : X.updateRow (Sum.inl ()) e₀ = Matrix.fromBlocks 1 0 c M := by
    ext i j; cases i with
    | inl u => cases u; cases j with
      | inl v => cases v; simp [e₀, Matrix.updateRow_self]
      | inr j => simp [e₀, Matrix.updateRow_self]
    | inr i => cases j with
      | inl v => cases v; simp [X, Matrix.updateRow_ne]
      | inr j => simp [X, Matrix.updateRow_ne]
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hupd0, hupd1,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private def sanyalUnitVec (r : ℕ) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun _ ↦ ((Real.sqrt r)⁻¹ : ℂ)

private lemma sanyalOrth_finrank {r : ℕ} (hr : 2 ≤ r) :
    Module.finrank ℂ (Submodule.span ℂ {sanyalUnitVec r})ᗮ = r - 1 := by
  have hu_ne : sanyalUnitVec r ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v.ofLp ⟨0, by omega⟩) h0
    simp only [sanyalUnitVec, WithLp.ofLp_zero, Pi.zero_apply, inv_eq_zero,
      Complex.ofReal_eq_zero, Real.sqrt_eq_zero'] at h
    linarith [show (0 : ℝ) < r by positivity]
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {sanyalUnitVec r})
  rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hadd
  omega

private def sanyalOrthBasis (r : ℕ) (hr : 2 ≤ r) :
    OrthonormalBasis (Fin (r - 1)) ℂ (Submodule.span ℂ {sanyalUnitVec r})ᗮ :=
  (stdOrthonormalBasis ℂ (Submodule.span ℂ {sanyalUnitVec r})ᗮ).reindex
    (finCongr (sanyalOrth_finrank hr))

/-- An isometric $r \times (r - 1)$ complex matrix whose columns form an orthonormal basis of
$\mathbf{1}^\perp \subseteq \mathbb{C}^r$. -/
def sanyalIsometry (r : ℕ) (hr : 2 ≤ r) : Matrix (Fin r) (Fin (r - 1)) ℂ :=
  Matrix.of fun i j ↦ (sanyalOrthBasis r hr j : EuclideanSpace ℂ (Fin r)).ofLp i

/-- `sanyalIsometry r hr` is an isometry: $W^* W = I_{r-1}$. -/
theorem conjTranspose_mul_sanyalIsometry {r : ℕ} (hr : 2 ≤ r) :
    (sanyalIsometry r hr)ᴴ * sanyalIsometry r hr = 1 := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ⟪(sanyalOrthBasis r hr j₁ : EuclideanSpace ℂ (Fin r)),
      (sanyalOrthBasis r hr j₂ : EuclideanSpace ℂ (Fin r))⟫_ℂ =
      if j₁ = j₂ then 1 else 0 := by
    simpa using orthonormal_iff_ite.mp (sanyalOrthBasis r hr).orthonormal j₁ j₂
  rw [PiLp.inner_apply] at hinner; rw [← hinner]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [sanyalIsometry, Matrix.conjTranspose_apply, mul_comm]

/-- Every column of `sanyalIsometry r hr` sums to $0$. -/
theorem sum_sanyalIsometry_col {r : ℕ} (hr : 2 ≤ r) (j : Fin (r - 1)) :
    ∑ i : Fin r, sanyalIsometry r hr i j = 0 := by
  have horth : ⟪sanyalUnitVec r, (sanyalOrthBasis r hr j : EuclideanSpace ℂ (Fin r))⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (sanyalOrthBasis r hr j).2 (sanyalUnitVec r)
      (Submodule.mem_span_singleton_self _)
  rw [PiLp.inner_apply] at horth
  have hsr : ((Real.sqrt r)⁻¹ : ℂ) ≠ 0 := by
    simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
    linarith [show (0 : ℝ) < r by positivity]
  apply mul_left_cancel₀ hsr
  rw [mul_zero, Finset.mul_sum, ← horth]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [sanyalIsometry, sanyalUnitVec, Complex.conj_ofReal, mul_comm]

/-- **Sanyal's rank-one determinant identity**: for any diagonal matrix $D = \mathrm{diag}(d)$ of
size $r \ge 2$ and the isometric compression $W : \mathbb{C}^{r-1} \to \mathbf{1}^\perp$,
$r \cdot \det(W^* D W) = \sum_{j=0}^{r-1} \prod_{k \ne j} d_k$. -/
theorem sanyal_det_diagonal {r : ℕ} (hr : 2 ≤ r) (d : Fin r → ℂ) :
    (r : ℂ) * ((sanyalIsometry r hr)ᴴ * Matrix.diagonal d * sanyalIsometry r hr).det =
      ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, d k := by
  let W := sanyalIsometry r hr
  have hWW : Wᴴ * W = 1 := conjTranspose_mul_sanyalIsometry hr
  have hWsum : ∀ j : Fin (r - 1), ∑ i : Fin r, W i j = 0 := sum_sanyalIsometry_col hr
  let u : Fin r → ℂ := fun _ ↦ ((Real.sqrt r)⁻¹ : ℂ)
  have hsr_sq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg r)
  have hsr_ne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, Real.sqrt_eq_zero']
    linarith [show (0 : ℝ) < r by positivity]
  have hu_sq : ∑ _i : Fin r, ((Real.sqrt r)⁻¹ : ℂ) * ((Real.sqrt r)⁻¹ : ℂ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hsr_ne]; exact hsr_sq.symm
  let U : Matrix (Fin r) (Unit ⊕ Fin (r - 1)) ℂ :=
    Matrix.of fun i c ↦ match c with | Sum.inl _ => u i | Sum.inr j => W i j
  have hUU : Uᴴ * U = 1 := by
    ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
    cases c₁ with
    | inl u₁ => cases u₁; cases c₂ with
      | inl u₂ =>
        cases u₂
        simpa [U, u, Matrix.conjTranspose_apply, Complex.conj_ofReal] using hu_sq
      | inr j =>
        simp only [U, u, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
          ← Finset.mul_sum, hWsum j, mul_zero, reduceCtorEq, ↓reduceIte]
    | inr j₁ => cases c₂ with
      | inl u₂ =>
        cases u₂
        have hconj : ∑ i : Fin r, star (W i j₁) = 0 := by rw [← star_sum, hWsum j₁, star_zero]
        simp only [U, u, Matrix.conjTranspose_apply, Matrix.of_apply, ← Finset.sum_mul, hconj,
          zero_mul, reduceCtorEq, ↓reduceIte]
      | inr j₂ =>
        simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hWW j₁) j₂
  have hdet_conj (X : Matrix (Fin r) (Fin r) ℂ) : (Uᴴ * X * U).det = X.det := by
    let e : Fin r ≃ Unit ⊕ Fin (r - 1) := Fintype.equivOfCardEq (by simp; omega)
    let Uq : Matrix (Fin r) (Fin r) ℂ := U.submatrix id e
    have hUq : Uqᴴ * Uq = 1 := by
      ext i j
      simpa [Uq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Matrix.one_apply, e.injective.eq_iff] using congrFun (congrFun hUU (e i)) (e j)
    have hsub : (Uᴴ * X * U).submatrix e e = Uqᴴ * X * Uq := by
      ext i j; simp [Uq, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    calc (Uᴴ * X * U).det
        = ((Uᴴ * X * U).submatrix e e).det := (Matrix.det_submatrix_equiv_self e _).symm
      _ = (Uqᴴ * X * Uq).det := by rw [hsub]
      _ = (Uqᴴ * Uq).det * X.det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
      _ = X.det := by rw [hUq, Matrix.det_one, one_mul]
  have hkey_ne (f : Fin r → ℂ) (hf : ∀ j, f j ≠ 0) :
      (r : ℂ) * (Wᴴ * Matrix.diagonal f * W).det =
        ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, f k := by
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal f
    let cu : Matrix (Fin r) Unit ℂ := Matrix.of fun i _ ↦ u i
    let ru : Matrix Unit (Fin r) ℂ := Matrix.of fun _ j ↦ u j
    have hUU_vec : Uᴴ * Matrix.vecMulVec u u * U =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0 := by
      have hvec : ∀ c, (Uᴴ * cu) c () = if c = Sum.inl () then 1 else 0 := by
        intro c; cases c with
        | inl u₁ => cases u₁; simpa [U, u, cu, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.conj_ofReal] using hu_sq
        | inr j =>
          have hconj : ∑ i : Fin r, (starRingEnd ℂ) (W i j) = 0 := by
            simpa [RCLike.star_def] using (by rw [← star_sum, hWsum j, star_zero] :
              ∑ i : Fin r, star (W i j) = 0)
          simp [U, u, cu, Matrix.mul_apply, Matrix.conjTranspose_apply, ← Finset.sum_mul, hconj]
      have hvecR : ∀ c, (ru * U) () c = if c = Sum.inl () then 1 else 0 := by
        intro c; cases c with
        | inl u₁ => cases u₁; simpa [U, u, ru, Matrix.mul_apply] using hu_sq
        | inr j => simp [U, u, ru, Matrix.mul_apply, ← Finset.mul_sum, hWsum j]
      have hfac : Uᴴ * Matrix.vecMulVec u u * U = (Uᴴ * cu) * (ru * U) := by
        have hv : Matrix.vecMulVec u u = cu * ru := by
          ext i j; simp [cu, ru, Matrix.mul_apply, Matrix.vecMulVec_apply]
        rw [hv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      ext c₁ c₂
      rw [hfac, Matrix.mul_apply, Fintype.sum_unique, hvec c₁, hvecR c₂]
      cases c₁ with
      | inl u₁ => cases u₁; cases c₂ with | inl u₂ => cases u₂; simp | inr _ => simp
      | inr _ => cases c₂ with | inl u₂ => cases u₂; simp | inr _ => simp
    have hblock : (D + (1 : ℂ) • Matrix.vecMulVec u u).det = D.det + (Wᴴ * D * W).det := by
      rw [← hdet_conj (D + (1 : ℂ) • Matrix.vecMulVec u u)]
      have hsplit : Uᴴ * (D + (1 : ℂ) • Matrix.vecMulVec u u) * U =
          Uᴴ * D * U + (1 : ℂ) • Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUU_vec]
      rw [hsplit]
      let a : ℂ := (Uᴴ * D * U) (Sum.inl ()) (Sum.inl ())
      let b : Matrix Unit (Fin (r - 1)) ℂ :=
        Matrix.of fun _ j ↦ (Uᴴ * D * U) (Sum.inl ()) (Sum.inr j)
      let c : Matrix (Fin (r - 1)) Unit ℂ :=
        Matrix.of fun i _ ↦ (Uᴴ * D * U) (Sum.inr i) (Sum.inl ())
      have hUDU : Uᴴ * D * U = Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) b c (Wᴴ * D * W) := by
        ext p q; cases p with
        | inl u₁ => cases u₁; cases q with | inl u₂ => cases u₂; simp [a] | inr _ => simp [b]
        | inr _ => cases q with
          | inl u₂ => cases u₂; simp [c]
          | inr _ => simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
              Matrix.conjTranspose_apply, U, Matrix.of_apply]
      have hUDUt : Uᴴ * D * U + (1 : ℂ) • Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0 =
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ a + 1) b c (Wᴴ * D * W) := by
        rw [hUDU]; ext p q; cases p with
        | inl u₁ => cases u₁; cases q with | inl u₂ => cases u₂; simp | inr _ => simp
        | inr _ => cases q with | inl u₂ => cases u₂; simp | inr _ => simp
      rw [hUDUt, det_fromBlocks_add_topLeft, one_mul, ← hUDU, hdet_conj]
    have hmdl : (D + (1 : ℂ) • Matrix.vecMulVec u u).det =
        D.det + (r : ℂ)⁻¹ * ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, f k := by
      have hfac : D + (1 : ℂ) • Matrix.vecMulVec u u =
          D * (1 + Matrix.vecMulVec (fun j ↦ (f j)⁻¹ * u j) u) := by
        ext i j
        simp only [D, one_smul, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_add, mul_one]
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hf i), one_mul]
        · simp only [hij, ↓reduceIte, zero_add]
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hf i), one_mul]
      rw [hfac, Matrix.det_mul, det_one_add_vecMulVec, Matrix.det_diagonal, mul_add, mul_one]
      congr 1
      have hdot : u ⬝ᵥ (fun j ↦ (f j)⁻¹ * u j) = (r : ℂ)⁻¹ * ∑ j : Fin r, (f j)⁻¹ := by
        simp only [dotProduct, u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hsr_ne, hf j]; rw [← hsr_sq]
      rw [hdot, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]; field_simp [hf j]
    have hsub := add_left_cancel (hblock.symm.trans hmdl)
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
  let lhs : ℝ → ℂ := fun t ↦ (r : ℂ) * (Wᴴ * Matrix.diagonal (fun j ↦ d j + (t : ℂ)) * W).det
  let rhs : ℝ → ℂ := fun t ↦ ∑ j : Fin r, ∏ k ∈ Finset.univ.erase j, (d k + (t : ℂ))
  have hlhs_cont : Continuous lhs := by
    have hdiag : Continuous fun t : ℝ ↦ Matrix.diagonal (fun j : Fin r ↦ d j + (t : ℂ)) := by
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; fun_prop
      · simp only [Matrix.diagonal_apply_ne _ hij]; fun_prop
    exact continuous_const.mul
      (((continuous_const.matrix_mul hdiag).matrix_mul continuous_const).matrix_det)
  have hrhs_cont : Continuous rhs := by dsimp only [rhs]; fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), lhs t = rhs t := by
    have hfin : ({t : ℝ | ∃ j : Fin r, d j + (t : ℂ) = 0}).Finite := by
      have hsub : {t : ℝ | ∃ j : Fin r, d j + (t : ℂ) = 0} ⊆
          (Finset.univ.image (fun j : Fin r ↦ -(d j).re) : Set ℝ) := by
        rintro t ⟨j, hj⟩
        have hre := congrArg Complex.re hj
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by linarith⟩)
      exact (Finset.finite_toSet _).subset hsub
    have hopen : IsOpen ({t : ℝ | ∃ j : Fin r, d j + (t : ℂ) = 0} \ {0})ᶜ :=
      (hfin.sdiff (t := {0})).isClosed.isOpen_compl
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
      with t ht ht0
    exact hkey_ne (fun j ↦ d j + (t : ℂ)) fun j hj ↦ ht ⟨⟨j, hj⟩, ht0⟩
  have hlim1 : Filter.Tendsto lhs (𝓝[≠] 0) (𝓝 (lhs 0)) :=
    (hlhs_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Filter.Tendsto rhs (𝓝[≠] 0) (𝓝 (rhs 0)) :=
    (hrhs_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [lhs, rhs] using tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- Diagonal Hermitian matrix tuple $L^{(r)} = (I_r, L_1, L_2)$ defining `regPolyCone r` and its
largest operator system $\mathcal{C}(P_r)^{\mathrm{lrg}}$. -/
def regPolyDiagLmi (r : ℕ) : Fin 3 → Matrix (Fin r) (Fin r) ℂ :=
  fun i ↦ Matrix.diagonal fun j : Fin r ↦ ((regPolyFacetNormal r j).ofLp i : ℂ)

lemma regPolyDiagLmi_def (r : ℕ) :
    regPolyDiagLmi r = fun i ↦
      Matrix.diagonal fun j : Fin r ↦ ((regPolyFacetNormal r j).ofLp i : ℂ) := by
  unfold regPolyDiagLmi; rfl

@[simp] lemma regPolyDiagLmi_apply (r : ℕ) (i : Fin 3) :
    regPolyDiagLmi r i =
      Matrix.diagonal fun j : Fin r ↦ ((regPolyFacetNormal r j).ofLp i : ℂ) := by
  rw [regPolyDiagLmi_def]

/-- Every matrix in `regPolyDiagLmi r` is Hermitian. -/
theorem isHermitian_regPolyDiagLmi (r : ℕ) : ∀ i : Fin 3, (regPolyDiagLmi r i).IsHermitian :=
  fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _

/-- The classical spectrahedral cone of `regPolyDiagLmi r` is `regPolyCone r`. -/
theorem spectrahedralCone_regPolyDiagLmi (r : ℕ) :
    ProperCone.spectrahedralCone (regPolyDiagLmi r) (isHermitian_regPolyDiagLmi r) =
      regPolyCone r :=
  ProperCone.spectrahedralCone_diagonal_eq (regPolyCone r) (fun _ ↦ mem_regPolyCone_iff)

/-- The compressed $(r - 1) \times (r - 1)$ Hermitian matrix tuple $N^{(r)}_i = W^* L^{(r)}_i W$
arising from Sanyal's construction. -/
def sanyalLmi (r : ℕ) (hr : 2 ≤ r) : Fin 3 → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
  fun i ↦ (sanyalIsometry r hr)ᴴ * regPolyDiagLmi r i * sanyalIsometry r hr

lemma sanyalLmi_def (r : ℕ) (hr : 2 ≤ r) :
    sanyalLmi r hr =
      fun i ↦ (sanyalIsometry r hr)ᴴ * regPolyDiagLmi r i * sanyalIsometry r hr := by
  unfold sanyalLmi; rfl

@[simp] lemma sanyalLmi_apply (r : ℕ) (hr : 2 ≤ r) (i : Fin 3) :
    sanyalLmi r hr i =
      (sanyalIsometry r hr)ᴴ * regPolyDiagLmi r i * sanyalIsometry r hr := by
  rw [sanyalLmi_def]

/-- Every matrix in `sanyalLmi r hr` is Hermitian. -/
theorem isHermitian_sanyalLmi {r : ℕ} (hr : 2 ≤ r) :
    ∀ i : Fin 3, (sanyalLmi r hr i).IsHermitian := by
  intro i
  rw [sanyalLmi_apply, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (isHermitian_regPolyDiagLmi r i).eq, Matrix.mul_assoc]

/-- The $0$-th matrix of `sanyalLmi r hr` is the identity matrix $I_{r-1}$. -/
theorem sanyalLmi_zero {r : ℕ} (hr : 2 ≤ r) : sanyalLmi r hr 0 = 1 := by
  rw [sanyalLmi_apply, regPolyDiagLmi_apply]
  have h1 : (Matrix.diagonal fun j : Fin r ↦ ((regPolyFacetNormal r j).ofLp 0 : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h1, Matrix.mul_one]
  exact conjTranspose_mul_sanyalIsometry hr

/-- Sanyal's determinantal identity specialized to `sanyalLmi r hr`:
$r \cdot \det(\sum_i x_i N^{(r)}_i) = (\partial_{x_0} h_r)(x)$. -/
theorem det_sanyalLmi_pencil {r : ℕ} (hr : 2 ≤ r) (x : EuclideanSpace ℝ (Fin 3)) :
    (r : ℂ) * (∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr i).det =
      ((MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 0 (regPolyProd r)) : ℝ) : ℂ) := by
  have hsum : ∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr i =
      (sanyalIsometry r hr)ᴴ *
        Matrix.diagonal (fun j : Fin r ↦ (MvPolynomial.eval x.ofLp (regPolyFacetForm r j) : ℂ)) *
        sanyalIsometry r hr := by
    have hdiag : ∑ i : Fin 3, (x.ofLp i : ℂ) • regPolyDiagLmi r i =
        Matrix.diagonal (fun j : Fin r ↦
          (MvPolynomial.eval x.ofLp (regPolyFacetForm r j) : ℂ)) := by
      ext j₁ j₂; by_cases hj : j₁ = j₂
      · subst hj; rw [Matrix.sum_apply, Fin.sum_univ_three]
        simp only [regPolyDiagLmi_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          regPolyFacetNormal_zero, regPolyFacetNormal_one, regPolyFacetNormal_two,
          eval_regPolyFacetForm]
        push_cast; ring
      · simp [regPolyDiagLmi_apply, Matrix.sum_apply, hj]
    calc ∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr i
        = ∑ i : Fin 3, (sanyalIsometry r hr)ᴴ * ((x.ofLp i : ℂ) • regPolyDiagLmi r i) *
            sanyalIsometry r hr :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [sanyalLmi_apply, Matrix.mul_smul, Matrix.smul_mul]
      _ = (sanyalIsometry r hr)ᴴ * (∑ i : Fin 3, (x.ofLp i : ℂ) • regPolyDiagLmi r i) *
            sanyalIsometry r hr := by rw [Matrix.rect_mul_sum, Matrix.rect_sum_mul]
      _ = _ := by rw [hdiag]
  rw [hsum, sanyal_det_diagonal hr, eval_pderiv_regPolyProd]
  push_cast; rfl

private lemma posDef_of_continuous_path_det_ne_zero {m : ℕ}
    (M : ℝ → Matrix (Fin m) (Fin m) ℂ) (hcont : Continuous M)
    (hherm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsHermitian)
    (h0 : (M 0).PosDef)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0) :
    (M 1).PosDef := by
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | (M t.1).PosDef}
  have hS_ne : S.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, h0⟩
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_forall_filter]
    intro t l hne hl hlim
    have hpsd : (M t.1).PosSemidef := by
      rw [isHermitian_posSemidef_iff_re_nonneg (hherm t.1 t.2)]
      intro v
      have hquad : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ (star v ⬝ᵥ (M s.1 *ᵥ v)).re := by
        have hM' : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ M s.1 :=
          hcont.comp continuous_subtype_val
        have hdot : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ star v ⬝ᵥ (M s.1 *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec]; fun_prop
        exact Complex.continuous_re.comp hdot
      have hge : ∀ᶠ s in l, 0 ≤ (star v ⬝ᵥ (M s.1 *ᵥ v)).re :=
        Filter.Eventually.mono (Filter.le_principal_iff.mp hl) fun s hs ↦
          Matrix.PosDef.posSemidef hs |>.re_dotProduct_nonneg v
      exact ge_of_tendsto ((hquad.tendsto t).mono_left hlim) hge
    change (M t.1).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hherm t.1 t.2, fun v hv ↦ ?_⟩
    have hre_nonneg : 0 ≤ (star v ⬝ᵥ (M t.1 *ᵥ v)).re := hpsd.re_dotProduct_nonneg v
    have him : (star v ⬝ᵥ (M t.1 *ᵥ v)).im = 0 := herm_quad_im_eq_zero (hherm t.1 t.2) v
    have hne0 : (star v ⬝ᵥ (M t.1 *ᵥ v)).re ≠ 0 := by
      intro hre0
      have hmv : M t.1 *ᵥ v = 0 := hpsd.dotProduct_mulVec_zero_iff.mp (Complex.ext hre0 him)
      have hinvL : (M t.1)⁻¹ * M t.1 = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet t.1 t.2))
      apply hv
      calc v = (1 : Matrix (Fin m) (Fin m) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = ((M t.1)⁻¹ * M t.1) *ᵥ v := by rw [hinvL]
        _ = (M t.1)⁻¹ *ᵥ (M t.1 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    exact RCLike.pos_iff.mpr ⟨lt_of_le_of_ne hre_nonneg hne0.symm, him⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    by_cases hm : m = 0
    · subst hm
      refine ⟨Set.univ, fun s _ ↦ ?_, isOpen_univ, trivial⟩
      change (M s.1).PosDef; rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨hherm s.1 s.2, fun v hv ↦ False.elim (hv (Subsingleton.elim v 0))⟩
    · let sph : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere 0 1
      have hsph_ne : sph.Nonempty :=
        ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1, by simp [sph, PiLp.norm_single]⟩
      let q : EuclideanSpace ℂ (Fin m) → ℝ := fun v ↦ (star v.ofLp ⬝ᵥ (M t.1 *ᵥ v.ofLp)).re
      have hq_cont : Continuous q := by
        have hdot : Continuous fun v : EuclideanSpace ℂ (Fin m) ↦
            star v.ofLp ⬝ᵥ (M t.1 *ᵥ v.ofLp) := by
          simp only [dotProduct, Matrix.mulVec]
          have hc (i : Fin m) : Continuous fun v : EuclideanSpace ℂ (Fin m) ↦ v.ofLp i :=
            PiLp.continuous_apply 2 _ i
          fun_prop
        exact Complex.continuous_re.comp hdot
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m)) 1).exists_isMinOn
          hsph_ne hq_cont.continuousOn
      have hv₀_ne : v₀.ofLp ≠ 0 := by
        intro h0; have hn : ‖v₀‖ = 1 := by simpa [sph] using hv₀_mem
        rw [show v₀ = 0 from (WithLp.ext_iff 2).mpr h0, norm_zero] at hn; norm_num at hn
      have hμ_pos : 0 < q v₀ := (RCLike.pos_iff.mp (ht.dotProduct_mulVec_pos hv₀_ne)).1
      let U : Set (Set.Icc (0 : ℝ) 1) :=
        {s | ∑ i : Fin m, ∑ j : Fin m, ‖(M s.1 - M t.1) i j‖ < q v₀}
      have hU_open : IsOpen U := by
        have hM' : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ M s.1 := hcont.comp continuous_subtype_val
        have hf : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
            ∑ i : Fin m, ∑ j : Fin m, ‖(M s.1 - M t.1) i j‖ := by fun_prop
        exact isOpen_lt hf continuous_const
      refine ⟨U, fun s hs ↦ ?_, hU_open, by simpa [U] using hμ_pos⟩
      change (M s.1).PosDef; rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hherm s.1 s.2, fun v hv ↦ ?_⟩
      let ve : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
      have hve_pos : 0 < ‖ve‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
      let w : EuclideanSpace ℂ (Fin m) := (‖ve‖⁻¹ : ℝ) • ve
      have hw_sph : w ∈ sph := by simp [sph, w, norm_smul, inv_mul_cancel₀ hve_pos.ne']
      have hdiff_le : |(star w.ofLp ⬝ᵥ ((M s.1 - M t.1) *ᵥ w.ofLp)).re| ≤
          ∑ i : Fin m, ∑ j : Fin m, ‖(M s.1 - M t.1) i j‖ := by
        calc |(star w.ofLp ⬝ᵥ ((M s.1 - M t.1) *ᵥ w.ofLp)).re|
            ≤ ‖star w.ofLp ⬝ᵥ ((M s.1 - M t.1) *ᵥ w.ofLp)‖ := Complex.abs_re_le_norm _
          _ = ‖∑ i : Fin m, ∑ j : Fin m,
                star (w.ofLp i) * (M s.1 - M t.1) i j * w.ofLp j‖ := by
              congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ i : Fin m, ∑ j : Fin m,
                ‖star (w.ofLp i) * (M s.1 - M t.1) i j * w.ofLp j‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖(M s.1 - M t.1) i j‖ := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hwi : ‖w.ofLp i‖ ≤ 1 :=
                (PiLp.norm_apply_le w i).trans_eq (by simpa [sph] using hw_sph)
              have hwj : ‖w.ofLp j‖ ≤ 1 :=
                (PiLp.norm_apply_le w j).trans_eq (by simpa [sph] using hw_sph)
              have hmul1 : ‖w.ofLp i‖ * ‖w.ofLp j‖ ≤ 1 := by
                calc ‖w.ofLp i‖ * ‖w.ofLp j‖ ≤ 1 * 1 :=
                      mul_le_mul hwi hwj (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              rw [norm_mul, norm_mul, norm_star]
              nlinarith [norm_nonneg ((M s.1 - M t.1) i j)]
      have hqs_pos : 0 < (star w.ofLp ⬝ᵥ (M s.1 *ᵥ w.ofLp)).re := by
        have hsub : (star w.ofLp ⬝ᵥ (M s.1 *ᵥ w.ofLp)).re - q w =
            (star w.ofLp ⬝ᵥ ((M s.1 - M t.1) *ᵥ w.ofLp)).re := by
          dsimp only [q]; rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        have habs := abs_le.mp hdiff_le
        have hqt : q v₀ ≤ q w := hv₀_min hw_sph
        have hhs : ∑ i : Fin m, ∑ j : Fin m, ‖(M s.1 - M t.1) i j‖ < q v₀ := hs
        linarith
      have hscale : (star v ⬝ᵥ (M s.1 *ᵥ v)).re =
          ‖ve‖ ^ 2 * (star w.ofLp ⬝ᵥ (M s.1 *ᵥ w.ofLp)).re := by
        have hv_eq : v = ((‖ve‖ : ℝ) : ℂ) • w.ofLp := by
          ext i; simp only [w, ve, Pi.smul_apply, Complex.real_smul, WithLp.ofLp_smul, smul_eq_mul,
            ← mul_assoc]
          rw [show ((‖ve‖ : ℝ) : ℂ) * ((‖ve‖⁻¹ : ℝ) : ℂ) = 1 from
            by exact_mod_cast mul_inv_cancel₀ hve_pos.ne', one_mul]
        conv_lhs => rw [hv_eq]
        rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc,
          show ((‖ve‖ : ℝ) : ℂ) * ((‖ve‖ : ℝ) : ℂ) = ((‖ve‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.re_ofReal_mul]
      refine RCLike.pos_iff.mpr ⟨?_, herm_quad_im_eq_zero (hherm s.1 s.2) v⟩
      change 0 < (star v ⬝ᵥ (M s.1 *ᵥ v)).re; rw [hscale]; positivity
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hSuniv : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  exact show (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S by
    rw [hSuniv]; trivial

/-- For every odd $r \ge 3$, the classical spectrahedral cone of `sanyalLmi r` equals
`circularCone`. -/
theorem spectrahedralCone_sanyalLmi {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    ProperCone.spectrahedralCone (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega)) =
      circularCone := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨C₀, lam, hC₀, hlam_ge, ⟨k₀, hk₀⟩, hfac⟩ := pderiv_regPolyProd_factorization hr hodd
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he0 : e₀.ofLp 0 = 1 := rfl
  have he1 : e₀.ofLp 1 = 0 := rfl
  have he2 : e₀.ofLp 2 = 0 := rfl
  have hMe₀ : ∑ i : Fin 3, (e₀.ofLp i : ℂ) • sanyalLmi r hr2 i = 1 := by
    rw [Fin.sum_univ_three, he0, he1, he2]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero]
    exact sanyalLmi_zero hr2
  have hdet_eq (x : EuclideanSpace ℝ (Fin 3)) :
      (r : ℂ) * (∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr2 i).det =
        ((C₀ * ∏ k : Fin ((r - 1) / 2),
          (lam k * x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2) : ℝ) : ℂ) := by
    rw [det_sanyalLmi_pencil hr2 x, hfac]; simp [map_mul, map_prod, map_sub, map_pow]
  have hint_posDef : ∀ x ∈ interior (circularCone : Set (EuclideanSpace ℝ (Fin 3))),
      (∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr2 i).PosDef := by
    intro x hx
    let M : ℝ → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ := fun t ↦
      ∑ i : Fin 3, ((((1 - t) • e₀ + t • x).ofLp i : ℝ) : ℂ) • sanyalLmi r hr2 i
    have hcont : Continuous M := by
      dsimp only [M]
      have hc (i : Fin 3) : Continuous fun t : ℝ ↦
          ((((1 - t) • e₀ + t • x).ofLp i : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
      fun_prop
    have hherm (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : (M t).IsHermitian := by
      dsimp only [M]; rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (isHermitian_sanyalLmi hr2 i).eq]
    have hM0 : (M 0).PosDef := by
      rw [show M 0 = 1 by simpa [M] using hMe₀]; exact Matrix.PosDef.one
    have hdet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (M t).det ≠ 0 := by
      let y : EuclideanSpace ℝ (Fin 3) := (1 - t) • e₀ + t • x
      have hy_int : y ∈ interior (circularCone : Set (EuclideanSpace ℝ (Fin 3))) :=
        circularCone.convex.interior (by rw [interior_circularCone]; simp [e₀])
          hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [interior_circularCone] at hy_int
      intro h0
      have hde := hdet_eq y; change (r : ℂ) * (M t).det = _ at hde; rw [h0, mul_zero] at hde
      have hre := congrArg Complex.re hde; simp only [Complex.zero_re, Complex.ofReal_re] at hre
      have hprod_pos : 0 < C₀ * ∏ k : Fin ((r - 1) / 2),
          (lam k * y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2 - y.ofLp 2 ^ 2) :=
        mul_pos hC₀ (Finset.prod_pos fun k _ ↦ by
          nlinarith [hlam_ge k, hy_int.1, hy_int.2, sq_nonneg (y.ofLp 0)])
      linarith
    simpa [M] using posDef_of_continuous_path_det_ne_zero M hcont hherm hM0 hdet
  apply le_antisymm
  · intro x hx
    by_contra hxnot
    let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • e₀ + t • x
    let f : ℝ → ℝ := fun t ↦ (y t).ofLp 0 ^ 2 - (y t).ofLp 1 ^ 2 - (y t).ofLp 2 ^ 2
    have hf_cont : Continuous f := by
      have hy_cont : Continuous y :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact ((((PiLp.continuous_apply 2 _ 0).comp hy_cont).pow 2).sub
        (((PiLp.continuous_apply 2 _ 1).comp hy_cont).pow 2)).sub
        (((PiLp.continuous_apply 2 _ 2).comp hy_cont).pow 2)
    have hf0 : f 0 = 1 := by simp [f, y, e₀]
    have hex_t1 : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, f t₁ = 0 := by
      rw [mem_circularCone_iff, not_and_or, not_le, not_le] at hxnot
      rcases hxnot with hx0 | hsq
      · let t₁ : ℝ := 1 / (1 - x.ofLp 0)
        have ht1_pos : 0 < t₁ := div_pos zero_lt_one (by linarith)
        have ht1_lt : t₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hy0 : (y t₁).ofLp 0 = 0 := by
          simp only [y, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, he0, mul_one, t₁]
          field_simp [show (1 : ℝ) - x.ofLp 0 ≠ 0 by linarith]; ring
        have hft1 : f t₁ ≤ 0 := by
          dsimp only [f]; rw [hy0]; nlinarith [sq_nonneg ((y t₁).ofLp 1), sq_nonneg ((y t₁).ofLp 2)]
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' ht1_pos.le hf_cont.continuousOn
          ⟨hft1, by linarith⟩
        have ht₀_pos : 0 < t₀ :=
          lt_of_le_of_ne ht₀_mem.1 (fun h ↦ by rw [← h, hf0] at ht₀_eq; norm_num at ht₀_eq)
        exact ⟨t₀, ⟨ht₀_pos, lt_of_le_of_lt ht₀_mem.2 ht1_lt⟩, ht₀_eq⟩
      · have hf1 : f 1 < 0 := by simp [f, y]; linarith
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
          ⟨hf1.le, by linarith⟩
        have ht₀_pos : 0 < t₀ :=
          lt_of_le_of_ne ht₀_mem.1 (fun h ↦ by rw [← h, hf0] at ht₀_eq; norm_num at ht₀_eq)
        have ht₀_lt : t₀ < 1 :=
          lt_of_le_of_ne ht₀_mem.2 (fun h ↦ by rw [h] at ht₀_eq; linarith)
        exact ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_eq⟩
    obtain ⟨t₀, ht₀, hft₀⟩ := hex_t1
    have hpsd_x : (∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr2 i).PosSemidef :=
      ProperCone.mem_spectrahedralCone_iff.mp hx
    have hM_eq : ∑ i : Fin 3, ((y t₀).ofLp i : ℂ) • sanyalLmi r hr2 i =
        ((1 - t₀ : ℝ) : ℂ) • (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) +
          ((t₀ : ℝ) : ℂ) • ∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr2 i := by
      rw [← hMe₀, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]; congr 1
      simp only [y, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hM_posDef : (∑ i : Fin 3, ((y t₀).ofLp i : ℂ) • sanyalLmi r hr2 i).PosDef := by
      rw [hM_eq]
      have h1 : (((1 - t₀ : ℝ) : ℂ) • (1 : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)).PosDef :=
        Matrix.PosDef.one.smul (RCLike.pos_iff.mpr ⟨by
          simp only [RCLike.re_to_complex, Complex.ofReal_re]; linarith [ht₀.2], rfl⟩)
      have h2 : (((t₀ : ℝ) : ℂ) • ∑ i : Fin 3, (x.ofLp i : ℂ) • sanyalLmi r hr2 i).PosSemidef :=
        hpsd_x.smul (RCLike.nonneg_iff.mpr ⟨by
          simp only [RCLike.re_to_complex, Complex.ofReal_re]; exact ht₀.1.le, rfl⟩)
      exact h1.add_posSemidef h2
    have hdet0 : (r : ℂ) * (∑ i : Fin 3, ((y t₀).ofLp i : ℂ) • sanyalLmi r hr2 i).det = 0 := by
      rw [hdet_eq (y t₀)]
      have hprod0 : ∏ k : Fin ((r - 1) / 2),
          (lam k * (y t₀).ofLp 0 ^ 2 - (y t₀).ofLp 1 ^ 2 - (y t₀).ofLp 2 ^ 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀, one_mul]; exact hft₀)
      rw [hprod0, mul_zero, Complex.ofReal_zero]
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    exact hM_posDef.det_pos.ne' ((mul_eq_zero.mp hdet0).resolve_left hr_ne)
  · intro x hx
    have hlim : Filter.Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • e₀) Filter.atTop (𝓝 x) := by
      have ht : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := e₀)))
    have hmem (n : ℕ) :
        x + (1 / ((n : ℝ) + 1)) • e₀ ∈
          ProperCone.spectrahedralCone (sanyalLmi r hr2) (isHermitian_sanyalLmi hr2) := by
      have hint : x + (1 / ((n : ℝ) + 1)) • e₀ ∈
          interior (circularCone : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [interior_circularCone]; rw [mem_circularCone_iff] at hx
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        change 0 < (x + (1 / ((n : ℝ) + 1)) • e₀).ofLp 0 ∧
          (x + (1 / ((n : ℝ) + 1)) • e₀).ofLp 1 ^ 2 +
            (x + (1 / ((n : ℝ) + 1)) • e₀).ofLp 2 ^ 2 <
          (x + (1 / ((n : ℝ) + 1)) • e₀).ofLp 0 ^ 2
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          he0, he1, he2, mul_one, mul_zero, add_zero]
        exact ⟨by linarith, by nlinarith [sq_nonneg (1 / ((n : ℝ) + 1))]⟩
      exact ProperCone.mem_spectrahedralCone_iff.mpr (hint_posDef _ hint).posSemidef
    have hcl := (ProperCone.spectrahedralCone (sanyalLmi r hr2)
      (isHermitian_sanyalLmi hr2)).isClosed
    exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- For every odd $r \ge 3$, the Sanyal free spectrahedron $\mathcal{S}(N^{(r)})$ over
`circularCone` contains $\mathcal{C}(P_r)^{\mathrm{lrg}}$. -/
theorem largestOver_regPolyCone_le_freeSpectrahedron_sanyalLmi {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    largestOver (regPolyCone r) (isRegular_regPolyCone hr) ≤
      freeSpectrahedron (sanyalLmi r (by omega)) (isHermitian_sanyalLmi (by omega))
        ((spectrahedralCone_sanyalLmi hr hodd).symm ▸ isRegular_circularCone) := by
  have hr2 : 2 ≤ r := by omega
  rw [largestOver_eq_diagonal_freeSpectrahedron (regPolyCone r) (isRegular_regPolyCone hr)
    (fun _ ↦ mem_regPolyCone_iff), freeSpectrahedron_le_iff_exists_kraus]
  refine ⟨1, fun _ ↦ sanyalIsometry r hr2, fun i ↦ ?_⟩
  simp [sanyalLmi_apply, regPolyDiagLmi_apply]

end Papers.arxiv_2301_11054

end
