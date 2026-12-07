module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Sattin, L. Salasnich, "Revisiting the
   Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems", arXiv:2310.01915
   (v2), https://arxiv.org/abs/2310.01915, DOI: https://doi.org/10.1016/j.physd.2024.134067.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01915.HamiltonianVariational
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Hénon–Heiles and Anti-Hénon–Heiles Systems

Formalizes Subsections 3.1 (`Eq:9`) and 3.2 (`Eq:10`) of F. Sattin and L. Salasnich,
*Revisiting the Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems*
(`arXiv:2310.01915v2`), under standard Lean axioms.

## Source correspondence

- Subsection 3.1 (`Eq:9`): `henonHeilesPot` through `henonHeiles_escape_above_one_sixth`
- Subsection 3.2 (`Eq:10`): `antiHenonHeilesPot` through `antiHenonHeiles_tbd_false_positive_fig3`
-/

namespace Papers.arxiv_2310_01915

open scoped InnerProductSpace Matrix

public section

private lemma hasFDerivAt_coord (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) q :=
  PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 q i

/-! ### Part A: Hénon–Heiles System (`Eq:9`, Subsection 3.1) -/

/-- Hénon–Heiles potential $V(x, y) = \frac{1}{2}(x^2 + y^2) + x^2 y - \frac{1}{3}y^3$
(`Eq:9`). -/
noncomputable def henonHeilesPot (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 - (1 / 3 : ℝ) * q 1 ^ 3

theorem henonHeilesPot_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPot q =
      (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 - (1 / 3 : ℝ) * q 1 ^ 3 := by rfl

@[simp] theorem henonHeilesPot_toLp (x y : ℝ) :
    henonHeilesPot (WithLp.toLp 2 ![x, y]) =
      (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) + x ^ 2 * y - (1 / 3 : ℝ) * y ^ 3 := by
  simp [henonHeilesPot_def]

/-- Gradient $\nabla V(x, y) = (x + 2xy, y + x^2 - y^2)$ of the Hénon–Heiles potential. -/
noncomputable def henonHeilesGrad (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2]

theorem henonHeilesGrad_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q = WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2] := by rfl

@[simp] theorem henonHeilesGrad_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q 0 = q 0 + 2 * q 0 * q 1 := by rfl
@[simp] theorem henonHeilesGrad_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q 1 = q 1 + q 0 ^ 2 - q 1 ^ 2 := by rfl

/-- Hessian matrix $\hat{\mathbf{H}}(x, y)$ of the Hénon–Heiles potential (`Eq:9`). -/
noncomputable def henonHeilesHess (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + 2 * q 1, 2 * q 0], ![2 * q 0, 1 - 2 * q 1]]

theorem henonHeilesHess_def (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHess q = Matrix.of ![![1 + 2 * q 1, 2 * q 0], ![2 * q 0, 1 - 2 * q 1]] := by rfl

@[simp] theorem henonHeilesHess_apply_zero_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHess q 0 0 = 1 + 2 * q 1 := by rfl
@[simp] theorem henonHeilesHess_apply_zero_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHess q 0 1 = 2 * q 0 := by rfl
@[simp] theorem henonHeilesHess_apply_one_zero (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHess q 1 0 = 2 * q 0 := by rfl
@[simp] theorem henonHeilesHess_apply_one_one (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHess q 1 1 = 1 - 2 * q 1 := by rfl

theorem hasFDerivAt_henonHeilesPot (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesPot (innerSL ℝ (henonHeilesGrad q)) q := by
  have h0 := hasFDerivAt_coord q 0; have h1 := hasFDerivAt_coord q 1
  refine ((((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).add ((h0.pow 2).mul h1)).sub
      ((h1.pow 3).const_mul (1 / 3 : ℝ)) |>.congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem hasFDerivAt_henonHeilesGrad (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt henonHeilesGrad
      (Matrix.toEuclideanLin (henonHeilesHess q)).toContinuousLinearMap q := by
  have h0 := hasFDerivAt_coord q 0; have h1 := hasFDerivAt_coord q 1
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![x 0 + 2 * x 0 * x 1, x 1 + x 0 ^ 2 - x 1 ^ 2])
      (ContinuousLinearMap.pi
        ![(1 + 2 * q 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
            (2 * q 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1,
          (2 * q 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
            (1 - 2 * q 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1]) q := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · dsimp; refine (h0.add ((h0.const_mul 2).mul h1)).congr_fderiv ?_; ext v; simp; ring
    · dsimp; refine ((h1.add (h0.pow 2)).sub (h1.pow 2)).congr_fderiv ?_; ext v; simp; ring
  refine ((PiLp.hasFDerivAt_toLp (E := fun _ : Fin 2 ↦ ℝ) 2
    ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 - q 1 ^ 2]).comp q hpi).congr_fderiv ?_
  ext v i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem henonHeilesHess_isSymm (q : EuclideanSpace ℝ (Fin 2)) : (henonHeilesHess q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conservation of mechanical energy along Hénon–Heiles trajectories. -/
theorem henonHeiles_energy_const_along_trajectory
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (mechanicalHamiltonianField henonHeilesGrad (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    mechanicalHamiltonian henonHeilesPot (γ t) = mechanicalHamiltonian henonHeilesPot (γ t₀) :=
  mechanicalHamiltonian_const_along_trajectory hs hasFDerivAt_henonHeilesPot hγ ht₀ ht

@[simp] theorem trace_henonHeilesHess (q : EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesHess q).trace = 2 := by rw [Matrix.trace_fin_two]; simp; ring

@[simp] theorem det_henonHeilesHess (q : EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesHess q).det = 1 - 4 * (q 0 ^ 2 + q 1 ^ 2) := by
  rw [Matrix.det_fin_two]; simp; ring

theorem henonHeilesHess_neg_det_iff (q : EuclideanSpace ℝ (Fin 2)) :
    (henonHeilesHess q).det < 0 ↔ 1 / 4 < q 0 ^ 2 + q 1 ^ 2 := by
  rw [det_henonHeilesHess]; constructor <;> intro h <;> linarith

/-- Radial lower-bound factorization for $r = \sqrt{x^2 + y^2}$. -/
theorem henonHeilesPot_radial_lb (q : EuclideanSpace ℝ (Fin 2)) :
    let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
    henonHeilesPot q - ((1 / 2 : ℝ) * r ^ 2 - (1 / 3 : ℝ) * r ^ 3) =
      (1 / 3 : ℝ) * (r - q 1) * (r + 2 * q 1) ^ 2 ∧
    0 ≤ (1 / 3 : ℝ) * (r - q 1) * (r + 2 * q 1) ^ 2 := by
  intro r
  have hr_sq : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hq1_le_r : q 1 ≤ r := calc
    q 1 ≤ |q 1| := le_abs_self _
    _ = Real.sqrt (q 1 ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg (q 0)])
  have hsub : 0 ≤ r - q 1 := sub_nonneg.mpr hq1_le_r
  exact ⟨by rw [henonHeilesPot_def, show q 0 ^ 2 = r ^ 2 - q 1 ^ 2 by linarith]; ring,
    by positivity⟩

/-- Exact TBD threshold $E = 1/12$ on $x^2 + y^2 \le 1$. -/
theorem one_twelfth_lt_henonHeilesPot_of_neg_det {q : EuclideanSpace ℝ (Fin 2)}
    (hdet : 1 / 4 < q 0 ^ 2 + q 1 ^ 2) (hwell : q 0 ^ 2 + q 1 ^ 2 ≤ 1) :
    (1 / 12 : ℝ) < henonHeilesPot q := by
  set r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
  obtain ⟨hid, hnonneg⟩ := henonHeilesPot_radial_lb q
  have hr_lt : 1 / 2 < r := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hr_le : r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hwell
  have hrad_diff : (1 / 2 : ℝ) * r ^ 2 - (1 / 3 : ℝ) * r ^ 3 - (1 / 12 : ℝ) =
      (1 / 12 : ℝ) * (2 * r - 1) * (2 * r * (1 - r) + 1) := by ring
  have hrad_pos : 0 < (1 / 2 : ℝ) * r ^ 2 - (1 / 3 : ℝ) * r ^ 3 - (1 / 12 : ℝ) := by
    rw [hrad_diff]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by nlinarith)
  linarith

/-- For $E \le 1/12$, no point in $x^2 + y^2 \le 1$ with $V(x, y) \le E$ has $\det < 0$. -/
theorem henonHeiles_no_tbd_instability_below_threshold {E : ℝ} (hE : E ≤ 1 / 12)
    {q : EuclideanSpace ℝ (Fin 2)} (hwell : q 0 ^ 2 + q 1 ^ 2 ≤ 1)
    (hV : henonHeilesPot q ≤ E) : 0 ≤ (henonHeilesHess q).det := by
  by_contra hneg; push Not at hneg
  linarith [one_twelfth_lt_henonHeilesPot_of_neg_det
    ((henonHeilesHess_neg_det_iff q).mp hneg) hwell]

/-- Sharpness of the TBD threshold $E = 1/12$ (`toda5.tex:291`). -/
theorem henonHeiles_tbd_threshold_sharp :
    henonHeilesPot (WithLp.toLp 2 ![0, 1 / 2]) = 1 / 12 ∧
    (henonHeilesHess (WithLp.toLp 2 ![0, 1 / 2])).det = 0 ∧
    ∀ E : ℝ, 1 / 12 < E → ∃ q : EuclideanSpace ℝ (Fin 2),
      q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ henonHeilesPot q ≤ E ∧ (henonHeilesHess q).det < 0 := by
  refine ⟨by simp; norm_num, by simp; norm_num, fun E hE ↦ ?_⟩
  set ε := min (E - 1 / 12) (1 / 2 : ℝ)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hE) (by norm_num)
  have hε_ub : ε ≤ 1 / 2 := min_le_right _ _
  have hε_E : ε ≤ E - 1 / 12 := min_le_left _ _
  refine ⟨WithLp.toLp 2 ![0, 1 / 2 + ε],
    by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith,
    ?_, by rw [henonHeilesHess_neg_det_iff]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith⟩
  simp only [henonHeilesPot_toLp]
  rw [show (1 / 2 : ℝ) * (0 ^ 2 + (1 / 2 + ε) ^ 2) + 0 ^ 2 * (1 / 2 + ε) -
      (1 / 3 : ℝ) * (1 / 2 + ε) ^ 3 = 1 / 12 + 1 / 4 * ε - 1 / 3 * ε ^ 3 by ring]
  nlinarith [pow_pos hε_pos 3]

/-- Equilateral triangle factorization at the escape energy $E = 1/6$ (`toda5.tex:291`). -/
theorem henonHeilesPot_sub_one_sixth (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesPot q - (1 / 6 : ℝ) =
      (1 / 6 : ℝ) * (1 + 2 * q 1) * (3 * q 0 ^ 2 - (1 - q 1) ^ 2) := by
  rw [henonHeilesPot_def]; ring

/-- Critical points of the Hénon–Heiles potential: $(0,0)$, $(0,1)$, and
$(\pm\sqrt{3}/2, -1/2)$. -/
theorem henonHeilesGrad_eq_zero_iff (q : EuclideanSpace ℝ (Fin 2)) :
    henonHeilesGrad q = 0 ↔
      q = 0 ∨ q = WithLp.toLp 2 ![0, 1] ∨
      q = WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] ∨
      q = WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2] := by
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · intro hq
    have h0 : q 0 + 2 * q 0 * q 1 = 0 := by
      simpa using congr_fun (congr_arg WithLp.ofLp hq) 0
    have h1 : q 1 + q 0 ^ 2 - q 1 ^ 2 = 0 := by
      simpa using congr_fun (congr_arg WithLp.ofLp hq) 1
    rcases mul_eq_zero.mp (show q 0 * (1 + 2 * q 1) = 0 by linarith) with hx | hy
    · rcases mul_eq_zero.mp (show q 1 * (1 - q 1) = 0 by nlinarith) with hy0 | hy1
      · left; ext i; fin_cases i <;> simp [hx, hy0]
      · right; left; ext i; fin_cases i <;> [simp [hx]; (simp; linarith)]
    · have hq1 : q 1 = -1 / 2 := by linarith
      have hxsq : q 0 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
      · right; right; left; ext i; fin_cases i <;> simp [hx, hq1]
      · right; right; right; ext i; fin_cases i <;> simp [hx, hq1]; ring
  · rintro (rfl | rfl | rfl | rfl)
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i
      · simp; ring
      · simp; nlinarith [hsq]
    · ext i; fin_cases i
      · simp; ring
      · simp; nlinarith [hsq, show (-Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 by ring]

theorem henonHeiles_crit_energies :
    henonHeilesPot 0 = 0 ∧ henonHeilesPot (WithLp.toLp 2 ![0, 1]) = 1 / 6 ∧
    henonHeilesPot (WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]) = 1 / 6 ∧
    henonHeilesPot (WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]) = 1 / 6 := by
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by simp [henonHeilesPot_def], by simp; norm_num, ?_, ?_⟩ <;>
    (simp only [henonHeilesPot_toLp]
     nlinarith [hsq, show (-Real.sqrt 3 / 2) ^ 2 = (Real.sqrt 3 / 2) ^ 2 by ring])

/-- The central triangle $-1/2 \le y \le 1$, $3x^2 \le (1 - y)^2$ lies in $x^2 + y^2 \le 1$
and satisfies $V(x, y) \le 1/6$. -/
theorem henonHeiles_triangle_bounded_well {q : EuclideanSpace ℝ (Fin 2)}
    (hy_lb : -1 / 2 ≤ q 1) (hy_ub : q 1 ≤ 1) (htri : 3 * q 0 ^ 2 ≤ (1 - q 1) ^ 2) :
    henonHeilesPot q ≤ 1 / 6 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  have hdiff := henonHeilesPot_sub_one_sixth q
  have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 / 6 : ℝ) * (1 + 2 * q 1) by linarith)
    (show 3 * q 0 ^ 2 - (1 - q 1) ^ 2 ≤ 0 by linarith)
  have hquad := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (2 * q 1 + 1) by linarith)
    (show q 1 - 1 ≤ 0 by linarith)
  exact ⟨by linarith, by nlinarith⟩

/-- Inside $x^2 + y^2 \le 1$, $V(x, y) \le 1/6$ characterizes the central triangle. -/
theorem henonHeiles_disk_sublevel_iff_triangle {q : EuclideanSpace ℝ (Fin 2)}
    (hdisk : q 0 ^ 2 + q 1 ^ 2 ≤ 1) :
    henonHeilesPot q ≤ 1 / 6 ↔ -1 / 2 ≤ q 1 ∧ q 1 ≤ 1 ∧ 3 * q 0 ^ 2 ≤ (1 - q 1) ^ 2 := by
  constructor
  · intro hV
    have hy_ub : q 1 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
    have hdiff := henonHeilesPot_sub_one_sixth q
    have hprod : (1 + 2 * q 1) * (3 * q 0 ^ 2 - (1 - q 1) ^ 2) ≤ 0 := by linarith
    have hy_lb : -1 / 2 ≤ q 1 := by
      by_contra hlt; push Not at hlt
      have h2 : 0 ≤ 3 * q 0 ^ 2 - (1 - q 1) ^ 2 := by nlinarith
      have hquad := mul_pos_of_neg_of_neg (show 2 * (2 * q 1 + 1) < 0 by linarith)
        (show q 1 - 1 < 0 by linarith)
      nlinarith
    refine ⟨hy_lb, hy_ub, ?_⟩
    rcases eq_or_lt_of_le hy_lb with hy_eq | hy_gt <;> nlinarith
  · rintro ⟨hy_lb, hy_ub, htri⟩; exact (henonHeiles_triangle_bounded_well hy_lb hy_ub htri).1

/-- Above $E > 1/6$, $V(x, y) \le E$ is unbounded along the ray $(0, t)$, $t \ge 0$. -/
theorem henonHeiles_escape_above_one_sixth {E : ℝ} (hE : 1 / 6 < E) (R : ℝ) :
    (∀ t : ℝ, 0 ≤ t → henonHeilesPot (WithLp.toLp 2 ![0, t]) ≤ 1 / 6) ∧
    ∃ q : EuclideanSpace ℝ (Fin 2), henonHeilesPot q ≤ E ∧ R < ‖q‖ := by
  have hray : ∀ t : ℝ, 0 ≤ t → henonHeilesPot (WithLp.toLp 2 ![0, t]) ≤ 1 / 6 := fun t ht ↦ by
    have hdiff := henonHeilesPot_sub_one_sixth (WithLp.toLp 2 ![0, t])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiff
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 / 6 : ℝ) * (1 + 2 * t) by positivity)
      (show 3 * (0 : ℝ) ^ 2 - (1 - t) ^ 2 ≤ 0 by nlinarith)]
  set y := max 0 (R + 1)
  refine ⟨hray, WithLp.toLp 2 ![0, y], le_trans (hray y (le_max_left _ _)) hE.le, ?_⟩
  have hyR : R < y := lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)
  have hsq : ‖WithLp.toLp 2 ![0, y]‖ ^ 2 = y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, y])]

/-! ### Part B: Anti-Hénon–Heiles System (`Eq:10`, Subsection 3.2) -/

/-- Anti-Hénon–Heiles potential $V(x, y) = \frac{1}{2}(x^2 + y^2) + x^2 y + \frac{1}{3}y^3$
(`Eq:10`). -/
noncomputable def antiHenonHeilesPot (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 + (1 / 3 : ℝ) * q 1 ^ 3

theorem antiHenonHeilesPot_def (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesPot q =
      (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2) + q 0 ^ 2 * q 1 + (1 / 3 : ℝ) * q 1 ^ 3 := by rfl

@[simp] theorem antiHenonHeilesPot_toLp (x y : ℝ) :
    antiHenonHeilesPot (WithLp.toLp 2 ![x, y]) =
      (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) + x ^ 2 * y + (1 / 3 : ℝ) * y ^ 3 := by
  simp [antiHenonHeilesPot_def]

/-- Gradient $\nabla V(x, y) = (x + 2xy, y + x^2 + y^2)$ of the anti-Hénon–Heiles potential. -/
noncomputable def antiHenonHeilesGrad (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 + q 1 ^ 2]

theorem antiHenonHeilesGrad_def (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesGrad q = WithLp.toLp 2 ![q 0 + 2 * q 0 * q 1, q 1 + q 0 ^ 2 + q 1 ^ 2] := by rfl

@[simp] theorem antiHenonHeilesGrad_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesGrad q 0 = q 0 + 2 * q 0 * q 1 := by rfl
@[simp] theorem antiHenonHeilesGrad_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesGrad q 1 = q 1 + q 0 ^ 2 + q 1 ^ 2 := by rfl

/-- Hessian matrix $\hat{\mathbf{H}}(x, y)$ of the anti-Hénon–Heiles potential (`Eq:10`). -/
noncomputable def antiHenonHeilesHess (q : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + 2 * q 1, 2 * q 0], ![2 * q 0, 1 + 2 * q 1]]

theorem antiHenonHeilesHess_def (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesHess q = Matrix.of ![![1 + 2 * q 1, 2 * q 0], ![2 * q 0, 1 + 2 * q 1]] := by rfl

@[simp] theorem antiHenonHeilesHess_apply_zero_zero (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesHess q 0 0 = 1 + 2 * q 1 := by rfl
@[simp] theorem antiHenonHeilesHess_apply_zero_one (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesHess q 0 1 = 2 * q 0 := by rfl
@[simp] theorem antiHenonHeilesHess_apply_one_zero (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesHess q 1 0 = 2 * q 0 := by rfl
@[simp] theorem antiHenonHeilesHess_apply_one_one (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesHess q 1 1 = 1 + 2 * q 1 := by rfl

theorem hasFDerivAt_antiHenonHeilesPot (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt antiHenonHeilesPot (innerSL ℝ (antiHenonHeilesGrad q)) q := by
  have h0 := hasFDerivAt_coord q 0; have h1 := hasFDerivAt_coord q 1
  refine ((((h0.pow 2).add (h1.pow 2)).const_mul (1 / 2 : ℝ)).add ((h0.pow 2).mul h1)).add
      ((h1.pow 3).const_mul (1 / 3 : ℝ)) |>.congr_fderiv ?_
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem antiHenonHeilesHess_isSymm (q : EuclideanSpace ℝ (Fin 2)) :
    (antiHenonHeilesHess q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact separation of the anti-Hénon–Heiles potential in $u = x + y$ and $v = x - y$. -/
theorem antiHenonHeilesPot_separated_eq (q : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesPot q =
      ((q 0 + q 1) ^ 2 / 4 + (q 0 + q 1) ^ 3 / 6) +
        ((q 0 - q 1) ^ 2 / 4 - (q 0 - q 1) ^ 3 / 6) := by
  rw [antiHenonHeilesPot_def]; ring

/-- Second integral $I(x, y, p_x, p_y) = p_x p_y + x y + \frac{1}{3} x^3 + x y^2$
(`toda5.tex:320`). -/
noncomputable def antiHenonHeilesIntegral
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z.2 0 * z.2 1 + z.1 0 * z.1 1 + (1 / 3 : ℝ) * z.1 0 ^ 3 + z.1 0 * z.1 1 ^ 2

theorem antiHenonHeilesIntegral_def
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesIntegral z =
      z.2 0 * z.2 1 + z.1 0 * z.1 1 + (1 / 3 : ℝ) * z.1 0 ^ 3 + z.1 0 * z.1 1 ^ 2 := by rfl

@[simp] theorem antiHenonHeilesIntegral_apply (q p : EuclideanSpace ℝ (Fin 2)) :
    antiHenonHeilesIntegral (q, p) =
      p 0 * p 1 + q 0 * q 1 + (1 / 3 : ℝ) * q 0 ^ 3 + q 0 * q 1 ^ 2 := by rfl

theorem hasFDerivAt_antiHenonHeilesIntegral
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt antiHenonHeilesIntegral
      ((innerSL ℝ (WithLp.toLp 2 ![z.1 1 + z.1 0 ^ 2 + z.1 1 ^ 2,
          z.1 0 + 2 * z.1 0 * z.1 1])).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ (WithLp.toLp 2 ![z.2 1, z.2 0])).comp (ContinuousLinearMap.snd ℝ _ _))
      z := by
  have hq0 := (hasFDerivAt_coord z.1 0).comp z hasFDerivAt_fst
  have hq1 := (hasFDerivAt_coord z.1 1).comp z hasFDerivAt_fst
  have hp0 := (hasFDerivAt_coord z.2 0).comp z hasFDerivAt_snd
  have hp1 := (hasFDerivAt_coord z.2 1).comp z hasFDerivAt_snd
  refine (((hp0.mul hp1).add (hq0.mul hq1)).add ((hq0.pow 3).const_mul (1 / 3 : ℝ))).add
      (hq0.mul (hq1.pow 2)) |>.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dq, dp⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Exact Poisson involution $\{H, I\} = 0$ everywhere on phase space (`toda5.tex:320`). -/
theorem antiHenonHeiles_poissonBracket_eq_zero
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.stdSymplecticForm.poissonBracket
      (mechanicalHamiltonian antiHenonHeilesPot) antiHenonHeilesIntegral z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    stdSymplecticForm_hamiltonianVectorField_eq (hasFDerivAt_antiHenonHeilesPot z.1),
    (hasFDerivAt_antiHenonHeilesIntegral z).fderiv]
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Conservation of `antiHenonHeilesIntegral` along anti-Hénon–Heiles trajectories. -/
theorem antiHenonHeilesIntegral_const_along_trajectory
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s,
      HasDerivWithinAt γ (mechanicalHamiltonianField antiHenonHeilesGrad (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    antiHenonHeilesIntegral (γ t) = antiHenonHeilesIntegral (γ t₀) := by
  have hd : ∀ τ ∈ s, HasDerivWithinAt (antiHenonHeilesIntegral ∘ γ) 0 s τ := fun τ hτ ↦ by
    convert (hasFDerivAt_antiHenonHeilesIntegral (γ τ)).comp_hasDerivWithinAt τ (hγ τ hτ) using 1
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := antiHenonHeilesIntegral ∘ γ) (f' := fun _ ↦ 0) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht

/-- Exact characterization of functional independence of $H$ and $I$. -/
theorem antiHenonHeiles_integrals_linearIndependent_iff
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ
        ![fderiv ℝ (mechanicalHamiltonian antiHenonHeilesPot) z,
          fderiv ℝ antiHenonHeilesIntegral z] ↔
      ((z.1 0 + z.1 1) * (1 + z.1 0 + z.1 1) ≠ 0 ∨ z.2 0 + z.2 1 ≠ 0) ∧
      ((z.1 0 - z.1 1) * (1 - z.1 0 + z.1 1) ≠ 0 ∨ z.2 0 - z.2 1 ≠ 0) := by
  have hH := (hasFDerivAt_mechanicalHamiltonian (p := z.2)
    (hasFDerivAt_antiHenonHeilesPot z.1)).fderiv
  have hI := (hasFDerivAt_antiHenonHeilesIntegral z).fderiv
  set gx := z.1 0 + 2 * z.1 0 * z.1 1; set gy := z.1 1 + z.1 0 ^ 2 + z.1 1 ^ 2
  set px := z.2 0; set py := z.2 1
  have hplus : gx + gy = (z.1 0 + z.1 1) * (1 + z.1 0 + z.1 1) := by dsimp [gx, gy]; ring
  have hminus : gx - gy = (z.1 0 - z.1 1) * (1 - z.1 0 + z.1 1) := by dsimp [gx, gy]; ring
  have heval (a b : ℝ) (dq dp : EuclideanSpace ℝ (Fin 2)) :
      (a • fderiv ℝ (mechanicalHamiltonian antiHenonHeilesPot) z +
        b • fderiv ℝ antiHenonHeilesIntegral z) (dq, dp) =
        ((a + b) * (gx + gy) * (dq 0 + dq 1) + (a + b) * (px + py) * (dp 0 + dp 1) +
         (a - b) * (gx - gy) * (dq 0 - dq 1) + (a - b) * (px - py) * (dp 0 - dp 1)) / 2 := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hH, hI]
    simp [PiLp.inner_apply, Fin.sum_univ_two, gx, gy, px, py]; ring
  rw [linearIndependent_fin2, ← hplus, ← hminus]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨_, hna⟩; refine ⟨?_, ?_⟩
    · by_contra h0; push Not at h0; apply hna (-1)
      apply ContinuousLinearMap.ext; rintro ⟨dq, dp⟩
      have hsum := heval 1 1 dq dp
      simp only [add_apply, smul_apply, smul_eq_mul, h0.1, h0.2] at hsum ⊢; linarith
    · by_contra h0; push Not at h0; apply hna 1
      apply ContinuousLinearMap.ext; rintro ⟨dq, dp⟩
      have hdiff := heval 1 (-1) dq dp
      simp only [add_apply, smul_apply, smul_eq_mul, h0.1, h0.2] at hdiff ⊢; linarith
  · rintro ⟨h1, h2⟩
    have vanish_ab (a b : ℝ)
        (h : a • fderiv ℝ (mechanicalHamiltonian antiHenonHeilesPot) z +
          b • fderiv ℝ antiHenonHeilesIntegral z = 0) : a + b = 0 ∧ a - b = 0 := by
      have e1 := congr_arg (fun L ↦ L (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0])) h
      have e2 := congr_arg (fun L ↦ L (WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1])) h
      have e3 := congr_arg (fun L ↦ L (WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![0, 0])) h
      have e4 := congr_arg (fun L ↦ L (WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, -1])) h
      rw [heval] at e1 e2 e3 e4
      simp only [zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e1 e2 e3 e4
      refine ⟨?_, ?_⟩
      · rcases h1 with hg | hp
        · exact (mul_eq_zero.mp (show (a + b) * (gx + gy) = 0 by linarith)).resolve_right hg
        · exact (mul_eq_zero.mp (show (a + b) * (px + py) = 0 by linarith)).resolve_right hp
      · rcases h2 with hg | hp
        · exact (mul_eq_zero.mp (show (a - b) * (gx - gy) = 0 by linarith)).resolve_right hg
        · exact (mul_eq_zero.mp (show (a - b) * (px - py) = 0 by linarith)).resolve_right hp
    refine ⟨fun hI0 ↦ by have ⟨h10, _⟩ := vanish_ab 0 1 (by simp [hI0]); norm_num at h10,
      fun a ha ↦ ?_⟩
    have ⟨hsum, hdiff⟩ := vanish_ab (-1) a (by rw [neg_one_smul, neg_add_eq_zero]; exact ha.symm)
    linarith

/-- Functional independence at $(3/10, -1/4)$ for any momentum $p$. -/
theorem antiHenonHeiles_integrals_linearIndependent_at_witness (p : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ
      ![fderiv ℝ (mechanicalHamiltonian antiHenonHeilesPot) (WithLp.toLp 2 ![3 / 10, -1 / 4], p),
        fderiv ℝ antiHenonHeilesIntegral (WithLp.toLp 2 ![3 / 10, -1 / 4], p)] := by
  rw [antiHenonHeiles_integrals_linearIndependent_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩

@[simp] theorem det_antiHenonHeilesHess (q : EuclideanSpace ℝ (Fin 2)) :
    (antiHenonHeilesHess q).det = (1 + 2 * q 1 - 2 * q 0) * (1 + 2 * q 1 + 2 * q 0) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Eigenvalues of `antiHenonHeilesHess q` are precisely $(1 + 2y) \pm 2x$. -/
theorem hasEigenvalue_antiHenonHeilesHess_iff (q : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toEuclideanLin (antiHenonHeilesHess q)) μ ↔
      μ = 1 + 2 * q 1 + 2 * q 0 ∨ μ = 1 + 2 * q 1 - 2 * q 0 := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hmul : (Matrix.toEuclideanLin (antiHenonHeilesHess q)) v = μ • v := hv.apply_eq_smul
    have hv0 : (1 + 2 * q 1) * v 0 + 2 * q 0 * v 1 = μ * v 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun (congr_arg WithLp.ofLp hmul) 0
    have hv1 : 2 * q 0 * v 0 + (1 + 2 * q 1) * v 1 = μ * v 1 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congr_fun (congr_arg WithLp.ofLp hmul) 1
    by_contra hne; push Not at hne
    have hvp : v 0 + v 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (sub_ne_zero.mpr hne.1.symm)
    have hvm : v 0 - v 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (sub_ne_zero.mpr hne.2.symm)
    exact hv.2 (by ext i; fin_cases i <;> simp <;> linarith)
  · rintro (rfl | rfl)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 ![1, 1]) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i
        · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
        · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; simp at this
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 ![1, -1]) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i <;>
          (simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]; ring)
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; simp at this

/-- Exact TBD threshold $E = 1/24$ inside $-1 \le x + y$, $x - y \le 1$ (`toda5.tex:320`). -/
theorem one_twentyfourth_lt_antiHenonHeilesPot_of_neg_eig {q : EuclideanSpace ℝ (Fin 2)}
    (hu_well : -1 ≤ q 0 + q 1) (hv_well : q 0 - q 1 ≤ 1)
    (heig : 1 + 2 * q 1 - 2 * q 0 < 0 ∨ 1 + 2 * q 1 + 2 * q 0 < 0) :
    (1 / 24 : ℝ) < antiHenonHeilesPot q := by
  set u := q 0 + q 1; set v := q 0 - q 1
  have hu_nonneg : 0 ≤ u ^ 2 / 4 + u ^ 3 / 6 := by
    rw [show u ^ 2 / 4 + u ^ 3 / 6 = u ^ 2 / 12 * (3 + 2 * u) by ring]
    exact mul_nonneg (by positivity) (by linarith)
  have hv_nonneg : 0 ≤ v ^ 2 / 4 - v ^ 3 / 6 := by
    rw [show v ^ 2 / 4 - v ^ 3 / 6 = v ^ 2 / 12 * (3 - 2 * v) by ring]
    exact mul_nonneg (by positivity) (by linarith)
  rw [antiHenonHeilesPot_separated_eq]
  rcases heig with hv_neg | hu_neg
  · have hid : v ^ 2 / 4 - v ^ 3 / 6 - 1 / 24 =
        (1 / 24 : ℝ) * (2 * v - 1) * (2 * v * (1 - v) + 1) := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 24)
      (show 0 < 2 * v - 1 by linarith)) (show 0 < 2 * v * (1 - v) + 1 by nlinarith)]
  · have hid : u ^ 2 / 4 + u ^ 3 / 6 - 1 / 24 =
        (1 / 24 : ℝ) * ((2 * u + 1) * (2 * u * (u + 1) - 1)) := by ring
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 24)
      (mul_pos_of_neg_of_neg (show 2 * u + 1 < 0 by linarith)
        (show 2 * u * (u + 1) - 1 < 0 by nlinarith))]

/-- For $E \le 1/24$ inside $-1 \le x + y$, $x - y \le 1$, no Hessian eigenvalue is negative. -/
theorem antiHenonHeiles_no_tbd_instability_below_threshold {E : ℝ} (hE : E ≤ 1 / 24)
    {q : EuclideanSpace ℝ (Fin 2)} (hu_well : -1 ≤ q 0 + q 1) (hv_well : q 0 - q 1 ≤ 1)
    (hV : antiHenonHeilesPot q ≤ E) :
    0 ≤ 1 + 2 * q 1 - 2 * q 0 ∧ 0 ≤ 1 + 2 * q 1 + 2 * q 0 ∧ 0 ≤ (antiHenonHeilesHess q).det := by
  have h1 : 0 ≤ 1 + 2 * q 1 - 2 * q 0 := by
    by_contra hlt; push Not at hlt
    linarith [one_twentyfourth_lt_antiHenonHeilesPot_of_neg_eig hu_well hv_well (Or.inl hlt)]
  have h2 : 0 ≤ 1 + 2 * q 1 + 2 * q 0 := by
    by_contra hlt; push Not at hlt
    linarith [one_twentyfourth_lt_antiHenonHeilesPot_of_neg_eig hu_well hv_well (Or.inr hlt)]
  exact ⟨h1, h2, by rw [det_antiHenonHeilesHess]; exact mul_nonneg h1 h2⟩

/-- Boundedness of the anti-Hénon–Heiles well $-1 \le x + y$ and $x - y \le 1$. -/
theorem antiHenonHeiles_well_bounded {q : EuclideanSpace ℝ (Fin 2)}
    (hu_well : -1 ≤ q 0 + q 1) (hv_well : q 0 - q 1 ≤ 1) :
    q 0 ^ 2 + q 1 ^ 2 ≤ 6 * antiHenonHeilesPot q := by
  rw [antiHenonHeilesPot_separated_eq]
  have hu : (q 0 + q 1) ^ 2 / 12 ≤ (q 0 + q 1) ^ 2 / 4 + (q 0 + q 1) ^ 3 / 6 := by
    linarith [mul_nonneg (show 0 ≤ (q 0 + q 1) ^ 2 / 6 by positivity)
      (show 0 ≤ 1 + q 0 + q 1 by linarith)]
  have hv : (q 0 - q 1) ^ 2 / 12 ≤ (q 0 - q 1) ^ 2 / 4 - (q 0 - q 1) ^ 3 / 6 := by
    linarith [mul_nonneg (show 0 ≤ (q 0 - q 1) ^ 2 / 6 by positivity)
      (show 0 ≤ 1 - (q 0 - q 1) by linarith)]
  have hsum : q 0 ^ 2 + q 1 ^ 2 = ((q 0 + q 1) ^ 2 + (q 0 - q 1) ^ 2) / 2 := by ring
  linarith

/-- Sharpness of the TBD threshold $E = 1/24$ for the anti-Hénon–Heiles potential. -/
theorem antiHenonHeiles_tbd_threshold_sharp :
    antiHenonHeilesPot (WithLp.toLp 2 ![-1 / 4, -1 / 4]) = 1 / 24 ∧
    (antiHenonHeilesHess (WithLp.toLp 2 ![-1 / 4, -1 / 4])).det = 0 ∧
    ∀ E : ℝ, 1 / 24 < E → ∃ q : EuclideanSpace ℝ (Fin 2),
      -1 ≤ q 0 + q 1 ∧ q 0 - q 1 ≤ 1 ∧ antiHenonHeilesPot q ≤ E ∧
        (antiHenonHeilesHess q).det < 0 := by
  refine ⟨by simp; norm_num, by simp; norm_num, fun E hE ↦ ?_⟩
  set ε := min (E - 1 / 24) (1 / 2 : ℝ)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hE) (by norm_num)
  have hε_ub : ε ≤ 1 / 2 := min_le_right _ _
  have hε_E : ε ≤ E - 1 / 24 := min_le_left _ _
  refine ⟨WithLp.toLp 2 ![1 / 4 + ε / 2, -1 / 4 - ε / 2],
    by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith,
    by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith,
    ?_, by rw [det_antiHenonHeilesHess]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith⟩
  simp only [antiHenonHeilesPot_toLp]
  rw [show (1 / 2 : ℝ) * ((1 / 4 + ε / 2) ^ 2 + (-1 / 4 - ε / 2) ^ 2) +
      (1 / 4 + ε / 2) ^ 2 * (-1 / 4 - ε / 2) + (1 / 3 : ℝ) * (-1 / 4 - ε / 2) ^ 3 =
      1 / 24 + 1 / 8 * ε - 1 / 6 * ε ^ 3 by ring]
  nlinarith [pow_pos hε_pos 3]

/-- Fig. 3 false positive (`toda5.tex:320--328`): at $E = 0.05 = 1/20 > 1/24$ and
$(3/10, -1/4)$, TBD flags instability despite exact Liouville integrability. -/
theorem antiHenonHeiles_tbd_false_positive_fig3 :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, -1 / 4];
    -1 ≤ q 0 + q 1 ∧ q 0 - q 1 ≤ 1 ∧ antiHenonHeilesPot q < (1 / 20 : ℝ) ∧
    (antiHenonHeilesHess q).det < 0 ∧
    ∃ (μ : ℝ) (v : Fin 2 ⊕ Fin 2 → ℝ), 0 < μ ∧ v ≠ 0 ∧
      tbdVariationalMatrix (antiHenonHeilesHess q) *ᵥ v = μ • v := by
  intro q
  refine ⟨by simp [q]; norm_num, by simp [q]; norm_num, by simp [q]; norm_num,
    by rw [det_antiHenonHeilesHess]; simp [q]; norm_num, ?_⟩
  refine ⟨Real.sqrt (1 / 10), Sum.elim ![1, -1] (fun i ↦ Real.sqrt (1 / 10) * (![1, -1] i)),
    Real.sqrt_pos.mpr (by norm_num), fun hv ↦ by simpa using congr_fun hv (Sum.inl 0), ?_⟩
  have hsq : (Real.sqrt 10)⁻¹ * (Real.sqrt 10)⁻¹ = 1 / 10 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  ext i
  rcases i with i | i <;> fin_cases i <;> simp [q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linarith [hsq]
  · linarith [hsq]

end

end Papers.arxiv_2310_01915
