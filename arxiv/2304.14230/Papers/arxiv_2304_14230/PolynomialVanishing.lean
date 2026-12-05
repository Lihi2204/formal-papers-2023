module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Funext
public import Papers.arxiv_2304_14230.DiscreteSpaces

/-!
# Iterated Normal Derivatives and Bivariate Polynomial Vanishing Lemmas

This module defines iterated directional derivatives `D_{\mathbf{n}}^j` on bivariate scalar and
vector polynomials and proves the polynomial rigidity and edge-vanishing theorems underlying
ghost-penalty coercivity in Frachon, Nilsson, and Zahedi (`arXiv:2304.14230v1`):

1. **Directional derivatives**: `polyDirDeriv`, `polyIterDirDeriv`, `vecPolyIterDirDeriv`, degree
   preservation (`polyIterDirDeriv_mem_restrictTotalDegree`), and compatibility with `fderiv`.
2. **Polynomial vanishing**:
   * `eq_zero_of_evalPoly2_eqOn_nonempty_open`: a bivariate polynomial vanishing on a nonempty
     open set is identically zero.
   * `eq_zero_of_iterDirDeriv_eqOn_segment`: a bivariate polynomial of total degree at most `d`
     whose normal derivatives `D_{\mathbf{n}_F}^j p` vanish along a non-degenerate mesh edge
     segment `F = [p_0, p_1]` for `0 \le j \le d` is identically zero.

## Main declarations

* `polyDirDeriv`, `polyIterDirDeriv`, `vecPolyIterDirDeriv`.
* `eq_zero_of_evalPoly2_eqOn_nonempty_open`, `eq_zero_of_iterDirDeriv_eqOn_segment`.

## Source correspondence

* `NumericalMethods.tex` (`\label{thm:divfree}` proof, lines `201-210`, Lemma 3.8 of
  Hansbo–Larson–Zahedi 2014): `eq_zero_of_evalPoly2_eqOn_nonempty_open`,
  `eq_zero_of_iterDirDeriv_eqOn_segment`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Iterated Directional Derivatives on Bivariate Polynomials -/

/-- First-order directional derivative `D_{\mathbf{n}} p = n_0 \partial_0 p + n_1 \partial_1 p`
on bivariate polynomials. -/
noncomputable def polyDirDeriv (n : Vec2) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ where
  toFun p := n 0 • MvPolynomial.pderiv 0 p + n 1 • MvPolynomial.pderiv 1 p
  map_add' p q := by simp [map_add, smul_add]; abel
  map_smul' c p := by simp [smul_add]; module

/-- Iterated directional derivative `D_{\mathbf{n}}^j p` on bivariate polynomials. -/
noncomputable def polyIterDirDeriv (n : Vec2) :
    ℕ → MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ
  | 0 => LinearMap.id
  | j + 1 => (polyDirDeriv n).comp (polyIterDirDeriv n j)

/-- Componentwise iterated directional derivative `D_{\mathbf{n}}^j \mathbf{v}` of a 2D
polynomial vector field. -/
noncomputable def vecPolyIterDirDeriv (n : Vec2) (j : ℕ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun i ↦ polyIterDirDeriv n j (v i)

lemma polyDirDeriv_apply (n : Vec2) (p : MvPolynomial (Fin 2) ℝ) :
    polyDirDeriv n p = n 0 • MvPolynomial.pderiv 0 p + n 1 • MvPolynomial.pderiv 1 p := by
  rw [polyDirDeriv]; rfl

lemma polyDirDeriv_C (n : Vec2) (c : ℝ) :
    polyDirDeriv n (MvPolynomial.C c) = 0 := by
  simp [polyDirDeriv_apply]

lemma polyIterDirDeriv_zero (n : Vec2) (p : MvPolynomial (Fin 2) ℝ) :
    polyIterDirDeriv n 0 p = p := by
  rw [polyIterDirDeriv]; rfl

lemma polyIterDirDeriv_succ (n : Vec2) (j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    polyIterDirDeriv n (j + 1) p = polyDirDeriv n (polyIterDirDeriv n j p) := by
  rw [polyIterDirDeriv]; rfl

lemma polyIterDirDeriv_C_succ (n : Vec2) (c : ℝ) (j : ℕ) :
    polyIterDirDeriv n (j + 1) (MvPolynomial.C c) = 0 := by
  induction j with
  | zero => rw [polyIterDirDeriv_succ, polyIterDirDeriv_zero]; exact polyDirDeriv_C n c
  | succ j ih => rw [polyIterDirDeriv_succ, ih, map_zero]

lemma vecPolyIterDirDeriv_apply (n : Vec2) (j : ℕ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    vecPolyIterDirDeriv n j v i = polyIterDirDeriv n j (v i) := by
  rw [vecPolyIterDirDeriv]

@[simp] lemma vecPolyIterDirDeriv_zero (n : Vec2) (j : ℕ) :
    vecPolyIterDirDeriv n j 0 = 0 := by
  ext i; simp [vecPolyIterDirDeriv_apply]

lemma vecPolyIterDirDeriv_add (n : Vec2) (j : ℕ)
    (u v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    vecPolyIterDirDeriv n j (u + v) =
      vecPolyIterDirDeriv n j u + vecPolyIterDirDeriv n j v := by
  ext i; simp [vecPolyIterDirDeriv_apply, map_add]

lemma vecPolyIterDirDeriv_smul (n : Vec2) (j : ℕ) (c : ℝ)
    (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    vecPolyIterDirDeriv n j (c • v) = c • vecPolyIterDirDeriv n j v := by
  ext i; simp [vecPolyIterDirDeriv_apply, map_smul]

lemma evalPoly2_polyDirDeriv (n : Vec2) (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (polyDirDeriv n p) x =
      n 0 * partialDeriv2 0 (evalPoly2 p) x + n 1 * partialDeriv2 1 (evalPoly2 p) x := by
  simp [polyDirDeriv_apply, evalPoly2_pderiv]

lemma evalPoly2_polyDirDeriv_eq_fderiv (n : Vec2) (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (polyDirDeriv n p) x = (fderiv ℝ (evalPoly2 p) x) n := by
  have hn : n = n 0 • EuclideanSpace.single 0 1 + n 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [evalPoly2_polyDirDeriv, partialDeriv2_def, partialDeriv2_def]
  conv_rhs => rw [hn]
  simp

private lemma pderiv_mem_restrictTotalDegree {d : ℕ} (i : Fin 2)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    MvPolynomial.pderiv i p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  have hp1 : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d + 1) :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp).trans (Nat.le_succ d))
  have h := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
    (d := 2) (k := d + 1) (v := fun _ ↦ p)
    (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp1) 0 i
  simpa using h

lemma polyIterDirDeriv_mem_restrictTotalDegree {n : Vec2} {d : ℕ} (j : ℕ)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    polyIterDirDeriv n j p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  induction j with
  | zero => rw [polyIterDirDeriv_zero]; exact hp
  | succ j ih =>
    rw [polyIterDirDeriv_succ, polyDirDeriv_apply]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (pderiv_mem_restrictTotalDegree 0 ih))
      (Submodule.smul_mem _ _ (pderiv_mem_restrictTotalDegree 1 ih))

/-! ### 2. Polynomial Vanishing on Open Sets and from Normal Derivatives on Edges -/

/-- A bivariate polynomial that vanishes on a nonempty open subset of `\mathbb{R}^2` is
identically zero. -/
theorem eq_zero_of_evalPoly2_eqOn_nonempty_open {U : Set Vec2} (hU : IsOpen U) (hne : U.Nonempty)
    {p : MvPolynomial (Fin 2) ℝ} (hp : Set.EqOn (evalPoly2 p) 0 U) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let s : Fin 2 → Set ℝ := fun i ↦ Set.Ioo (x₀ i - r / 2) (x₀ i + r / 2)
  have hs_inf : ∀ i : Fin 2, (s i).Infinite := fun i ↦
    Set.Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs_inf fun y hy ↦ ?_
  rw [map_zero]
  have hy_mem : WithLp.toLp 2 y ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hy0 := hy 0 trivial
    have hy1 := hy 1 trivial
    dsimp only [s] at hy0 hy1
    rw [Set.mem_Ioo] at hy0 hy1
    have h0 : |y 0 - x₀ 0| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 : |y 1 - x₀ 1| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc ‖WithLp.toLp 2 y - x₀‖
        ≤ |y 0 - x₀ 0| + |y 1 - x₀ 1| := by
          have hvec : WithLp.toLp 2 y - x₀ =
              (y 0 - x₀ 0) • EuclideanSpace.single 0 1 +
              (y 1 - x₀ 1) • EuclideanSpace.single 1 1 := by
            ext i; fin_cases i <;> simp
          rw [hvec]
          have hs0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec2)‖ = 1 := by simp
          have hs1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : Vec2)‖ = 1 := by simp
          calc ‖(y 0 - x₀ 0) • (EuclideanSpace.single 0 1 : Vec2) +
                (y 1 - x₀ 1) • (EuclideanSpace.single 1 1 : Vec2)‖
              ≤ ‖(y 0 - x₀ 0) • (EuclideanSpace.single 0 1 : Vec2)‖ +
                ‖(y 1 - x₀ 1) • (EuclideanSpace.single 1 1 : Vec2)‖ := norm_add_le _ _
            _ = |y 0 - x₀ 0| + |y 1 - x₀ 1| := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs0, hs1,
                  mul_one, mul_one]
      _ < r / 2 + r / 2 := add_lt_add h0 h1
      _ = r := add_halves r
  have hzero := hp hy_mem
  rw [evalPoly2_def] at hzero
  exact hzero

private noncomputable def evalFirstVar (t : ℝ) (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 2 ↦ if i = 0 then Polynomial.C t else Polynomial.X) p

private lemma eval_evalFirstVar (t s : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    Polynomial.eval s (evalFirstVar t p) = evalPoly2 p (WithLp.toLp 2 ![t, s]) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [evalFirstVar, evalPoly2_def]
  | add p q hp hq =>
    rw [evalFirstVar, MvPolynomial.eval₂_add, Polynomial.eval_add, ← evalFirstVar,
      ← evalFirstVar, hp, hq, evalPoly2_add]
  | mul_X p i hp =>
    rw [evalFirstVar, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
      ← evalFirstVar, hp, evalPoly2_mul]
    fin_cases i <;> simp [evalPoly2_def]

private lemma derivative_evalFirstVar (t : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    Polynomial.derivative (evalFirstVar t p) = evalFirstVar t (MvPolynomial.pderiv 1 p) := by
  refine Polynomial.funext fun s ↦ ?_
  have hcurve : HasDerivAt (fun u : ℝ ↦ WithLp.toLp 2 ![t, u]) (EuclideanSpace.single 1 1) s := by
    have heq : (fun u : ℝ ↦ WithLp.toLp 2 ![t, u]) =
        fun u : ℝ ↦ WithLp.toLp 2 ![t, 0] + u • EuclideanSpace.single 1 1 := by
      ext u i; fin_cases i <;> simp
    rw [heq]
    simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single 1 (1 : ℝ)) |>.const_add
      (WithLp.toLp 2 ![t, 0])
  have hcomp : HasDerivAt (fun u : ℝ ↦ evalPoly2 p (WithLp.toLp 2 ![t, u]))
      ((fderiv ℝ (evalPoly2 p) (WithLp.toLp 2 ![t, s])) (EuclideanSpace.single 1 1)) s :=
    (evalPoly2_differentiable p).differentiableAt.hasFDerivAt.comp_hasDerivAt s hcurve
  have hpoly : HasDerivAt (fun u : ℝ ↦ Polynomial.eval u (evalFirstVar t p))
      (Polynomial.eval s (Polynomial.derivative (evalFirstVar t p))) s :=
    Polynomial.hasDerivAt (evalFirstVar t p) s
  have hfun : (fun u : ℝ ↦ Polynomial.eval u (evalFirstVar t p)) =
      fun u : ℝ ↦ evalPoly2 p (WithLp.toLp 2 ![t, u]) := by
    ext u; exact eval_evalFirstVar t u p
  rw [hfun] at hpoly
  rw [hpoly.unique hcomp, ← partialDeriv2_def, ← evalPoly2_pderiv, eval_evalFirstVar]

private lemma iterate_derivative_evalFirstVar (t s : ℝ) (j : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    Polynomial.eval s ((Polynomial.derivative^[j]) (evalFirstVar t p)) =
      evalPoly2 (((MvPolynomial.pderiv 1 :
        MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ)^[j]) p)
        (WithLp.toLp 2 ![t, s]) := by
  induction j generalizing p with
  | zero => exact eval_evalFirstVar t s p
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_evalFirstVar, ih]

private lemma iterate_derivative_eval_zero (Q : Polynomial ℝ) (j : ℕ) :
    Polynomial.eval 0 ((Polynomial.derivative^[j]) Q) = (j.factorial : ℝ) * Q.coeff j := by
  induction j generalizing Q with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

private noncomputable def edgeCoordPoly (e : MeshEdge2D) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 ↦
    MvPolynomial.C (e.p0 i) + e.tangent i • MvPolynomial.X 0 + e.normal i • MvPolynomial.X 1) p

private lemma evalPoly2_edgeCoordPoly (e : MeshEdge2D) (p : MvPolynomial (Fin 2) ℝ) (s r : ℝ) :
    evalPoly2 (edgeCoordPoly e p) (WithLp.toLp 2 ![s, r]) =
      evalPoly2 p (e.p0 + s • e.tangent + r • e.normal) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [edgeCoordPoly, evalPoly2_def]
  | add p q hp hq =>
    rw [edgeCoordPoly, map_add, evalPoly2_add, ← edgeCoordPoly, ← edgeCoordPoly, hp, hq,
      evalPoly2_add]
  | mul_X p i hp =>
    rw [edgeCoordPoly, map_mul, MvPolynomial.aeval_X, evalPoly2_mul, ← edgeCoordPoly, hp,
      evalPoly2_mul]
    congr 1
    fin_cases i <;> simp [evalPoly2_def] <;> ring

private lemma pderiv_one_edgeCoordPoly (e : MeshEdge2D) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv 1 (edgeCoordPoly e p) =
      edgeCoordPoly e (polyDirDeriv e.normal p) := by
  refine MvPolynomial.funext fun y ↦ ?_
  have heq_y : y = (!₂[y 0, y 1] : Vec2).ofLp := by ext i; fin_cases i <;> rfl
  have h1 : MvPolynomial.eval y (MvPolynomial.pderiv 1 (edgeCoordPoly e p)) =
      evalPoly2 (MvPolynomial.pderiv 1 (edgeCoordPoly e p))
        (WithLp.toLp 2 ![y 0, y 1]) := by
    rw [evalPoly2_def, ← heq_y]
  have h2 : MvPolynomial.eval y (edgeCoordPoly e (polyDirDeriv e.normal p)) =
      evalPoly2 (edgeCoordPoly e (polyDirDeriv e.normal p)) (WithLp.toLp 2 ![y 0, y 1]) := by
    rw [evalPoly2_def, ← heq_y]
  rw [h1, h2, evalPoly2_pderiv, partialDeriv2_def, evalPoly2_edgeCoordPoly]
  let γ : ℝ → Vec2 := fun u ↦ e.p0 + y 0 • e.tangent + u • e.normal
  have hγ : HasDerivAt γ e.normal (y 1) := by
    simpa [γ] using (hasDerivAt_id (y 1)).smul_const e.normal |>.const_add
      (e.p0 + y 0 • e.tangent)
  have hcomp : HasDerivAt (fun u : ℝ ↦ evalPoly2 p (γ u))
      ((fderiv ℝ (evalPoly2 p) (γ (y 1))) e.normal) (y 1) :=
    (evalPoly2_differentiable p).differentiableAt.hasFDerivAt.comp_hasDerivAt (y 1) hγ
  have hcurve : HasDerivAt (fun u : ℝ ↦ WithLp.toLp 2 ![y 0, u])
      (EuclideanSpace.single 1 1) (y 1) := by
    have heq : (fun u : ℝ ↦ WithLp.toLp 2 ![y 0, u]) =
        fun u : ℝ ↦ WithLp.toLp 2 ![y 0, 0] + u • EuclideanSpace.single 1 1 := by
      ext u i; fin_cases i <;> simp
    rw [heq]
    simpa using (hasDerivAt_id (y 1)).smul_const (EuclideanSpace.single 1 (1 : ℝ)) |>.const_add
      (WithLp.toLp 2 ![y 0, 0])
  have hcompL : HasDerivAt (fun u : ℝ ↦ evalPoly2 (edgeCoordPoly e p) (WithLp.toLp 2 ![y 0, u]))
      ((fderiv ℝ (evalPoly2 (edgeCoordPoly e p)) (WithLp.toLp 2 ![y 0, y 1]))
        (EuclideanSpace.single 1 1)) (y 1) :=
    (evalPoly2_differentiable (edgeCoordPoly e p)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (y 1) hcurve
  have hfun : (fun u : ℝ ↦ evalPoly2 (edgeCoordPoly e p) (WithLp.toLp 2 ![y 0, u])) =
      fun u : ℝ ↦ evalPoly2 p (γ u) := by
    ext u; exact evalPoly2_edgeCoordPoly e p (y 0) u
  rw [hfun] at hcompL
  rw [hcompL.unique hcomp, ← evalPoly2_polyDirDeriv_eq_fderiv]

private lemma iterate_pderiv_one_edgeCoordPoly (e : MeshEdge2D) (j : ℕ)
    (p : MvPolynomial (Fin 2) ℝ) :
    ((MvPolynomial.pderiv 1 :
      MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ)^[j]) (edgeCoordPoly e p) =
      edgeCoordPoly e (polyIterDirDeriv e.normal j p) := by
  induction j generalizing p with
  | zero => rw [polyIterDirDeriv_zero]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', polyIterDirDeriv_succ, ih, pderiv_one_edgeCoordPoly]

private lemma totalDegree_pow_le (q : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    (q ^ m).totalDegree ≤ m * q.totalDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc (q ^ m * q).totalDegree
        ≤ (q ^ m).totalDegree + q.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ m * q.totalDegree + q.totalDegree := Nat.add_le_add_right ih _
      _ = (m + 1) * q.totalDegree := by ring

private lemma edgeCoordPoly_mem_restrictTotalDegree (e : MeshEdge2D) {d : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    edgeCoordPoly e p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hp
  rw [p.as_sum, edgeCoordPoly, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ d := by
    have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    exact hsum ▸ le_trans (MvPolynomial.le_totalDegree hs) hp
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i ↦
    MvPolynomial.C (e.p0 i) + e.tangent i • MvPolynomial.X 0 + e.normal i • MvPolynomial.X 1
  have hf_deg : ∀ i : Fin 2, (f i).totalDegree ≤ 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two, map_pow,
    map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [MvPolynomial.mem_restrictTotalDegree]
  calc (MvPolynomial.C (p.coeff s) * (f 0 ^ s 0 * f 1 ^ s 1)).totalDegree
      ≤ (MvPolynomial.C (p.coeff s)).totalDegree + (f 0 ^ s 0 * f 1 ^ s 1).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ((f 0 ^ s 0).totalDegree + (f 1 ^ s 1).totalDegree) :=
        add_le_add (by simp) (MvPolynomial.totalDegree_mul _ _)
    _ ≤ s 0 * (f 0).totalDegree + s 1 * (f 1).totalDegree := by
        rw [zero_add]
        exact add_le_add (totalDegree_pow_le _ _) (totalDegree_pow_le _ _)
    _ ≤ s 0 * 1 + s 1 * 1 :=
        add_le_add (Nat.mul_le_mul_left _ (hf_deg 0)) (Nat.mul_le_mul_left _ (hf_deg 1))
    _ ≤ d := by simpa using hs_le

private lemma natDegree_evalFirstVar_le {d : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) (t : ℝ) :
    (evalFirstVar t P).natDegree ≤ d := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  let φ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 ↦ if i = 0 then Polynomial.C t else Polynomial.X)
  have hsum_eq : evalFirstVar t P =
      ∑ s ∈ P.support, φ (MvPolynomial.monomial s (P.coeff s)) := by
    change φ P = _
    conv_lhs => rw [P.as_sum]
    exact map_sum φ _ _
  rw [hsum_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  have hs_le : s 0 + s 1 ≤ d := by
    have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    exact hsum ▸ le_trans (MvPolynomial.le_totalDegree hs) hP
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
    map_finsuppProd, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two,
    map_pow, map_pow]
  have hx0 : φ (MvPolynomial.X 0) = Polynomial.C t := by
    dsimp only [φ]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    simp
  have hx1 : φ (MvPolynomial.X 1) = Polynomial.X := by
    dsimp only [φ]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    simp
  rw [hx0, hx1, ← map_pow, ← mul_assoc, ← map_mul]
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans (by omega))

/-- If a bivariate polynomial `p` of total degree at most `d` has vanishing iterated normal
derivatives `D_{\mathbf{n}_F}^j p = 0` along an edge segment `F = [p_0, p_1]` for all
`0 \le j \le d`, then `p = 0` identically on `\mathbb{R}^2`. -/
theorem eq_zero_of_iterDirDeriv_eqOn_segment (e : MeshEdge2D) {d : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hderiv : ∀ j ∈ Finset.range (d + 1),
      Set.EqOn (evalPoly2 (polyIterDirDeriv e.normal j p)) 0 (segment ℝ e.p0 e.p1)) :
    p = 0 := by
  let P := edgeCoordPoly e p
  have hP_deg : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
    edgeCoordPoly_mem_restrictTotalDegree e hp
  have hP_zero : P = 0 := by
    let box : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Set.Ioo 0 e.length else Set.univ
    have hbox_inf : ∀ i : Fin 2, (box i).Infinite := by
      intro i; fin_cases i
      · exact Set.Ioo_infinite e.length_pos
      · exact Set.infinite_univ
    refine MvPolynomial.funext_set box hbox_inf fun y hy ↦ ?_
    rw [map_zero]
    have hy0 : y 0 ∈ Set.Ioo 0 e.length := by simpa [box] using hy 0 trivial
    have hQ_zero : evalFirstVar (y 0) P = 0 := by
      ext j
      rw [Polynomial.coeff_zero]
      by_cases hj : j ≤ d
      · have hseg : e.p0 + y 0 • e.tangent ∈ segment ℝ e.p0 e.p1 := by
          rw [segment_eq_image]
          refine ⟨y 0 / e.length, ⟨div_nonneg hy0.1.le e.length_pos.le,
            (div_le_one e.length_pos).mpr hy0.2.le⟩, ?_⟩
          have htan : e.length • e.tangent = e.p1 - e.p0 := by
            rw [MeshEdge2D.tangent_def, smul_smul, mul_inv_cancel₀ e.length_pos.ne', one_smul]
          calc (1 - y 0 / e.length) • e.p0 + (y 0 / e.length) • e.p1
              = e.p0 + (y 0 / e.length) • (e.p1 - e.p0) := by module
            _ = e.p0 + (y 0 / e.length) • (e.length • e.tangent) := by rw [htan]
            _ = e.p0 + ((y 0 / e.length) * e.length) • e.tangent := by rw [smul_smul]
            _ = e.p0 + y 0 • e.tangent := by rw [div_mul_cancel₀ _ e.length_pos.ne']
        have hval : evalPoly2 (((MvPolynomial.pderiv 1 :
            MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℝ)^[j]) P)
            (WithLp.toLp 2 ![y 0, 0]) = 0 := by
          rw [iterate_pderiv_one_edgeCoordPoly, evalPoly2_edgeCoordPoly, zero_smul, add_zero]
          exact hderiv j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hseg
        rw [← iterate_derivative_evalFirstVar (y 0) 0 j P,
          iterate_derivative_eval_zero] at hval
        exact (mul_eq_zero.mp hval).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_evalFirstVar_le hP_deg (y 0)) (Nat.lt_of_not_le hj))
    have hev := congrArg (Polynomial.eval (y 1)) hQ_zero
    rw [eval_evalFirstVar, evalPoly2_def, Polynomial.eval_zero] at hev
    have hy_eq : y = (!₂[y 0, y 1] : Vec2).ofLp := by ext i; fin_cases i <;> rfl
    rwa [hy_eq]
  refine MvPolynomial.funext fun x ↦ ?_
  rw [map_zero]
  let w : Vec2 := WithLp.toLp 2 x - e.p0
  let s : ℝ := ⟪w, e.tangent⟫_ℝ
  let r : ℝ := ⟪w, e.normal⟫_ℝ
  have hrecon : e.p0 + s • e.tangent + r • e.normal = WithLp.toLp 2 x := by
    have hunit : e.tangent 0 ^ 2 + e.tangent 1 ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) e.norm_tangent
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    ext i; fin_cases i
    · simp only [s, r, w, Fin.zero_eta, inner_vec2_eq, MeshEdge2D.normal_zero,
        MeshEdge2D.normal_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (x 0 - e.p0 0) * hunit
    · simp only [s, r, w, Fin.mk_one, inner_vec2_eq, MeshEdge2D.normal_zero,
        MeshEdge2D.normal_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (x 1 - e.p0 1) * hunit
  have hevP : evalPoly2 (edgeCoordPoly e p) (WithLp.toLp 2 ![s, r]) = 0 := by
    change evalPoly2 P (WithLp.toLp 2 ![s, r]) = 0
    rw [hP_zero, evalPoly2_zero]
  rw [evalPoly2_edgeCoordPoly, hrecon, evalPoly2_def] at hevP
  have hx_eq : x = (WithLp.toLp 2 x : Vec2).ofLp := by ext i; fin_cases i <;> rfl
  rwa [hx_eq]

end Papers.arxiv_2304_14230
