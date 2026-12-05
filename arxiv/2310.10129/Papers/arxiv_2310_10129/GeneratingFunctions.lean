module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ognian Kassabov, Velichka Milousheva,
   "Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical Parameters",
   arXiv:2310.10129, https://arxiv.org/abs/2310.10129, DOI:
   https://doi.org/10.55630/serdica.2023.49.301-316. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10129.Defs
public import Papers.arxiv_2310_10129.SplitCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Holomorphic Generating Functions, Reparametrizations, and $SO(1,2)$ Actions

Formalization of Section 4 (Enneper exponential reparametrization, Proposition 4.1, and
Theorem 4.3) of Kassabov and Milousheva (`arXiv:2310.10129`), together with the counterexample
refuting the converse of Theorem 4.3 for parabolic $SO^+(1,2)$ motions and the sharp
classification by all split-complex Möbius transformations with $|\beta|^2 - |\alpha|^2 \neq 0$.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_10129

private theorem j_def : j = QuadraticAlgebra.omega := rfl
private theorem doubleExpJ_def (φ : ℝ) : doubleExpJ φ = ⟨Real.cosh φ, Real.sinh φ⟩ := rfl
private theorem doubleNullMinus_def (z : Double) : doubleNullMinus z = z.re - z.im := rfl
private theorem doubleNullPlus_def (z : Double) : doubleNullPlus z = z.re + z.im := rfl
private theorem ofNullFuncs_def (fm fp : ℝ → ℝ) (z : Double) : ofNullFuncs fm fp z =
    SplitComplex.toNullCoordsFieldAlgEquiv.symm (fm (doubleNullMinus z), fp (doubleNullPlus z)) :=
  rfl
private theorem lorentzJ_def : lorentzJ = Matrix.diagonal ![-1, 1, 1] := rfl
private theorem isO12_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsO12 A ↔ A.transpose * lorentzJ * A = lorentzJ := Iff.rfl
private theorem weierstrassIntegrand_def (f g : Double) : weierstrassIntegrand f g =
    ![(-(1 / 2 : ℝ)) • (f * (1 + g ^ 2)), (1 / 2 : ℝ) • (j * f * (1 - g ^ 2)), f * g] := rfl
private theorem canonicalIntegrand_def (g g' : Double) :
    canonicalIntegrand g g' = weierstrassIntegrand (doubleInv g') g := rfl

/-! ### 1. Weierstrass integrand recovery, Proposition 4.1, and Enneper example -/

private theorem weierstrassIntegrand_mul_right (f g a : Double) :
    weierstrassIntegrand (f * a) g = fun i => weierstrassIntegrand f g i * a := by
  ext i <;> fin_cases i <;>
    simp [weierstrassIntegrand_def, j_def, smul_eq_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;> ring

private theorem hasSplitCurveDerivAt_comp {Ψ : Double → (Fin 3 → Double)}
    {Ψ' : Fin 3 → Double} {w : Double → Double} {w' z : Double}
    (hΨ : HasSplitCurveDerivAt Ψ Ψ' (w z)) (hw : HasSplitDerivAt w w' z) :
    HasSplitCurveDerivAt (Ψ ∘ w) (fun i => Ψ' i * w') z := fun i => (hΨ i).comp hw

private theorem doubleInv_one : doubleInv (1 : Double) = 1 :=
  (doubleInv_eq_of_mul_eq_one (one_mul (1 : Double))).symm

private theorem doubleInv_mul_of_units {x y : Double} (hx : IsUnit x) (hy : IsUnit y) :
    doubleInv (x * y) = doubleInv x * doubleInv y := by
  symm; apply doubleInv_eq_of_mul_eq_one
  calc x * y * (doubleInv x * doubleInv y) = (x * doubleInv x) * (y * doubleInv y) := by ring
    _ = 1 := by rw [mul_doubleInv_of_isUnit hx, mul_doubleInv_of_isUnit hy, one_mul]

/-- Recovery identities (Section 4) expressing $f$, $f g^2$, and $f g$ from the three components
of the Weierstrass integrand. -/
theorem weierstrassIntegrand_recover (f g : Double) :
    -weierstrassIntegrand f g 0 + j * weierstrassIntegrand f g 1 = f ∧
    -weierstrassIntegrand f g 0 - j * weierstrassIntegrand f g 1 = f * g ^ 2 ∧
    weierstrassIntegrand f g 2 = f * g := by
  refine ⟨?_, ?_, rfl⟩ <;>
    (ext <;> simp [weierstrassIntegrand_def, j_def, sq, smul_eq_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring)

private theorem curve_eq_add_const_of_deriv_eq {V : Set Double}
    {Ψ₁ Ψ₂ : Double → (Fin 3 → Double)} (hV : Convex ℝ (doubleToPair '' V))
    (hzero : ∀ z ∈ V, ∀ i : Fin 3, HasSplitDerivAt (fun u => Ψ₁ u i - Ψ₂ u i) 0 z) :
    ∃ C : Fin 3 → Double, ∀ z ∈ V, Ψ₁ z = Ψ₂ z + C := by
  by_cases hne : V.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨fun i => Ψ₁ z₀ i - Ψ₂ z₀ i, fun z hz => funext fun i => ?_⟩
    have hz' : ∀ p ∈ doubleToPair '' V,
        HasSplitDerivAt (fun u => Ψ₁ u i - Ψ₂ u i) 0 (doubleOfPair p) := by
      rintro p ⟨u, hu, rfl⟩; simpa [doubleOfPair_doubleToPair] using hzero u hu i
    have heq := HasSplitDerivAt.const_of_convex hV hz' (doubleToPair z) ⟨z, hz, rfl⟩
      (doubleToPair z₀) ⟨z₀, hz₀, rfl⟩
    simp only [doubleOfPair_doubleToPair] at heq
    change Ψ₁ z i = Ψ₂ z i + (Ψ₁ z₀ i - Ψ₂ z₀ i); rw [← heq]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, fun z hz => by simp [hne] at hz⟩

/-- Sufficiency half of Proposition 4.1: split-holomorphic reparametrization $w$ on a convex
coordinate domain preserves the Weierstrass curve (and its real and split-imaginary parts) up to
translation. -/
theorem proposition_4_1_of_reparam {U V : Set Double}
    {Ψ Ψt : Double → (Fin 3 → Double)} {f g ft gt w w' : Double → Double}
    (hΨ : IsWeierstrassCurveOn U Ψ f g) (hΨt : IsWeierstrassCurveOn V Ψt ft gt)
    (hV : Convex ℝ (doubleToPair '' V))
    (hw : ∀ z ∈ V, w z ∈ U ∧ HasSplitDerivAt w (w' z) z ∧
      gt z = g (w z) ∧ ft z = f (w z) * w' z) :
    (∃ C : Fin 3 → Double, ∀ z ∈ V, Ψt z = Ψ (w z) + C) ∧
    (∃ c : Vec3, ∀ z ∈ V,
      curveRePart Ψt (doubleToPair z) = curveRePart Ψ (doubleToPair (w z)) + c) ∧
    (∃ d : Vec3, ∀ z ∈ V,
      curveImPart Ψt (doubleToPair z) = curveImPart Ψ (doubleToPair (w z)) + d) := by
  obtain ⟨C, hC⟩ := curve_eq_add_const_of_deriv_eq (Ψ₁ := Ψt) (Ψ₂ := Ψ ∘ w) hV fun z hz i => by
    obtain ⟨hwU, hwd, hgt, hft⟩ := hw z hz
    have h1 : HasSplitDerivAt (fun x => Ψt x i)
        (weierstrassIntegrand (f (w z) * w' z) (g (w z)) i) z := by
      rw [← hft, ← hgt]; exact hΨt z hz i
    simpa [weierstrassIntegrand_mul_right] using h1.sub ((hΨ (w z) hwU i).comp hwd)
  refine ⟨⟨C, hC⟩, ⟨fun i => (C i).re, fun z hz => funext fun i => ?_⟩,
    ⟨fun i => (C i).im, fun z hz => funext fun i => ?_⟩⟩
  · change (Ψt z i).re = (Ψ (w z) i).re + (C i).re; rw [hC z hz]; rfl
  · change (Ψt z i).im = (Ψ (w z) i).im + (C i).im; rw [hC z hz]; rfl

/-- Necessity half of Proposition 4.1: if two Weierstrass curves on an open domain have real
parts coinciding up to translation via $w$ with unit $\tilde f$, then $\tilde g = g \circ w$ and
$\tilde f = (f \circ w) \cdot w'$. -/
theorem proposition_4_1_to_reparam {U V : Set Double}
    {Ψ Ψt : Double → (Fin 3 → Double)} {f g ft gt w w' : Double → Double}
    (hV : IsOpen (doubleToPair '' V))
    (hΨ : IsWeierstrassCurveOn U Ψ f g) (hΨt : IsWeierstrassCurveOn V Ψt ft gt)
    (hw : ∀ z ∈ V, w z ∈ U ∧ HasSplitDerivAt w (w' z) z ∧ IsUnit (ft z))
    (hre : ∃ c : Vec3, ∀ z ∈ V,
      curveRePart Ψt (doubleToPair z) = curveRePart Ψ (doubleToPair (w z)) + c) :
    ∀ z ∈ V, gt z = g (w z) ∧ ft z = f (w z) * w' z := by
  obtain ⟨c, hc⟩ := hre; intro z hz; obtain ⟨hwU, hwd, hftu⟩ := hw z hz
  have hcomp : HasSplitCurveDerivAt (Ψ ∘ w)
      (weierstrassIntegrand (f (w z) * w' z) (g (w z))) z := by
    rw [weierstrassIntegrand_mul_right]; exact hasSplitCurveDerivAt_comp (hΨ (w z) hwU) hwd
  have hev : curveRePart Ψt =ᶠ[nhds (doubleToPair z)] fun p => curveRePart (Ψ ∘ w) p + c := by
    filter_upwards [hV.mem_nhds ⟨z, hz, rfl⟩] with p hp; rcases hp with ⟨u, hu, rfl⟩; exact hc u hu
  have hdiff : DifferentiableAt ℝ (curveRePart (Ψ ∘ w)) (doubleToPair z) :=
    differentiableAt_pi.mpr fun i =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (doubleToPair z) (hcomp i)).differentiableAt
  have hfd : fderiv ℝ (curveRePart Ψt) (doubleToPair z) =
      fderiv ℝ (curveRePart (Ψ ∘ w)) (doubleToPair z) := by
    rw [hev.fderiv_eq, (hdiff.hasFDerivAt.add_const c).fderiv]
  have hdu : surfDu (curveRePart Ψt) (doubleToPair z) =
      surfDu (curveRePart (Ψ ∘ w)) (doubleToPair z) := congrArg (· (1, 0)) hfd
  have hdv : surfDv (curveRePart Ψt) (doubleToPair z) =
      surfDv (curveRePart (Ψ ∘ w)) (doubleToPair z) := congrArg (· (0, 1)) hfd
  rw [surfDu_curveRePart (hΨt z hz), surfDu_curveRePart hcomp] at hdu
  rw [surfDv_curveRePart (hΨt z hz), surfDv_curveRePart hcomp] at hdv
  have hvec : weierstrassIntegrand (ft z) (gt z) =
      weierstrassIntegrand (f (w z) * w' z) (g (w z)) :=
    funext fun i => QuadraticAlgebra.ext (congrFun hdu i) (congrFun hdv i)
  have hr1 := weierstrassIntegrand_recover (ft z) (gt z)
  have hr2 := weierstrassIntegrand_recover (f (w z) * w' z) (g (w z))
  have hft : ft z = f (w z) * w' z := by rw [← hr1.1, hvec, hr2.1]
  exact ⟨hftu.mul_left_cancel (by rw [← hr1.2.2, hvec, hr2.2.2, ← hft]), hft⟩

/-- Proposition 4.1: on an open convex domain, two Weierstrass curves (with fixed
split-holomorphic reparametrization $w$ and unit $\tilde f$) define the same minimal timelike
surface up to translation iff $\tilde g = g \circ w$ and $\tilde f = (f \circ w) w'$. -/
theorem proposition_4_1 {U V : Set Double}
    {Ψ Ψt : Double → (Fin 3 → Double)} {f g ft gt w w' : Double → Double}
    (hVopen : IsOpen (doubleToPair '' V)) (hVconv : Convex ℝ (doubleToPair '' V))
    (hΨ : IsWeierstrassCurveOn U Ψ f g) (hΨt : IsWeierstrassCurveOn V Ψt ft gt)
    (hw : ∀ z ∈ V, w z ∈ U ∧ HasSplitDerivAt w (w' z) z ∧ IsUnit (ft z)) :
    (∃ c : Vec3, ∀ z ∈ V,
      curveRePart Ψt (doubleToPair z) = curveRePart Ψ (doubleToPair (w z)) + c) ↔
    (∀ z ∈ V, gt z = g (w z) ∧ ft z = f (w z) * w' z) :=
  ⟨proposition_4_1_to_reparam hVopen hΨ hΨt hw,
   fun h => (proposition_4_1_of_reparam hΨ hΨt hVconv fun z hz =>
     ⟨(hw z hz).1, (hw z hz).2.1, (h z hz).1, (h z hz).2⟩).2.1⟩

/-- The Enneper exponential reparametrization example: $w(z) = e^z$ maps $(1, z)$ to
$(e^z, e^z)$, and `enneperCurve ∘ doubleExp` is a Weierstrass curve for `(doubleExp, doubleExp)`.
-/
theorem enneper_exp_reparam_example :
    (∀ z : Double, HasSplitDerivAt doubleExp (doubleExp z) z ∧
      doubleExp z = id (doubleExp z) ∧ doubleExp z = (1 : Double) * doubleExp z) ∧
    IsWeierstrassCurveOn Set.univ (enneperCurve ∘ doubleExp) doubleExp doubleExp := by
  refine ⟨fun z => ⟨hasSplitDerivAt_doubleExp z, rfl, (one_mul _).symm⟩, fun z _ => ?_⟩
  have hcomp := hasSplitCurveDerivAt_comp
    (isCanonicalWeierstrassCurveOn_enneperCurve (doubleExp z) trivial).2.2
    (hasSplitDerivAt_doubleExp z)
  rwa [canonicalIntegrand_def, doubleInv_one, ← weierstrassIntegrand_mul_right, one_mul] at hcomp

/-! ### 2. Matrix action on split-complex 3-vectors and $SO(1,2)$ generators -/

/-- Action of a real $3 \times 3$ matrix on a split-complex 3-vector `Fin 3 → Double`. -/
def matMulDoubleVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → Double) : Fin 3 → Double :=
  fun i => ⟨∑ k : Fin 3, M i k * (v k).re, ∑ k : Fin 3, M i k * (v k).im⟩

@[simp] theorem matMulDoubleVec_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → Double)
    (i : Fin 3) :
    matMulDoubleVec M v i =
      ⟨∑ k : Fin 3, M i k * (v k).re, ∑ k : Fin 3, M i k * (v k).im⟩ := by ext <;> rfl

theorem curveRePart_matMulDoubleVec (M : Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ : Double → (Fin 3 → Double)) (p : ℝ × ℝ) :
    curveRePart (fun z => matMulDoubleVec M (Ψ z)) p = M.mulVec (curveRePart Ψ p) := by ext i; rfl

theorem curveImPart_matMulDoubleVec (M : Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ : Double → (Fin 3 → Double)) (p : ℝ × ℝ) :
    curveImPart (fun z => matMulDoubleVec M (Ψ z)) p = M.mulVec (curveImPart Ψ p) := by ext i; rfl

theorem matMulDoubleVec_mul (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → Double) :
    matMulDoubleVec (M * N) v = matMulDoubleVec M (matMulDoubleVec N v) := by
  ext i <;> simp [matMulDoubleVec, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem matMulDoubleVec_eq_sum_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → Double)
    (i : Fin 3) : matMulDoubleVec M v i = M i 0 • v 0 + M i 1 • v 1 + M i 2 • v 2 := by
  ext <;> simp [matMulDoubleVec, Fin.sum_univ_three]

private theorem matMulDoubleVec_mul_left (M : Matrix (Fin 3) (Fin 3) ℝ) (f : Double)
    (v : Fin 3 → Double) :
    matMulDoubleVec M (fun k => f * v k) = fun i => f * matMulDoubleVec M v i := by
  funext i; rw [matMulDoubleVec_eq_sum_smul, matMulDoubleVec_eq_sum_smul]
  simp only [mul_smul_comm, mul_add]

theorem hasSplitCurveDerivAt_matMulDoubleVec {M : Matrix (Fin 3) (Fin 3) ℝ}
    {Ψ : Double → (Fin 3 → Double)} {Ψ' : Fin 3 → Double} {z : Double}
    (hΨ : HasSplitCurveDerivAt Ψ Ψ' z) :
    HasSplitCurveDerivAt (fun w => matMulDoubleVec M (Ψ w)) (matMulDoubleVec M Ψ') z := by
  intro i
  have hfun : (fun w => matMulDoubleVec M (Ψ w) i) =
      fun w => M i 0 • Ψ w 0 + M i 1 • Ψ w 1 + M i 2 • Ψ w 2 :=
    funext fun w => matMulDoubleVec_eq_sum_smul M (Ψ w) i
  rw [hfun, matMulDoubleVec_eq_sum_smul]
  exact (((hΨ 0).smul (M i 0)).add ((hΨ 1).smul (M i 1))).add ((hΨ 2).smul (M i 2))

/-- Hyperbolic boost matrix $A(\varphi) \in SO^+(1,2)$. -/
noncomputable def matA (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cosh φ, Real.sinh φ, 0], ![Real.sinh φ, Real.cosh φ, 0], ![0, 0, 1]]

/-- Lorentz matrix $B(\alpha) \in SO(1,2)$ corresponding to $g \mapsto (\alpha+g)/(1+\bar\alpha g)$.
-/
noncomputable def matB (α : Double) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := α.re; let b := α.im; let d := 1 - doubleNorm α
  ![![(1 + a ^ 2 + b ^ 2) / d, (-2 * a * b) / d, (-2 * a) / d],
    ![(2 * a * b) / d, (1 - a ^ 2 - b ^ 2) / d, (-2 * b) / d],
    ![(-2 * a) / d, (2 * b) / d, (1 + a ^ 2 - b ^ 2) / d]]

/-- Diagonal sign matrix $\mathrm{diag}(\varepsilon, \varepsilon, 1)$ in $SO(1,2)$. -/
def matSign (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![ε, ε, 1]

/-- Inversion matrix $\mathrm{diag}(-1, 1, -1) \in SO(1,2)$ corresponding to $g \mapsto 1/g$. -/
def matInv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, -1]

/-- General split-complex Möbius transformation
$g \mapsto (\beta g + \alpha) / (\bar\alpha g + \bar\beta)$. -/
noncomputable def splitMobius (β α g : Double) : Double :=
  (β * g + α) * doubleInv (star α * g + star β)

/-- The $SO(1,2)$ matrix associated with a nondegenerate split-complex Möbius transformation
$(\beta, \alpha)$ with $|\beta|^2 - |\alpha|^2 \neq 0$. -/
noncomputable def matMobius (β α : Double) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := doubleNorm β - doubleNorm α
  ![![((β ^ 2).re + (α ^ 2).re) / d, ((β ^ 2).im - (α ^ 2).im) / d, (-2 * (α * β).re) / d],
    ![((β ^ 2).im + (α ^ 2).im) / d, ((β ^ 2).re - (α ^ 2).re) / d, (-2 * (α * β).im) / d],
    ![(-2 * (α * star β).re) / d, (2 * (α * star β).im) / d, (doubleNorm β + doubleNorm α) / d]]

private theorem isSO12_matMobius {β α : Double} (hd : doubleNorm β - doubleNorm α ≠ 0) :
    IsSO12 (matMobius β α) := by
  have hd' : β.re ^ 2 - β.im ^ 2 - (α.re ^ 2 - α.im ^ 2) ≠ 0 := by simpa [doubleNorm_def] using hd
  refine ⟨?_, ?_⟩
  · ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [matMobius, lorentzJ_def, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, doubleNorm_def, sq, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star];
        norm_num; field_simp; ring)
  · rw [Matrix.det_fin_three]
    simp only [matMobius, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, doubleNorm_def, sq, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
    field_simp; ring

private theorem matB_eq_matMobius (α : Double) : matB α = matMobius 1 α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [matB, matMobius, doubleNorm_def, sq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring)

private theorem matA_eq_matMobius (φ : ℝ) : matA φ = matMobius (doubleExpJ (φ / 2)) 0 := by
  have hsq : doubleExpJ (φ / 2) ^ 2 = doubleExpJ φ := by rw [sq, ← doubleExpJ_add, add_halves]
  have h0 : doubleNorm (0 : Double) = 0 := by simp [doubleNorm_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [matA, matMobius, hsq, doubleNorm_doubleExpJ, h0, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero, mul_zero, zero_mul,
      QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; simp [doubleExpJ_def])

private theorem matSign_one_eq_matMobius : matSign 1 = matMobius 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matSign, matMobius, doubleNorm_def, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem matSign_neg_one_eq_matMobius : matSign (-1) = matMobius j 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matSign, matMobius, j_def, doubleNorm_def, sq]

private theorem matInv_eq_matMobius : matInv = matMobius 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matInv, matMobius, doubleNorm_def, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem isSO12Plus_matA (φ : ℝ) : IsSO12Plus (matA φ) :=
  ⟨by rw [matA_eq_matMobius]; exact isSO12_matMobius (by
      rw [doubleNorm_doubleExpJ]; simp [doubleNorm_def]),
   by simpa [matA] using Real.cosh_pos φ⟩

theorem isSO12_matB {α : Double} (hα : doubleNorm α ≠ 1) : IsSO12 (matB α) := by
  rw [matB_eq_matMobius]
  exact isSO12_matMobius (by rw [doubleNorm_one]; exact sub_ne_zero.mpr hα.symm)

theorem isSO12_matSign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsSO12 (matSign ε) := by
  rcases hε with rfl | rfl
  · rw [matSign_one_eq_matMobius]
    exact isSO12_matMobius (by rw [doubleNorm_one]; simp [doubleNorm_def])
  · rw [matSign_neg_one_eq_matMobius]
    exact isSO12_matMobius (by rw [doubleNorm_j]; simp [doubleNorm_def])

theorem isSO12_matInv : IsSO12 matInv := by
  rw [matInv_eq_matMobius]; exact isSO12_matMobius (by rw [doubleNorm_one]; simp [doubleNorm_def])

/-! ### 3. Action of `matMobius` on canonical integrands and Theorem 4.3 forward direction -/

private theorem matMobius_weierstrass_one {β α g : Double}
    (hd : doubleNorm β - doubleNorm α ≠ 0) :
    matMulDoubleVec (matMobius β α) (weierstrassIntegrand 1 g) =
      ![(-(1 / (2 * (doubleNorm β - doubleNorm α)))) •
          ((star α * g + star β) ^ 2 + (β * g + α) ^ 2),
        (1 / (2 * (doubleNorm β - doubleNorm α))) •
          (j * ((star α * g + star β) ^ 2 - (β * g + α) ^ 2)),
        (doubleNorm β - doubleNorm α)⁻¹ • ((β * g + α) * (star α * g + star β))] := by
  have hd' : β.re ^ 2 - β.im ^ 2 - (α.re ^ 2 - α.im ^ 2) ≠ 0 := by simpa [doubleNorm_def] using hd
  ext i <;> fin_cases i <;>
    (simp only [matMulDoubleVec, matMobius, weierstrassIntegrand_def, j_def, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, doubleNorm_def, sq, smul_eq_mul,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; field_simp; ring)

private theorem matMobius_canonicalIntegrand {β α g g' : Double}
    (hd : doubleNorm β - doubleNorm α ≠ 0) (hg' : IsUnit g')
    (hden : IsUnit (star α * g + star β)) :
    matMulDoubleVec (matMobius β α) (canonicalIntegrand g g') =
      canonicalIntegrand (splitMobius β α g)
        ((doubleNorm β - doubleNorm α) • (g' * doubleInv (star α * g + star β) ^ 2)) := by
  set d := doubleNorm β - doubleNorm α; set q := star α * g + star β; set u := doubleInv q
  have hqu : q * u = 1 := mul_doubleInv_of_isUnit hden
  have hinv_gt' : doubleInv (d • (g' * u ^ 2)) = d⁻¹ • (doubleInv g' * q ^ 2) := by
    symm; apply doubleInv_eq_of_mul_eq_one
    calc d • (g' * u ^ 2) * (d⁻¹ • (doubleInv g' * q ^ 2))
        = (d * d⁻¹) • ((g' * doubleInv g') * (q * u) ^ 2) := by
            rw [smul_mul_smul_comm]; congr 1; ring
      _ = 1 := by rw [mul_inv_cancel₀ hd, mul_doubleInv_of_isUnit hg', hqu]; simp
  have hfac : canonicalIntegrand g g' = fun k => doubleInv g' * weierstrassIntegrand 1 g k :=
    funext fun k => by
      simpa [canonicalIntegrand_def, mul_comm] using
        congrFun (weierstrassIntegrand_mul_right 1 g (doubleInv g')) k
  rw [hfac, matMulDoubleVec_mul_left, matMobius_weierstrass_one hd]
  funext i; fin_cases i
  · change doubleInv g' * (-(1 / (2 * d))) • (q ^ 2 + (β * g + α) ^ 2) =
      (-(1 / 2 : ℝ)) • (doubleInv (d • (g' * u ^ 2)) * (1 + ((β * g + α) * u) ^ 2))
    have hsq : q ^ 2 * (1 + ((β * g + α) * u) ^ 2) = q ^ 2 + (β * g + α) ^ 2 := by
      calc q ^ 2 * (1 + ((β * g + α) * u) ^ 2) = q ^ 2 + (β * g + α) ^ 2 * (q * u) ^ 2 := by ring
        _ = q ^ 2 + (β * g + α) ^ 2 := by rw [hqu]; ring
    rw [hinv_gt', smul_mul_assoc, smul_smul, mul_assoc, hsq, mul_smul_comm]; congr 1; ring
  · change doubleInv g' * (1 / (2 * d)) • (j * (q ^ 2 - (β * g + α) ^ 2)) =
      (1 / 2 : ℝ) • (j * doubleInv (d • (g' * u ^ 2)) * (1 - ((β * g + α) * u) ^ 2))
    have hsq : q ^ 2 * (1 - ((β * g + α) * u) ^ 2) = q ^ 2 - (β * g + α) ^ 2 := by
      calc q ^ 2 * (1 - ((β * g + α) * u) ^ 2) = q ^ 2 - (β * g + α) ^ 2 * (q * u) ^ 2 := by ring
        _ = q ^ 2 - (β * g + α) ^ 2 := by rw [hqu]; ring
    rw [hinv_gt', mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, mul_assoc,
      hsq]; congr 1 <;> ring
  · change doubleInv g' * d⁻¹ • ((β * g + α) * q) =
      doubleInv (d • (g' * u ^ 2)) * ((β * g + α) * u)
    have hlin : q ^ 2 * ((β * g + α) * u) = (β * g + α) * q := by
      calc q ^ 2 * ((β * g + α) * u) = (β * g + α) * q * (q * u) := by ring
        _ = (β * g + α) * q := by rw [hqu, mul_one]
    rw [hinv_gt', smul_mul_assoc, mul_smul_comm, mul_assoc, hlin]

private theorem hasSplitDerivAt_splitMobius {β α : Double} {g : Double → Double}
    {g' z : Double} (hg : HasSplitDerivAt g g' z) (hden : IsUnit (star α * g z + star β)) :
    HasSplitDerivAt (fun w => splitMobius β α (g w))
      ((doubleNorm β - doubleNorm α) • (g' * doubleInv (star α * g z + star β) ^ 2)) z := by
  have hnum : HasSplitDerivAt (fun w => β * g w + α) (β * g') z := by
    simpa using (hg.const_mul β).add (hasSplitDerivAt_const α z)
  have hden' : HasSplitDerivAt (fun w => star α * g w + star β) (star α * g') z := by
    simpa using (hg.const_mul (star α)).add (hasSplitDerivAt_const (star β) z)
  have halg : β * g' * (star α * g z + star β) - (β * g z + α) * (star α * g') =
      (doubleNorm β - doubleNorm α) • g' := by
    ext <;> simp [doubleNorm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring
  simpa [splitMobius, halg, smul_mul_assoc] using hnum.div hden' hden

private theorem isUnit_splitMobius_deriv {β α g g' : Double}
    (hd : doubleNorm β - doubleNorm α ≠ 0) (hg' : IsUnit g')
    (hden : IsUnit (star α * g + star β)) :
    IsUnit ((doubleNorm β - doubleNorm α) • (g' * doubleInv (star α * g + star β) ^ 2)) := by
  rw [isUnit_iff_doubleNorm_ne_zero]
  have hsm : ∀ (r : ℝ) (x : Double), doubleNorm (r • x) = r ^ 2 * doubleNorm x := fun r x => by
    simp [doubleNorm_def]; ring
  rw [hsm, doubleNorm_mul, show doubleInv (star α * g + star β) ^ 2 =
    doubleInv (star α * g + star β) * doubleInv (star α * g + star β) by ring, doubleNorm_mul]
  exact mul_ne_zero (pow_ne_zero 2 hd) (mul_ne_zero ((isUnit_iff_doubleNorm_ne_zero g').mp hg')
    (mul_ne_zero ((isUnit_iff_doubleNorm_ne_zero _).mp (doubleInv_isUnit hden))
      ((isUnit_iff_doubleNorm_ne_zero _).mp (doubleInv_isUnit hden))))

private theorem canonical_congruence_of_mat {U : Set Double}
    {Φ Φt : Double → (Fin 3 → Double)} {gt gt' : Double → Double}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hU : Convex ℝ (doubleToPair '' U))
    (hΦM : IsCanonicalWeierstrassCurveOn U (fun z => matMulDoubleVec M (Φ z)) gt gt')
    (hΦt : IsCanonicalWeierstrassCurveOn U Φt gt gt') :
    (∃ c : Vec3, ∀ z ∈ U,
      curveRePart Φt (doubleToPair z) = M.mulVec (curveRePart Φ (doubleToPair z)) + c) ∧
    (∃ d : Vec3, ∀ z ∈ U,
      curveImPart Φt (doubleToPair z) = M.mulVec (curveImPart Φ (doubleToPair z)) + d) := by
  obtain ⟨C, hC⟩ := curve_eq_add_const_of_deriv_eq (Ψ₁ := Φt)
    (Ψ₂ := fun z => matMulDoubleVec M (Φ z)) hU fun z hz i => by
      simpa using ((hΦt z hz).2.2 i).sub ((hΦM z hz).2.2 i)
  refine ⟨⟨fun i => (C i).re, fun z hz => ?_⟩, ⟨fun i => (C i).im, fun z hz => ?_⟩⟩
  · rw [← curveRePart_matMulDoubleVec]; ext i
    change (Φt z i).re = (matMulDoubleVec M (Φ z) i).re + (C i).re; rw [hC z hz]; rfl
  · rw [← curveImPart_matMulDoubleVec]; ext i
    change (Φt z i).im = (matMulDoubleVec M (Φ z) i).im + (C i).im; rw [hC z hz]; rfl

private theorem signExp_param {ε φ : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ c : Double, doubleNorm c = ε ∧ IsUnit (star c) ∧
      doubleInv (star c) = ε • c ∧ c * c = doubleExpJ φ ∧
      matSign ε * matA φ = matMobius c 0 := by
  have he2 : doubleExpJ (φ / 2) * doubleExpJ (φ / 2) = doubleExpJ φ := by
    rw [← doubleExpJ_add, add_halves]
  have hneg : doubleExpJ (-(φ / 2)) * doubleExpJ (φ / 2) = 1 := by
    rw [← doubleExpJ_add, neg_add_cancel, doubleExpJ_zero]
  have h0 : doubleNorm (0 : Double) = 0 := by simp [doubleNorm_def]
  rcases hε with rfl | rfl
  · have hu : IsUnit (star (doubleExpJ (φ / 2))) :=
      (isUnit_iff_doubleNorm_ne_zero _).mpr
        (by rw [doubleNorm_star, doubleNorm_doubleExpJ]; norm_num)
    refine ⟨doubleExpJ (φ / 2), doubleNorm_doubleExpJ _, hu,
      by simpa using (doubleInv_eq_of_mul_eq_one (by rw [← doubleExpJ_neg, hneg])).symm, he2, ?_⟩
    rw [matA_eq_matMobius]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [matSign]
  · have hmul : j * doubleExpJ (φ / 2) * (j * doubleExpJ (φ / 2)) = doubleExpJ φ := by
      calc j * doubleExpJ (φ / 2) * (j * doubleExpJ (φ / 2))
          = (j * j) * (doubleExpJ (φ / 2) * doubleExpJ (φ / 2)) := by ring
        _ = doubleExpJ φ := by rw [j_mul_j, he2, one_mul]
    have hdn : doubleNorm (j * doubleExpJ (φ / 2)) = -1 := by
      rw [doubleNorm_mul, doubleNorm_j, doubleNorm_doubleExpJ]; ring
    refine ⟨j * doubleExpJ (φ / 2), hdn,
      (isUnit_iff_doubleNorm_ne_zero _).mpr (by rw [doubleNorm_star, hdn]; norm_num), ?_, hmul, ?_⟩
    · symm; apply doubleInv_eq_of_mul_eq_one
      have hsj : star j = -j := by ext <;> simp [j_def]
      rw [star_mul, hsj, ← doubleExpJ_neg, neg_smul, one_smul]
      calc doubleExpJ (-(φ / 2)) * -j * -(j * doubleExpJ (φ / 2))
          = (j * j) * (doubleExpJ (-(φ / 2)) * doubleExpJ (φ / 2)) := by ring
        _ = 1 := by rw [j_mul_j, hneg, one_mul]
    · have hsq : (j * doubleExpJ (φ / 2)) ^ 2 = doubleExpJ φ := by rw [sq, hmul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        (simp only [matSign, matA, matMobius, Matrix.diagonal_apply, hsq, hdn, h0, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero, mul_zero,
          zero_mul, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero];
          simp [doubleExpJ_def, div_neg])

private theorem matMobius_diag_mul_matB {c α : Double} (hc : doubleNorm c ≠ 0)
    (hα : doubleNorm α ≠ 1) : matMobius c 0 * matB α = matMobius c (c * α) := by
  have h0 : doubleNorm (0 : Double) = 0 := by simp [doubleNorm_def]
  have hfac : doubleNorm c - doubleNorm (c * α) = doubleNorm c * (1 - doubleNorm α) := by
    rw [doubleNorm_mul]; ring
  have hα' : 1 - doubleNorm α ≠ 0 := sub_ne_zero.mpr hα.symm
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [matMobius, matB, h0, hfac, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, add_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
      QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]; field_simp;
      simp only [doubleNorm_def, sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]; ring)

private theorem matMobius_diag_mul_matInv (c : Double) :
    matMobius c 0 * matInv = matMobius 0 c := by
  have h0 : doubleNorm (0 : Double) = 0 := by simp [doubleNorm_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [matMobius, matInv, Matrix.diagonal_apply, h0, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero, zero_sub, add_zero, zero_add, div_neg,
      neg_div, neg_neg, zero_pow two_ne_zero, mul_zero, zero_mul, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero]; norm_num)

private theorem matInv_mul_matMobius (β α : Double) :
    matInv * matMobius β α = matMobius (star α) (star β) := by
  have hneg : doubleNorm α - doubleNorm β = -(doubleNorm β - doubleNorm α) := by ring
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [matMobius, matInv, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, doubleNorm_star, hneg, div_neg, sq,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]; norm_num; ring)

/-- Forward direction of Theorem 4.3 for the first (Möbius) transformation: the Lorentz motion
$M = \mathrm{diag}(\varepsilon, \varepsilon, 1) A(\varphi) B(\alpha) \in SO(1,2)$ transforms
canonical Weierstrass data $(g, g')$ into the Möbius-transformed data $(\tilde g, \tilde g')$,
yielding a congruent surface on any convex coordinate domain. -/
theorem theorem_4_3_forward_mobius {U : Set Double}
    {Φ : Double → (Fin 3 → Double)} {g g' : Double → Double} {ε φ : ℝ} {α : Double}
    (hε : ε = 1 ∨ ε = -1) (hα : doubleNorm α ≠ 1)
    (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g') (hden : ∀ z ∈ U, IsUnit (1 + star α * g z)) :
    let gt := fun z => (ε • doubleExpJ φ) * (α + g z) * doubleInv (1 + star α * g z)
    let gt' := fun z => (ε • doubleExpJ φ) * ((1 - doubleNorm α) • g' z) *
      doubleInv (1 + star α * g z) ^ 2
    let M := matSign ε * matA φ * matB α
    IsSO12 M ∧
    (∀ z ∈ U, matMulDoubleVec M (canonicalIntegrand (g z) (g' z)) =
      canonicalIntegrand (gt z) (gt' z)) ∧
    IsCanonicalWeierstrassCurveOn U (fun z => matMulDoubleVec M (Φ z)) gt gt' ∧
    (∀ Φt, Convex ℝ (doubleToPair '' U) → IsCanonicalWeierstrassCurveOn U Φt gt gt' →
      (∃ c : Vec3, ∀ z ∈ U,
        curveRePart Φt (doubleToPair z) = M.mulVec (curveRePart Φ (doubleToPair z)) + c) ∧
      (∃ d : Vec3, ∀ z ∈ U,
        curveImPart Φt (doubleToPair z) = M.mulVec (curveImPart Φ (doubleToPair z)) + d)) := by
  intro gt gt' M
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : IsSO12 M :=
    isSO12_mul (isSO12_mul (isSO12_matSign hε) (isSO12Plus_matA φ).1) (isSO12_matB hα)
  obtain ⟨c, hcn, hscu, hscinv, hc2, hSA⟩ := signExp_param (φ := φ) hε
  have hMeq : M = matMobius c (c * α) := by
    change matSign ε * matA φ * matB α = _; rw [hSA, matMobius_diag_mul_matB (by rwa [hcn]) hα]
  have hd : doubleNorm c - doubleNorm (c * α) = ε * (1 - doubleNorm α) := by
    rw [doubleNorm_mul, hcn]; ring
  have hd0 : doubleNorm c - doubleNorm (c * α) ≠ 0 := by
    rw [hd]; exact mul_ne_zero hε0 (sub_ne_zero.mpr hα.symm)
  have hgt_eq : ∀ z ∈ U, IsUnit (star (c * α) * g z + star c) ∧
      splitMobius c (c * α) (g z) = gt z ∧
      (doubleNorm c - doubleNorm (c * α)) •
        (g' z * doubleInv (star (c * α) * g z + star c) ^ 2) = gt' z := fun z hz => by
    have hq : star (c * α) * g z + star c = star c * (1 + star α * g z) := by rw [star_mul]; ring
    refine ⟨by rw [hq]; exact hscu.mul (hden z hz), ?_, ?_⟩
    · rw [splitMobius, hq, doubleInv_mul_of_units hscu (hden z hz), hscinv]
      calc (c * g z + c * α) * ((ε • c) * doubleInv (1 + star α * g z))
          = (ε • (c * c)) * (α + g z) * doubleInv (1 + star α * g z) := by
              simp only [smul_mul_assoc, mul_smul_comm]; congr 1; ring
        _ = gt z := by rw [hc2]
    · rw [hd, hq, doubleInv_mul_of_units hscu (hden z hz), mul_pow, hscinv, sq,
        smul_mul_smul_comm, hε2, one_smul, hc2]
      change (ε * (1 - doubleNorm α)) • (g' z * (doubleExpJ φ * doubleInv (1 + star α * g z) ^ 2)) =
        (ε • doubleExpJ φ) * ((1 - doubleNorm α) • g' z) * doubleInv (1 + star α * g z) ^ 2
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1 <;> ring
  have hint : ∀ z ∈ U, matMulDoubleVec M (canonicalIntegrand (g z) (g' z)) =
      canonicalIntegrand (gt z) (gt' z) := fun z hz => by
    obtain ⟨hden0, h1, h2⟩ := hgt_eq z hz
    rw [hMeq, matMobius_canonicalIntegrand hd0 (hΦ z hz).2.1 hden0, h1, h2]
  have hcanon : IsCanonicalWeierstrassCurveOn U (fun z => matMulDoubleVec M (Φ z)) gt gt' := by
    intro z hz; obtain ⟨hgd, hgu, hΦd⟩ := hΦ z hz; obtain ⟨hden0, _, h2⟩ := hgt_eq z hz
    have hdg : HasSplitDerivAt gt (gt' z) z := by
      have hdiv := (((hasSplitDerivAt_const α z).add hgd).div
        ((hasSplitDerivAt_const 1 z).add (hgd.const_mul (star α))) (hden z hz)).const_mul
        (ε • doubleExpJ φ)
      have hfun : (fun w => (ε • doubleExpJ φ) * ((α + g w) * doubleInv (1 + star α * g w))) =
          gt := funext fun w => (mul_assoc _ _ _).symm
      have halg : (0 + g' z) * (1 + star α * g z) - (α + g z) * (0 + star α * g' z) =
          (1 - doubleNorm α) • g' z := by
        ext <;> simp [doubleNorm_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one] <;> ring
      rwa [hfun, halg, ← mul_assoc] at hdiv
    exact ⟨hdg, by rw [← h2]; exact isUnit_splitMobius_deriv hd0 hgu hden0,
      by rw [← hint z hz]; exact hasSplitCurveDerivAt_matMulDoubleVec hΦd⟩
  exact ⟨hM, hint, hcanon, fun Φt hU hΦt => canonical_congruence_of_mat hU hcanon hΦt⟩

/-- Forward direction of Theorem 4.3 for the second (inversion) transformation
$\tilde g(z) = \pm e^{\varphi \mathrm{j}} / g(z)$ (correcting the misprint $1/f(z)$ in the
paper): $M = \mathrm{diag}(\varepsilon, \varepsilon, 1) A(\varphi) \mathrm{diag}(-1, 1, -1)
\in SO(1,2)$ transforms $(g, g')$ into $(\tilde g, \tilde g')$ and yields a congruent surface. -/
theorem theorem_4_3_forward_inv {U : Set Double}
    {Φ : Double → (Fin 3 → Double)} {g g' : Double → Double} {ε φ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g') (hg : ∀ z ∈ U, IsUnit (g z)) :
    let gt := fun z => (ε • doubleExpJ φ) * doubleInv (g z)
    let gt' := fun z => -(ε • doubleExpJ φ) * g' z * doubleInv (g z) ^ 2
    let M := matSign ε * matA φ * matInv
    IsSO12 M ∧
    (∀ z ∈ U, matMulDoubleVec M (canonicalIntegrand (g z) (g' z)) =
      canonicalIntegrand (gt z) (gt' z)) ∧
    IsCanonicalWeierstrassCurveOn U (fun z => matMulDoubleVec M (Φ z)) gt gt' ∧
    (∀ Φt, Convex ℝ (doubleToPair '' U) → IsCanonicalWeierstrassCurveOn U Φt gt gt' →
      (∃ c : Vec3, ∀ z ∈ U,
        curveRePart Φt (doubleToPair z) = M.mulVec (curveRePart Φ (doubleToPair z)) + c) ∧
      (∃ d : Vec3, ∀ z ∈ U,
        curveImPart Φt (doubleToPair z) = M.mulVec (curveImPart Φ (doubleToPair z)) + d)) := by
  intro gt gt' M
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hM : IsSO12 M :=
    isSO12_mul (isSO12_mul (isSO12_matSign hε) (isSO12Plus_matA φ).1) isSO12_matInv
  obtain ⟨c, hcn, hscu, hscinv, hc2, hSA⟩ := signExp_param (φ := φ) hε
  have hMeq : M = matMobius 0 c := by
    change matSign ε * matA φ * matInv = _; rw [hSA, matMobius_diag_mul_matInv c]
  have hd : doubleNorm (0 : Double) - doubleNorm c = -ε := by rw [hcn]; simp [doubleNorm_def]
  have hd0 : doubleNorm (0 : Double) - doubleNorm c ≠ 0 := by rw [hd]; exact neg_ne_zero.mpr hε0
  have hgt_eq : ∀ z ∈ U, IsUnit (star c * g z + star 0) ∧
      splitMobius 0 c (g z) = gt z ∧
      (doubleNorm (0 : Double) - doubleNorm c) •
        (g' z * doubleInv (star c * g z + star 0) ^ 2) = gt' z := fun z hz => by
    refine ⟨by rw [star_zero, add_zero]; exact hscu.mul (hg z hz), ?_, ?_⟩
    · rw [splitMobius, zero_mul, zero_add, star_zero, add_zero,
        doubleInv_mul_of_units hscu (hg z hz), ← mul_assoc, hscinv, mul_smul_comm, hc2]
    · rw [hd, star_zero, add_zero, doubleInv_mul_of_units hscu (hg z hz), mul_pow, hscinv, sq,
        smul_mul_smul_comm, hε2, one_smul, hc2]
      change (-ε) • (g' z * (doubleExpJ φ * doubleInv (g z) ^ 2)) =
        -(ε • doubleExpJ φ) * g' z * doubleInv (g z) ^ 2
      simp only [neg_smul, neg_mul, smul_mul_assoc]; congr 1; ring
  have hint : ∀ z ∈ U, matMulDoubleVec M (canonicalIntegrand (g z) (g' z)) =
      canonicalIntegrand (gt z) (gt' z) := fun z hz => by
    obtain ⟨hden0, h1, h2⟩ := hgt_eq z hz
    rw [hMeq, matMobius_canonicalIntegrand hd0 (hΦ z hz).2.1 hden0, h1, h2]
  have hcanon : IsCanonicalWeierstrassCurveOn U (fun z => matMulDoubleVec M (Φ z)) gt gt' := by
    intro z hz; obtain ⟨hgd, hgu, hΦd⟩ := hΦ z hz; obtain ⟨hden0, _, h2⟩ := hgt_eq z hz
    exact ⟨by convert (hgd.inv (hg z hz)).const_mul (ε • doubleExpJ φ) using 1; ring,
      by rw [← h2]; exact isUnit_splitMobius_deriv hd0 hgu hden0,
      by rw [← hint z hz]; exact hasSplitCurveDerivAt_matMulDoubleVec hΦd⟩
  exact ⟨hM, hint, hcanon, fun Φt hU hΦt => canonical_congruence_of_mat hU hcanon hΦt⟩

/-! ### 4. Counterexample refuting the converse of Theorem 4.3 -/

/-- Explicit parabolic element of $SO^+(1,2)$ with $(2, 2)$-entry equal to $-1$. -/
noncomputable def matParabolic : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![3 / 2, 1 / 2, 1], ![1 / 2, -1 / 2, 1], ![-1, -1, -1]]

/-- Open convex domain $\{z \in \mathbb{D} : u - v < 0,\; u + v > 0\}$ for the parabolic
counterexample, on which both $z$ and $g_{\mathrm{par}}(z)$ avoid the singular locus
$|g|^2 = 1$ and $|g_{\mathrm{par}}'(z)|^2 > 0$. -/
def parabolicDomain : Set Double := {z : Double | doubleNullMinus z < 0 ∧ 0 < doubleNullPlus z}

/-- Generating function $g_{\mathrm{par}}(u + \mathrm{j} v)$ with null components
$((1 - s)^{-1},\, 1 - t^{-1})$. -/
noncomputable def gParabolic : Double → Double :=
  ofNullFuncs (fun s => (1 - s)⁻¹) (fun t => 1 - t⁻¹)

private theorem matParabolic_eq_matMobius : matParabolic = matMobius ⟨1 / 2, 1 / 2⟩ (-j) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [matParabolic, matMobius, j_def, doubleNorm_def, sq, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; norm_num)

theorem isSO12Plus_matParabolic : IsSO12Plus matParabolic := by
  refine ⟨?_, by norm_num [matParabolic]⟩
  rw [matParabolic_eq_matMobius]; exact isSO12_matMobius (by simp [doubleNorm_def, j_def])

private theorem gParabolic_null (z : Double) :
    doubleNullMinus (gParabolic z) = (1 - doubleNullMinus z)⁻¹ ∧
    doubleNullPlus (gParabolic z) = 1 - (doubleNullPlus z)⁻¹ := by
  constructor <;>
    (simp [gParabolic, ofNullFuncs_def, SplitComplex.toNullCoordsFieldAlgEquiv_symm_apply,
      doubleNullMinus_def, doubleNullPlus_def]; ring)

/-- Disproof of the converse of Theorem 4.3: on the nonempty open convex domain
`parabolicDomain`, `enneperNeg` is a regular timelike minimal surface in negative canonical
parameters, and `matParabolic ∈ SO^+(1,2)` moves `enneperCurve` to a canonical Weierstrass curve
with generating function `gParabolic` whose real part is likewise a regular timelike minimal
surface in negative canonical parameters on all of `parabolicDomain`, yet `gParabolic` is neither
of the Möbius form $\pm e^{\varphi \mathrm{j}} (\alpha + z)/(1 + \bar\alpha z)$ nor of the
inversion form $\pm e^{\varphi \mathrm{j}} / z$. -/
theorem theorem_4_3_converse_disproof :
    (parabolicDomain.Nonempty ∧
      IsOpen (doubleToPair '' parabolicDomain) ∧ Convex ℝ (doubleToPair '' parabolicDomain)) ∧
    (∀ z ∈ parabolicDomain,
      IsTimelikeAt enneperNeg (doubleToPair z) ∧
      IsMinimalAt enneperNeg (doubleToPair z) ∧
      IsCanonicalNegAt enneperNeg (doubleToPair z)) ∧
    (∃ gParabolic', IsCanonicalWeierstrassCurveOn parabolicDomain
      (fun z => matMulDoubleVec matParabolic (enneperCurve z)) gParabolic gParabolic') ∧
    (∀ z ∈ parabolicDomain,
      IsTimelikeAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z) ∧
      IsMinimalAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z) ∧
      IsCanonicalNegAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z)) ∧
    (¬ ∃ (ε φ : ℝ) (α : Double), (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ parabolicDomain, IsUnit (1 + star α * z) →
        gParabolic z = (ε • doubleExpJ φ) * (α + z) * doubleInv (1 + star α * z)) ∧
    (¬ ∃ (ε φ : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ parabolicDomain, IsUnit z →
        gParabolic z = (ε • doubleExpJ φ) * doubleInv z) := by
  have himg : doubleToPair '' parabolicDomain = {p : ℝ × ℝ | p.1 - p.2 < 0 ∧ 0 < p.1 + p.2} := by
    ext p; exact ⟨fun ⟨_, hz, h⟩ => h ▸ hz, fun hp => ⟨doubleOfPair p, hp, rfl⟩⟩
  have hpre : doubleOfPair ⁻¹' parabolicDomain = doubleToPair '' parabolicDomain := by
    ext p; exact ⟨fun hp => ⟨doubleOfPair p, hp, rfl⟩, fun ⟨z, hz, h⟩ => by
      simpa [← h, doubleOfPair_doubleToPair] using hz⟩
  have hdom : parabolicDomain.Nonempty ∧
      IsOpen (doubleToPair '' parabolicDomain) ∧ Convex ℝ (doubleToPair '' parabolicDomain) := by
    refine ⟨⟨⟨0, 1⟩, by simp [parabolicDomain, doubleNullMinus_def, doubleNullPlus_def]⟩, ?_, ?_⟩
    · rw [himg]
      exact (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
    · rw [himg]; intro p hp q hq a b ha hb hab
      change (a * p.1 + b * q.1) - (a * p.2 + b * q.2) < 0 ∧
        0 < (a * p.1 + b * q.1) + (a * p.2 + b * q.2)
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        exact ⟨by simpa [hb1] using hq.1, by simpa [hb1] using hq.2⟩
      · constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hnhds : ∀ z ∈ parabolicDomain, doubleOfPair ⁻¹' parabolicDomain ∈ nhds (doubleToPair z) :=
    fun z hz => by rw [hpre]; exact hdom.2.1.mem_nhds ⟨z, hz, rfl⟩
  have henneper : ∀ z ∈ parabolicDomain,
      IsTimelikeAt enneperNeg (doubleToPair z) ∧
      IsMinimalAt enneperNeg (doubleToPair z) ∧
      IsCanonicalNegAt enneperNeg (doubleToPair z) := fun z hz => by
    have hzn : doubleNorm z ≠ 1 := by
      rw [doubleNorm_eq_null_mul]; nlinarith [hz.1, hz.2]
    have hW : IsWeierstrassCurveOn Set.univ enneperCurve (fun _ => doubleInv 1) id :=
      fun w _ => (isCanonicalWeierstrassCurveOn_enneperCurve w trivial).2.2
    rw [← curveRePart_enneperCurve]
    refine ⟨isTimelikeAt_weierstrass_re (hW z trivial) (doubleInv_isUnit isUnit_one) hzn,
      isMinimalAt_weierstrass_re Filter.univ_mem hW (hasSplitDerivAt_const _ z)
        (hasSplitDerivAt_id z) (doubleInv_isUnit isUnit_one) hzn,
      isCanonicalNegAt_canonical_re Filter.univ_mem isCanonicalWeierstrassCurveOn_enneperCurve
        (hasSplitDerivAt_const 1 z) (by rw [doubleNorm_one]; norm_num) hzn⟩
  have hbeta : doubleNorm (⟨1 / 2, 1 / 2⟩ : Double) - doubleNorm (-j) = 1 := by
    simp [doubleNorm_def, j_def]
  have hpar_null : ∀ z, doubleNullMinus (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) =
      1 - doubleNullMinus z ∧
      doubleNullPlus (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) = doubleNullPlus z := fun z =>
    ⟨by simp [doubleNullMinus_def, j_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring,
     by simp [doubleNullPlus_def, j_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring⟩
  have hden_par : ∀ z ∈ parabolicDomain,
      IsUnit (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) := fun z hz => by
    rw [isUnit_iff_null_ne_zero, (hpar_null z).1, (hpar_null z).2]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hg_eq : ∀ z ∈ parabolicDomain, gParabolic z = splitMobius ⟨1 / 2, 1 / 2⟩ (-j) z := by
    intro z hz; have hdu := hden_par z hz
    have h1 : gParabolic z * (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) =
        (⟨1 / 2, 1 / 2⟩ : Double) * z + (-j) := by
      apply double_ext_null
      · rw [doubleNullMinus_mul, (gParabolic_null z).1, (hpar_null z).1,
          inv_mul_cancel₀ (by linarith [hz.1])]
        simp [doubleNullMinus_def, j_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
      · rw [doubleNullPlus_mul, (gParabolic_null z).2, (hpar_null z).2, sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith [hz.2])]
        simp [doubleNullPlus_def, j_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
    calc gParabolic z = gParabolic z * ((star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) *
            doubleInv (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double))) := by
              rw [mul_doubleInv_of_isUnit hdu, mul_one]
      _ = splitMobius ⟨1 / 2, 1 / 2⟩ (-j) z := by rw [← mul_assoc, h1]; rfl
  let gParabolic' : Double → Double :=
    fun z => doubleInv (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) ^ 2
  have hcanon_on : IsCanonicalWeierstrassCurveOn parabolicDomain
      (fun z => matMulDoubleVec matParabolic (enneperCurve z)) gParabolic gParabolic' := by
    intro z hz; have hdu := hden_par z hz
    have hdg : HasSplitDerivAt gParabolic (gParabolic' z) z := by
      have h1 := hasSplitDerivAt_splitMobius (β := ⟨1 / 2, 1 / 2⟩) (α := -j)
        (hasSplitDerivAt_id z) hdu
      rw [hbeta, one_smul, one_mul] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hdom.2.1.mem_nhds ⟨z, hz, rfl⟩] with p hp
      rcases hp with ⟨u, hu, rfl⟩; simpa [doubleOfPair_doubleToPair] using (hg_eq u hu).symm
    have hu' : IsUnit (gParabolic' z) := by
      have h := isUnit_splitMobius_deriv (β := ⟨1 / 2, 1 / 2⟩) (α := -j) (g := z) (g' := 1)
        (by rw [hbeta]; norm_num) isUnit_one hdu
      rwa [hbeta, one_smul, one_mul] at h
    have hact := matMobius_canonicalIntegrand (β := ⟨1 / 2, 1 / 2⟩) (α := -j)
      (g := z) (g' := 1) (by rw [hbeta]; norm_num) isUnit_one hdu
    rw [← matParabolic_eq_matMobius, ← hg_eq z hz, hbeta, one_smul, one_mul] at hact
    have hΦd : HasSplitCurveDerivAt (fun w => matMulDoubleVec matParabolic (enneperCurve w))
        (canonicalIntegrand (gParabolic z) (gParabolic' z)) z := by
      rw [← hact]
      exact hasSplitCurveDerivAt_matMulDoubleVec
        (isCanonicalWeierstrassCurveOn_enneperCurve z trivial).2.2
    exact ⟨hdg, hu', hΦd⟩
  have hpar_surf : ∀ z ∈ parabolicDomain,
      IsTimelikeAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z) ∧
      IsMinimalAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z) ∧
      IsCanonicalNegAt (curveRePart (fun w => matMulDoubleVec matParabolic (enneperCurve w)))
        (doubleToPair z) := fun z hz => by
    have hdu := hden_par z hz
    have hgn : doubleNorm (gParabolic z) ≠ 1 := by
      rw [doubleNorm_eq_null_mul, (gParabolic_null z).1, (gParabolic_null z).2]
      have h1s : 1 - doubleNullMinus z ≠ 0 := by linarith [hz.1]
      have ht : doubleNullPlus z ≠ 0 := by linarith [hz.2]
      intro h; field_simp at h; nlinarith [hz.1, hz.2]
    have hg'_pos : 0 < doubleNorm (gParabolic' z) := by
      change 0 < doubleNorm (doubleInv (star (-j) * z + star (⟨1 / 2, 1 / 2⟩ : Double)) ^ 2)
      rw [sq, doubleNorm_mul, ← sq]
      exact sq_pos_of_ne_zero ((isUnit_iff_doubleNorm_ne_zero _).mp (doubleInv_isUnit hdu))
    have hq_deriv : HasSplitDerivAt (fun w => star (-j) * w + star (⟨1 / 2, 1 / 2⟩ : Double))
        (star (-j)) z := by
      simpa using ((hasSplitDerivAt_id z).const_mul (star (-j))).add (hasSplitDerivAt_const _ z)
    have hg'_deriv := (hq_deriv.inv hdu).pow 2
    have hW : IsWeierstrassCurveOn parabolicDomain
        (fun w => matMulDoubleVec matParabolic (enneperCurve w))
        (fun w => doubleInv (gParabolic' w)) gParabolic :=
      fun w hw => (hcanon_on w hw).2.2
    exact ⟨isTimelikeAt_weierstrass_re (hcanon_on z hz).2.2
        (doubleInv_isUnit (hcanon_on z hz).2.1) hgn,
      isMinimalAt_weierstrass_re (hnhds z hz) hW (hg'_deriv.inv (hcanon_on z hz).2.1)
        (hcanon_on z hz).1 (doubleInv_isUnit (hcanon_on z hz).2.1) hgn,
      isCanonicalNegAt_canonical_re (hnhds z hz) hcanon_on hg'_deriv hg'_pos hgn⟩
  have hnot_mob : ¬ ∃ (ε φ : ℝ) (α : Double), (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ parabolicDomain, IsUnit (1 + star α * z) →
        gParabolic z = (ε • doubleExpJ φ) * (α + z) * doubleInv (1 + star α * z) := by
    rintro ⟨ε, φ, α, hε, hform⟩
    let am := doubleNullMinus α; let ap := doubleNullPlus α
    let cm := doubleNullMinus (ε • doubleExpJ φ)
    have hcm_ne : cm ≠ 0 := by
      have h1 : cm = ε * Real.exp (-φ) := by
        simp [cm, doubleNullMinus_def, doubleExpJ_def, ← mul_sub, Real.cosh_sub_sinh]
      rw [h1]; exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (Real.exp_pos _).ne'
    obtain ⟨t, ht_pos, ht_ne⟩ : ∃ t : ℝ, 0 < t ∧ 1 + am * t ≠ 0 :=
      if h1 : 1 + am * 1 = 0 then ⟨2, by norm_num, by linarith⟩ else ⟨1, by norm_num, h1⟩
    have hpoly : ∀ s : ℝ, s < 0 → 1 + ap * s ≠ 0 →
        1 + ap * s - cm * (am + s) * (1 - s) = 0 := fun s hs hsp => by
      let z : Double := ⟨(s + t) / 2, (t - s) / 2⟩
      have hzm : doubleNullMinus z = s := by simp [z, doubleNullMinus_def]; ring
      have hzp : doubleNullPlus z = t := by simp [z, doubleNullPlus_def]; ring
      have h1m : doubleNullMinus (1 : Double) = 1 := by
        simp [doubleNullMinus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      have h1p : doubleNullPlus (1 : Double) = 1 := by
        simp [doubleNullPlus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      have hzu : IsUnit (1 + star α * z) := by
        rw [isUnit_iff_null_ne_zero, doubleNullMinus_add, doubleNullPlus_add, doubleNullMinus_mul,
          doubleNullPlus_mul, doubleNullMinus_star, doubleNullPlus_star, h1m, h1p, hzm, hzp]
        exact ⟨hsp, ht_ne⟩
      have heq := congrArg (fun w => doubleNullMinus (w * (1 + star α * z)))
        (hform z ⟨by rw [hzm]; exact hs, by rw [hzp]; exact ht_pos⟩ hzu)
      rw [mul_assoc, doubleInv_mul_of_isUnit hzu, mul_one, doubleNullMinus_mul, doubleNullMinus_mul,
        doubleNullMinus_add, doubleNullMinus_add, doubleNullMinus_mul, doubleNullMinus_star,
        (gParabolic_null z).1, h1m, hzm] at heq
      have h1s : 1 - s ≠ 0 := by linarith
      have hmul := congrArg (fun x => (1 - s) * x) heq; field_simp at hmul; linarith
    have htri : ∀ s₁ s₂ s₃ : ℝ, s₁ < 0 → s₂ < 0 → s₃ < 0 →
        1 + ap * s₁ ≠ 0 → 1 + ap * s₂ ≠ 0 → 1 + ap * s₃ ≠ 0 →
        s₁ ≠ s₂ → s₂ ≠ s₃ → s₃ ≠ s₁ → False := fun s₁ s₂ s₃ h1 h2 h3 u1 u2 u3 d12 d23 d31 => by
      have hvand : (s₂ - s₃) * (1 + ap * s₁ - cm * (am + s₁) * (1 - s₁)) +
          (s₃ - s₁) * (1 + ap * s₂ - cm * (am + s₂) * (1 - s₂)) +
          (s₁ - s₂) * (1 + ap * s₃ - cm * (am + s₃) * (1 - s₃)) =
          -cm * (s₁ - s₂) * (s₂ - s₃) * (s₃ - s₁) := by ring
      rw [hpoly s₁ h1 u1, hpoly s₂ h2 u2, hpoly s₃ h3 u3] at hvand
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hcm_ne)
        (sub_ne_zero.mpr d12)) (sub_ne_zero.mpr d23)) (sub_ne_zero.mpr d31) (by linarith)
    by_cases h1 : 1 + ap * (-1) = 0
    · exact htri (-2) (-3) (-4) (by norm_num) (by norm_num) (by norm_num)
        (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h2 : 1 + ap * (-2) = 0
      · exact htri (-1) (-3) (-4) (by norm_num) (by norm_num) (by norm_num)
          h1 (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h3 : 1 + ap * (-3) = 0
        · exact htri (-1) (-2) (-4) (by norm_num) (by norm_num) (by norm_num)
            h1 h2 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        · exact htri (-1) (-2) (-3) (by norm_num) (by norm_num) (by norm_num)
            h1 h2 h3 (by norm_num) (by norm_num) (by norm_num)
  have hnot_inv : ¬ ∃ (ε φ : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ parabolicDomain, IsUnit z → gParabolic z = (ε • doubleExpJ φ) * doubleInv z := by
    rintro ⟨ε, φ, _, hform⟩
    have heval : ∀ s : ℝ, s < 0 →
        (1 - s)⁻¹ * s = doubleNullMinus (ε • doubleExpJ φ) := fun s hs => by
      let z : Double := ⟨(s + 1) / 2, (1 - s) / 2⟩
      have hzm : doubleNullMinus z = s := by simp [z, doubleNullMinus_def]; ring
      have hzp : doubleNullPlus z = 1 := by simp [z, doubleNullPlus_def]; ring
      have hzu : IsUnit z := by rw [isUnit_iff_null_ne_zero, hzm, hzp]; exact ⟨hs.ne, one_ne_zero⟩
      have heq := congrArg (fun w => doubleNullMinus (w * z))
        (hform z ⟨by rw [hzm]; exact hs, by rw [hzp]; norm_num⟩ hzu)
      rw [mul_assoc, doubleInv_mul_of_isUnit hzu, mul_one, doubleNullMinus_mul,
        (gParabolic_null z).1, hzm] at heq; exact heq
    have e1 := heval (-1) (by norm_num)
    have e2 := heval (-2) (by norm_num); norm_num at e1 e2; linarith
  exact ⟨hdom, henneper, ⟨gParabolic', hcanon_on⟩, hpar_surf, hnot_mob, hnot_inv⟩

/-! ### 5. Sharp repair of Theorem 4.3: full $SO(1,2)$ classification -/

/-- Composition law for split-complex Möbius transformations. -/
theorem splitMobius_comp {β₁ α₁ β₂ α₂ g : Double}
    (h2 : IsUnit (star α₂ * g + star β₂))
    (h1 : IsUnit (star α₁ * splitMobius β₂ α₂ g + star β₁)) :
    splitMobius β₁ α₁ (splitMobius β₂ α₂ g) =
      splitMobius (β₁ * β₂ + α₁ * star α₂) (β₁ * α₂ + α₁ * star β₂) g := by
  set q₂ := star α₂ * g + star β₂; set u₂ := doubleInv q₂
  have hq₂u : q₂ * u₂ = 1 := mul_doubleInv_of_isUnit h2
  set q₁ := star α₁ * splitMobius β₂ α₂ g + star β₁
  set q₁₂ := star (β₁ * α₂ + α₁ * star β₂) * g + star (β₁ * β₂ + α₁ * star α₂)
  have hq₁_eq : q₁ = q₁₂ * u₂ := by
    calc q₁ = star α₁ * ((β₂ * g + α₂) * u₂) + star β₁ * (q₂ * u₂) := by rw [hq₂u, mul_one]; rfl
      _ = q₁₂ * u₂ := by simp only [q₂, q₁₂, star_add, star_mul, star_star]; ring
  have hq₁₂_u : IsUnit q₁₂ := by
    have hmul : q₁ * q₂ = q₁₂ := by rw [hq₁_eq, mul_assoc, mul_comm u₂, hq₂u, mul_one]
    rw [← hmul]; exact h1.mul h2
  have hnum : β₁ * splitMobius β₂ α₂ g + α₁ =
      ((β₁ * β₂ + α₁ * star α₂) * g + (β₁ * α₂ + α₁ * star β₂)) * u₂ := by
    calc β₁ * splitMobius β₂ α₂ g + α₁
        = β₁ * ((β₂ * g + α₂) * u₂) + α₁ * (q₂ * u₂) := by rw [hq₂u, mul_one]; rfl
      _ = ((β₁ * β₂ + α₁ * star α₂) * g + (β₁ * α₂ + α₁ * star β₂)) * u₂ := by
            simp only [q₂]; ring
  have hinv : doubleInv q₁ = q₂ * doubleInv q₁₂ := by
    symm; apply doubleInv_eq_of_mul_eq_one
    rw [hq₁_eq, show q₁₂ * u₂ * (q₂ * doubleInv q₁₂) = (q₁₂ * doubleInv q₁₂) * (q₂ * u₂) by ring,
      mul_doubleInv_of_isUnit hq₁₂_u, hq₂u, one_mul]
  have hlhs : splitMobius β₁ α₁ (splitMobius β₂ α₂ g) =
      (β₁ * splitMobius β₂ α₂ g + α₁) * doubleInv q₁ := rfl
  rw [hlhs, hnum, hinv,
    show ((β₁ * β₂ + α₁ * star α₂) * g + (β₁ * α₂ + α₁ * star β₂)) * u₂ * (q₂ * doubleInv q₁₂) =
      ((β₁ * β₂ + α₁ * star α₂) * g + (β₁ * α₂ + α₁ * star β₂)) * (q₂ * u₂) * doubleInv q₁₂ by
        ring, hq₂u, mul_one]
  rfl

private theorem lorentzJ_mul_self : lorentzJ * lorentzJ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three]

private theorem isO12_transpose {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsO12 M) :
    IsO12 M.transpose := by
  have hleft : (lorentzJ * M.transpose * lorentzJ) * M = 1 := by
    calc (lorentzJ * M.transpose * lorentzJ) * M
        = lorentzJ * (M.transpose * lorentzJ * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, lorentzJ_mul_self]
  have hright : M * (lorentzJ * M.transpose * lorentzJ) = 1 := mul_eq_one_comm.mp hleft
  rw [isO12_iff, Matrix.transpose_transpose]
  calc M * lorentzJ * M.transpose
      = (M * (lorentzJ * M.transpose * lorentzJ)) * lorentzJ := by
          simp only [Matrix.mul_assoc, lorentzJ_mul_self, Matrix.mul_one]
    _ = lorentzJ := by rw [hright, Matrix.one_mul]

private theorem matB_mul_neg {α : Double} (hα : doubleNorm α ≠ 1) : matB α * matB (-α) = 1 := by
  have hα' : 1 - (α.re ^ 2 - α.im ^ 2) ≠ 0 := by
    simpa [doubleNorm_def] using sub_ne_zero.mpr hα.symm
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [matB, doubleNorm_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Matrix.one_apply];
      norm_num; field_simp; ring)

private theorem matInv_mul_self : matInv * matInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matInv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem so12_of_row2_eq_e2 {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : IsSO12 N)
    (h20 : N 2 0 = 0) (h21 : N 2 1 = 0) (h22 : N 2 2 = 1) :
    ∃ (ε φ : ℝ), (ε = 1 ∨ ε = -1) ∧ N = matSign ε * matA φ := by
  have hNT : N * lorentzJ * N.transpose = lorentzJ := by
    simpa [isO12_iff] using isO12_transpose hN.1
  have h02 : N 0 2 = 0 := by
    simpa [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three, h20, h21, h22] using
      congrFun (congrFun hNT 0) 2
  have h12 : N 1 2 = 0 := by
    simpa [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three, h20, h21, h22] using
      congrFun (congrFun hNT 1) 2
  have h00 : N 0 0 ^ 2 - N 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hN.1 0) 0
    simp [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three, h20] at h; nlinarith
  have h11 : N 1 1 ^ 2 - N 0 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hN.1 1) 1
    simp [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three, h21] at h; nlinarith
  have h01 : N 0 0 * N 0 1 - N 1 0 * N 1 1 = 0 := by
    have h := congrFun (congrFun hN.1 0) 1
    simp [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three, h20, h21] at h; linarith
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have h := hN.2; rw [Matrix.det_fin_three, h20, h21, h22, h02, h12] at h; linarith
  have heq_diag : N 1 1 = N 0 0 := by
    have h : (N 0 0 ^ 2 - N 1 0 ^ 2) * N 1 1 = N 0 0 := by
      calc (N 0 0 ^ 2 - N 1 0 ^ 2) * N 1 1
          = N 0 0 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) +
              N 1 0 * (N 0 0 * N 0 1 - N 1 0 * N 1 1) := by ring
        _ = N 0 0 := by rw [hdet, h01]; ring
    rwa [h00, one_mul] at h
  have heq_off : N 1 0 = N 0 1 := by
    have h : (N 1 1 ^ 2 - N 0 1 ^ 2) * N 1 0 = N 0 1 := by
      calc (N 1 1 ^ 2 - N 0 1 ^ 2) * N 1 0
          = -N 1 1 * (N 0 0 * N 0 1 - N 1 0 * N 1 1) +
              N 0 1 * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := by ring
        _ = N 0 1 := by rw [hdet, h01]; ring
    rwa [h11, one_mul] at h
  have hsq : N 0 0 ^ 2 = 1 + N 0 1 ^ 2 := by rw [← heq_off]; linarith [h00]
  have hne0 : N 0 0 ≠ 0 := fun hz => by nlinarith [sq_nonneg (N 0 1)]
  obtain ⟨ε, φ, hε, hch, hsh⟩ : ∃ ε φ : ℝ, (ε = 1 ∨ ε = -1) ∧
      ε * Real.cosh φ = N 0 0 ∧ ε * Real.sinh φ = N 0 1 := by
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact ⟨-1, Real.arsinh (-N 0 1), Or.inr rfl,
        by rw [Real.cosh_arsinh, neg_sq, ← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hneg]; ring,
        by rw [Real.sinh_arsinh]; ring⟩
    · exact ⟨1, Real.arsinh (N 0 1), Or.inl rfl,
        by rw [one_mul, Real.cosh_arsinh, ← hsq, Real.sqrt_sq hpos.le],
        by rw [one_mul, Real.sinh_arsinh]⟩
  refine ⟨ε, φ, hε, ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    (simp only [matSign, matA, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, heq_diag, heq_off, h02, h12, h20, h21, h22]; simp [hch, hsh])

private theorem so12_decomp_of_m22_ne {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSO12 M)
    (h22 : M 2 2 ≠ -1) :
    ∃ (ε φ : ℝ) (α : Double),
      (ε = 1 ∨ ε = -1) ∧ doubleNorm α ≠ 1 ∧ M = matSign ε * matA φ * matB α := by
  have h122 : 1 + M 2 2 ≠ 0 := fun h => h22 (by linarith)
  have hrow2 : -(M 2 0) ^ 2 + (M 2 1) ^ 2 + (M 2 2) ^ 2 = 1 := by
    have hMT : M * lorentzJ * M.transpose = lorentzJ := by
      simpa [isO12_iff] using isO12_transpose hM.1
    have h := congrFun (congrFun hMT 2) 2
    simp [lorentzJ_def, Matrix.mul_apply, Fin.sum_univ_three] at h; nlinarith
  let α : Double := ⟨-M 2 0 / (1 + M 2 2), M 2 1 / (1 + M 2 2)⟩
  have hden : 1 - doubleNorm α = 2 / (1 + M 2 2) := by
    simp only [α, doubleNorm_def]; field_simp; linarith [hrow2]
  have hα : doubleNorm α ≠ 1 := fun h => by
    rw [h, sub_self] at hden; exact div_ne_zero (by norm_num) h122 hden.symm
  have hB20 : matB α 2 0 = M 2 0 := by
    simp only [matB, hden, α, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons]; field_simp
  have hB21 : matB α 2 1 = M 2 1 := by
    simp only [matB, hden, α, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons]; field_simp
  have hB22 : matB α 2 2 = M 2 2 := by
    have hnum : 1 + α.re ^ 2 - α.im ^ 2 = 2 * M 2 2 / (1 + M 2 2) := by
      simp only [α]; field_simp; linarith [hrow2]
    simp only [matB, hden, hnum, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; field_simp
  have hα' : doubleNorm (-α) ≠ 1 := by simpa [doubleNorm_def] using hα
  have hrowN : ∀ k : Fin 3, (M * matB (-α)) 2 k = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 k := fun k => by
    rw [← congrFun (congrFun (matB_mul_neg hα) 2) k]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hB20, hB21, hB22]
  obtain ⟨ε, φ, hε, hNeq⟩ := so12_of_row2_eq_e2 (isSO12_mul hM (isSO12_matB hα'))
    (by simpa using hrowN 0) (by simpa using hrowN 1) (by simpa using hrowN 2)
  refine ⟨ε, φ, α, hε, hα, ?_⟩
  calc M = M * (matB (-α) * matB α) := by
        simpa using (Matrix.mul_one M).symm.trans (congrArg (M * ·) (matB_mul_neg hα').symm)
    _ = matSign ε * matA φ * matB α := by rw [← Matrix.mul_assoc, hNeq]

/-- Complete two-chart decomposition of $SO(1,2)$: every $M \in SO(1,2)$ equals either
$\mathrm{matSign}\,\varepsilon \cdot A(\varphi) \cdot B(\alpha)$ (when $M_{22} \neq -1$) or
$\mathrm{matInv} \cdot \mathrm{matSign}\,\varepsilon \cdot A(\varphi) \cdot B(\alpha)$
(when $M_{22} = -1$). -/
theorem so12_decomp (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : IsSO12 M) :
    (∃ (ε φ : ℝ) (α : Double),
      (ε = 1 ∨ ε = -1) ∧ doubleNorm α ≠ 1 ∧ M = matSign ε * matA φ * matB α) ∨
    (∃ (ε φ : ℝ) (α : Double),
      (ε = 1 ∨ ε = -1) ∧ doubleNorm α ≠ 1 ∧ M = matInv * matSign ε * matA φ * matB α) := by
  by_cases h22 : M 2 2 = -1
  · right
    have h22' : (matInv * M) 2 2 ≠ -1 := by
      have hv : (matInv * M) 2 2 = 1 := by
        simp [matInv, Matrix.mul_apply, Fin.sum_univ_three, h22]
      rw [hv]; norm_num
    obtain ⟨ε, φ, α, hε, hα, hEq⟩ :=
      so12_decomp_of_m22_ne (isSO12_mul isSO12_matInv hM) h22'
    exact ⟨ε, φ, α, hε, hα, by
      calc M = (matInv * matInv) * M := by rw [matInv_mul_self, Matrix.one_mul]
        _ = matInv * matSign ε * matA φ * matB α := by
              rw [Matrix.mul_assoc, hEq]; simp only [Matrix.mul_assoc]⟩
  · exact Or.inl (so12_decomp_of_m22_ne hM h22)

private theorem so12_eq_matMobius {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSO12 M) :
    ∃ β α : Double, doubleNorm β - doubleNorm α ≠ 0 ∧ M = matMobius β α := by
  have h1 : ∀ (ε φ : ℝ) (α : Double), (ε = 1 ∨ ε = -1) → doubleNorm α ≠ 1 →
      ∃ β₀ α₀ : Double, doubleNorm β₀ - doubleNorm α₀ ≠ 0 ∧
        matSign ε * matA φ * matB α = matMobius β₀ α₀ := fun ε φ α hε hα => by
    obtain ⟨c, hcn, _, _, _, hSA⟩ := signExp_param (φ := φ) hε
    have hc0 : doubleNorm c ≠ 0 := by rw [hcn]; rcases hε with rfl | rfl <;> norm_num
    refine ⟨c, c * α, ?_, by rw [hSA, matMobius_diag_mul_matB hc0 hα]⟩
    rw [doubleNorm_mul, show doubleNorm c - doubleNorm c * doubleNorm α =
      doubleNorm c * (1 - doubleNorm α) by ring]
    exact mul_ne_zero hc0 (sub_ne_zero.mpr hα.symm)
  rcases so12_decomp M hM with ⟨ε, φ, α, hε, hα, rfl⟩ | ⟨ε, φ, α, hε, hα, rfl⟩
  · exact h1 ε φ α hε hα
  · obtain ⟨β₀, α₀, hd, hEq⟩ := h1 ε φ α hε hα
    refine ⟨star α₀, star β₀, by rw [doubleNorm_star, doubleNorm_star]; intro h; exact hd (by
      linarith), by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (matSign ε), hEq,
        matInv_mul_matMobius]⟩

private theorem exists_two_valid_reals {β α : Double} (hd : doubleNorm β - doubleNorm α ≠ 0) :
    ∃ r₁ r₂ : ℝ, 2 ≤ r₁ ∧ 2 ≤ r₂ ∧ r₁ ≠ r₂ ∧
      IsUnit (star α * (r₁ • (1 : Double)) + star β) ∧
      IsUnit (star α * (r₂ • (1 : Double)) + star β) := by
  classical
  let am := doubleNullMinus α; let ap := doubleNullPlus α
  let bm := doubleNullMinus β; let bp := doubleNullPlus β
  have hd_null : bm * bp - am * ap ≠ 0 := by
    simpa [bm, bp, am, ap, doubleNorm_eq_null_mul] using hd
  have hlin : ∀ a b : ℝ, (a = 0 → b = 0 → False) →
      ∀ x y : ℝ, x ≠ y → a * x + b = 0 → a * y + b = 0 → False := fun a b hab x y hxy hx hy => by
    have ha : a = 0 := (mul_eq_zero.mp (by linarith : a * (x - y) = 0)).resolve_right
      (sub_ne_zero.mpr hxy)
    exact hab ha (by linarith [show a * x = 0 by rw [ha, zero_mul]])
  have hP := hlin ap bp fun h1 h2 => hd_null (by rw [h1, h2]; ring)
  have hQ := hlin am bm fun h1 h2 => hd_null (by rw [h1, h2]; ring)
  let bad (r : ℝ) : Prop := ap * r + bp = 0 ∨ am * r + bm = 0
  have h3 : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → bad a → bad b → bad c → False :=
    fun a b c hab hbc hac ha hb hc => by
      rcases ha with pa | qa <;> rcases hb with pb | qb <;> rcases hc with pc | qc
      · exact hP a b hab pa pb
      · exact hP a b hab pa pb
      · exact hP a c hac pa pc
      · exact hQ b c hbc qb qc
      · exact hP b c hbc pb pc
      · exact hQ a c hac qa qc
      · exact hQ a b hab qa qb
      · exact hQ a b hab qa qb
  have hu : ∀ r : ℝ, ¬bad r → IsUnit (star α * (r • (1 : Double)) + star β) := fun r hr => by
    obtain ⟨h1, h2⟩ := not_or.mp hr
    rw [isUnit_iff_null_ne_zero, doubleNullMinus_add, doubleNullPlus_add, doubleNullMinus_mul,
      doubleNullPlus_mul, doubleNullMinus_star, doubleNullPlus_star, doubleNullMinus_star,
      doubleNullPlus_star, show doubleNullMinus (r • (1 : Double)) = r by
        simp [doubleNullMinus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one],
      show doubleNullPlus (r • (1 : Double)) = r by
        simp [doubleNullPlus_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]]
    exact ⟨h1, h2⟩
  by_cases g2 : ¬bad 2
  · by_cases g3 : ¬bad 3
    · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, hu 2 g2, hu 3 g3⟩
    · by_cases g4 : ¬bad 4
      · exact ⟨2, 4, by norm_num, by norm_num, by norm_num, hu 2 g2, hu 4 g4⟩
      · exact ⟨2, 5, by norm_num, by norm_num, by norm_num, hu 2 g2, hu 5 fun h5 =>
          h3 3 4 5 (by norm_num) (by norm_num) (by norm_num) (not_not.mp g3) (not_not.mp g4) h5⟩
  · by_cases g3 : ¬bad 3
    · by_cases g4 : ¬bad 4
      · exact ⟨3, 4, by norm_num, by norm_num, by norm_num, hu 3 g3, hu 4 g4⟩
      · exact ⟨3, 5, by norm_num, by norm_num, by norm_num, hu 3 g3, hu 5 fun h5 =>
          h3 2 4 5 (by norm_num) (by norm_num) (by norm_num) (not_not.mp g2) (not_not.mp g4) h5⟩
    · exact ⟨4, 5, by norm_num, by norm_num, by norm_num,
        hu 4 fun h4 => h3 2 3 4 (by norm_num) (by norm_num) (by norm_num) (not_not.mp g2)
          (not_not.mp g3) h4,
        hu 5 fun h5 => h3 2 3 5 (by norm_num) (by norm_num) (by norm_num) (not_not.mp g2)
          (not_not.mp g3) h5⟩

/-- Sharp classification repairing Theorem 4.3: $M \in SO(1,2)$ iff there exist $\beta, \alpha \in
\mathbb{D}$ with $|\beta|^2 - |\alpha|^2 \neq 0$ such that $M$ acts on every canonical Weierstrass
integrand via the split-complex Möbius transformation `splitMobius β α`. -/
theorem theorem_4_3_sharp_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO12 M ↔
    ∃ β α : Double, doubleNorm β - doubleNorm α ≠ 0 ∧
      ∀ g g' : Double, IsUnit g' → IsUnit (star α * g + star β) →
        matMulDoubleVec M (canonicalIntegrand g g') =
          canonicalIntegrand (splitMobius β α g)
            ((doubleNorm β - doubleNorm α) • (g' * doubleInv (star α * g + star β) ^ 2)) := by
  constructor
  · intro hM; obtain ⟨β, α, hd, rfl⟩ := so12_eq_matMobius hM
    exact ⟨β, α, hd, fun g g' hg' hden => matMobius_canonicalIntegrand hd hg' hden⟩
  · rintro ⟨β, α, hd, hact⟩
    have hMeq : M = matMobius β α := by
      obtain ⟨r₁, r₂, hr₁, hr₂, hne, hu₁, hu₂⟩ := exists_two_valid_reals hd
      have hrow : ∀ (r : ℝ), IsUnit (star α * (r • (1 : Double)) + star β) → ∀ i : Fin 3,
          (M i 0 - matMobius β α i 0) * (-(1 + r ^ 2) / 2) +
            (M i 2 - matMobius β α i 2) * r = 0 ∧
          (M i 1 - matMobius β α i 1) * ((1 - r ^ 2) / 2) = 0 := fun r hr i => by
        have heq : matMulDoubleVec M (canonicalIntegrand (r • 1) 1) i =
            matMulDoubleVec (matMobius β α) (canonicalIntegrand (r • 1) 1) i := by
          rw [hact (r • 1) 1 isUnit_one hr, ← matMobius_canonicalIntegrand hd isUnit_one hr]
        have hre := congrArg QuadraticAlgebra.re heq; have him := congrArg QuadraticAlgebra.im heq
        simp only [matMulDoubleVec_apply, canonicalIntegrand_def, doubleInv_one,
          weierstrassIntegrand_def, j_def, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sq,
          smul_eq_mul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
          QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega] at hre him
        constructor <;> linarith
      ext i k; obtain ⟨e1re, e1im⟩ := hrow r₁ hu₁ i; obtain ⟨e2re, _⟩ := hrow r₂ hu₂ i
      have hdet : (r₂ - r₁) * (r₁ * r₂ - 1) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hne.symm) (by nlinarith)
      have hM0 : M i 0 - matMobius β α i 0 = 0 := by
        have hlin : r₂ * ((M i 0 - matMobius β α i 0) * (-(1 + r₁ ^ 2) / 2) +
            (M i 2 - matMobius β α i 2) * r₁) -
          r₁ * ((M i 0 - matMobius β α i 0) * (-(1 + r₂ ^ 2) / 2) +
            (M i 2 - matMobius β α i 2) * r₂) =
          (M i 0 - matMobius β α i 0) * ((r₂ - r₁) * (r₁ * r₂ - 1) / 2) := by ring
        rw [e1re, e2re] at hlin
        have h0 : (M i 0 - matMobius β α i 0) * ((r₂ - r₁) * (r₁ * r₂ - 1) / 2) = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_right (div_ne_zero hdet (by norm_num))
      have hM1 : M i 1 - matMobius β α i 1 = 0 :=
        (mul_eq_zero.mp e1im).resolve_right (by nlinarith : (1 - r₁ ^ 2) / 2 ≠ 0)
      have hM2 : M i 2 - matMobius β α i 2 = 0 := by
        rw [hM0, zero_mul, zero_add] at e1re
        exact (mul_eq_zero.mp e1re).resolve_right (by linarith : r₁ ≠ 0)
      fin_cases k
      · exact sub_eq_zero.mp hM0
      · exact sub_eq_zero.mp hM1
      · exact sub_eq_zero.mp hM2
    rw [hMeq]; exact isSO12_matMobius hd

/-- Converse of the sharp Theorem 4.3 at the curve level: if two canonical Weierstrass curves
for $g$ and $\tilde g$ have integrands related by $M \in SO(1,2)$, then for every $z \in U$ the
Möbius denominator $\bar\alpha g(z) + \bar\beta$ is automatically a unit and $\tilde g$ is the
split-complex Möbius transform `splitMobius β α g`. -/
theorem theorem_4_3_sharp_curve_converse {U : Set Double}
    {Φ Φt : Double → (Fin 3 → Double)} {g g' gt gt' : Double → Double}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsSO12 M)
    (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g')
    (hΦt : IsCanonicalWeierstrassCurveOn U Φt gt gt')
    (hrel : ∀ z ∈ U,
      canonicalIntegrand (gt z) (gt' z) = matMulDoubleVec M (canonicalIntegrand (g z) (g' z))) :
    ∃ β α : Double, doubleNorm β - doubleNorm α ≠ 0 ∧ M = matMobius β α ∧
      ∀ z ∈ U, IsUnit (star α * g z + star β) ∧
        gt z = splitMobius β α (g z) ∧
        gt' z = (doubleNorm β - doubleNorm α) •
          (g' z * doubleInv (star α * g z + star β) ^ 2) := by
  obtain ⟨β, α, hd, rfl⟩ := so12_eq_matMobius hM
  refine ⟨β, α, hd, rfl, fun z hz => ?_⟩
  obtain ⟨_, hgu, _⟩ := hΦ z hz; obtain ⟨_, hgtu, _⟩ := hΦt z hz
  have hr1 := weierstrassIntegrand_recover (doubleInv (gt' z)) (gt z)
  have hden : IsUnit (star α * g z + star β) := by
    have hfac : canonicalIntegrand (g z) (g' z) =
        fun k => doubleInv (g' z) * weierstrassIntegrand 1 (g z) k :=
      funext fun k => by
        simpa [canonicalIntegrand_def, mul_comm] using
          congrFun (weierstrassIntegrand_mul_right 1 (g z) (doubleInv (g' z))) k
    have hrec : doubleInv (gt' z) =
        (doubleInv (g' z) * ((doubleNorm β - doubleNorm α)⁻¹ • (star α * g z + star β))) *
          (star α * g z + star β) := by
      rw [← hr1.1]; change -canonicalIntegrand (gt z) (gt' z) 0 +
        j * canonicalIntegrand (gt z) (gt' z) 1 = _
      rw [hrel z hz, hfac, matMulDoubleVec_mul_left, matMobius_weierstrass_one hd]
      set d := doubleNorm β - doubleNorm α
      set q := star α * g z + star β
      set p := β * g z + α
      change -(doubleInv (g' z) * (-(1 / (2 * d))) • (q ^ 2 + p ^ 2)) +
          j * (doubleInv (g' z) * (1 / (2 * d)) • (j * (q ^ 2 - p ^ 2))) =
        doubleInv (g' z) * (d⁻¹ • q) * q
      have hjj : j * (doubleInv (g' z) * (1 / (2 * d)) • (j * (q ^ 2 - p ^ 2))) =
          doubleInv (g' z) * (1 / (2 * d)) • (q ^ 2 - p ^ 2) := by
        rw [mul_smul_comm, mul_smul_comm,
          show j * (doubleInv (g' z) * (j * (q ^ 2 - p ^ 2))) =
            doubleInv (g' z) * ((j * j) * (q ^ 2 - p ^ 2)) by ring, j_mul_j, one_mul,
          ← mul_smul_comm]
      rw [hjj, neg_smul, mul_neg, neg_neg, ← mul_add, ← smul_add,
        show (q ^ 2 + p ^ 2) + (q ^ 2 - p ^ 2) = (2 : ℝ) • (q * q) by
          rw [sq, two_smul]; ring, smul_smul, show 1 / (2 * d) * 2 = d⁻¹ by field_simp,
        ← smul_mul_assoc, ← mul_assoc]
    have hu : IsUnit ((doubleInv (g' z) *
        ((doubleNorm β - doubleNorm α)⁻¹ • (star α * g z + star β))) *
        (star α * g z + star β)) := hrec ▸ doubleInv_isUnit hgtu
    exact isUnit_of_mul_isUnit_right hu
  set gt2 := (doubleNorm β - doubleNorm α) • (g' z * doubleInv (star α * g z + star β) ^ 2)
  have heq : canonicalIntegrand (gt z) (gt' z) =
      canonicalIntegrand (splitMobius β α (g z)) gt2 := by
    rw [hrel z hz, matMobius_canonicalIntegrand hd hgu hden]
  have hr2 := weierstrassIntegrand_recover (doubleInv gt2) (splitMobius β α (g z))
  have hinv_eq : doubleInv (gt' z) = doubleInv gt2 := by
    rw [← hr1.1]; change -canonicalIntegrand (gt z) (gt' z) 0 +
      j * canonicalIntegrand (gt z) (gt' z) 1 = _
    rw [heq]; exact hr2.1
  have hgt_eq : gt z = splitMobius β α (g z) := by
    have hmul : doubleInv (gt' z) * gt z = doubleInv (gt' z) * splitMobius β α (g z) := by
      rw [← hr1.2.2]; change canonicalIntegrand (gt z) (gt' z) 2 = _
      rw [heq]; change weierstrassIntegrand (doubleInv gt2) (splitMobius β α (g z)) 2 = _
      rw [hr2.2.2, hinv_eq]
    exact (doubleInv_isUnit hgtu).mul_left_cancel hmul
  have hgt'_eq : gt' z = gt2 := by
    have h2 : doubleInv (gt' z) * gt2 = 1 := by
      rw [hinv_eq]; exact doubleInv_mul_of_isUnit (isUnit_splitMobius_deriv hd hgu hden)
    exact (doubleInv_isUnit hgtu).mul_left_cancel ((doubleInv_mul_of_isUnit hgtu).trans h2.symm)
  exact ⟨hden, hgt_eq, hgt'_eq⟩

end Papers.arxiv_2310_10129
