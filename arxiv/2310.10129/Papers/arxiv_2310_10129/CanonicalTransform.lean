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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Parameter Transformations, Linear Weierstrass Data, and Liouville PDE

Formalization of Section 3 (`Theorem 3.1`, parameter ambiguity `(2.3)`, and `Corollary 3.3`)
and the forward direction of `Theorem A` on the Enneper surfaces (Section 2) from Kassabov and
Milousheva, *Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical
Parameters*.
-/

public section

namespace Papers.arxiv_2310_10129

/-! ### 0. Local Definition API and Private Algebra Helpers -/

private theorem j_eq : j = QuadraticAlgebra.omega := rfl
private theorem doubleExpJ_eq (φ : ℝ) : doubleExpJ φ = ⟨Real.cosh φ, Real.sinh φ⟩ := rfl
private theorem doubleToPair_eq (z : Double) : doubleToPair z = (z.re, z.im) := rfl
private theorem doubleOfPair_eq (p : ℝ × ℝ) : doubleOfPair p = ⟨p.1, p.2⟩ := rfl
private theorem lorentzJ_eq : lorentzJ = Matrix.diagonal ![-1, 1, 1] := rfl
private theorem isTimelikeAt_iff (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) :
    IsTimelikeAt x p ↔ fffE x p * fffG x p - (fffF x p) ^ 2 < 0 := Iff.rfl
private theorem curveRePart_eq (Ψ : Double → Fin 3 → Double) (p : ℝ × ℝ) :
    curveRePart Ψ p = fun i => (Ψ (doubleOfPair p) i).re := rfl
private theorem curveImPart_eq (Ψ : Double → Fin 3 → Double) (p : ℝ × ℝ) :
    curveImPart Ψ p = fun i => (Ψ (doubleOfPair p) i).im := rfl
private theorem weierstrassIntegrand_eq (f g : Double) :
    weierstrassIntegrand f g =
      ![(-(1 / 2 : ℝ)) • (f * (1 + g ^ 2)), (1 / 2 : ℝ) • (j * f * (1 - g ^ 2)), f * g] := rfl

private theorem hasSplitDerivAt_var (z : Double) :
    HasSplitDerivAt (fun w : Double => w) 1 z := hasSplitDerivAt_id z

private theorem double_sq_eq_one_pos_norm {u : Double} (hu : u ^ 2 = 1)
    (hpos : 0 < doubleNorm u) : u = 1 ∨ u = -1 := by
  have him : u.im = 0 := by
    have him2 : 2 * u.re * u.im = 0 := by
      have h := congrArg QuadraticAlgebra.im hu
      simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one] at h; linarith
    rcases mul_eq_zero.mp him2 with h2r | him0
    · have hr0 : u.re = 0 := by linarith
      have hle : doubleNorm u ≤ 0 := by rw [doubleNorm_def, hr0]; nlinarith [sq_nonneg u.im]
      linarith
    · exact him0
  have hre2 : u.re ^ 2 = 1 := by
    have h := congrArg QuadraticAlgebra.re hu
    simpa [sq, him, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one] using h
  rcases sq_eq_one_iff.mp hre2 with h1 | hm1
  · left; ext <;> simp [h1, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · right; ext <;> simp [hm1, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem weierstrassIntegrand_mul_left (c f g : Double) (i : Fin 3) :
    weierstrassIntegrand (c * f) g i = c * weierstrassIntegrand f g i := by
  rw [weierstrassIntegrand_eq, weierstrassIntegrand_eq]
  fin_cases i <;> simp [Algebra.smul_def] <;> ring

private theorem weierstrassIntegrand_smul (r : ℝ) (f g : Double) (i : Fin 3) :
    r • weierstrassIntegrand f g i = weierstrassIntegrand (r • f) g i := by
  rw [weierstrassIntegrand_eq, weierstrassIntegrand_eq]
  fin_cases i <;> simp [Algebra.smul_def] <;> ring

private theorem nhds_doubleToPair_of_isOpen {V : Set Double} {w : Double}
    (hV : IsOpen (doubleToPair '' V)) (hw : w ∈ V) :
    doubleOfPair ⁻¹' V ∈ nhds (doubleToPair w) := by
  have heq : doubleOfPair ⁻¹' V = doubleToPair '' V := by
    ext p; exact ⟨fun hp => ⟨doubleOfPair p, hp, doubleToPair_doubleOfPair p⟩,
      fun ⟨v, hv, hvp⟩ => by simpa [← hvp] using hv⟩
  rw [heq]; exact hV.mem_nhds ⟨w, hw, rfl⟩

/-! ### 1. Theorem 3.1: Transformation of isothermal parameters to canonical ones -/

/-- Equivalence between the algebraic ODE `(3.3)` in $\mathbb{D}$ and invertibility of `v`
with `u ^ 2 = doubleInv v`. -/
theorem theorem_3_1_ode_iff {u v : Double} :
    IsUnit v ∧ u ^ 2 = doubleInv v ↔ u ^ 2 * v = 1 := by
  refine ⟨fun ⟨hv, hu⟩ => by rw [hu, doubleInv_mul_of_isUnit hv], fun huv => ?_⟩
  have hvu : v * u ^ 2 = 1 := by rwa [mul_comm]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨u ^ 2, hvu⟩, doubleInv_eq_of_mul_eq_one hvu⟩

/-- **Theorem 3.1 (canonical curve form)**: any split-holomorphic solution `z` to `(3.3)`
transforms a Weierstrass curve generated by `(f, g)` into a canonical Weierstrass curve
generated by `g ∘ z`. -/
theorem theorem_3_1_canonical_curve {U V : Set Double} {Ψ : Double → Fin 3 → Double}
    {f g g' z z' : Double → Double} (hΨ : IsWeierstrassCurveOn U Ψ f g)
    (hUV : ∀ w ∈ V, z w ∈ U) (hz : ∀ w ∈ V, HasSplitDerivAt z (z' w) w)
    (hg : ∀ u ∈ U, HasSplitDerivAt g (g' u) u)
    (hode : ∀ w ∈ V, (z' w) ^ 2 * (f (z w) * g' (z w)) = 1) :
    IsCanonicalWeierstrassCurveOn V (Ψ ∘ z) (g ∘ z) (fun w => g' (z w) * z' w) := by
  intro w hw
  have hzw : z w ∈ U := hUV w hw
  have hunit : IsUnit (g' (z w) * z' w) := isUnit_iff_exists_inv.mpr ⟨z' w * f (z w), by
    calc (g' (z w) * z' w) * (z' w * f (z w)) = (z' w) ^ 2 * (f (z w) * g' (z w)) := by ring
      _ = 1 := hode w hw⟩
  have hf_eq : f (z w) * z' w = doubleInv (g' (z w) * z' w) := doubleInv_eq_of_mul_eq_one (by
    calc (g' (z w) * z' w) * (f (z w) * z' w) = (z' w) ^ 2 * (f (z w) * g' (z w)) := by ring
      _ = 1 := hode w hw)
  refine ⟨(hg (z w) hzw).comp (hz w hw), hunit, fun i => ?_⟩
  have hid : weierstrassIntegrand (f (z w)) (g (z w)) i * z' w =
      canonicalIntegrand (g (z w)) (g' (z w) * z' w) i := by
    calc weierstrassIntegrand (f (z w)) (g (z w)) i * z' w
        = z' w * weierstrassIntegrand (f (z w)) (g (z w)) i := mul_comm _ _
      _ = weierstrassIntegrand (z' w * f (z w)) (g (z w)) i :=
          (weierstrassIntegrand_mul_left _ _ _ i).symm
      _ = canonicalIntegrand (g (z w)) (g' (z w) * z' w) i := by
          rw [mul_comm (z' w) (f (z w)), hf_eq]; rfl
  simpa only [Function.comp_apply, hid] using (hΨ (z w) hzw i).comp (hz w hw)

/-- **Theorem 3.1**: under the ODE `(3.3)`, `curveRePart (Ψ ∘ z)` is in
canonical negative-curvature parameters (`eq:principal`), `curveImPart (Ψ ∘ z)` is in canonical
positive-curvature parameters (`eq:asymptotic`), and the Gauss curvature formula holds. -/
theorem theorem_3_1 {U V : Set Double} {Ψ : Double → Fin 3 → Double}
    {f g g' z z' : Double → Double} {gt'' w : Double}
    (hΨ : IsWeierstrassCurveOn U Ψ f g) (hUV : ∀ t ∈ V, z t ∈ U)
    (hz : ∀ t ∈ V, HasSplitDerivAt z (z' t) t) (hg : ∀ u ∈ U, HasSplitDerivAt g (g' u) u)
    (hode : ∀ t ∈ V, (z' t) ^ 2 * (f (z t) * g' (z t)) = 1)
    (hV : IsOpen (doubleToPair '' V)) (hw : w ∈ V)
    (hgt'' : HasSplitDerivAt (fun t => g' (z t) * z' t) gt'' w)
    (hpos : 0 < doubleNorm (g' (z w) * z' w)) (hg1 : doubleNorm (g (z w)) ≠ 1) :
    IsCanonicalNegAt (curveRePart (Ψ ∘ z)) (doubleToPair w) ∧
    IsCanonicalPosAt (curveImPart (Ψ ∘ z)) (doubleToPair w) ∧
    gaussCurvature (curveRePart (Ψ ∘ z)) (doubleToPair w) =
      -16 * (doubleNorm (g' (z w) * z' w)) ^ 2 / (1 - doubleNorm (g (z w))) ^ 4 := by
  have hCan := theorem_3_1_canonical_curve hΨ hUV hz hg hode
  have hnhds := nhds_doubleToPair_of_isOpen hV hw
  exact ⟨isCanonicalNegAt_canonical_re hnhds hCan hgt'' hpos hg1,
    isCanonicalPosAt_canonical_im hnhds hCan hgt'' hpos hg1,
    gaussCurvature_canonical_re hnhds hCan hgt'' hg1⟩

/-- Sharpness counterexample for the positive-norm condition `0 < doubleNorm (g' (z w) * z' w)` in
`theorem_3_1`: for `enneperCurve` (`f = 1`, `g = id`, `g' = 1`) and `z(w) = j * w`, the ODE `(3.3)`
holds everywhere and `enneperCurve ∘ z` is a canonical Weierstrass curve, yet `doubleNorm j = -1`
forces `G = -1/4 < 0` on the real part and `E = -1/4 < 0` on the imaginary part at `(0, 0)`, so
neither surface is in canonical parameters. -/
theorem theorem_3_1_sign_counterexample :
    let z : Double → Double := fun w => j * w
    let z' : Double → Double := fun _ => j
    (∀ w : Double, HasSplitDerivAt z (z' w) w ∧ (z' w) ^ 2 * (1 * 1) = 1) ∧
    IsCanonicalWeierstrassCurveOn Set.univ (enneperCurve ∘ z) (id ∘ z) (fun _ => j) ∧
    fffG (curveRePart (enneperCurve ∘ z)) (0, 0) = -(1 / 4 : ℝ) ∧
    fffE (curveImPart (enneperCurve ∘ z)) (0, 0) = -(1 / 4 : ℝ) ∧
    ¬ IsCanonicalNegAt (curveRePart (enneperCurve ∘ z)) (0, 0) ∧
    ¬ IsCanonicalPosAt (curveImPart (enneperCurve ∘ z)) (0, 0) := by
  intro z z'
  have hz : ∀ w : Double, HasSplitDerivAt z (z' w) w := fun w => by
    simpa only [z, z', mul_one] using (hasSplitDerivAt_var w).const_mul j
  have hode : ∀ w : Double, (z' w) ^ 2 * (1 * 1) = 1 := fun _ => by
    simp only [z', j_sq, mul_one]
  have hinv1 : doubleInv (1 : Double) = 1 :=
    (doubleInv_eq_of_mul_eq_one (one_mul (1 : Double))).symm
  have hW : IsWeierstrassCurveOn Set.univ enneperCurve (fun _ => 1) id := fun u hu => by
    have h := (isCanonicalWeierstrassCurveOn_enneperCurve u hu).2.2
    change HasSplitCurveDerivAt enneperCurve (weierstrassIntegrand (doubleInv 1) (id u)) u at h
    rwa [hinv1] at h
  have hCan : IsCanonicalWeierstrassCurveOn Set.univ (enneperCurve ∘ z) (id ∘ z) (fun _ => j) := by
    have h := theorem_3_1_canonical_curve (V := Set.univ) hW (fun _ _ => Set.mem_univ _)
      (fun w _ => hz w) (fun u _ => hasSplitDerivAt_id u) (fun w _ => hode w)
    rwa [show (fun w : Double => (1 : Double) * z' w) = fun _ => j by
      funext _; simp only [z', one_mul]] at h
  have h0 : HasSplitCurveDerivAt (enneperCurve ∘ z)
      (weierstrassIntegrand (doubleInv j) (z 0)) 0 := (hCan 0 (Set.mem_univ 0)).2.2
  have hj_unit : IsUnit j := isUnit_iff_exists_inv.mpr ⟨j, j_mul_j⟩
  have hnorm_inv : doubleNorm (doubleInv j) = -1 := by
    rw [doubleNorm_doubleInv hj_unit, doubleNorm_j]; norm_num
  have hnorm0 : doubleNorm (z 0) = 0 := by simp [z, doubleNorm_def]
  have h0pair : doubleToPair (0 : Double) = (0, 0) := rfl
  have hG : fffG (curveRePart (enneperCurve ∘ z)) (0, 0) = -(1 / 4 : ℝ) := by
    have h := fffG_weierstrass_re h0
    rw [h0pair, hnorm_inv, hnorm0] at h
    linarith
  have hE : fffE (curveImPart (enneperCurve ∘ z)) (0, 0) = -(1 / 4 : ℝ) := by
    have h := fffE_weierstrass_im h0
    rw [h0pair, hnorm_inv, hnorm0] at h
    linarith
  refine ⟨fun w => ⟨hz w, hode w⟩, hCan, hG, hE, ?_, ?_⟩
  · intro hneg
    have hge : 0 ≤ fffG (curveRePart (enneperCurve ∘ z)) (0, 0) := by
      rw [hneg.2.2.1]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  · intro hpos
    have hge : 0 ≤ fffE (curveImPart (enneperCurve ∘ z)) (0, 0) := by
      rw [hpos.2.2.1]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith

/-! ### 2. Canonical parameter transformations (eq. 2.3) -/

/-- Forward invariance of canonical Weierstrass curves under the signed translations `(2.3)`
`w ↦ ε • w + C` with `ε = ±1`. -/
theorem canonical_param_transform_2_3_forward {U V : Set Double} {Φ : Double → Fin 3 → Double}
    {g g' : Double → Double} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (C : Double)
    (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g') (hUV : ∀ w ∈ V, ε • w + C ∈ U) :
    IsCanonicalWeierstrassCurveOn V (Φ ∘ fun w => ε • w + C) (g ∘ fun w => ε • w + C)
      (fun w => ε • g' (ε • w + C)) := by
  have hz : ∀ w ∈ V, HasSplitDerivAt (fun t => ε • t + C) (ε • (1 : Double)) w := fun w _ => by
    simpa only [add_zero] using ((hasSplitDerivAt_var w).smul ε).add (hasSplitDerivAt_const C w)
  have hode : ∀ w ∈ V,
      (ε • (1 : Double)) ^ 2 * (doubleInv (g' (ε • w + C)) * g' (ε • w + C)) = 1 := by
    intro w hw
    have hsq : (ε • (1 : Double)) ^ 2 = 1 := by
      rcases hε with rfl | rfl <;> simp [one_smul, neg_smul]
    rw [hsq, one_mul, doubleInv_mul_of_isUnit (hΦ _ (hUV w hw)).2.1]
  have hres := theorem_3_1_canonical_curve (fun u hu => (hΦ u hu).2.2) hUV hz
    (fun u hu => (hΦ u hu).1) hode
  rwa [show (fun w => g' (ε • w + C) * (ε • (1 : Double))) = fun w => ε • g' (ε • w + C) from
    funext fun w => by rw [mul_smul_comm, mul_one]] at hres

/-- A split-holomorphic transition `z` between two canonical curves satisfies `(z')^2 = 1`. -/
theorem canonical_param_ode_eq_one {U : Set Double} {Φ : Double → Fin 3 → Double}
    {g g' : Double → Double} {u z' : Double} (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g')
    (hu : u ∈ U) : z' ^ 2 * (doubleInv (g' u) * g' u) = 1 ↔ z' ^ 2 = 1 := by
  rw [doubleInv_mul_of_isUnit (hΦ u hu).2.1, mul_one]

/-- ODE helper for converse uniqueness `(2.3)`: on a convex set `S`, any continuous
split-holomorphic parameter transformation satisfying `(z')^2 = 1` and preserving timelike
orientation (`0 < doubleNorm (z')`) has the form `z(w) = ε • w + C` with `ε = ±1`. -/
theorem canonical_param_transform_2_3_ode_converse {S : Set (ℝ × ℝ)} {z z' : Double → Double}
    (hS : Convex ℝ S) (hz : ∀ p ∈ S, HasSplitDerivAt z (z' (doubleOfPair p)) (doubleOfPair p))
    (hode : ∀ p ∈ S, (z' (doubleOfPair p)) ^ 2 = 1)
    (hpos : ∀ p ∈ S, 0 < doubleNorm (z' (doubleOfPair p)))
    (hcont : ContinuousOn (fun p => doubleToPair (z' (doubleOfPair p))) S) :
    ∃ (ε : ℝ) (C : Double), (ε = 1 ∨ ε = -1) ∧
      ∀ p ∈ S, z (doubleOfPair p) = ε • doubleOfPair p + C := by
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hunit : ∀ p ∈ S, z' (doubleOfPair p) = 1 ∨ z' (doubleOfPair p) = -1 := fun p hp =>
      double_sq_eq_one_pos_norm (hode p hp) (hpos p hp)
    have hconst_re : ∀ p ∈ S, (z' (doubleOfPair p)).re = (z' (doubleOfPair p₀)).re := by
      intro p hp
      let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p₀ + t • p
      let f : ℝ → ℝ := fun t => (doubleToPair (z' (doubleOfPair (γ t)))).1
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht =>
        hS hp₀ hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
        continuous_fst.comp_continuousOn (hcont.comp (((continuous_const.sub
          continuous_id).smul continuous_const).add (continuous_id.smul
            continuous_const)).continuousOn hγ_mem)
      have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 1 ∨ f t = -1 := fun t ht => by
        rcases hunit (γ t) (hγ_mem t ht) with h1 | hm1
        · left; simp [f, h1, doubleToPair_eq, QuadraticAlgebra.re_one]
        · right; simp [f, hm1, doubleToPair_eq, QuadraticAlgebra.re_one]
      have hf0 : f 0 = (z' (doubleOfPair p₀)).re := by simp [f, γ, doubleToPair_eq]
      have hf1 : f 1 = (z' (doubleOfPair p)).re := by simp [f, γ, doubleToPair_eq]
      by_contra hne_re
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hzero : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
        rcases hval 0 ⟨le_rfl, zero_le_one⟩ with h0 | h0 <;>
          rcases hval 1 ⟨zero_le_one, le_rfl⟩ with h1 | h1
        · exact (hne_re (by rw [← hf1, ← hf0, h0, h1])).elim
        · exact intermediate_value_Icc' zero_le_one hf_cont (by rw [h0, h1]; exact h0_mem)
        · exact intermediate_value_Icc zero_le_one hf_cont (by rw [h0, h1]; exact h0_mem)
        · exact (hne_re (by rw [← hf1, ← hf0, h0, h1])).elim
      obtain ⟨t, ht, hft⟩ := hzero; rcases hval t ht with h1 | hm1 <;> linarith
    let ε : ℝ := (z' (doubleOfPair p₀)).re
    have hε : ε = 1 ∨ ε = -1 := by
      rcases hunit p₀ hp₀ with h1 | hm1
      · left; simp [ε, h1, QuadraticAlgebra.re_one]
      · right; simp [ε, hm1, QuadraticAlgebra.re_one]
    have hz'_eq : ∀ p ∈ S, z' (doubleOfPair p) = ε • (1 : Double) := fun p hp => by
      have hre := hconst_re p hp
      rcases hunit p hp with h1 | hm1
      · ext <;> simp [h1, ε, ← hre, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · ext <;> simp [hm1, ε, ← hre, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    let g : Double → Double := fun w => z w - ε • w
    have hg0 : ∀ p ∈ S, HasSplitDerivAt g 0 (doubleOfPair p) := fun p hp => by
      have hsub := (hz p hp).sub ((hasSplitDerivAt_var (doubleOfPair p)).smul ε)
      rwa [hz'_eq p hp, sub_self] at hsub
    refine ⟨ε, g (doubleOfPair p₀), hε, fun p hp => ?_⟩
    have hgp := HasSplitDerivAt.const_of_convex hS hg0 p hp p₀ hp₀
    change z (doubleOfPair p) - ε • doubleOfPair p = g (doubleOfPair p₀) at hgp
    rw [← hgp]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 0, Or.inl rfl, fun p hp => by simp [hne] at hp⟩

private theorem weierstrassIntegrand_eq_left {f₁ f₂ g : Double}
    (h0 : weierstrassIntegrand f₁ g 0 = weierstrassIntegrand f₂ g 0)
    (h1 : weierstrassIntegrand f₁ g 1 = weierstrassIntegrand f₂ g 1) : f₁ = f₂ := by
  have heq0 : f₁ * (1 + g ^ 2) = f₂ * (1 + g ^ 2) := by
    have h := congrArg (fun x : Double => (-2 : ℝ) • x) h0
    simpa [weierstrassIntegrand_eq, smul_smul] using h
  have heq1 : f₁ * (1 - g ^ 2) = f₂ * (1 - g ^ 2) := by
    have h := congrArg (fun x : Double => j * ((2 : ℝ) • x)) h1
    simp only [weierstrassIntegrand_eq, Matrix.cons_val_one, Matrix.cons_val_zero, smul_smul] at h
    norm_num at h
    have hj : ∀ x : Double, j * (j * x * (1 - g ^ 2)) = x * (1 - g ^ 2) := fun x => by
      rw [← mul_assoc, ← mul_assoc, j_mul_j, one_mul]
    simpa only [hj] using h
  have h2 : (2 : ℝ) • f₁ = (2 : ℝ) • f₂ := by
    have hsum := congrArg₂ (· + ·) heq0 heq1
    have hlin : ∀ x : Double, x * (1 + g ^ 2) + x * (1 - g ^ 2) = (2 : ℝ) • x := fun x => by
      rw [← mul_add, Algebra.smul_def, map_ofNat]; ring
    simpa only [hlin] using hsum
  have h := congrArg (fun x : Double => (1 / 2 : ℝ) • x) h2
  simpa [smul_smul] using h

private theorem doubleNorm_pos_of_isCanonicalNegAt {Φ : Double → Fin 3 → Double}
    {g g' u : Double} (hgu : IsUnit g')
    (hΦ : HasSplitCurveDerivAt Φ (canonicalIntegrand g g') u)
    (hCan : IsCanonicalNegAt (curveRePart Φ) (doubleToPair u)) : 0 < doubleNorm g' := by
  have hGpos : 0 < fffG (curveRePart Φ) (doubleToPair u) := by
    rw [hCan.2.2.1]; exact inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hCan.1))
  have hGeq : fffG (curveRePart Φ) (doubleToPair u) =
      (1 / 4 : ℝ) * doubleNorm (doubleInv g') * (1 - doubleNorm g) ^ 2 :=
    fffG_weierstrass_re hΦ
  have hinv_pos : 0 < doubleNorm (doubleInv g') := by
    by_contra hle; push Not at hle
    have : (1 / 4 : ℝ) * doubleNorm (doubleInv g') * (1 - doubleNorm g) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (1 - doubleNorm g)]
    linarith
  rw [doubleNorm_doubleInv hgu] at hinv_pos
  exact inv_pos.mp hinv_pos

/-- Converse geometric uniqueness `(2.3)` (lines 291–300 & 351): if `Φ` is a canonical Weierstrass
curve on `U` and `z : V → U` is a split-holomorphic reparametrization on a convex domain `V` such
that `Φ ∘ z` is again a canonical Weierstrass curve for `g ∘ z` and both real parts are in
canonical negative-curvature parameters, then `z(w) = ε • w + C` on `V` with `ε = ±1`. -/
theorem canonical_param_transform_2_3_converse {U V : Set Double} {Φ : Double → Fin 3 → Double}
    {g g' gt' z z' : Double → Double} (hV : Convex ℝ (doubleToPair '' V))
    (hΦ : IsCanonicalWeierstrassCurveOn U Φ g g') (hUV : ∀ w ∈ V, z w ∈ U)
    (hz : ∀ w ∈ V, HasSplitDerivAt z (z' w) w)
    (hcont : ContinuousOn (fun p => doubleToPair (z' (doubleOfPair p))) (doubleToPair '' V))
    (hΦz : IsCanonicalWeierstrassCurveOn V (Φ ∘ z) (g ∘ z) gt')
    (hCanU : ∀ u ∈ U, IsCanonicalNegAt (curveRePart Φ) (doubleToPair u))
    (hCanV : ∀ w ∈ V, IsCanonicalNegAt (curveRePart (Φ ∘ z)) (doubleToPair w)) :
    ∃ (ε : ℝ) (C : Double), (ε = 1 ∨ ε = -1) ∧ ∀ w ∈ V, z w = ε • w + C := by
  have hmem : ∀ p ∈ doubleToPair '' V, doubleOfPair p ∈ V := fun p ⟨v, hv, hvp⟩ => by
    simpa [← hvp] using hv
  have hstep : ∀ w ∈ V, (z' w) ^ 2 = 1 ∧ 0 < doubleNorm (z' w) := fun w hw => by
    have hu : z w ∈ U := hUV w hw
    obtain ⟨hg_u, hgu, hΦ_u⟩ := hΦ (z w) hu
    obtain ⟨hgz_w, hgtu, hΦz_w⟩ := hΦz w hw
    have hgt_eq : gt' w = g' (z w) * z' w := hgz_w.unique (hg_u.comp (hz w hw))
    have hcomp : ∀ i : Fin 3,
        weierstrassIntegrand (doubleInv (g' (z w)) * z' w) (g (z w)) i =
        weierstrassIntegrand (doubleInv (gt' w)) (g (z w)) i := fun i => by
      have hi := ((hΦ_u i).comp (hz w hw)).unique (hΦz_w i)
      calc weierstrassIntegrand (doubleInv (g' (z w)) * z' w) (g (z w)) i
          = z' w * weierstrassIntegrand (doubleInv (g' (z w))) (g (z w)) i := by
              rw [mul_comm (doubleInv (g' (z w))), weierstrassIntegrand_mul_left]
        _ = canonicalIntegrand (g (z w)) (g' (z w)) i * z' w := by rw [mul_comm]; rfl
        _ = weierstrassIntegrand (doubleInv (gt' w)) (g (z w)) i := hi
    have hinv_eq : doubleInv (g' (z w)) * z' w = doubleInv (gt' w) :=
      weierstrassIntegrand_eq_left (hcomp 0) (hcomp 1)
    have hode : (z' w) ^ 2 = 1 := by
      calc (z' w) ^ 2 = (doubleInv (g' (z w)) * g' (z w)) * (z' w) ^ 2 := by
            rw [doubleInv_mul_of_isUnit hgu, one_mul]
        _ = (doubleInv (g' (z w)) * z' w) * (g' (z w) * z' w) := by ring
        _ = doubleInv (gt' w) * gt' w := by rw [hinv_eq, ← hgt_eq]
        _ = 1 := doubleInv_mul_of_isUnit hgtu
    have hpos_g' : 0 < doubleNorm (g' (z w)) :=
      doubleNorm_pos_of_isCanonicalNegAt hgu hΦ_u (hCanU (z w) hu)
    have hpos_gt' : 0 < doubleNorm (gt' w) :=
      doubleNorm_pos_of_isCanonicalNegAt hgtu hΦz_w (hCanV w hw)
    rw [hgt_eq, doubleNorm_mul] at hpos_gt'
    exact ⟨hode, pos_of_mul_pos_right hpos_gt' hpos_g'.le⟩
  obtain ⟨ε, C, hε, hform⟩ := canonical_param_transform_2_3_ode_converse hV
    (fun p hp => hz (doubleOfPair p) (hmem p hp))
    (fun p hp => (hstep (doubleOfPair p) (hmem p hp)).1)
    (fun p hp => (hstep (doubleOfPair p) (hmem p hp)).2) hcont
  exact ⟨ε, C, hε, fun w hw => by simpa using hform (doubleToPair w) ⟨w, hw, rfl⟩⟩

/-! ### 3. Corollary 3.3: Minimal surfaces from linear Weierstrass data `(a, b z + c)` -/

/-- Explicit Weierstrass curve for linear data `f(z) = a`, `g(z) = b * z + c`. -/
@[expose] noncomputable def linearWeierstrassCurve (a b c : Double) (z : Double) :
    Fin 3 → Double :=
  ![(-(1 / 2 : ℝ)) • (a * (z + (1 / 3 : ℝ) • (b ^ 2 * z ^ 3) + b * c * z ^ 2 + c ^ 2 * z)),
    (1 / 2 : ℝ) • (j * a * (z - ((1 / 3 : ℝ) • (b ^ 2 * z ^ 3) + b * c * z ^ 2 + c ^ 2 * z))),
    a * ((1 / 2 : ℝ) • (b * z ^ 2) + c * z)]

@[simp] theorem linearWeierstrassCurve_apply (a b c z : Double) :
    linearWeierstrassCurve a b c z =
      ![(-(1 / 2 : ℝ)) • (a * (z + (1 / 3 : ℝ) • (b ^ 2 * z ^ 3) + b * c * z ^ 2 + c ^ 2 * z)),
        (1 / 2 : ℝ) • (j * a * (z - ((1 / 3 : ℝ) • (b ^ 2 * z ^ 3) + b * c * z ^ 2 + c ^ 2 * z))),
        a * ((1 / 2 : ℝ) • (b * z ^ 2) + c * z)] := rfl

/-- The explicit curve `linearWeierstrassCurve a b c` is a Weierstrass curve on all of
$\mathbb{D}$ generated by `f(z) = a` and `g(z) = b * z + c`. -/
theorem isWeierstrassCurveOn_linearWeierstrassCurve (a b c : Double) :
    IsWeierstrassCurveOn Set.univ (linearWeierstrassCurve a b c)
      (fun _ => a) (fun z => b * z + c) := by
  intro z _ i
  have hid := hasSplitDerivAt_var z
  have hz2 : HasSplitDerivAt (fun w => w ^ 2) ((2 : ℝ) • z) z := by simpa using hid.pow 2
  have hz3 : HasSplitDerivAt (fun w => w ^ 3) ((3 : ℝ) • z ^ 2) z := by simpa using hid.pow 3
  have hpoly : HasSplitDerivAt
      (fun w => (1 / 3 : ℝ) • (b ^ 2 * w ^ 3) + b * c * w ^ 2 + c ^ 2 * w)
      (b ^ 2 * z ^ 2 + (2 : ℝ) • (b * c * z) + c ^ 2) z := by
    have h1 := (hz3.const_mul (b ^ 2)).smul (1 / 3 : ℝ)
    have h2 := hz2.const_mul (b * c); have h3 := hid.const_mul (c ^ 2)
    rw [show (1 / 3 : ℝ) • (b ^ 2 * (3 : ℝ) • z ^ 2) = b ^ 2 * z ^ 2 by
      rw [mul_smul_comm, smul_smul]; norm_num] at h1
    rw [show b * c * (2 : ℝ) • z = (2 : ℝ) • (b * c * z) by rw [mul_smul_comm]] at h2
    rw [mul_one] at h3; exact (h1.add h2).add h3
  fin_cases i
  · convert ((hid.add hpoly).const_mul a).smul (-(1 / 2 : ℝ)) using 1
    · funext w; simp [linearWeierstrassCurve, add_assoc]
    · change weierstrassIntegrand a (b * z + c) 0 = _
      rw [weierstrassIntegrand_eq]; simp [Algebra.smul_def, map_ofNat]; ring
  · convert (((hid.sub hpoly).const_mul a).const_mul j).smul (1 / 2 : ℝ) using 1
    · funext w; simp [linearWeierstrassCurve, mul_assoc]
    · change weierstrassIntegrand a (b * z + c) 1 = _
      rw [weierstrassIntegrand_eq]; simp [Algebra.smul_def, map_ofNat]; ring
  · have h2 := (hz2.const_mul b).smul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • (b * (2 : ℝ) • z) = b * z by
      rw [mul_smul_comm, smul_smul]; norm_num] at h2
    have hc' := hid.const_mul c; rw [mul_one] at hc'
    exact (h2.add hc').const_mul a

private noncomputable def boostMatrix (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![Real.cosh φ, Real.sinh φ, 0], ![Real.sinh φ, Real.cosh φ, 0], ![0, 0, 1]]

private theorem isSO12_boostMatrix (φ : ℝ) : IsSO12 (boostMatrix φ) := by
  have hsq : Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq φ
  refine ⟨?_, ?_⟩
  · change (boostMatrix φ).transpose * lorentzJ * boostMatrix φ = lorentzJ
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzJ_eq, Matrix.diagonal_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [boostMatrix] <;> linarith [hsq]
  · rw [Matrix.det_fin_three]; simp [boostMatrix]; linarith [hsq]

private theorem isO12_smul_sign {s : ℝ} (hs : s = 1 ∨ s = -1)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsO12 B) : IsO12 (s • B) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  change (s • B).transpose * lorentzJ * (s • B) = lorentzJ
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hs2,
    one_smul]
  exact hB

private noncomputable def matMulDoubleVec (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → Double) : Fin 3 → Double :=
  fun i => ∑ k : Fin 3, A i k • v k

private theorem hasSplitCurveDerivAt_matMulDoubleVec {A : Matrix (Fin 3) (Fin 3) ℝ}
    {Φ : Double → Fin 3 → Double} {Φ' : Fin 3 → Double} {z : Double}
    (hΦ : HasSplitCurveDerivAt Φ Φ' z) :
    HasSplitCurveDerivAt (fun w => matMulDoubleVec A (Φ w)) (matMulDoubleVec A Φ') z := fun i => by
  simp only [matMulDoubleVec, Fin.sum_univ_three]
  exact (((hΦ 0).smul (A i 0)).add ((hΦ 1).smul (A i 1))).add ((hΦ 2).smul (A i 2))

private theorem matMulDoubleVec_boost_weierstrass (t : ℝ) (b u : Double) :
    matMulDoubleVec (boostMatrix (-t / 2))
      (weierstrassIntegrand (doubleExpJ (t / 2) * b) (doubleExpJ (t / 2) * u)) =
    weierstrassIntegrand (doubleExpJ t * b) u := by
  let α := doubleExpJ (t / 2); let C := Real.cosh (t / 2) • (1 : Double)
  let S := Real.sinh (t / 2) • (1 : Double)
  have h1 : C + j * S = α := by
    ext <;> simp [C, S, α, doubleExpJ_eq, j_eq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h2 : C - j * S = doubleExpJ (-t / 2) := by
    ext <;> simp [C, S, doubleExpJ_eq, j_eq, neg_div, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
  have hα2 : α * α = doubleExpJ t := by rw [← doubleExpJ_add]; congr 1; ring
  have hα_cancel : doubleExpJ (-t / 2) * α = 1 := by
    rw [← doubleExpJ_add, neg_div, neg_add_cancel, doubleExpJ_zero]
  have hsmul : ∀ (r : ℝ) (x : Double), r • x = (r • (1 : Double)) * x := fun r x => by
    rw [smul_mul_assoc, one_mul]
  rw [weierstrassIntegrand_eq, weierstrassIntegrand_eq]; funext i; fin_cases i
  · simp only [matMulDoubleVec, boostMatrix, Fin.sum_univ_three, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_smul, add_zero, neg_div, Real.cosh_neg, Real.sinh_neg]
    have hsplit : (Real.cosh (t / 2) • (-(1 / 2 : ℝ)) • (α * b * (1 + (α * u) ^ 2)) +
        (-Real.sinh (t / 2)) • (1 / 2 : ℝ) • (j * (α * b) * (1 - (α * u) ^ 2))) =
        (-(1 / 2 : ℝ)) • (b * (((C + j * S) * α) + ((C - j * S) * α) * (α * α) * u ^ 2)) := by
      rw [hsmul (Real.cosh (t / 2)), hsmul (-Real.sinh (t / 2)), neg_smul]
      simp only [← show Real.cosh (t / 2) • (1 : Double) = C from rfl,
        ← show Real.sinh (t / 2) • (1 : Double) = S from rfl, Algebra.smul_def, map_neg]; ring
    rw [hsplit, h1, h2, hα2, hα_cancel, one_mul]; ring
  · simp only [matMulDoubleVec, boostMatrix, Fin.sum_univ_three, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_smul, add_zero, neg_div, Real.cosh_neg, Real.sinh_neg]
    have hsplit : ((-Real.sinh (t / 2)) • (-(1 / 2 : ℝ)) • (α * b * (1 + (α * u) ^ 2)) +
        Real.cosh (t / 2) • (1 / 2 : ℝ) • (j * (α * b) * (1 - (α * u) ^ 2))) =
        (1 / 2 : ℝ) • (j * b * (((C + j * S) * α) - ((C - j * S) * α) * (α * α) * u ^ 2)) := by
      rw [hsmul (Real.cosh (t / 2)), hsmul (-Real.sinh (t / 2)), neg_smul]
      simp only [← show Real.cosh (t / 2) • (1 : Double) = C from rfl,
        ← show Real.sinh (t / 2) • (1 : Double) = S from rfl, Algebra.smul_def, map_neg]
      linear_combination -(algebraMap ℝ Double (1 / 2 : ℝ) *
        algebraMap ℝ Double (Real.sinh (t / 2)) * α * b * (1 + α ^ 2 * u ^ 2)) * j_sq
    rw [hsplit, h1, h2, hα2, hα_cancel, one_mul]; ring
  · simp only [matMulDoubleVec, boostMatrix, Fin.sum_univ_three, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons, zero_smul, zero_add, one_smul]
    calc α * b * (α * u) = (α * α) * b * u := by ring
      _ = doubleExpJ t * b * u := by rw [hα2]

private theorem linearWeierstrass_eq_enneper_shift (b c τ : Double) (r t s : ℝ) :
    let a := (r * s) • (τ * doubleExpJ t * b)
    let μ := doubleExpJ (t / 2) * b; let d := doubleExpJ (t / 2) * c
    let A := s • boostMatrix (-t / 2)
    let Φ (z : Double) : Fin 3 → Double :=
      r • matMulDoubleVec A (fun k => τ * enneperCurve (μ * z + d) k)
    ∀ z : Double, linearWeierstrassCurve a b c z =
      Φ z + (linearWeierstrassCurve a b c 0 - Φ 0) := by
  intro a μ d A Φ z
  have hdiff : ∀ w : Double,
      HasSplitCurveDerivAt (fun x => linearWeierstrassCurve a b c x - Φ x) 0 w := fun w => by
    have hL := isWeierstrassCurveOn_linearWeierstrassCurve a b c w (Set.mem_univ w)
    have hψ : HasSplitDerivAt (fun x => μ * x + d) μ w := by
      simpa using ((hasSplitDerivAt_var w).const_mul μ).add (hasSplitDerivAt_const d w)
    have hE := (isCanonicalWeierstrassCurveOn_enneperCurve (μ * w + d) (Set.mem_univ _)).2.2
    have hEcomp : HasSplitCurveDerivAt (fun x => enneperCurve (μ * x + d))
        (fun k => weierstrassIntegrand (doubleInv 1) (μ * w + d) k * μ) w := fun k => by
      change HasSplitDerivAt (fun x => enneperCurve (μ * x + d) k)
        (canonicalIntegrand (id (μ * w + d)) 1 k * μ) w
      simpa only [Function.comp_apply] using (hE k).comp (f := fun x => μ * x + d) hψ
    have hEsimp : (fun k => weierstrassIntegrand (doubleInv 1) (μ * w + d) k * μ) =
        weierstrassIntegrand μ (doubleExpJ (t / 2) * (b * w + c)) := by
      funext k
      have hinv1 : doubleInv 1 = 1 := (doubleInv_eq_of_mul_eq_one (one_mul (1 : Double))).symm
      rw [hinv1, mul_comm, ← weierstrassIntegrand_mul_left, mul_one,
        show μ * w + d = doubleExpJ (t / 2) * (b * w + c) by dsimp [μ, d]; ring]
    rw [hEsimp] at hEcomp
    have hτ : HasSplitCurveDerivAt (fun x k => τ * enneperCurve (μ * x + d) k)
        (fun k => τ * weierstrassIntegrand (doubleExpJ (t / 2) * b)
          (doubleExpJ (t / 2) * (b * w + c)) k) w := fun k => (hEcomp k).const_mul τ
    have hΦ' : HasSplitCurveDerivAt Φ (r • matMulDoubleVec A (fun k =>
        τ * weierstrassIntegrand (doubleExpJ (t / 2) * b)
          (doubleExpJ (t / 2) * (b * w + c)) k)) w :=
      fun i => ((hasSplitCurveDerivAt_matMulDoubleVec (A := A) hτ) i).smul r
    have hΦ_eq : r • matMulDoubleVec A (fun k => τ * weierstrassIntegrand (doubleExpJ (t / 2) * b)
        (doubleExpJ (t / 2) * (b * w + c)) k) = weierstrassIntegrand a (b * w + c) := by
      funext k
      have hsm : matMulDoubleVec (s • boostMatrix (-t / 2)) (fun k => τ * weierstrassIntegrand
          (doubleExpJ (t / 2) * b) (doubleExpJ (t / 2) * (b * w + c)) k) k =
          (s • τ) * matMulDoubleVec (boostMatrix (-t / 2)) (weierstrassIntegrand
            (doubleExpJ (t / 2) * b) (doubleExpJ (t / 2) * (b * w + c))) k := by
        simp only [matMulDoubleVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
          Algebra.smul_def, map_mul]; ring
      dsimp only [Pi.smul_apply]
      rw [show A = s • boostMatrix (-t / 2) from rfl, hsm, matMulDoubleVec_boost_weierstrass,
        ← weierstrassIntegrand_mul_left, weierstrassIntegrand_smul,
        show r • ((s • τ) * (doubleExpJ t * b)) = a by
          dsimp [a]; simp only [Algebra.smul_def, map_mul]; ring]
    intro i; have hsub := (hL i).sub (hΦ' i); rwa [hΦ_eq, sub_self] at hsub
  funext i
  have hc' : linearWeierstrassCurve a b c z i - Φ z i =
      linearWeierstrassCurve a b c 0 i - Φ 0 i := by
    simpa [doubleOfPair_eq, doubleToPair_eq] using
      HasSplitDerivAt.const_of_convex convex_univ (fun p _ => hdiff (doubleOfPair p) i)
        (doubleToPair z) (Set.mem_univ _) (0, 0) (Set.mem_univ _)
  simp only [Pi.add_apply, Pi.sub_apply]; rw [sub_eq_iff_eq_add] at hc'; rw [hc', add_comm]

private theorem curveRePart_r_mul_matMulDoubleVec (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (Φ : Double → Fin 3 → Double) (p : ℝ × ℝ) :
    curveRePart (fun w => r • matMulDoubleVec A (Φ w)) p =
      r • A.mulVec (curveRePart Φ p) := by
  ext i
  simp only [curveRePart_eq, matMulDoubleVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add]

private theorem corollary_3_3_core {a b c τ : Double} {r t s : ℝ} (hb : IsUnit b)
    (hr : 0 < r) (hs : s = 1 ∨ s = -1) (ha_eq : a = (r * s) • (τ * doubleExpJ t * b)) :
    let μ := doubleExpJ (t / 2) * b; let d := doubleExpJ (t / 2) * c
    let A := s • boostMatrix (-t / 2)
    0 < r ∧ IsO12 A ∧ IsUnit μ ∧
      ∀ p : ℝ × ℝ, curveRePart (linearWeierstrassCurve a b c) p =
        r • A.mulVec (curveRePart (fun w k => τ * enneperCurve (μ * w + d) k) p) +
          (curveRePart (linearWeierstrassCurve a b c) (0, 0) -
            r • A.mulVec (curveRePart (fun w k => τ * enneperCurve (μ * w + d) k) (0, 0))) := by
  have hbn : doubleNorm b ≠ 0 := (isUnit_iff_doubleNorm_ne_zero b).mp hb
  let μ := doubleExpJ (t / 2) * b; let d := doubleExpJ (t / 2) * c
  let A := s • boostMatrix (-t / 2)
  have hμ : IsUnit μ := by
    rw [isUnit_iff_doubleNorm_ne_zero, doubleNorm_mul, doubleNorm_doubleExpJ, one_mul]; exact hbn
  refine ⟨hr, isO12_smul_sign hs (isSO12_boostMatrix (-t / 2)).1, hμ, fun p => ?_⟩
  let Φ (z : Double) : Fin 3 → Double :=
    r • matMulDoubleVec A (fun k => τ * enneperCurve (μ * z + d) k)
  have hcurve : linearWeierstrassCurve a b c (doubleOfPair p) =
      Φ (doubleOfPair p) + (linearWeierstrassCurve a b c 0 - Φ 0) := by
    simpa only [← ha_eq] using linearWeierstrass_eq_enneper_shift b c τ r t s (doubleOfPair p)
  have hre : curveRePart (linearWeierstrassCurve a b c) p = curveRePart Φ p +
      (curveRePart (linearWeierstrassCurve a b c) (0, 0) - curveRePart Φ (0, 0)) := by
    ext i
    have hi := congrArg QuadraticAlgebra.re (congrFun hcurve i)
    change (linearWeierstrassCurve a b c (doubleOfPair p) i).re =
      (Φ (doubleOfPair p) i).re + ((linearWeierstrassCurve a b c 0 i).re - (Φ 0 i).re)
    rw [hi]
    simp only [Pi.add_apply, Pi.sub_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub]
  rw [hre, curveRePart_r_mul_matMulDoubleVec r A _ p,
    curveRePart_r_mul_matMulDoubleVec r A _ (0, 0)]

private theorem quotient_norm_sign {a b : Double} (hab : doubleNorm (a * b) ≠ 0) :
    IsUnit b ∧ doubleNorm (a * doubleInv b) = doubleNorm (a * b) / doubleNorm b ^ 2 := by
  have hbn : doubleNorm b ≠ 0 := by rw [doubleNorm_mul] at hab; exact right_ne_zero_of_mul hab
  have hb : IsUnit b := (isUnit_iff_doubleNorm_ne_zero b).mpr hbn
  refine ⟨hb, ?_⟩
  rw [doubleNorm_mul, doubleNorm_doubleInv hb, doubleNorm_mul]; field_simp

/-- **Corollary 3.3 (positive-norm case)**: if `0 < doubleNorm (a * b)`, the minimal timelike
surface generated by `f(z) = a`, `g(z) = b * z + c` is homothetic and `O(1,2)`-congruent via a
global split-affine reparametrization to `enneperNeg`. -/
theorem corollary_3_3_pos {a b c : Double} (hab : 0 < doubleNorm (a * b)) :
    ∃ (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Vec3) (μ d : Double),
      0 < r ∧ IsO12 A ∧ IsUnit μ ∧
      ∀ p : ℝ × ℝ, curveRePart (linearWeierstrassCurve a b c) p =
        r • A.mulVec (enneperNeg (doubleToPair (μ * doubleOfPair p + d))) + v₀ := by
  obtain ⟨hb, hqn⟩ := quotient_norm_sign hab.ne'
  have hq : 0 < doubleNorm (a * doubleInv b) := by
    rw [hqn]; exact div_pos hab (sq_pos_of_ne_zero ((isUnit_iff_doubleNorm_ne_zero b).mp hb))
  obtain ⟨r, t, σ, hr, hσ, heq⟩ := double_unit_polar_pos hq
  let s : ℝ := if σ = 1 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : σ = 1 <;> simp [s, h]
  have hσ_eq : σ = s • (1 : Double) := by
    rcases hσ with rfl | rfl <;> simp [s, one_smul, neg_smul]
  have ha_eq : a = (r * s) • ((1 : Double) * doubleExpJ t * b) := by
    calc a = (a * doubleInv b) * b := by rw [mul_assoc, doubleInv_mul_of_isUnit hb, mul_one]
      _ = (r • (σ * doubleExpJ t)) * b := by rw [heq]
      _ = (r * s) • ((1 : Double) * doubleExpJ t * b) := by
          rw [hσ_eq]; simp only [Algebra.smul_def, map_mul]; ring
  obtain ⟨hr', hA, hμ, hmain⟩ := corollary_3_3_core (c := c) hb hr hs ha_eq
  let A := s • boostMatrix (-t / 2); let μ := doubleExpJ (t / 2) * b
  let d := doubleExpJ (t / 2) * c
  have hre_eq : ∀ q : ℝ × ℝ, curveRePart (fun w k => (1 : Double) * enneperCurve (μ * w + d) k) q =
      enneperNeg (doubleToPair (μ * doubleOfPair q + d)) := fun q => by
    rw [← curveRePart_enneperCurve]; ext i; simp [curveRePart_eq]
  refine ⟨r, A, curveRePart (linearWeierstrassCurve a b c) (0, 0) -
      r • A.mulVec (enneperNeg (doubleToPair d)), μ, d, hr', hA, hμ, fun p => ?_⟩
  have hp := hmain p; dsimp only [A, μ, d]
  rw [hp, hre_eq p, hre_eq (0, 0), show μ * doubleOfPair (0, 0) + d = d by
    simp [doubleOfPair_eq]]

/-- **Corollary 3.3 (negative-norm case)**: if `doubleNorm (a * b) < 0`, the minimal timelike
surface generated by `f(z) = a`, `g(z) = b * z + c` is homothetic and `O(1,2)`-congruent via a
global split-affine reparametrization to `enneperPos`. -/
theorem corollary_3_3_neg {a b c : Double} (hab : doubleNorm (a * b) < 0) :
    ∃ (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Vec3) (μ d : Double),
      0 < r ∧ IsO12 A ∧ IsUnit μ ∧
      ∀ p : ℝ × ℝ, curveRePart (linearWeierstrassCurve a b c) p =
        r • A.mulVec (enneperPos (doubleToPair (μ * doubleOfPair p + d))) + v₀ := by
  obtain ⟨hb, hqn⟩ := quotient_norm_sign hab.ne
  have hq : doubleNorm (a * doubleInv b) < 0 := by
    rw [hqn]
    exact div_neg_of_neg_of_pos hab (sq_pos_of_ne_zero ((isUnit_iff_doubleNorm_ne_zero b).mp hb))
  obtain ⟨r, t, σ, hr, hσ, heq⟩ := double_unit_polar_neg hq
  let s : ℝ := if σ = j then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : σ = j <;> simp [s, h]
  have hσ_eq : σ = s • j := by
    rcases hσ with rfl | rfl
    · simp [s]
    · have hjne : (-j : Double) ≠ j := fun h => by
        have him := congrArg QuadraticAlgebra.im h; simp [j_eq] at him; norm_num at him
      simp [s, hjne]
  have ha_eq : a = (r * s) • (j * doubleExpJ t * b) := by
    calc a = (a * doubleInv b) * b := by rw [mul_assoc, doubleInv_mul_of_isUnit hb, mul_one]
      _ = (r • (σ * doubleExpJ t)) * b := by rw [heq]
      _ = (r * s) • (j * doubleExpJ t * b) := by
          rw [hσ_eq]; simp only [Algebra.smul_def, map_mul]; ring
  obtain ⟨hr', hA, hμ, hmain⟩ := corollary_3_3_core (c := c) hb hr hs ha_eq
  let A := s • boostMatrix (-t / 2); let μ := doubleExpJ (t / 2) * b
  let d := doubleExpJ (t / 2) * c
  have him_eq : ∀ q : ℝ × ℝ, curveRePart (fun w k => j * enneperCurve (μ * w + d) k) q =
      enneperPos (doubleToPair (μ * doubleOfPair q + d)) := fun q => by
    rw [← curveImPart_enneperCurve]; ext i
    simp [curveRePart_eq, curveImPart_eq, j_eq, QuadraticAlgebra.re_mul]
  refine ⟨r, A, curveRePart (linearWeierstrassCurve a b c) (0, 0) -
      r • A.mulVec (enneperPos (doubleToPair d)), μ, d, hr', hA, hμ, fun p => ?_⟩
  have hp := hmain p; dsimp only [A, μ, d]
  rw [hp, him_eq p, him_eq (0, 0), show μ * doubleOfPair (0, 0) + d = d by
    simp [doubleOfPair_eq]]

/-- **Corollary 3.3** (`\label{T:3.3}`, lines 357–393): for all units `a, b : Double` and
`c : Double`, either `0 < doubleNorm (a * b)` and the real part of `linearWeierstrassCurve a b c`
coincides globally with `enneperNeg`, or `doubleNorm (a * b) < 0` and it coincides with
`enneperPos`, up to `O(1,2)` motion, translation, homothety, and split-affine reparametrization. -/
theorem corollary_3_3 {a b c : Double} (ha : IsUnit a) (hb : IsUnit b) :
    (0 < doubleNorm (a * b) ∧
      ∃ (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Vec3) (μ d : Double),
        0 < r ∧ IsO12 A ∧ IsUnit μ ∧
        ∀ p : ℝ × ℝ, curveRePart (linearWeierstrassCurve a b c) p =
          r • A.mulVec (enneperNeg (doubleToPair (μ * doubleOfPair p + d))) + v₀) ∨
    (doubleNorm (a * b) < 0 ∧
      ∃ (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : Vec3) (μ d : Double),
        0 < r ∧ IsO12 A ∧ IsUnit μ ∧
        ∀ p : ℝ × ℝ, curveRePart (linearWeierstrassCurve a b c) p =
          r • A.mulVec (enneperPos (doubleToPair (μ * doubleOfPair p + d))) + v₀) := by
  have hab : doubleNorm (a * b) ≠ 0 := by
    rw [doubleNorm_mul]
    exact mul_ne_zero ((isUnit_iff_doubleNorm_ne_zero a).mp ha)
      ((isUnit_iff_doubleNorm_ne_zero b).mp hb)
  rcases lt_or_gt_of_ne hab with hneg | hpos
  · exact Or.inr ⟨hneg, corollary_3_3_neg hneg⟩
  · exact Or.inl ⟨hpos, corollary_3_3_pos hpos⟩

private theorem isLocallyCongruent_of_affine_reparam {x y : ℝ × ℝ → Vec3}
    {r : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {v₀ : Vec3} {μ d : Double} {p₀ : ℝ × ℝ}
    (hr : 0 < r) (hA : IsO12 A) (hμ : IsUnit μ)
    (heq : ∀ p : ℝ × ℝ, x p = r • A.mulVec (y (doubleToPair (μ * doubleOfPair p + d))) + v₀) :
    IsLocallyCongruentUpToHomothetyAt x y p₀ (doubleToPair (μ * doubleOfPair p₀ + d)) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => doubleToPair (μ * doubleOfPair p + d)
  have hφ_lin : φ = fun p => doubleMulCLM μ p + doubleToPair d := by
    funext p; ext <;> simp [φ, doubleMulCLM_apply, doubleToPair_eq, doubleOfPair_eq,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  have hφ_fderiv : HasFDerivAt φ (doubleMulCLM μ) p₀ := by
    rw [hφ_lin]; simpa using (doubleMulCLM μ).hasFDerivAt.add_const (doubleToPair d)
  have hdet : (fderiv ℝ φ p₀ (1, 0)).1 * (fderiv ℝ φ p₀ (0, 1)).2 -
      (fderiv ℝ φ p₀ (1, 0)).2 * (fderiv ℝ φ p₀ (0, 1)).1 ≠ 0 := by
    rw [hφ_fderiv.fderiv]; simp only [doubleMulCLM_apply, mul_one, mul_zero, add_zero, zero_add]
    rw [← sq, ← sq, ← doubleNorm_def]; exact (isUnit_iff_doubleNorm_ne_zero μ).mp hμ
  exact ⟨r, A, v₀, φ, hr.ne', hA, rfl,
    by rw [hφ_lin]; exact (((doubleMulCLM μ).contDiff).add contDiff_const).contDiffAt,
    hdet, Filter.Eventually.of_forall heq⟩

/-- Local congruence form of Corollary 3.3 in terms of `IsLocallyCongruentUpToHomothetyAt`. -/
theorem corollary_3_3_locally_congruent {a b c : Double} (ha : IsUnit a) (hb : IsUnit b)
    (p₀ : ℝ × ℝ) :
    (0 < doubleNorm (a * b) ∧ ∃ q₀ : ℝ × ℝ,
      IsLocallyCongruentUpToHomothetyAt (curveRePart (linearWeierstrassCurve a b c))
        enneperNeg p₀ q₀) ∨
    (doubleNorm (a * b) < 0 ∧ ∃ q₀ : ℝ × ℝ,
      IsLocallyCongruentUpToHomothetyAt (curveRePart (linearWeierstrassCurve a b c))
        enneperPos p₀ q₀) := by
  rcases corollary_3_3 (c := c) ha hb with
    ⟨hpos, r, A, v₀, μ, d, hr, hA, hμ, heq⟩ | ⟨hneg, r, A, v₀, μ, d, hr, hA, hμ, heq⟩
  · exact Or.inl ⟨hpos, _, isLocallyCongruent_of_affine_reparam hr hA hμ heq⟩
  · exact Or.inr ⟨hneg, _, isLocallyCongruent_of_affine_reparam hr hA hμ heq⟩

/-- Exact Gauss curvature of `curveRePart (linearWeierstrassCurve a b c)` at `z`. -/
theorem corollary_3_3_gaussCurvature {a b c z : Double} (ha : IsUnit a)
    (hz : doubleNorm (b * z + c) ≠ 1) :
    gaussCurvature (curveRePart (linearWeierstrassCurve a b c)) (doubleToPair z) =
      -16 * doubleNorm b / (doubleNorm a * (1 - doubleNorm (b * z + c)) ^ 4) := by
  have hg : HasSplitDerivAt (fun w => b * w + c) b z := by
    simpa only [mul_one, add_zero] using
      ((hasSplitDerivAt_var z).const_mul b).add (hasSplitDerivAt_const c z)
  exact gaussCurvature_weierstrass_re Filter.univ_mem
    (isWeierstrassCurveOn_linearWeierstrassCurve a b c) (hasSplitDerivAt_const a z) hg ha hz

/-- Gauss curvature of `curveRePart (linearWeierstrassCurve a b c)` in canonical rescaled
parameters `w = μ * z + d` matching Section 3 (line 377), where
`|b / a| = √(doubleNorm b / doubleNorm a)`. -/
theorem corollary_3_3_gaussCurvature_canonical {a b c : Double}
    (ha : IsUnit a) (hb : IsUnit b) (hab : 0 < doubleNorm (a * b)) :
    ∃ (μ d : Double), IsUnit μ ∧
      ∀ z : Double, let w := μ * z + d
      Real.sqrt (doubleNorm b / doubleNorm a) * doubleNorm w ≠ 1 →
      gaussCurvature (curveRePart (linearWeierstrassCurve a b c)) (doubleToPair z) =
        -16 * (doubleNorm b / doubleNorm a) /
          (1 - Real.sqrt (doubleNorm b / doubleNorm a) * (w.re ^ 2 - w.im ^ 2)) ^ 4 := by
  have han : doubleNorm a ≠ 0 := (isUnit_iff_doubleNorm_ne_zero a).mp ha
  have hbn : doubleNorm b ≠ 0 := (isUnit_iff_doubleNorm_ne_zero b).mp hb
  have hba_pos : 0 < doubleNorm b / doubleNorm a := by
    rw [show doubleNorm b / doubleNorm a = doubleNorm (a * b) / doubleNorm a ^ 2 by
      rw [doubleNorm_mul]; field_simp]
    exact div_pos hab (sq_pos_of_ne_zero han)
  let s : ℝ := Real.sqrt (doubleNorm a / doubleNorm b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by simpa using inv_pos.mpr hba_pos)
  let t : ℝ := Real.sqrt s
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have hprod : Real.sqrt (doubleNorm b / doubleNorm a) * t ^ 2 = 1 := by
    rw [Real.sq_sqrt hs_pos.le, show s = Real.sqrt (doubleNorm a / doubleNorm b) from rfl,
      ← Real.sqrt_mul hba_pos.le, div_mul_div_cancel₀ han, div_self hbn, Real.sqrt_one]
  refine ⟨t • b, t • c, ?_, fun z hw => ?_⟩
  · rw [isUnit_iff_doubleNorm_ne_zero, show doubleNorm (t • b) = t ^ 2 * doubleNorm b by
      simp [doubleNorm_def]; ring]
    exact mul_ne_zero (pow_ne_zero 2 ht_pos.ne') hbn
  · have hw_eq : doubleNorm (t • b * z + t • c) = t ^ 2 * doubleNorm (b * z + c) := by
      rw [show t • b * z + t • c = t • (b * z + c) by simp [smul_add]]; simp [doubleNorm_def]; ring
    have hnorm : doubleNorm (b * z + c) = Real.sqrt (doubleNorm b / doubleNorm a) *
        ((t • b * z + t • c).re ^ 2 - (t • b * z + t • c).im ^ 2) := by
      rw [← doubleNorm_def, hw_eq, ← mul_assoc, hprod, one_mul]
    rw [corollary_3_3_gaussCurvature ha (by rw [hnorm]; simpa [doubleNorm_def] using hw), hnorm]
    field_simp

/-- Zero-divisor degeneracy warning for Corollary 3.3: `a ≠ 0`, `b ≠ 0`, `a * b ≠ 0` is
insufficient in $\mathbb{D}$ when `a` and `b` are zero divisors (`1 + j`). -/
theorem corollary_3_3_zeroDivisor_degenerate :
    let a : Double := ⟨1, 1⟩; let b : Double := ⟨1, 1⟩; let c : Double := 0
    a ≠ 0 ∧ b ≠ 0 ∧ a * b ≠ 0 ∧
      ∀ p : ℝ × ℝ,
        fffE (curveRePart (linearWeierstrassCurve a b c)) p = 0 ∧
        fffF (curveRePart (linearWeierstrassCurve a b c)) p = 0 ∧
        fffG (curveRePart (linearWeierstrassCurve a b c)) p = 0 ∧
        ¬ IsTimelikeAt (curveRePart (linearWeierstrassCurve a b c)) p := by
  intro a b c
  have ha0 : a ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp [a] at this
  have hab0 : a * b ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp [a, b] at this
  refine ⟨ha0, ha0, hab0, fun p => ?_⟩
  have hΨ := isWeierstrassCurveOn_linearWeierstrassCurve a b c (doubleOfPair p) (Set.mem_univ _)
  have hda : doubleNorm a = 0 := by simp [doubleNorm_def, a]
  have hE : fffE (curveRePart (linearWeierstrassCurve a b c)) p = 0 := by
    simpa [hda] using fffE_weierstrass_re hΨ
  have hF : fffF (curveRePart (linearWeierstrassCurve a b c)) p = 0 := by
    simpa using fffF_weierstrass_re hΨ
  have hG : fffG (curveRePart (linearWeierstrassCurve a b c)) p = 0 := by
    simpa [hda] using fffG_weierstrass_re hΨ
  exact ⟨hE, hF, hG, by rw [isTimelikeAt_iff, hE, hF, hG]; norm_num⟩

/-- Sharpness witness for `IsUnit b` in Corollary 3.3: when `a = 1` is a unit, `b = 1 + j` is a
nonzero zero divisor, and `c = 0`, we have `a * b ≠ 0` and the surface is everywhere a regular
timelike isothermal minimal surface, yet it is flat (`gaussCurvature = 0`) and hence not locally
congruent up to homothety to either Enneper surface. -/
theorem corollary_3_3_planar_zeroDivisor :
    let a : Double := (1 : Double); let b : Double := ⟨1, 1⟩; let c : Double := (0 : Double)
    IsUnit a ∧ b ≠ 0 ∧ a * b ≠ 0 ∧
      ∀ p : ℝ × ℝ,
        IsTimelikeAt (curveRePart (linearWeierstrassCurve a b c)) p ∧
        IsIsothermalAt (curveRePart (linearWeierstrassCurve a b c)) p ∧
        IsMinimalAt (curveRePart (linearWeierstrassCurve a b c)) p ∧
        gaussCurvature (curveRePart (linearWeierstrassCurve a b c)) p = 0 := by
  intro a b c
  have hb0 : b ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp [b] at this
  have hab0 : a * b ≠ 0 := by simpa [a] using hb0
  have hdb : doubleNorm b = 0 := by simp [doubleNorm_def, b]
  refine ⟨isUnit_one, hb0, hab0, fun p => ?_⟩
  let z : Double := doubleOfPair p
  have hW := isWeierstrassCurveOn_linearWeierstrassCurve a b c
  have hg : HasSplitDerivAt (fun w => b * w + c) b z := by
    simpa only [mul_one, add_zero] using
      ((hasSplitDerivAt_var z).const_mul b).add (hasSplitDerivAt_const c z)
  have hnorm : doubleNorm (b * z + c) ≠ 1 := by
    rw [show b * z + c = b * z by simp [c], doubleNorm_mul, hdb, zero_mul]; norm_num
  have hT : IsTimelikeAt (curveRePart (linearWeierstrassCurve a b c)) p := by
    simpa [z] using isTimelikeAt_weierstrass_re (hW z (Set.mem_univ z)) isUnit_one hnorm
  have hI : IsIsothermalAt (curveRePart (linearWeierstrassCurve a b c)) p := by
    simpa [z] using isIsothermalAt_weierstrass_re (hW z (Set.mem_univ z))
  have hM : IsMinimalAt (curveRePart (linearWeierstrassCurve a b c)) p := by
    simpa [z] using isMinimalAt_weierstrass_re Filter.univ_mem hW
      (hasSplitDerivAt_const a z) hg isUnit_one hnorm
  have hK : gaussCurvature (curveRePart (linearWeierstrassCurve a b c)) p = 0 := by
    have h := corollary_3_3_gaussCurvature (a := a) (b := b) (c := c) (z := z) isUnit_one hnorm
    simpa [z, hdb] using h
  exact ⟨hT, hI, hM, hK⟩

/-! ### 4. Forward direction of Theorem A (Section 2, lines 275–285) -/

private theorem gaussCurvature_enneperNeg_eq {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    gaussCurvature enneperNeg q = -16 / (1 - (q.1 ^ 2 - q.2 ^ 2)) ^ 4 := by
  have hg1 : doubleNorm (id (doubleOfPair q)) ≠ 1 := by
    simpa [doubleNorm_def, doubleOfPair_eq] using hq
  have h := gaussCurvature_canonical_re Filter.univ_mem isCanonicalWeierstrassCurveOn_enneperCurve
    (hasSplitDerivAt_const 1 _) hg1
  simp only [curveRePart_enneperCurve, doubleToPair_doubleOfPair, doubleNorm_one, one_pow,
    mul_one, id_eq] at h
  simpa [doubleNorm_def, doubleOfPair_eq] using h

private theorem sqrt_neg_gaussCurvature_enneperNeg {q : ℝ × ℝ} (hq : q.1 ^ 2 - q.2 ^ 2 ≠ 1) :
    Real.sqrt (-gaussCurvature enneperNeg q) = 4 / (1 - (q.1 ^ 2 - q.2 ^ 2)) ^ 2 := by
  rw [gaussCurvature_enneperNeg_eq hq]
  have hne : 1 - (q.1 ^ 2 - q.2 ^ 2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [show -(-16 / (1 - (q.1 ^ 2 - q.2 ^ 2)) ^ 4) = (4 / (1 - (q.1 ^ 2 - q.2 ^ 2)) ^ 2) ^ 2 by
    field_simp; ring, Real.sqrt_sq (by positivity)]

/-- **Theorem A (forward direction for `enneperNeg`)**: on `{q | q.1 ^ 2 - q.2 ^ 2 ≠ 1}`,
`L(q) = log √(-K(q))` satisfies the hyperbolic Liouville equation `L_{uu} - L_{vv} = 2 √(-K)`. -/
theorem theorem_A_forward_enneperNeg {p : ℝ × ℝ} (hp : p.1 ^ 2 - p.2 ^ 2 ≠ 1) :
    let L : ℝ × ℝ → ℝ := fun q => Real.log (Real.sqrt (-gaussCurvature enneperNeg q))
    fderiv ℝ (fun q => fderiv ℝ L q (1, 0)) p (1, 0) -
      fderiv ℝ (fun q => fderiv ℝ L q (0, 1)) p (0, 1) =
      2 * Real.sqrt (-gaussCurvature enneperNeg p) := by
  intro L
  let D : ℝ × ℝ → ℝ := fun q => 1 - (q.1 ^ 2 - q.2 ^ 2)
  have hD_open : IsOpen {q : ℝ × ℝ | q.1 ^ 2 - q.2 ^ 2 ≠ 1} :=
    isOpen_ne.preimage ((continuous_fst.pow 2).sub (continuous_snd.pow 2))
  have hD_ne : ∀ q ∈ ({q : ℝ × ℝ | q.1 ^ 2 - q.2 ^ 2 ≠ 1} : Set (ℝ × ℝ)), D q ≠ 0 :=
    fun q hq => sub_ne_zero.mpr (Ne.symm hq)
  let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ; let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdD : ∀ q : ℝ × ℝ, HasFDerivAt D ((-2 * q.1) • p1 + (2 * q.2) • p2) q := fun q => by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2) ((2 * q.1) • p1) q := by
      convert (p1.hasFDerivAt (x := q)).fun_mul (p1.hasFDerivAt (x := q)) using 1
      · funext x; simp [p1, sq]
      · ext <;> simp [p1]; ring
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2 ^ 2) ((2 * q.2) • p2) q := by
      convert (p2.hasFDerivAt (x := q)).fun_mul (p2.hasFDerivAt (x := q)) using 1
      · funext x; simp [p2, sq]
      · ext <;> simp [p2]; ring
    convert (hasFDerivAt_const (1 : ℝ) q).sub (h1.sub h2) using 1; ext <;> simp [p1, p2]
  have hL_fderiv : ∀ q ∈ ({q : ℝ × ℝ | q.1 ^ 2 - q.2 ^ 2 ≠ 1} : Set (ℝ × ℝ)),
      fderiv ℝ L q = (4 * q.1 / D q) • p1 + (-4 * q.2 / D q) • p2 := fun q hq => by
    have hL_ev : L =ᶠ[nhds q] (fun x => Real.log 4 - Real.log ((D x) ^ 2)) := by
      filter_upwards [hD_open.mem_nhds hq] with x hx
      dsimp only [L]
      rw [sqrt_neg_gaussCurvature_enneperNeg hx, Real.log_div (by positivity)
        (pow_ne_zero 2 (hD_ne x hx))]
    have hD2 : HasFDerivAt (fun x => (D x) ^ 2)
        ((2 * D q) • ((-2 * q.1) • p1 + (2 * q.2) • p2)) q := by
      simpa [pow_one] using (hdD q).pow 2
    have hlog := (hasFDerivAt_const (Real.log 4) q).sub (hD2.log (pow_ne_zero 2 (hD_ne q hq)))
    rw [hL_ev.fderiv_eq, show (fun x => Real.log 4 - Real.log ((D x) ^ 2)) =
      (fun _ => Real.log 4) - fun x => Real.log ((D x) ^ 2) from rfl, hlog.fderiv]
    have hDq := hD_ne q hq; ext <;> simp [p1, p2] <;> field_simp <;> ring
  have hLu_ev : (fun q => fderiv ℝ L q (1, 0)) =ᶠ[nhds p] (fun q => 4 * q.1 / D q) := by
    filter_upwards [hD_open.mem_nhds hp] with q hq; rw [hL_fderiv q hq]; simp [p1, p2]
  have hLv_ev : (fun q => fderiv ℝ L q (0, 1)) =ᶠ[nhds p] (fun q => -4 * q.2 / D q) := by
    filter_upwards [hD_open.mem_nhds hp] with q hq; rw [hL_fderiv q hq]; simp [p1, p2]
  have hDp := hD_ne p hp
  have hDinv := (hasDerivAt_inv hDp).comp_hasFDerivAt p (hdD p)
  have hLu_d := ((p1.hasFDerivAt (x := p)).const_mul 4).fun_mul hDinv
  have hLv_d := ((p2.hasFDerivAt (x := p)).const_mul (-4)).fun_mul hDinv
  have hLuu : fderiv ℝ (fun q => fderiv ℝ L q (1, 0)) p (1, 0) =
      (4 * D p + 8 * p.1 ^ 2) / D p ^ 2 := by
    rw [hLu_ev.fderiv_eq, show (fun q => 4 * q.1 / D q) =
      (fun q => 4 * p1 q * ((fun y => y⁻¹) ∘ D) q) by funext q; simp [p1, div_eq_mul_inv],
      hLu_d.fderiv]
    simp [p1, p2]; field_simp; ring
  have hLvv : fderiv ℝ (fun q => fderiv ℝ L q (0, 1)) p (0, 1) =
      (-4 * D p + 8 * p.2 ^ 2) / D p ^ 2 := by
    rw [hLv_ev.fderiv_eq, show (fun q => -4 * q.2 / D q) =
      (fun q => -4 * p2 q * ((fun y => y⁻¹) ∘ D) q) by funext q; simp [p2, div_eq_mul_inv],
      hLv_d.fderiv]
    simp [p1, p2]; field_simp; ring
  rw [hLuu, hLvv, sqrt_neg_gaussCurvature_enneperNeg hp]
  change (4 * D p + 8 * p.1 ^ 2) / D p ^ 2 - (-4 * D p + 8 * p.2 ^ 2) / D p ^ 2 = 2 * (4 / D p ^ 2)
  have hD_def : D p = 1 - (p.1 ^ 2 - p.2 ^ 2) := rfl
  field_simp; rw [hD_def]; ring

/-- **Theorem A (forward direction for `enneperPos`)**: on `{q | q.1 ^ 2 - q.2 ^ 2 ≠ 1}`,
`L(q) = log √(K(q))` satisfies the hyperbolic Liouville equation `L_{uu} - L_{vv} = 2 √K`. -/
theorem theorem_A_forward_enneperPos {p : ℝ × ℝ} (hp : p.1 ^ 2 - p.2 ^ 2 ≠ 1) :
    let L : ℝ × ℝ → ℝ := fun q => Real.log (Real.sqrt (gaussCurvature enneperPos q))
    fderiv ℝ (fun q => fderiv ℝ L q (1, 0)) p (1, 0) -
      fderiv ℝ (fun q => fderiv ℝ L q (0, 1)) p (0, 1) =
      2 * Real.sqrt (gaussCurvature enneperPos p) := by
  have hK : ∀ q : ℝ × ℝ, q.1 ^ 2 - q.2 ^ 2 ≠ 1 →
      gaussCurvature enneperPos q = -gaussCurvature enneperNeg q := fun q hq => by
    have hW : IsWeierstrassCurveOn Set.univ enneperCurve (fun _ => doubleInv 1) id :=
      fun w hw => (isCanonicalWeierstrassCurveOn_enneperCurve w hw).2.2
    have him := gaussCurvature_weierstrass_im (U := Set.univ) (f := fun _ => doubleInv 1)
      (g := id) (f' := 0) (g' := 1) (z := doubleOfPair q) Filter.univ_mem hW
      (hasSplitDerivAt_const _ _) (hasSplitDerivAt_id _)
      (doubleInv_isUnit isUnit_one) (by simpa [doubleNorm_def, doubleOfPair_eq] using hq)
    simpa [curveImPart_enneperCurve, curveRePart_enneperCurve, doubleToPair_doubleOfPair] using him
  have hev : (fun q => Real.log (Real.sqrt (gaussCurvature enneperPos q))) =ᶠ[nhds p]
      (fun q => Real.log (Real.sqrt (-gaussCurvature enneperNeg q))) := by
    filter_upwards [(isOpen_ne.preimage ((continuous_fst.pow 2).sub
      (continuous_snd.pow 2))).mem_nhds hp] with q hq; rw [hK q hq]
  have hev_u : (fun q => fderiv ℝ (fun x => Real.log (Real.sqrt (gaussCurvature enneperPos x)))
      q (1, 0)) =ᶠ[nhds p] (fun q => fderiv ℝ (fun x =>
        Real.log (Real.sqrt (-gaussCurvature enneperNeg x))) q (1, 0)) := by
    filter_upwards [hev.eventuallyEq_nhds] with q hq; rw [hq.fderiv_eq]
  have hev_v : (fun q => fderiv ℝ (fun x => Real.log (Real.sqrt (gaussCurvature enneperPos x)))
      q (0, 1)) =ᶠ[nhds p] (fun q => fderiv ℝ (fun x =>
        Real.log (Real.sqrt (-gaussCurvature enneperNeg x))) q (0, 1)) := by
    filter_upwards [hev.eventuallyEq_nhds] with q hq; rw [hq.fderiv_eq]
  dsimp only; rw [hev_u.fderiv_eq, hev_v.fderiv_eq, hK p hp]
  exact theorem_A_forward_enneperNeg hp

end Papers.arxiv_2310_10129
