module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v2), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2312_09667.HelmholtzShooting
import Papers.arxiv_2312_09667.ToeplitzEigenpairs

/-!
# Reduction of the Coupled 1D Helmholtz System to the Capacitance Matrix

This module proves the asymptotic subwavelength reduction of the coupled one-dimensional
Helmholtz system to the general capacitance matrix eigenvalue problem in arXiv:2312.09667v2
(Proposition 2.2) under standard Lean axioms,
together with explicit counterexamples for the eigenmode error order and exterior support
boundary cases.
-/

public section

namespace Papers.arxiv_2312_09667

open Filter Matrix Polynomial Topology
open scoped BigOperators

/-! ## Holomorphic Implicit-Function Construction and Capacitance Reduction -/

private theorem shootAB_at_zero_freq {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ : ℂ) :
    ∀ k : ℕ, shootAB c v vB σ 0 k = (1, 0)
  | 0 => by simp [shootAB_zero, shootKappa_apply]
  | k + 1 => by
      simp [shootAB_succ, shootAB_at_zero_freq c v vB σ k, shootResUR_apply, shootResDR_apply,
        shootGapStep_apply, shootKappa_apply, zero_pow (by omega : 2 ≠ 0)]

private theorem shootResidual_at_zero_freq {N : ℕ} (c : ResonatorChain N) (v vB : ℝ) (σ : ℂ) :
    shootResidual c v vB σ 0 = 0 := by
  simp [shootResidual_def, shootAB_at_zero_freq, shootResUR_apply, shootResDR_apply,
    shootKappa_apply, zero_pow (by omega : 2 ≠ 0)]

private theorem aeval_ofReal_eq_ofReal_eval (P : ℝ[X]) (r : ℝ) :
    Polynomial.aeval (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, Algebra.algebraMap_eq_smul_one]

private theorem deriv_shootResidual_zero_ne_zero {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v : ℝ) {vB lam : ℝ} (hvB : 0 < vB) (hlam : 0 < lam)
    (hroot : (capacitanceMatrix c.spacing).charpoly.eval (lam * c.ell) = 0) :
    let z₀ : ℂ := (vB * Real.sqrt lam : ℂ)
    shootResidual c v vB 0 z₀ = 0 ∧ deriv (shootResidual c v vB 0) z₀ ≠ 0 := by
  dsimp only; let z₀ : ℂ := (vB * Real.sqrt lam : ℂ)
  let g : ℂ → ℂ := fun ζ ↦ (ζ / (vB : ℂ)) ^ 2 * (c.ell : ℂ)
  have hvB_ne : (vB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvB.ne'
  have hg0 : g z₀ = ((lam * c.ell : ℝ) : ℂ) := by
    dsimp [g, z₀]; rw [mul_div_cancel_left₀ (Real.sqrt lam : ℂ) hvB_ne, ← Complex.ofReal_pow,
      Real.sq_sqrt hlam.le, Complex.ofReal_mul]
  have hF0 : shootResidual c v vB 0 z₀ = 0 := by
    rw [shootResidual_zero_eq_aeval, show (z₀ / (vB : ℂ)) ^ 2 * (c.ell : ℂ) = g z₀ from rfl,
      hg0, aeval_ofReal_eq_ofReal_eval, shootPoly_eq_leadingCoeff_mul_charpoly c hN]; simp [hroot]
  have hg_deriv : HasDerivAt g (2 * z₀ / (vB : ℂ) ^ 2 * (c.ell : ℂ)) z₀ := by
    have h1 := (hasDerivAt_id z₀).div_const (vB : ℂ)
    have hsq : HasDerivAt (fun ζ : ℂ ↦ (ζ / (vB : ℂ)) ^ 2) (2 * z₀ / (vB : ℂ) ^ 2) z₀ := by
      convert h1.mul h1 using 1; · ext ζ; simp; ring
      · dsimp only [id_eq]; field_simp [hvB_ne]; ring
    exact hsq.mul_const (c.ell : ℂ)
  have hF_deriv :=
    (((shootPoly c).hasDerivAt_aeval (g z₀)).comp z₀ hg_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun ζ ↦ shootResidual_zero_eq_aeval c v vB ζ)
  refine ⟨hF0, ?_⟩
  rw [hF_deriv.deriv, hg0, aeval_ofReal_eq_ofReal_eval,
    shootPoly_eq_leadingCoeff_mul_charpoly c hN, derivative_C_mul, eval_mul, eval_C]
  have hp_ne : (((shootPoly c).leadingCoeff *
      (capacitanceMatrix c.spacing).charpoly.derivative.eval (lam * c.ell) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (natDegree_shootPoly c hN).2
      (separable_eval_derivative_ne_zero (simple_eigenvalues_capacitanceMatrix c.hspacing).2.2.1
        hroot))
  have hz₀_ne : z₀ ≠ 0 := by
    rw [show z₀ = ((vB * Real.sqrt lam : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (mul_pos hvB (Real.sqrt_pos.mpr hlam)).ne'
  simpa using mul_ne_zero hp_ne (mul_ne_zero
    (div_ne_zero (mul_ne_zero two_ne_zero hz₀_ne) (pow_ne_zero 2 hvB_ne))
    (Complex.ofReal_ne_zero.mpr c.hell.ne'))

private theorem isInvertible_inr_fderiv_of_deriv_ne_zero {F : ℂ × ℂ → ℂ} {σ₀ z₀ : ℂ}
    (hF : DifferentiableAt ℂ F (σ₀, z₀)) (hd : deriv (fun z ↦ F (σ₀, z)) z₀ ≠ 0) :
    (fderiv ℂ F (σ₀, z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  have h01 : (fderiv ℂ F (σ₀, z₀)) (0, 1) = deriv (fun z ↦ F (σ₀, z)) z₀ :=
    (hF.hasFDerivAt.comp z₀
      ((hasFDerivAt_const σ₀ z₀).prodMk (hasFDerivAt_id z₀))).hasDerivAt.deriv.symm
  let G : ℂ →L[ℂ] ℂ := (deriv (fun z ↦ F (σ₀, z)) z₀)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := G) ?_ ?_ <;>
    ext1 <;> simp [G, h01, inv_mul_cancel₀ hd]

private theorem exists_resonance_curve_of_eigenvalue {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v : ℝ) {vB lam : ℝ} (hvB : 0 < vB) (hlam : 0 ≤ lam)
    (hroot : (capacitanceMatrix c.spacing).charpoly.eval (lam * c.ell) = 0) :
    ∃ ζ : ℂ → ℂ, ζ 0 = (vB * Real.sqrt lam : ℂ) ∧ ContDiffAt ℂ 1 ζ 0 ∧
      ∀ᶠ σ in nhds 0, shootResidual c v vB σ (ζ σ) = 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · exact ⟨fun _ ↦ 0, by simp, contDiffAt_const,
      Eventually.of_forall fun σ ↦ shootResidual_at_zero_freq c v vB σ⟩
  · have hF : ContDiffAt ℂ (1 : WithTop ℕ∞) (fun p : ℂ × ℂ ↦ shootResidual c v vB p.1 p.2)
        (0, (vB * Real.sqrt lam : ℂ)) :=
      (contDiff_shootResidual c v vB (n := (1 : WithTop ℕ∞))).contDiffAt
    obtain ⟨hF0, hd0⟩ := deriv_shootResidual_zero_ne_zero c hN v hvB hpos hroot
    have hne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
    have hinv := isInvertible_inr_fderiv_of_deriv_ne_zero (hF.differentiableAt hne) hd0
    exact ⟨hF.implicitFunction hne hinv, hF.implicitFunction_apply_self hne hinv,
      hF.contDiffAt_implicitFunction hne hinv,
      (hF.eventually_apply_implicitFunction hne hinv).mono fun _ hσ ↦ hσ.trans hF0⟩

private theorem exists_norm_sub_le_of_contDiffAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} (hg : ContDiffAt ℂ 1 g 0) :
    ∃ C > 0, ∃ r > 0, ∀ w : ℂ, ‖w‖ ≤ r → ‖g w - g 0‖ ≤ C * ‖w‖ := by
  obtain ⟨K, s, hs, hlip⟩ := hg.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨(K : ℝ) + 1, by positivity, r / 2, half_pos hr, fun w hw ↦ ?_⟩
  have hd := hlip.dist_le_mul w (hball (by rw [Metric.mem_ball, dist_zero_right]; linarith)) 0
    (hball (Metric.mem_ball_self hr))
  rw [dist_eq_norm, dist_zero_right] at hd; nlinarith [norm_nonneg w]

private theorem norm_mul_sub_of_one_le {a a₀ b : ℂ} {Ca Cb Mb s : ℝ} (hCa : 0 ≤ Ca)
    (hs : 0 ≤ s) (ha : ‖a - a₀‖ ≤ Ca * s) (hb1 : ‖b - 1‖ ≤ Cb * s) (hbM : ‖b‖ ≤ Mb) :
    ‖a * b - a₀‖ ≤ (Ca * Mb + ‖a₀‖ * Cb) * s := by
  calc ‖a * b - a₀‖ = ‖(a - a₀) * b + a₀ * (b - 1)‖ := by ring_nf
    _ ≤ ‖(a - a₀) * b‖ + ‖a₀ * (b - 1)‖ := norm_add_le _ _
    _ = ‖a - a₀‖ * ‖b‖ + ‖a₀‖ * ‖b - 1‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Ca * s) * Mb + ‖a₀‖ * (Cb * s) :=
        add_le_add (mul_le_mul ha hbM (norm_nonneg _) (mul_nonneg hCa hs))
          (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))
    _ = (Ca * Mb + ‖a₀‖ * Cb) * s := by ring

private theorem kernel_curve_approx {fA fμ K : ℂ → ℂ} (hfA : ContDiffAt ℂ 1 fA 0)
    (hfμ : ContDiffAt ℂ 1 fμ 0) (hμ0 : fμ 0 = 0) (hK : ContDiffAt ℂ 1 K 0) (hK0 : K 0 = 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∃ r > 0, ∀ σ : ℂ, ‖σ‖ ≤ r → ∀ t : ℝ, |t| ≤ M →
      ‖fA σ * K (fμ σ * (t : ℂ)) - fA 0‖ ≤ C * ‖σ‖ := by
  obtain ⟨CA, hCA, rA, hrA, hAlip⟩ := exists_norm_sub_le_of_contDiffAt_zero hfA
  obtain ⟨Cμ, hCμ, rμ, hrμ, hμlip⟩ := exists_norm_sub_le_of_contDiffAt_zero hfμ
  obtain ⟨CK, hCK, rK, hrK, hKlip⟩ := exists_norm_sub_le_of_contDiffAt_zero hK
  refine ⟨CA * (1 + CK) + ‖fA 0‖ * (CK * Cμ * M) + 1, by positivity,
    min rA (min rμ (min 1 rK / (Cμ * M))),
    lt_min hrA (lt_min hrμ (div_pos (lt_min zero_lt_one hrK) (mul_pos hCμ hM))),
    fun σ hσ t ht ↦ ?_⟩
  have hμ_le : ‖fμ σ‖ ≤ Cμ * ‖σ‖ := by
    simpa [hμ0] using hμlip σ (hσ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  let w : ℂ := fμ σ * (t : ℂ)
  have hw_le : ‖w‖ ≤ Cμ * M * ‖σ‖ := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul hμ_le ht (abs_nonneg _) (mul_nonneg hCμ.le (norm_nonneg _))]
  have hw_min : ‖w‖ ≤ min 1 rK := hw_le.trans ((le_div_iff₀' (mul_pos hCμ hM)).mp
    (hσ.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hK_raw : ‖K w - 1‖ ≤ CK * ‖w‖ := by
    simpa [hK0] using hKlip w (hw_min.trans (min_le_right _ _))
  have hKM : ‖K w‖ ≤ 1 + CK := by
    have h2 : ‖w‖ ≤ 1 := hw_min.trans (min_le_left _ _)
    have h3 := norm_add_le (K w - 1) 1; simp at h3; nlinarith [hCK]
  have hKw1 : ‖K w - 1‖ ≤ (CK * Cμ * M) * ‖σ‖ := by nlinarith [hCK]
  have hmain := norm_mul_sub_of_one_le hCA.le (norm_nonneg σ)
    (hAlip σ (hσ.trans (min_le_left _ _))) hKw1 hKM
  nlinarith [norm_nonneg σ]

private theorem cexp_curve_approx {fA fμ : ℂ → ℂ} (hfA : ContDiffAt ℂ 1 fA 0)
    (hfμ : ContDiffAt ℂ 1 fμ 0) (hμ0 : fμ 0 = 0) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∃ r > 0, ∀ σ : ℂ, ‖σ‖ ≤ r → ∀ t : ℝ, |t| ≤ M →
      ‖fA σ * Complex.exp (fμ σ * (t : ℂ)) - fA 0‖ ≤ C * ‖σ‖ :=
  kernel_curve_approx hfA hfμ hμ0 (Complex.contDiff_exp (n := 1)).contDiffAt Complex.exp_zero hM

private theorem helmPiece_curve_approx {fA fB fκ : ℂ → ℂ} (hfA : ContDiffAt ℂ 1 fA 0)
    (hfB : ContDiffAt ℂ 1 fB 0) (hfκ : ContDiffAt ℂ 1 fκ 0) (hκ0 : fκ 0 = 0)
    {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∃ r > 0, ∀ σ : ℂ, ‖σ‖ ≤ r → ∀ x x₀ : ℝ, |x - x₀| ≤ M →
      ‖helmPiece (fκ σ) x₀ (fA σ) (fB σ) x - helmPiece 0 x₀ (fA 0) (fB 0) x‖ ≤ C * ‖σ‖ := by
  obtain ⟨C₁, hC₁, r₁, hr₁, hb₁⟩ := kernel_curve_approx hfA hfκ hκ0
    (Complex.contDiff_cos (n := 1)).contDiffAt Complex.cos_zero hM
  obtain ⟨C₂, hC₂, r₂, hr₂, hb₂⟩ := kernel_curve_approx hfB hfκ hκ0
    (contDiff_cSinc (n := 1)).contDiffAt cSinc_zero hM
  refine ⟨C₁ + M * C₂, by positivity, min r₁ r₂, lt_min hr₁ hr₂, fun σ hσ x x₀ ht ↦ ?_⟩
  rw [show helmPiece (fκ σ) x₀ (fA σ) (fB σ) x - helmPiece 0 x₀ (fA 0) (fB 0) x =
      (fA σ * Complex.cos (fκ σ * ↑(x - x₀)) - fA 0) +
        ↑(x - x₀) * (fB σ * cSinc (fκ σ * ↑(x - x₀)) - fB 0) by
    simp only [helmPiece_apply, helmSinc_apply, ← Complex.ofReal_sub, zero_mul,
      Complex.cos_zero, cSinc_zero, mul_one]; ring]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hb₁ σ (hσ.trans (min_le_left _ _)) (x - x₀) ht
  have h2 := mul_le_mul ht (hb₂ σ (hσ.trans (min_le_right _ _)) (x - x₀) ht) (norm_nonneg _) hM.le
  nlinarith [norm_nonneg σ]

private theorem exists_uniform_fin_lipschitz :
    ∀ {m : ℕ} {S : Fin m → Set ℝ} {g : Fin m → ℂ → ℝ → ℂ},
      (∀ k : Fin m, ∃ C > 0, ∃ r > 0, ∀ σ : ℂ, ‖σ‖ ≤ r →
        ∀ x ∈ S k, ‖g k σ x - g k 0 x‖ ≤ C * ‖σ‖) →
      ∃ C > 0, ∃ r > 0, ∀ k : Fin m, ∀ σ : ℂ, ‖σ‖ ≤ r →
        ∀ x ∈ S k, ‖g k σ x - g k 0 x‖ ≤ C * ‖σ‖
  | 0, _, _, _ => ⟨1, zero_lt_one, 1, zero_lt_one, fun k ↦ Fin.elim0 k⟩
  | m + 1, S, g, h => by
      obtain ⟨C₁, hC₁, r₁, hr₁, h₁⟩ := exists_uniform_fin_lipschitz
        (S := fun k : Fin m ↦ S k.castSucc) (g := fun k ↦ g k.castSucc) (fun k ↦ h k.castSucc)
      obtain ⟨C₂, hC₂, r₂, hr₂, h₂⟩ := h (Fin.last m)
      refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, min r₁ r₂, lt_min hr₁ hr₂, fun k σ hσ x hx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
      · exact (h₁ j σ (hσ.trans (min_le_left _ _)) x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg σ))
      · exact (h₂ σ (hσ.trans (min_le_right _ _)) x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg σ))

private theorem shootMode_curve_approx {N : ℕ} (c : ResonatorChain N) (hN : 0 < N)
    (v vB : ℝ) {z₀ : ℂ} {ζ : ℂ → ℂ} (hζ0 : ζ 0 = z₀) (hζ : ContDiffAt ℂ 1 ζ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∃ r > 0, ∀ σ : ℂ, ‖σ‖ ≤ r → ∀ x ∈ Set.Icc (-R) R,
      ‖shootMode c hN v vB σ (ζ σ) x - shootMode c hN v vB 0 z₀ x‖ ≤ C * ‖σ‖ := by
  have hp : ContDiffAt ℂ 1 (fun σ : ℂ ↦ (σ, ζ σ)) 0 := contDiffAt_id.prodMk hζ
  have hκ_cd (w : ℝ) : ContDiffAt ℂ 1 (fun σ : ℂ ↦ shootKappa w σ (ζ σ)) 0 := by
    rw [show (fun σ : ℂ ↦ shootKappa w σ (ζ σ)) = fun σ ↦ σ * ζ σ / (w : ℂ) from
      funext fun _ ↦ shootKappa_apply _ _ _]
    exact (contDiffAt_id.mul hζ).div_const (w : ℂ)
  have hα_cd (k : ℕ) : ContDiffAt ℂ 1 (fun σ : ℂ ↦ (shootAB c v vB σ (ζ σ) k).1) 0 :=
    (contDiff_fst.comp (contDiff_shootAB c v vB (n := 1) k)).contDiffAt.comp 0 hp
  have hβ_cd (k : ℕ) : ContDiffAt ℂ 1 (fun σ : ℂ ↦ (shootAB c v vB σ (ζ σ) k).2) 0 :=
    (contDiff_snd.comp (contDiff_shootAB c v vB (n := 1) k)).contDiffAt.comp 0 hp
  have hcosB_cd := (Complex.contDiff_cos (n := 1)).contDiffAt.comp 0
    ((hκ_cd vB).mul (contDiffAt_const (c := (c.ell : ℂ))))
  have hsincB_cd : ContDiffAt ℂ 1 (fun σ : ℂ ↦ helmSinc (shootKappa vB σ (ζ σ)) c.ell) 0 := by
    rw [show (fun σ : ℂ ↦ helmSinc (shootKappa vB σ (ζ σ)) c.ell) =
        fun σ ↦ (c.ell : ℂ) * cSinc (shootKappa vB σ (ζ σ) * (c.ell : ℂ)) from
      funext fun _ ↦ helmSinc_apply _ _]
    exact contDiffAt_const.mul
      ((contDiff_cSinc (n := 1)).contDiffAt.comp 0 ((hκ_cd vB).mul contDiffAt_const))
  have huR_cd (k : ℕ) : ContDiffAt ℂ 1 (fun σ : ℂ ↦ shootResUR c vB σ (ζ σ)
      (shootAB c v vB σ (ζ σ) k).1 (shootAB c v vB σ (ζ σ) k).2) 0 := by
    rw [show (fun σ : ℂ ↦ shootResUR c vB σ (ζ σ)
        (shootAB c v vB σ (ζ σ) k).1 (shootAB c v vB σ (ζ σ) k).2) =
        fun σ ↦ (shootAB c v vB σ (ζ σ) k).1 *
          Complex.cos (shootKappa vB σ (ζ σ) * (c.ell : ℂ)) +
          σ ^ 2 * (shootAB c v vB σ (ζ σ) k).2 * helmSinc (shootKappa vB σ (ζ σ)) c.ell from
      funext fun _ ↦ shootResUR_apply _ _ _ _ _ _]
    exact ((hα_cd k).mul hcosB_cd).add (((contDiffAt_id.pow 2).mul (hβ_cd k)).mul hsincB_cd)
  have hdR_cd (k : ℕ) : ContDiffAt ℂ 1 (fun σ : ℂ ↦ shootResDR c vB σ (ζ σ)
      (shootAB c v vB σ (ζ σ) k).1 (shootAB c v vB σ (ζ σ) k).2) 0 := by
    rw [show (fun σ : ℂ ↦ shootResDR c vB σ (ζ σ)
        (shootAB c v vB σ (ζ σ) k).1 (shootAB c v vB σ (ζ σ) k).2) =
        fun σ ↦ -(shootAB c v vB σ (ζ σ) k).1 * (ζ σ / (vB : ℂ)) ^ 2 *
          helmSinc (shootKappa vB σ (ζ σ)) c.ell +
          (shootAB c v vB σ (ζ σ) k).2 * Complex.cos (shootKappa vB σ (ζ σ) * (c.ell : ℂ)) from
      funext fun _ ↦ shootResDR_apply _ _ _ _ _ _]
    exact (((hα_cd k).neg.mul ((hζ.div_const (vB : ℂ)).pow 2)).mul hsincB_cd).add
      ((hβ_cd k).mul hcosB_cd)
  let ML : ℝ := R + |c.xL ⟨0, hN⟩| + 1; let MR : ℝ := R + |c.xR (finLast hN)| + 1
  obtain ⟨CL, hCL, rL, hrL, hL_bd⟩ := cexp_curve_approx
    (fA := fun _ ↦ 1) (fμ := fun σ ↦ -(Complex.I * shootKappa v σ (ζ σ)))
    contDiffAt_const ((contDiffAt_const.mul (hκ_cd v)).neg)
    (by simp [shootKappa_apply]) (show 0 < ML by dsimp [ML]; positivity)
  obtain ⟨CR, hCR, rR, hrR, hR_bd⟩ := cexp_curve_approx
    (fA := fun σ ↦ shootResUR c vB σ (ζ σ)
      (shootAB c v vB σ (ζ σ) (N - 1)).1 (shootAB c v vB σ (ζ σ) (N - 1)).2)
    (fμ := fun σ ↦ Complex.I * shootKappa v σ (ζ σ))
    (huR_cd (N - 1)) (contDiffAt_const.mul (hκ_cd v))
    (by simp [shootKappa_apply]) (show 0 < MR by dsimp [MR]; positivity)
  let gRes : Fin N → ℂ → ℝ → ℂ := fun i σ x ↦ helmPiece (shootKappa vB σ (ζ σ)) (c.xL i)
    (shootAB c v vB σ (ζ σ) i.1).1 (σ ^ 2 * (shootAB c v vB σ (ζ σ) i.1).2) x
  obtain ⟨Cres, hCres, rres, hrres, hres_bd⟩ := exists_uniform_fin_lipschitz
    (S := fun i : Fin N ↦ Set.Icc (c.xL i) (c.xR i)) (g := gRes) fun i ↦ by
      obtain ⟨Ci, hCi, ri, hri, hbi⟩ := helmPiece_curve_approx (hα_cd i.1)
        ((contDiffAt_id.pow 2).mul (hβ_cd i.1)) (hκ_cd vB) (by simp [shootKappa_apply]) c.hell
      refine ⟨Ci, hCi, ri, hri, fun σ hσ x hx ↦ ?_⟩
      simpa [gRes, shootKappa_apply] using hbi σ hσ x (c.xL i) (by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2, c.xR_sub_xL i])
  let gGap : Fin (N - 1) → ℂ → ℝ → ℂ := fun p σ x ↦
    let ab := shootAB c v vB σ (ζ σ) p.1
    helmPiece (shootKappa v σ (ζ σ)) (c.xR (gapL p))
      (shootResUR c vB σ (ζ σ) ab.1 ab.2) (shootResDR c vB σ (ζ σ) ab.1 ab.2) x
  obtain ⟨Cgap, hCgap, rgap, hrgap, hgap_bd⟩ := exists_uniform_fin_lipschitz
    (S := fun p : Fin (N - 1) ↦ Set.Icc (c.xR (gapL p)) (c.xL (gapR p))) (g := gGap) fun p ↦ by
      obtain ⟨Cp, hCp, rp, hrp, hbp⟩ := helmPiece_curve_approx (huR_cd p.1) (hdR_cd p.1)
        (hκ_cd v) (by simp [shootKappa_apply]) (c.hspacing p)
      refine ⟨Cp, hCp, rp, hrp, fun σ hσ x hx ↦ ?_⟩
      simpa [gGap, shootKappa_apply] using hbp σ hσ x _ (by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2, c.xL_succ_sub_xR p])
  refine ⟨max (max CL CR) (max Cres Cgap), lt_max_of_lt_left (lt_max_of_lt_left hCL),
    min (min rL rR) (min rres rgap), lt_min (lt_min hrL hrR) (lt_min hrres hrgap),
    fun σ hσ x hx ↦ ?_⟩
  have habs_x : |x| ≤ R := abs_le.mpr hx
  rcases chain_point_trichotomy c hN x with hL | ⟨i, hi⟩ | ⟨p, hp⟩ | hR_gt
  · rw [shootMode_of_le_xL_zero c hN v vB σ (ζ σ) hL.le,
      shootMode_of_le_xL_zero c hN v vB 0 z₀ hL.le]
    simp only [shootKappa_apply, zero_mul, zero_div, mul_zero, neg_zero, Complex.exp_zero,
      ← Complex.ofReal_sub]
    have hb := hL_bd σ (hσ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (x - c.xL ⟨0, hN⟩) (by have := abs_sub x (c.xL ⟨0, hN⟩); dsimp [ML]; linarith)
    simp only [one_mul, shootKappa_apply] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg σ))
  · rw [shootMode_of_mem_resonator_Icc c hN v vB σ (ζ σ) i hi,
      shootMode_of_mem_resonator_Icc c hN v vB 0 z₀ i hi, ← hζ0]
    exact (hres_bd i σ (hσ.trans ((min_le_right _ _).trans (min_le_left _ _))) x hi).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg σ))
  · rw [shootMode_of_mem_gap_Icc c hN v vB σ (ζ σ) p ⟨hp.1.le, hp.2.le⟩,
      shootMode_of_mem_gap_Icc c hN v vB 0 z₀ p ⟨hp.1.le, hp.2.le⟩, ← hζ0]
    exact (hgap_bd p σ (hσ.trans ((min_le_right _ _).trans (min_le_right _ _)))
      x ⟨hp.1.le, hp.2.le⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg σ))
  · rw [shootMode_of_xR_last_le c hN v vB σ (ζ σ) hR_gt.le,
      shootMode_of_xR_last_le c hN v vB 0 z₀ hR_gt.le, ← hζ0,
      show Complex.exp (Complex.I * shootKappa v 0 (ζ 0) *
        ((x : ℂ) - (c.xR (finLast hN) : ℂ))) = 1 by simp [shootKappa_apply],
      mul_one, ← Complex.ofReal_sub]
    exact (hR_bd σ (hσ.trans ((min_le_left _ _).trans (min_le_right _ _))) (x - c.xR (finLast hN))
      (by have := abs_sub x (c.xR (finLast hN)); dsimp [MR]; linarith)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg σ))

/-- Each eigenpair `(lam, a)` of the length-scaled capacitance matrix problem
`capacitanceMatrix c.spacing *ᵥ a = (lam * c.ell) • a` satisfies `0 ≤ lam` and induces a
subwavelength resonant frequency branch `ω(δ) = v_b √(δ lam) + O(δ)` together with a non-trivial
one-dimensional Helmholtz eigenmode family `u(δ)` approximated to order `O(√δ)` by `hatBasis` on
the chain interval (and on `c.resonatorSet`) and by `extendedHatBasis` on every compact interval
`[-R, R]`. -/
theorem subwavelength_resonance_of_eigenpair {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (mat : MaterialParams) {lam : ℝ} {a : Fin N → ℝ} (ha_ne : a ≠ 0)
    (ha_eig : capacitanceMatrix c.spacing *ᵥ a = (lam * c.ell) • a) :
    0 ≤ lam ∧
    ∃ ω : ℝ → ℂ, ∃ u : ℝ → ℝ → ℂ,
      IsSubwavelengthResonance c mat ω ∧
      (∃ C > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ‖ω δ - (mat.waveSpeedB * Real.sqrt (δ * lam) : ℂ)‖ ≤ C * δ) ∧
      (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), u δ ≠ 0 ∧
        IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) (u δ) ∧
        ∀ w : ℝ → ℂ, IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) w →
          ∃ γ : ℂ, w = γ • u δ) ∧
      (∃ C' > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ∀ x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩),
          ‖u δ x - ∑ j : Fin N, (a j : ℂ) * (hatBasis c j x : ℂ)‖ ≤ C' * Real.sqrt δ) ∧
      (∀ R : ℝ, 0 < R → ∃ CR > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ∀ x ∈ Set.Icc (-R) R,
          ‖u δ x - ∑ j : Fin N, (a j : ℂ) * (extendedHatBasis c j x : ℂ)‖ ≤
            CR * Real.sqrt δ) := by
  obtain ⟨ha0_ne, ha_poly, hshoot_root⟩ := shootPolyAB_eval_eq_eigenvector c hN ha_ne ha_eig
  have hlam_nonneg : 0 ≤ lam := by
    have hnn : 0 ≤ a ⬝ᵥ (capacitanceMatrix c.spacing *ᵥ a) :=
      dotProduct_capacitanceMatrix_mulVec c.spacing a ▸ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr (c.hspacing i).le) (sq_nonneg _)
    rw [ha_eig, dotProduct_smul, smul_eq_mul] at hnn
    have ha_dot_pos : 0 < a ⬝ᵥ a := (mul_self_pos.mpr ha0_ne).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (a j)) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
    nlinarith [mul_pos c.hell ha_dot_pos]
  rw [shootPoly_eq_leadingCoeff_mul_charpoly c hN, eval_mul, eval_C] at hshoot_root
  obtain ⟨ζ, hζ0, hζ_cd, hζ_res⟩ := exists_resonance_curve_of_eigenvalue c hN mat.waveSpeed
    mat.waveSpeedB_pos hlam_nonneg
    ((mul_eq_zero.mp hshoot_root).resolve_left (natDegree_shootPoly c hN).2)
  let z₀ : ℂ := (mat.waveSpeedB * Real.sqrt lam : ℂ); let A : ℂ := (a ⟨0, hN⟩ : ℂ)
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr ha0_ne
  let ω : ℝ → ℂ := fun δ ↦ (Real.sqrt δ : ℂ) * ζ (Real.sqrt δ)
  let u : ℝ → ℝ → ℂ := fun δ x ↦
    A * shootMode c hN mat.waveSpeed mat.waveSpeedB (Real.sqrt δ) (ζ (Real.sqrt δ)) x
  obtain ⟨Cζ, hCζ, rζ, hrζ, hζ_lip⟩ := exists_norm_sub_le_of_contDiffAt_zero hζ_cd
  obtain ⟨r_res, hr_res_pos, h_res_ball⟩ := Metric.mem_nhds_iff.mp hζ_res
  have hsqrt_ev (r : ℝ) (hr : 0 < r) :
      ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧ ‖(Real.sqrt δ : ℂ)‖ ≤ r := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sq_pos_of_pos hr))] with δ hδ_pos hδ_lt
    refine ⟨hδ_pos, ?_⟩; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ)]
    exact (Real.sqrt_lt_sqrt hδ_pos.le hδ_lt).le.trans (by rw [Real.sqrt_sq hr.le])
  have hmode_ev : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), u δ ≠ 0 ∧
      IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) (u δ) ∧
      ∀ w : ℝ → ℂ, IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) w →
        ∃ γ : ℂ, w = γ • u δ := by
    filter_upwards [hsqrt_ev (r_res / 2) (half_pos hr_res_pos)] with δ ⟨hδ_pos, hσ_le⟩
    let σ : ℂ := (Real.sqrt δ : ℂ)
    have hσ_ne : σ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hδ_pos).ne'
    have hres0 : shootResidual c mat.waveSpeed mat.waveSpeedB σ (ζ σ) = 0 :=
      h_res_ball (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hσ2_im : (σ ^ 2).im = 0 := by dsimp [σ]; rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hσ2_re : (σ ^ 2).re = δ := by
      dsimp [σ]; rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sq_sqrt hδ_pos.le]
    have hsol : IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) (u δ) := by
      have h := isHelmholtzSolution_smul_shootMode_of_residual_eq_zero c hN
        mat.waveSpeed mat.waveSpeedB σ (ζ σ) A hσ2_im (by rw [hres0, mul_zero])
      rwa [hσ2_re] at h
    have hu_nz : u δ ≠ 0 := fun h0 ↦ by
      have hx0 := congrFun h0 (c.xL ⟨0, hN⟩); dsimp [u] at hx0
      rw [shootMode_of_le_xL_zero c hN _ _ _ _ le_rfl] at hx0
      simp only [sub_self, mul_zero, Complex.exp_zero, mul_one] at hx0; exact hA_ne hx0
    refine ⟨hu_nz, hsol, fun w hw ↦ ⟨w (c.xL ⟨0, hN⟩) / A, funext fun x ↦ ?_⟩⟩
    rw [Pi.smul_apply, smul_eq_mul, (eq_shootMode_of_isHelmholtzSolution c hN hδ_pos (ω δ) hw).1 x,
      mul_div_cancel_left₀ (ζ σ) hσ_ne]
    dsimp [u, σ]; field_simp [hA_ne]
  have hfreq_bound : ∃ C > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ‖ω δ - (mat.waveSpeedB * Real.sqrt (δ * lam) : ℂ)‖ ≤ C * δ := by
    refine ⟨Cζ, hCζ, ?_⟩; filter_upwards [hsqrt_ev rζ hrζ] with δ ⟨hδ_pos, hσ_le⟩
    rw [show ω δ - (mat.waveSpeedB * Real.sqrt (δ * lam) : ℂ) =
        (Real.sqrt δ : ℂ) * (ζ (Real.sqrt δ) - z₀) by
      dsimp [ω, z₀]; rw [Real.sqrt_mul hδ_pos.le lam]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ)]
    have hlip := hζ_lip (Real.sqrt δ) hσ_le
    rw [hζ0, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ)] at hlip
    nlinarith [Real.sqrt_nonneg δ, Real.mul_self_sqrt hδ_pos.le]
  have hs_tendsto : Tendsto (fun δ : ℝ ↦ (Real.sqrt δ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (hsqrt_ev (ε / 2) (half_pos hε)).mono fun _ hδ ↦ by
      rw [dist_zero_right]; linarith [hδ.2]
  have hzero_mode (x : ℝ) : A * shootMode c hN mat.waveSpeed mat.waveSpeedB 0 z₀ x =
      ∑ j : Fin N, (a j : ℂ) * (extendedHatBasis c j x : ℂ) := by
    rw [shootMode_zero_eq_sum_extendedHatBasis, Finset.mul_sum]
    have hvB_ne : (mat.waveSpeedB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr mat.waveSpeedB_pos.ne'
    have hμ : (z₀ / (mat.waveSpeedB : ℂ)) ^ 2 * (c.ell : ℂ) = ((lam * c.ell : ℝ) : ℂ) := by
      dsimp [z₀]; rw [mul_div_cancel_left₀ (Real.sqrt lam : ℂ) hvB_ne, ← Complex.ofReal_pow,
        Real.sq_sqrt hlam_nonneg, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hμ, aeval_ofReal_eq_ofReal_eval, ← mul_assoc, ← Complex.ofReal_mul (a ⟨0, hN⟩), ha_poly j]
  have hext_approx (R : ℝ) (hR : 0 < R) : ∃ CR > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ x ∈ Set.Icc (-R) R,
        ‖u δ x - ∑ j : Fin N, (a j : ℂ) * (extendedHatBasis c j x : ℂ)‖ ≤ CR * Real.sqrt δ := by
    obtain ⟨Cm, hCm, rm, hrm, hm_approx⟩ := shootMode_curve_approx c hN
      mat.waveSpeed mat.waveSpeedB hζ0 hζ_cd hR
    refine ⟨‖A‖ * Cm + 1, by have := mul_nonneg (norm_nonneg A) hCm.le; linarith, ?_⟩
    filter_upwards [hsqrt_ev rm hrm] with δ ⟨_, hσ_le⟩ x hx
    rw [← hzero_mode x]; dsimp [u]; rw [← mul_sub, norm_mul]
    have hm := hm_approx (Real.sqrt δ) hσ_le x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg δ)] at hm
    nlinarith [norm_nonneg A, Real.sqrt_nonneg δ]
  have hchain_approx : ∃ C' > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩),
        ‖u δ x - ∑ j : Fin N, (a j : ℂ) * (hatBasis c j x : ℂ)‖ ≤ C' * Real.sqrt δ := by
    let x0 := c.xL ⟨0, hN⟩; let xN := c.xR (finLast hN); let R₀ : ℝ := max |x0| |xN| + 1
    obtain ⟨CR₀, hCR₀, hev⟩ := hext_approx R₀ (by dsimp [R₀]; positivity)
    refine ⟨CR₀, hCR₀, ?_⟩; filter_upwards [hev] with δ hδ x hx
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [← extendedHatBasis_eq_hatBasis_on_chain c hN j hx]]
    exact hδ x ⟨by dsimp [R₀]; linarith [hx.1, neg_abs_le x0, le_max_left |x0| |xN|],
      by dsimp [R₀]; linarith [hx.2, le_abs_self xN, le_max_right |x0| |xN|]⟩
  refine ⟨hlam_nonneg, ω, u, ?_, hfreq_bound, hmode_ev, hchain_approx, hext_approx⟩
  rw [isSubwavelengthResonance_iff]
  refine ⟨hmode_ev.mono fun δ ⟨hu_nz, hsol, _⟩ ↦ ⟨u δ, hu_nz, hsol⟩,
    by simpa [ω] using hs_tendsto.mul (hζ_cd.continuousAt.tendsto.comp hs_tendsto)⟩

/-- Asymptotic reduction of the one-dimensional subwavelength Helmholtz resonance problem to the
general `N × N` capacitance matrix eigenvalue problem: all `N` scaled eigenvalues
`lam i = (isHermitian_capacitanceMatrix c.spacing).eigenvalues i / c.ell` are non-negative and
pairwise distinct (simple), and they correspond to `N` pairwise distinct subwavelength resonant
frequency branches `ω i (δ) = v_b √(δ * lam i) + O(δ)` and `1`-dimensional Helmholtz eigenmodes
`u i (δ)` approximated to order `O(√δ)` by `hatBasis` on `[xL 0, xR (N - 1)]` (and hence on
`c.resonatorSet`) and by `extendedHatBasis` on every compact interval `[-R, R]`. -/
theorem reduction_to_capacitance_matrix {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (mat : MaterialParams) :
    let hH := isHermitian_capacitanceMatrix c.spacing
    let lam : Fin N → ℝ := fun i ↦ hH.eigenvalues i / c.ell
    let a : Fin N → Fin N → ℝ := fun i ↦ ⇑(hH.eigenvectorBasis i)
    Function.Injective lam ∧
    (∀ i : Fin N, 0 ≤ lam i ∧ a i ≠ 0 ∧
      capacitanceMatrix c.spacing *ᵥ a i = (lam i * c.ell) • a i) ∧
    ∃ ω : Fin N → ℝ → ℂ, ∃ u : Fin N → ℝ → ℝ → ℂ,
      (∀ i j : Fin N, i ≠ j → ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ω i δ ≠ ω j δ) ∧
      ∀ i : Fin N,
        IsSubwavelengthResonance c mat (ω i) ∧
        (∃ C > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖ω i δ - (mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ)‖ ≤ C * δ) ∧
        (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), u i δ ≠ 0 ∧
          IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω i δ) (u i δ) ∧
          ∀ w : ℝ → ℂ, IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω i δ) w →
            ∃ γ : ℂ, w = γ • u i δ) ∧
        (∃ C' > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          (∀ x ∈ Set.Icc (c.xL ⟨0, hN⟩) (c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩),
            ‖u i δ x - ∑ j : Fin N, (a i j : ℂ) * (hatBasis c j x : ℂ)‖ ≤
              C' * Real.sqrt δ) ∧
          (∀ x ∈ c.resonatorSet,
            ‖u i δ x - ∑ j : Fin N, (a i j : ℂ) * (hatBasis c j x : ℂ)‖ ≤
              C' * Real.sqrt δ)) ∧
        (∀ R : ℝ, 0 < R → ∃ CR > 0, ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ∀ x ∈ Set.Icc (-R) R,
            ‖u i δ x - ∑ j : Fin N, (a i j : ℂ) * (extendedHatBasis c j x : ℂ)‖ ≤
              CR * Real.sqrt δ) := by
  dsimp only; let hH := isHermitian_capacitanceMatrix c.spacing
  let lam : Fin N → ℝ := fun i ↦ hH.eigenvalues i / c.ell
  let a : Fin N → Fin N → ℝ := fun i ↦ ⇑(hH.eigenvectorBasis i)
  have hinj_lam : Function.Injective lam := fun _ _ hij ↦
    (simple_eigenvalues_capacitanceMatrix c.hspacing).2.1 ((div_left_inj₀ c.hell.ne').mp hij)
  have ha_eig (i : Fin N) : a i ≠ 0 ∧
      capacitanceMatrix c.spacing *ᵥ a i = (lam i * c.ell) • a i := by
    let ui : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis i
    have hnz : a i ≠ 0 := fun h0 ↦ by
      have hnorm : ‖ui‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      rw [show ui = 0 by ext k; exact congrFun h0 k, norm_zero] at hnorm; norm_num at hnorm
    have hmv := hH.mulVec_eigenvectorBasis i
    rw [show hH.eigenvalues i = lam i * c.ell from (div_mul_cancel₀ _ c.hell.ne').symm] at hmv
    exact ⟨hnz, hmv⟩
  have hbranch (i : Fin N) :=
    subwavelength_resonance_of_eigenpair hN c mat (ha_eig i).1 (ha_eig i).2
  let ω : Fin N → ℝ → ℂ := fun i ↦ (hbranch i).2.choose
  let u : Fin N → ℝ → ℝ → ℂ := fun i ↦ (hbranch i).2.choose_spec.choose
  have hspec (i : Fin N) := (hbranch i).2.choose_spec.choose_spec
  refine ⟨hinj_lam, fun i ↦ ⟨(hbranch i).1, (ha_eig i).1, (ha_eig i).2⟩, ω, u, ?_, fun i ↦ ?_⟩
  · intro i j hij
    obtain ⟨Ci, _, hevi⟩ := (hspec i).2.1; obtain ⟨Cj, _, hevj⟩ := (hspec j).2.1
    have hne_sqrt : Real.sqrt (lam i) ≠ Real.sqrt (lam j) := fun h ↦
      hij (hinj_lam (by rw [← Real.sq_sqrt (hbranch i).1, ← Real.sq_sqrt (hbranch j).1, h]))
    let gap : ℝ := mat.waveSpeedB * |Real.sqrt (lam i) - Real.sqrt (lam j)|
    have h0 : Tendsto (fun δ : ℝ ↦ (Ci + Cj + 1) * Real.sqrt δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [hevi, hevj, self_mem_nhdsWithin,
      h0.eventually (Iio_mem_nhds (mul_pos mat.waveSpeedB_pos
        (abs_pos.mpr (sub_ne_zero.mpr hne_sqrt))))] with δ hbdi hbdj hδ_pos hmul_lt h_eq
    have hlead_diff : ‖(mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ) -
        (mat.waveSpeedB * Real.sqrt (δ * lam j) : ℂ)‖ = gap * Real.sqrt δ := by
      rw [show (mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ) -
          (mat.waveSpeedB * Real.sqrt (δ * lam j) : ℂ) =
          ((mat.waveSpeedB * (Real.sqrt (lam i) - Real.sqrt (lam j)) * Real.sqrt δ : ℝ) : ℂ) by
        rw [Real.sqrt_mul hδ_pos.le, Real.sqrt_mul hδ_pos.le]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos mat.waveSpeedB_pos,
        abs_of_pos (Real.sqrt_pos.mpr hδ_pos)]
    have htri : gap * Real.sqrt δ ≤
        ‖ω i δ - (mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ)‖ +
          ‖ω j δ - (mat.waveSpeedB * Real.sqrt (δ * lam j) : ℂ)‖ := by
      rw [← hlead_diff, h_eq, show (mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ) -
          (mat.waveSpeedB * Real.sqrt (δ * lam j) : ℂ) =
          -(ω j δ - (mat.waveSpeedB * Real.sqrt (δ * lam i) : ℂ)) +
            (ω j δ - (mat.waveSpeedB * Real.sqrt (δ * lam j) : ℂ)) by ring]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    have hδ_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
    nlinarith [Real.sqrt_pos.mpr hδ_pos, hδ_eq]
  · obtain ⟨hsub, hfreq, hmode, ⟨C', hC', hchain⟩, hext⟩ := hspec i
    refine ⟨hsub, hfreq, hmode, ⟨C', hC', hchain.mono fun δ hδ ↦ ⟨hδ, fun x hx ↦ ?_⟩⟩, hext⟩
    rw [ResonatorChain.resonatorSet_def, Set.mem_iUnion] at hx; obtain ⟨k, hk⟩ := hx
    exact hδ x ⟨(xL_mono c (Nat.zero_le _)).trans hk.1.le,
      hk.2.le.trans (xR_mono c (show k ≤ finLast hN by change k.1 ≤ N - 1; have := k.2; omega))⟩

/-! ## Counterexamples for Exterior Support and `O(√δ)` Sharpness -/

/-- Every constant function `x ↦ A` is an exact classical solution of `IsHelmholtzSolution` at
zero frequency `ω = 0` for any resonator chain, wave speeds, and contrast parameter. -/
theorem const_isHelmholtzSolution_zero {N : ℕ} (c : ResonatorChain N) (v vB δ : ℝ) (A : ℂ) :
    IsHelmholtzSolution c v vB δ 0 (fun _ ↦ A) := by
  have hd : deriv (fun _ : ℝ ↦ A) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  refine (isHelmholtzSolution_iff _ _ _ _ _ _).mpr ⟨fun _ _ ↦ ⟨differentiableAt_const A,
      by rw [hd]; exact differentiableAt_const 0, by simp [hd]⟩,
    fun _ _ ↦ ⟨differentiableAt_const A, by rw [hd]; exact differentiableAt_const 0,
      by simp [hd]⟩, continuous_const,
    fun _ ↦ ⟨0, 0, by rw [hd]; exact tendsto_const_nhds, by rw [hd]; exact tendsto_const_nhds,
      by ring⟩,
    fun _ ↦ ⟨0, 0, by rw [hd]; exact tendsto_const_nhds, by rw [hd]; exact tendsto_const_nhds,
      by ring⟩, fun _ ↦ ⟨fun _ _ ↦ by simp [hd], fun _ _ ↦ by simp [hd]⟩⟩

/-- On the left exterior half-line `x < c.xL ⟨0, hN⟩`, every compactly supported `hatBasis`
linear combination vanishes identically, whereas non-zero constant zero-frequency Helmholtz modes
remain non-zero there. -/
theorem hatBasis_sum_eq_zero_of_lt_xL_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (a : Fin N → ℝ) {x : ℝ} (hx : x < c.xL ⟨0, hN⟩) :
    (∑ j : Fin N, (a j : ℂ) * (hatBasis c j x : ℂ)) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [hatBasis_eq_zero_of_left_bound c j (hx.trans_le (xL_mono c (Nat.zero_le _)))
      (fun _ ↦ hx.le.trans ((xL_mono c (Nat.zero_le _)).trans (c.xL_lt_xR _).le)),
      Complex.ofReal_zero, mul_zero]

/-- Counterexample on a three-resonator chain proving that the `O(√δ)` resonator eigenmode error
cannot be strengthened to `O(δ)`: for `N = 3`, `ℓ = 1`, unit spacings, unit wave speeds, and the
positive simple capacitance eigenvalue `lam = 3`, no eigenvector `a ≠ 0`, resonant frequency
branch `ω(δ) = v_b √(δ lam) + O(δ)`, and Helmholtz solution family `u(δ)` can satisfy
`‖u δ x - ∑ j, a j * hatBasis c j x‖ = O(δ)` on `c.resonatorSet` as `δ → 0⁺`. -/
theorem helmholtz_eigenmode_not_bigO_delta_counterexample :
    ∃ (c : ResonatorChain 3) (mat : MaterialParams) (lam : ℝ), 0 < lam ∧
      (∃ a₀ : Fin 3 → ℝ, a₀ ≠ 0 ∧ capacitanceMatrix c.spacing *ᵥ a₀ = (lam * c.ell) • a₀) ∧
      ¬ ∃ (a : Fin 3 → ℝ) (ω : ℝ → ℂ) (u : ℝ → ℝ → ℂ) (C : ℝ), a ≠ 0 ∧
        capacitanceMatrix c.spacing *ᵥ a = (lam * c.ell) • a ∧ 0 < C ∧
        ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          ‖ω δ - (mat.waveSpeedB * Real.sqrt (δ * lam) : ℂ)‖ ≤ C * δ ∧
          IsHelmholtzSolution c mat.waveSpeed mat.waveSpeedB δ (ω δ) (u δ) ∧
          ∀ x ∈ c.resonatorSet,
            ‖u δ x - ∑ j : Fin 3, (a j : ℂ) * (hatBasis c j x : ℂ)‖ ≤ C * δ := by
  let c : ResonatorChain 3 :=
    { ell := 1, spacing := ![1, 1], hell := zero_lt_one,
      hspacing := fun i ↦ by fin_cases i <;> norm_num }
  let mat : MaterialParams :=
    { kappaB := 1, rhoB := 1, kappa := 1, rho := 1,
      hkappaB := zero_lt_one, hrhoB := zero_lt_one, hkappa := zero_lt_one, hrho := zero_lt_one }
  let a₀ : Fin 3 → ℝ := ![1, -2, 1]
  have ha₀_eig : capacitanceMatrix c.spacing *ᵥ a₀ = ((3 : ℝ) * c.ell) • a₀ := by
    ext i; rw [capacitanceMatrix_mulVec_apply_flux]; fin_cases i <;> simp [c, a₀] <;> norm_num
  refine ⟨c, mat, 3, by norm_num,
    ⟨a₀, fun h ↦ by have := congrFun h 0; norm_num [a₀] at this, ha₀_eig⟩, ?_⟩
  rintro ⟨a, ω, u, C, ha_ne, ha_eig, hC, hev⟩
  rw [show mat.waveSpeed = 1 by simp [mat], show mat.waveSpeedB = 1 by simp [mat]] at hev
  obtain ⟨ha0_ne, ha_poly, _⟩ := shootPolyAB_eval_eq_eigenvector c (by decide) ha_ne ha_eig
  have ha1 : a 1 = -2 * a 0 := by
    have h := (ha_poly 1).symm; simp [shootPolyAB_zero, shootPolyAB_succ, c] at h; linarith
  have ha2 : a 2 = a 0 := by
    have h := (ha_poly 2).symm; simp [shootPolyAB_zero, shootPolyAB_succ, c] at h; linarith
  have ha_lin : (5 : ℂ) * (a 0 : ℂ) + 3 * (a 1 : ℂ) + (a 2 : ℂ) = 0 := by
    exact_mod_cast (show 5 * a 0 + 3 * a 1 + a 2 = 0 by linarith)
  let Φ : ℂ × ℂ → ℂ := fun p ↦ 5 * (shootAB c 1 1 p.1 p.2 0).1 +
    3 * (shootAB c 1 1 p.1 p.2 1).1 + (shootAB c 1 1 p.1 p.2 2).1
  let z₀ : ℂ := (Real.sqrt 3 : ℂ)
  have hz₀_sq : z₀ ^ 2 = 3 := by
    dsimp [z₀]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hΦ_zero (ζ : ℂ) : Φ (0, ζ) = (ζ ^ 2 - 3) ^ 2 := by
    dsimp [Φ]; rw [shootAB_zero_eq_aeval, shootAB_zero_eq_aeval, shootAB_zero_eq_aeval]
    simp [shootPolyAB_zero, shootPolyAB_succ, c, map_add, map_sub, map_mul, aeval_X]; ring
  have hΦ_cd : ContDiff ℂ (1 : WithTop ℕ∞) Φ :=
    ((contDiff_const.mul (contDiff_fst.comp (contDiff_shootAB c 1 1 0))).add
      (contDiff_const.mul (contDiff_fst.comp (contDiff_shootAB c 1 1 1)))).add
      (contDiff_fst.comp (contDiff_shootAB c 1 1 2))
  have hd_w : HasDerivAt (fun w : ℂ ↦ Φ (w, z₀)) (-2 * Complex.I * z₀) 0 := by
    let f : ℂ → ℂ := fun w ↦ Φ (w, z₀)
    let cw := fun w : ℂ ↦ Complex.cos (w * z₀); let sw := fun w : ℂ ↦ cSinc (w * z₀)
    let ψ : ℂ → ℂ := fun w ↦ -2 * Complex.I * z₀ * (cw w * sw w *
      ((w ^ 2 + 1) * (2 * cw w ^ 2 + 3 - 3 * sw w ^ 2 * (w ^ 4 + 1))))
    have hodd (w : ℂ) : f w - f (-w) = w * ψ w := by
      have hc0 : c.spacing ⟨0, by decide⟩ = 1 := by simp [c]
      have hc1 : c.spacing ⟨1, by decide⟩ = 1 := by simp [c]
      simp only [f, Φ, shootAB_zero, shootAB_succ, show (0 : ℕ) < 3 - 1 by decide,
        show (1 : ℕ) < 3 - 1 by decide, ↓reduceDIte, show c.ell = 1 from rfl, hc0, hc1,
        shootGapStep_apply, shootResUR_apply, shootResDR_apply, shootKappa_apply, helmSinc_apply,
        Complex.ofReal_one, div_one, mul_one, one_mul, neg_mul, Complex.cos_neg, cSinc_neg,
        mul_pow, hz₀_sq, cw, sw, ψ]
      ring
    have hf_d : HasDerivAt f (deriv f 0) 0 :=
      ((hΦ_cd.contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        one_ne_zero).hasDerivAt
    have hneg_d : HasDerivAt (fun w ↦ f (-w)) (deriv f 0 * (-1)) 0 :=
      (by simpa using hf_d : HasDerivAt f (deriv f 0) (-0)).comp 0 (hasDerivAt_neg 0)
    have hcw_cd : ContDiff ℂ 1 cw := Complex.contDiff_cos.comp (contDiff_id.mul contDiff_const)
    have hsw_cd : ContDiff ℂ 1 sw := contDiff_cSinc.comp (contDiff_id.mul contDiff_const)
    have hψ_cd : ContDiff ℂ 1 ψ := contDiff_const.mul ((hcw_cd.mul hsw_cd).mul
      (((contDiff_id.pow 2).add contDiff_const).mul
        (((contDiff_const.mul (hcw_cd.pow 2)).add contDiff_const).sub
          ((contDiff_const.mul (hsw_cd.pow 2)).mul ((contDiff_id.pow 4).add contDiff_const)))))
    have heq_d := ((hf_d.sub hneg_d).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (hodd w).symm)).unique ((hasDerivAt_id (0 : ℂ)).mul
      (hψ_cd.contDiffAt.differentiableAt one_ne_zero).hasDerivAt)
    simp only [id_eq, one_mul, zero_mul, add_zero, ψ, cw, sw, Complex.cos_zero,
      cSinc_zero] at heq_d
    exact hf_d.congr_deriv (by linear_combination heq_d / 2)
  let g1 : ℂ × ℂ → ℂ := fun p ↦ Φ p - Φ (0, p.2)
  have hg1_cd : ContDiffAt ℂ 1 g1 (0, z₀) :=
    hΦ_cd.contDiffAt.sub (hΦ_cd.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_snd))
  have hg1_d : HasFDerivAt g1 (fderiv ℂ g1 (0, z₀)) (0, z₀) :=
    (hg1_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hLg10 : (fderiv ℂ g1 (0, z₀)) (1, 0) = -2 * Complex.I * z₀ := by
    have hd := (hg1_d.comp (0 : ℂ) ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const z₀ 0))).hasDerivAt
    simpa [g1] using hd.unique (hd_w.sub (hasDerivAt_const 0 (Φ (0, z₀))))
  have hLg01 : (fderiv ℂ g1 (0, z₀)) (0, 1) = 0 := by
    have hd :=
      (hg1_d.comp z₀ ((hasFDerivAt_const (0 : ℂ) z₀).prodMk (hasFDerivAt_id z₀))).hasDerivAt
    have hconst : g1 ∘ (fun ζ : ℂ ↦ ((0 : ℂ), ζ)) = fun _ ↦ (0 : ℂ) :=
      funext fun _ ↦ sub_self _
    rw [hconst] at hd
    simpa using hd.unique (hasDerivAt_const z₀ (0 : ℂ))
  let ε : ℝ := Real.sqrt 3 / (2 * (1 + C))
  have hε : 0 < ε := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  obtain ⟨r_o, hr_o, hball_o⟩ := Metric.mem_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hg1_d) hε)
  have ha0_abs : 0 < |a 0| := abs_pos.mpr ha0_ne
  have hsqrt_t : Tendsto (fun δ : ℝ ↦ Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hsqrt_lt (k : ℝ) {b : ℝ} (hb : 0 < b) :
      ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), k * Real.sqrt δ < b :=
    (show Tendsto (fun δ : ℝ ↦ k * Real.sqrt δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      simpa using tendsto_const_nhds.mul hsqrt_t).eventually (Iio_mem_nhds hb)
  have hz_bound_ev : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      C ^ 2 * (2 * Real.sqrt 3 + C * Real.sqrt δ) ^ 2 * Real.sqrt δ < Real.sqrt 3 / 2 := by
    have ht : Tendsto (fun δ : ℝ ↦ C ^ 2 * (2 * Real.sqrt 3 + C * Real.sqrt δ) ^ 2 * Real.sqrt δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (tendsto_const_nhds (x := C ^ 2)).mul
        ((((tendsto_const_nhds (x := 2 * Real.sqrt 3)).add
          ((tendsto_const_nhds (x := C)).mul hsqrt_t)).pow 2).mul hsqrt_t)
      simpa only [mul_zero, mul_assoc] using h
    exact ht.eventually (Iio_mem_nhds (half_pos (Real.sqrt_pos.mpr (by norm_num))))
  have hev2 : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), C * δ < |a 0| / 2 :=
    (show Tendsto (fun δ : ℝ ↦ C * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      simpa using tendsto_const_nhds.mul
        (continuous_id.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto).eventually
      (Iio_mem_nhds (half_pos ha0_abs))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨δ, ⟨⟨hδ_pos, hmul1⟩, ⟨hCδ, hmul3, hzb⟩, hω_bd, hu_sol, hu_bd⟩⟩ :=
    ((eventually_mem_nhdsWithin.and (hsqrt_lt (1 + C) (half_pos hr_o))).and
      ((hev2.and ((hsqrt_lt (18 * C + 1)
        (mul_pos ha0_abs (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)))).and
        hz_bound_ev)).and hev)).exists
  have h_endpt (j : Fin 3) : ‖u δ (c.xL j) - (a j : ℂ)‖ ≤ C * δ := by
    have hu_cont : Continuous (u δ) := ((isHelmholtzSolution_iff _ _ _ _ _ _).mp hu_sol).2.2.1
    have : (nhdsWithin (c.xL j) (Set.Ioi (c.xL j))).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto ((((hu_cont.sub continuous_const).norm).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsGT (c.xL_lt_xR j)) fun x hx ↦ ?_)
    have hsum : (∑ k : Fin 3, (a k : ℂ) * (hatBasis c k x : ℂ)) = (a j : ℂ) := by
      refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)).trans ?_
      · rw [hatBasis_eq_zero_of_mem_other_Icc c hkj ⟨hx.1.le, hx.2.le⟩,
          Complex.ofReal_zero, mul_zero]
      · rw [hatBasis_of_mem_Icc c j ⟨hx.1.le, hx.2.le⟩, Complex.ofReal_one, mul_one]
    simpa [hsum] using hu_bd x (c.resonatorSet_def ▸ Set.mem_iUnion.mpr ⟨j, hx⟩)
  let σ : ℂ := (Real.sqrt δ : ℂ); let z : ℂ := ω δ / σ
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
  have hσ_norm : ‖σ‖ = Real.sqrt δ := by
    dsimp [σ]; rw [Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  let A : ℂ := u δ (c.xL 0)
  have hu_xL (j : Fin 3) : u δ (c.xL j) = A * (shootAB c 1 1 σ z j.1).1 := by
    rw [(eq_shootMode_of_isHelmholtzSolution c (by decide) hδ_pos (ω δ) hu_sol).1 (c.xL j),
      shootMode_of_mem_resonator_Icc c (by decide) 1 1 σ z j ⟨le_rfl, (c.xL_lt_xR j).le⟩,
      helmPiece_self]; rfl
  have hAΦ_le : ‖A‖ * ‖Φ (σ, z)‖ ≤ 9 * C * δ := by
    have h0 := hu_xL 0; have h1 := hu_xL 1; have h2 := hu_xL 2
    rw [← norm_mul, show A * Φ (σ, z) = 5 * (u δ (c.xL 0) - (a 0 : ℂ)) +
        3 * (u δ (c.xL 1) - (a 1 : ℂ)) + (u δ (c.xL 2) - (a 2 : ℂ)) by
      dsimp [Φ] at *; linear_combination -5 * h0 - 3 * h1 - h2 + ha_lin]
    have ht1 := norm_add_le
      (5 * (u δ (c.xL 0) - (a 0 : ℂ)) + 3 * (u δ (c.xL 1) - (a 1 : ℂ))) (u δ (c.xL 2) - (a 2 : ℂ))
    have ht2 := norm_add_le (5 * (u δ (c.xL 0) - (a 0 : ℂ))) (3 * (u δ (c.xL 1) - (a 1 : ℂ)))
    rw [norm_mul, norm_mul, show ‖(5 : ℂ)‖ = 5 by norm_num,
      show ‖(3 : ℂ)‖ = 3 by norm_num] at ht2
    linarith [h_endpt 0, h_endpt 1, h_endpt 2]
  have hA_ge : |a 0| / 2 ≤ ‖A‖ := by
    have htri := norm_add_le ((a 0 : ℂ) - A) A
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at htri
    linarith [h_endpt 0]
  have hz_diff : ‖z - z₀‖ ≤ C * Real.sqrt δ := by
    have hmul : σ * z = ω δ := mul_div_cancel₀ (ω δ) (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
    rw [show ω δ - ((1 : ℝ) : ℂ) * (Real.sqrt (δ * 3) : ℂ) = σ * (z - z₀) by
      dsimp [z₀, σ] at hmul ⊢; rw [Real.sqrt_mul hδ_pos.le, one_mul, Complex.ofReal_mul]
      linear_combination -hmul, norm_mul, hσ_norm] at hω_bd
    exact le_of_mul_le_mul_left (hω_bd.trans_eq (by nlinarith [Real.mul_self_sqrt hδ_pos.le]))
      hsqrt_pos
  have hp_norm : ‖((σ, z) : ℂ × ℂ) - (0, z₀)‖ ≤ (1 + C) * Real.sqrt δ := by
    rw [Prod.norm_def]; simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hσ_norm]
    exact max_le (by nlinarith [hC, hsqrt_pos]) (by nlinarith [hsqrt_pos])
  have hg1_err : ‖g1 (σ, z) - (-2 * Complex.I * z₀ * σ)‖ ≤ (Real.sqrt 3 / 2) * Real.sqrt δ := by
    have h1 : ‖g1 (σ, z) - g1 (0, z₀) - (fderiv ℂ g1 (0, z₀)) ((σ, z) - (0, z₀))‖ ≤
        ε * ‖(σ, z) - (0, z₀)‖ := @hball_o (σ, z) (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hLg : (fderiv ℂ g1 (0, z₀)) ((σ, z) - (0, z₀)) = -2 * Complex.I * z₀ * σ := by
      rw [show (σ, z) - ((0 : ℂ), z₀) = σ • ((1 : ℂ), (0 : ℂ)) + (z - z₀) • ((0 : ℂ), (1 : ℂ))
          by ext <;> simp, map_add, map_smul, map_smul, hLg10, hLg01]; simp; ring
    rw [show g1 (0, z₀) = 0 from sub_self _, sub_zero, hLg] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hp_norm hε.le)).trans_eq
      (by dsimp [ε]; field_simp [(by positivity : (0 : ℝ) < 1 + C).ne'])
  have hz₀_norm : ‖z₀‖ = Real.sqrt 3 := by
    dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hΦ0_le : ‖Φ (0, z)‖ ≤ (Real.sqrt 3 / 2) * Real.sqrt δ := by
    rw [hΦ_zero, show z ^ 2 - 3 = (z - z₀) * (z + z₀) by rw [← hz₀_sq]; ring, mul_pow,
      norm_mul, norm_pow, norm_pow]
    have hz_plus : ‖z + z₀‖ ≤ 2 * Real.sqrt 3 + C * Real.sqrt δ := by
      have htri := norm_add_le (z - z₀) (2 * z₀)
      rw [show (z - z₀) + 2 * z₀ = z + z₀ by ring, norm_mul, Complex.norm_ofNat, hz₀_norm] at htri
      linarith
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hz_diff 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hz_plus 2
    have hmul := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    rw [show (C * Real.sqrt δ) ^ 2 * (2 * Real.sqrt 3 + C * Real.sqrt δ) ^ 2 =
        C ^ 2 * (2 * Real.sqrt 3 + C * Real.sqrt δ) ^ 2 * Real.sqrt δ * Real.sqrt δ by ring] at hmul
    nlinarith [hmul, hzb, hsqrt_pos]
  have hΦ_ge : Real.sqrt 3 * Real.sqrt δ ≤ ‖Φ (σ, z)‖ := by
    have hlin : ‖-2 * Complex.I * z₀ * σ‖ = 2 * Real.sqrt 3 * Real.sqrt δ := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
        hz₀_norm, hσ_norm]; ring
    have htri1 := norm_add_le (g1 (σ, z) - (-2 * Complex.I * z₀ * σ)) (-(g1 (σ, z)))
    have htri2 := norm_add_le (Φ (σ, z)) (-(Φ (0, z)))
    rw [show (g1 (σ, z) - (-2 * Complex.I * z₀ * σ)) + -(g1 (σ, z)) =
        -(-2 * Complex.I * z₀ * σ) by ring, norm_neg, norm_neg] at htri1
    rw [show Φ (σ, z) + -(Φ (0, z)) = g1 (σ, z) by rfl, norm_neg] at htri2
    linarith
  have hprod_ge :=
    mul_le_mul hA_ge hΦ_ge (by positivity) ((by positivity : 0 ≤ |a 0| / 2).trans hA_ge)
  rw [show δ = Real.sqrt δ * Real.sqrt δ from (Real.mul_self_sqrt hδ_pos.le).symm] at hAΦ_le
  nlinarith [hsqrt_pos, ha0_abs]

end Papers.arxiv_2312_09667
