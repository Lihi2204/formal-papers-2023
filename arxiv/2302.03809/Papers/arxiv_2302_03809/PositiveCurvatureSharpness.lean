module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809 (v1),
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.SharpnessExamples

/-!
# Positive-Curvature Circle Models and Crystallographic Sharpness Bound (Section 7.4)

Formalization of Section 7.4 (`\label{subsec:k>0}`, `affine_lattice.tex`, lines 2023–2096) and
Figure 3 (`\label{fig:circ_example}`):
- `circlePosCurv`: the constant positive affine curvature ($k_0 > 0$) unit-speed circle
  $c(s) = (r \cos(\sqrt{k_0}\,s), r \sin(\sqrt{k_0}\,s))$ of radius $r = k_0^{-3/4}$.
- `crystallographic_two_cos_int_classification` & `rotation_preserving_lattice_two_cos_int`:
  crystallographic restriction $2\cos\theta \in \{-2, -1, 0, 1, 2\}$ for lattice-preserving
  rotations.
- `circlePosCurv_four_equally_spaced_crystal_bound`: if four distinct equally spaced lattice points
  lie on `circlePosCurv k₀` with $\mathrm{area}(\triangle p_1 p_2 p_3) = A_\Lambda / 2$, then the
  lattice-preserving special affine motion from Proposition 7.2 is a Euclidean rotation by
  $\theta = \sqrt{k_0}\,L$ with $\cos\theta \in \{0, 1/2\}$ and
  $\#(\Lambda \cap \mathcal{C}) \le 6$.
- `circle_square_and_hexagonal_witnesses`: realization of the square ($4$-point) and hexagonal
  ($6$-point) sharp configurations of Figure 3 together with their triangle-area sharpness
  equalities.
-/

namespace Papers.arxiv_2302_03809

open Set

public section

section PositiveCurvatureCircleModel

/-- **Section 7.4 (lines 2029–2034):**
The constant positive affine curvature ($k_0 > 0$) circle centered at the origin of radius
$r = k_0^{-3/4}$ with affine unit-speed parameterization
$c(s) = (r \cos(\sqrt{k_0}\,s), r \sin(\sqrt{k_0}\,s))$. -/
@[expose] noncomputable def circlePosCurv (k₀ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let r := k₀ ^ (-(3 / 4 : ℝ))
  let ω := Real.sqrt k₀
  WithLp.toLp 2 ![r * Real.cos (ω * s), r * Real.sin (ω * s)]

private noncomputable def circleProjCoord (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma circlePosCurv_contDiff (k₀ : ℝ) : ContDiff ℝ ⊤ (circlePosCurv k₀) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContDiff ℝ ⊤ (fun s : ℝ ↦
      ![k₀ ^ (-(3 / 4 : ℝ)) * Real.cos (Real.sqrt k₀ * s),
        k₀ ^ (-(3 / 4 : ℝ)) * Real.sin (Real.sqrt k₀ * s)]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact e.contDiff.comp hpi

private lemma circlePosCurv_deriv (k₀ s : ℝ) :
    deriv (circlePosCurv k₀) s =
      let r := k₀ ^ (-(3 / 4 : ℝ))
      let ω := Real.sqrt k₀
      WithLp.toLp 2 ![-r * ω * Real.sin (ω * s), r * ω * Real.cos (ω * s)] := by
  have hdiff : DifferentiableAt ℝ (circlePosCurv k₀) s :=
    ((circlePosCurv_contDiff k₀).of_le le_top).differentiable one_ne_zero s
  ext i; fin_cases i
  · have hfun : (fun t ↦ circleProjCoord 0 (circlePosCurv k₀ t)) =
        fun t ↦ k₀ ^ (-(3 / 4 : ℝ)) * Real.cos (Real.sqrt k₀ * t) := funext fun _ ↦ rfl
    have h0 : HasDerivAt (fun t ↦ circleProjCoord 0 (circlePosCurv k₀ t))
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ * Real.sin (Real.sqrt k₀ * s)) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_cos (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (k₀ ^ (-(3 / 4 : ℝ)))).congr_deriv ?_
      ring
    have hp := ((circleProjCoord 0).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h0.deriv
  · have hfun : (fun t ↦ circleProjCoord 1 (circlePosCurv k₀ t)) =
        fun t ↦ k₀ ^ (-(3 / 4 : ℝ)) * Real.sin (Real.sqrt k₀ * t) := funext fun _ ↦ rfl
    have h1 : HasDerivAt (fun t ↦ circleProjCoord 1 (circlePosCurv k₀ t))
        (k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ * Real.cos (Real.sqrt k₀ * s)) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_sin (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (k₀ ^ (-(3 / 4 : ℝ)))).congr_deriv ?_
      ring
    have hp := ((circleProjCoord 1).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h1.deriv

private lemma circlePosCurv_deriv2 (k₀ s : ℝ) :
    iteratedDeriv 2 (circlePosCurv k₀) s =
      let r := k₀ ^ (-(3 / 4 : ℝ))
      let ω := Real.sqrt k₀
      WithLp.toLp 2 ![-r * ω ^ 2 * Real.cos (ω * s), -r * ω ^ 2 * Real.sin (ω * s)] := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hcd2 : DifferentiableAt ℝ (deriv (circlePosCurv k₀)) s :=
    (((contDiff_succ_iff_deriv (n := 1)).1
      ((circlePosCurv_contDiff k₀).of_le (by norm_num))).2.2.differentiable
      (by norm_num)).differentiableAt
  ext i; fin_cases i
  · have hfun : (fun t ↦ circleProjCoord 0 (deriv (circlePosCurv k₀) t)) =
        fun t ↦ -k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ * Real.sin (Real.sqrt k₀ * t) :=
      funext fun t ↦ by rw [circlePosCurv_deriv]; rfl
    have h0 : HasDerivAt (fun t ↦ circleProjCoord 0 (deriv (circlePosCurv k₀) t))
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2 * Real.cos (Real.sqrt k₀ * s)) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_sin (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀)).congr_deriv ?_
      ring
    have hp := ((circleProjCoord 0).hasFDerivAt.comp_hasDerivAt s hcd2.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h0.deriv
  · have hfun : (fun t ↦ circleProjCoord 1 (deriv (circlePosCurv k₀) t)) =
        fun t ↦ k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ * Real.cos (Real.sqrt k₀ * t) :=
      funext fun t ↦ by rw [circlePosCurv_deriv]; rfl
    have h1 : HasDerivAt (fun t ↦ circleProjCoord 1 (deriv (circlePosCurv k₀) t))
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2 * Real.sin (Real.sqrt k₀ * s)) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_cos (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀)).congr_deriv ?_
      ring
    have hp := ((circleProjCoord 1).hasFDerivAt.comp_hasDerivAt s hcd2.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h1.deriv

private lemma circlePosCurv_deriv3 (k₀ s : ℝ) :
    iteratedDeriv 3 (circlePosCurv k₀) s = -(Real.sqrt k₀ ^ 2) • deriv (circlePosCurv k₀) s := by
  rw [iteratedDeriv_succ]
  have hcd3_eq : iteratedDeriv 2 (circlePosCurv k₀) =
      fun t : ℝ ↦ WithLp.toLp 2
        ![-(k₀ ^ (-(3 / 4 : ℝ))) * Real.sqrt k₀ ^ 2 * Real.cos (Real.sqrt k₀ * t),
          -(k₀ ^ (-(3 / 4 : ℝ))) * Real.sqrt k₀ ^ 2 * Real.sin (Real.sqrt k₀ * t)] :=
    funext fun t ↦ circlePosCurv_deriv2 k₀ t
  have hcd3 : DifferentiableAt ℝ (iteratedDeriv 2 (circlePosCurv k₀)) s := by
    rw [hcd3_eq]
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hpi : ContDiff ℝ ⊤ (fun t : ℝ ↦
        ![-(k₀ ^ (-(3 / 4 : ℝ))) * Real.sqrt k₀ ^ 2 * Real.cos (Real.sqrt k₀ * t),
          -(k₀ ^ (-(3 / 4 : ℝ))) * Real.sqrt k₀ ^ 2 * Real.sin (Real.sqrt k₀ * t)]) := by
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
      · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    exact ((e.contDiff.comp hpi).of_le le_top).differentiable one_ne_zero s
  ext i; fin_cases i
  · have hfun : (fun t ↦ circleProjCoord 0 (iteratedDeriv 2 (circlePosCurv k₀) t)) =
        fun t ↦ -k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2 * Real.cos (Real.sqrt k₀ * t) :=
      funext fun t ↦ by rw [circlePosCurv_deriv2]; rfl
    have h0 : HasDerivAt (fun t ↦ circleProjCoord 0 (iteratedDeriv 2 (circlePosCurv k₀) t))
        (-(Real.sqrt k₀ ^ 2) * deriv (circlePosCurv k₀) s 0) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_cos (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2)).congr_deriv ?_
      rw [circlePosCurv_deriv]; simp only [Matrix.cons_val_zero]; ring
    have hp := ((circleProjCoord 0).hasFDerivAt.comp_hasDerivAt s hcd3.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h0.deriv
  · have hfun : (fun t ↦ circleProjCoord 1 (iteratedDeriv 2 (circlePosCurv k₀) t)) =
        fun t ↦ -k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2 * Real.sin (Real.sqrt k₀ * t) :=
      funext fun t ↦ by rw [circlePosCurv_deriv2]; rfl
    have h1 : HasDerivAt (fun t ↦ circleProjCoord 1 (iteratedDeriv 2 (circlePosCurv k₀) t))
        (-(Real.sqrt k₀ ^ 2) * deriv (circlePosCurv k₀) s 1) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_sin (Real.sqrt k₀ * s)).comp s
        ((hasDerivAt_id' s).const_mul (Real.sqrt k₀))).const_mul
        (-k₀ ^ (-(3 / 4 : ℝ)) * Real.sqrt k₀ ^ 2)).congr_deriv ?_
      rw [circlePosCurv_deriv]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hp := ((circleProjCoord 1).hasFDerivAt.comp_hasDerivAt s hcd3.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h1.deriv

/-- **Section 7.4 (lines 2029–2034):**
For any $k_0 > 0$, `circlePosCurv k₀` is $C^\infty$, has unit affine speed (`IsAffineUnitSpeedOn`),
has constant affine curvature $k_0$, and lies on the circle of radius $r = k_0^{-3/4}$ centered
at the origin. -/
theorem circlePosCurv_unit_curv {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ContDiff ℝ ⊤ (circlePosCurv k₀) ∧
    IsAffineUnitSpeedOn (circlePosCurv k₀) univ ∧
    (∀ s : ℝ, affineCurvatureOn (circlePosCurv k₀) univ s = k₀) ∧
    (∀ s : ℝ, (circlePosCurv k₀ s) 0 ^ 2 + (circlePosCurv k₀ s) 1 ^ 2 =
      (k₀ ^ (-(3 / 4 : ℝ))) ^ 2) := by
  set r : ℝ := k₀ ^ (-(3 / 4 : ℝ))
  set ω : ℝ := Real.sqrt k₀
  have hω_sq : ω ^ 2 = k₀ := Real.sq_sqrt hk₀.le
  have hr_ω : r ^ 2 * ω ^ 3 = 1 := by
    have hω_rpow : ω = k₀ ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow k₀
    calc r ^ 2 * ω ^ 3
        = (k₀ ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) * (k₀ ^ ((1 / 2 : ℝ))) ^ (3 : ℕ) := by
            simp only [r, hω_rpow]
      _ = (k₀ ^ (-(3 / 4 : ℝ))) ^ ((2 : ℕ) : ℝ) * (k₀ ^ ((1 / 2 : ℝ))) ^ ((3 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = k₀ ^ ((-(3 / 4 : ℝ)) * (2 : ℕ)) * k₀ ^ (((1 / 2 : ℝ)) * (3 : ℕ)) := by
            rw [← Real.rpow_mul hk₀.le, ← Real.rpow_mul hk₀.le]
      _ = k₀ ^ ((-(3 / 4 : ℝ)) * (2 : ℕ) + ((1 / 2 : ℝ)) * (3 : ℕ)) :=
            (Real.rpow_add hk₀ _ _).symm
      _ = 1 := by
            have hexp : (-(3 / 4 : ℝ)) * ((2 : ℕ) : ℝ) + ((1 / 2 : ℝ)) * ((3 : ℕ) : ℝ) = 0 := by
              push_cast; norm_num
            rw [hexp, Real.rpow_zero]
  have hwronsk : ∀ s : ℝ, affineWronskianOn (circlePosCurv k₀) univ s = 1 := by
    intro s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ,
      circlePosCurv_deriv, circlePosCurv_deriv2]
    simp only [Affine.planarDetForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hcs : Real.sin (ω * s) ^ 2 + Real.cos (ω * s) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    calc (-r * ω * Real.sin (ω * s)) * (-r * ω ^ 2 * Real.sin (ω * s)) -
          (r * ω * Real.cos (ω * s)) * (-r * ω ^ 2 * Real.cos (ω * s))
        = (r ^ 2 * ω ^ 3) * (Real.sin (ω * s) ^ 2 + Real.cos (ω * s) ^ 2) := by ring
      _ = 1 * 1 := by rw [hr_ω, hcs]
      _ = 1 := mul_one 1
  refine ⟨circlePosCurv_contDiff k₀, ?_, ?_, ?_⟩
  · rw [isAffineUnitSpeedOn_iff]
    exact ⟨(circlePosCurv_contDiff k₀).contDiffOn.of_le (by norm_num), fun s _ ↦ hwronsk s⟩
  · intro s
    have hw := hwronsk s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ,
      Affine.planarDetForm_apply] at hw
    rw [affineCurvatureOn_apply, iteratedDerivWithin_univ, iteratedDerivWithin_univ,
      circlePosCurv_deriv3]
    simp only [Affine.planarDetForm_apply, PiLp.smul_apply, smul_eq_mul]
    calc (iteratedDeriv 2 (circlePosCurv k₀) s 0) *
            (-(ω ^ 2) * deriv (circlePosCurv k₀) s 1) -
          (iteratedDeriv 2 (circlePosCurv k₀) s 1) *
            (-(ω ^ 2) * deriv (circlePosCurv k₀) s 0)
        = ω ^ 2 * (deriv (circlePosCurv k₀) s 0 * iteratedDeriv 2 (circlePosCurv k₀) s 1 -
            deriv (circlePosCurv k₀) s 1 * iteratedDeriv 2 (circlePosCurv k₀) s 0) := by ring
      _ = k₀ * 1 := by rw [hω_sq, hw]
      _ = k₀ := mul_one k₀
  · intro s
    dsimp only [circlePosCurv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcs : Real.cos (ω * s) ^ 2 + Real.sin (ω * s) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    calc (r * Real.cos (ω * s)) ^ 2 + (r * Real.sin (ω * s)) ^ 2
        = r ^ 2 * (Real.cos (ω * s) ^ 2 + Real.sin (ω * s) ^ 2) := by ring
      _ = r ^ 2 := by rw [hcs, mul_one]

end PositiveCurvatureCircleModel

section CrystallographicPositiveCurvature

/-- **Section 7.4 (`\label{subsec:k>0}`, lines 2085–2088):**
If a rotation matrix of angle $\theta$ preserves a planar lattice, its trace $2\cos\theta$ is an
integer, so $2\cos\theta \in \{-2, -1, 0, 1, 2\}$ and $\cos\theta \in \{-1, -1/2, 0, 1/2, 1\}$
(crystallographic restriction to orders $1, 2, 3, 4, 6$). -/
theorem crystallographic_two_cos_int_classification {θ : ℝ} {n : ℤ}
    (h : 2 * Real.cos θ = n) :
    n ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) ∧
    (Real.cos θ = -1 ∨ Real.cos θ = -1 / 2 ∨ Real.cos θ = 0 ∨
      Real.cos θ = 1 / 2 ∨ Real.cos θ = 1) := by
  have hlo : (-2 : ℝ) ≤ (n : ℝ) := by linarith [Real.neg_one_le_cos θ]
  have hhi : (n : ℝ) ≤ 2 := by linarith [Real.cos_le_one θ]
  have hlo_z : (-2 : ℤ) ≤ n := by exact_mod_cast hlo
  have hhi_z : n ≤ 2 := by exact_mod_cast hhi
  interval_cases n
  · norm_num at h; refine ⟨by decide, Or.inl (by linarith)⟩
  · norm_num at h; refine ⟨by decide, Or.inr (Or.inl (by linarith))⟩
  · norm_num at h; refine ⟨by decide, Or.inr (Or.inr (Or.inl (by linarith)))⟩
  · norm_num at h; refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))⟩
  · norm_num at h; refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))⟩

/-- **Section 7.4 (`\label{subsec:k>0}`, lines 2078–2087):**
If a Euclidean rotation $M$ by angle $\theta$ maps a basis $(v_1, v_2)$ of $\mathbb{R}^2$ into
integer linear combinations of $(v_1, v_2)$, then
$\mathrm{tr}(M) = 2\cos\theta \in \mathbb{Z}$. -/
theorem rotation_preserving_lattice_two_cos_int
    (θ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hdet : Affine.planarDetForm ![v₁, v₂] ≠ 0)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ)
    (hv₁ : WithLp.toLp 2 ![Real.cos θ * v₁ 0 - Real.sin θ * v₁ 1,
      Real.sin θ * v₁ 0 + Real.cos θ * v₁ 1] = (a₁₁ : ℝ) • v₁ + (a₁₂ : ℝ) • v₂)
    (hv₂ : WithLp.toLp 2 ![Real.cos θ * v₂ 0 - Real.sin θ * v₂ 1,
      Real.sin θ * v₂ 0 + Real.cos θ * v₂ 1] = (a₂₁ : ℝ) • v₁ + (a₂₂ : ℝ) • v₂) :
    2 * Real.cos θ = ((a₁₁ + a₂₂ : ℤ) : ℝ) := by
  have h10 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv₁
  have h11 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv₁
  have h20 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv₂
  have h21 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv₂
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h11 h20 h21
  rw [Affine.planarDetForm_apply] at hdet
  have hprod : (2 * Real.cos θ - ((a₁₁ + a₂₂ : ℤ) : ℝ)) *
      (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
    push_cast
    linear_combination v₂ 1 * h10 - v₂ 0 * h11 - v₁ 1 * h20 + v₁ 0 * h21
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hdet)

private noncomputable def rotVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1]

private lemma circlePosCurv_add_eq_rotVec (k₀ s L : ℝ) :
    circlePosCurv k₀ (s + L) = rotVec (Real.sqrt k₀ * L) (circlePosCurv k₀ s) := by
  ext i; fin_cases i
  · dsimp only [circlePosCurv, rotVec]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_add, Real.cos_add]; ring
  · dsimp only [circlePosCurv, rotVec]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_add, Real.sin_add]; ring

private lemma rotVec_norm_sq (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rotVec θ v) 0 ^ 2 + (rotVec θ v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  dsimp only [rotVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, one_mul]

private lemma rotVec_inner (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v 0 * (rotVec θ v) 0 + v 1 * (rotVec θ v) 1 = Real.cos θ * (v 0 ^ 2 + v 1 ^ 2) := by
  dsimp only [rotVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma rotVec_add_rotVec_of_cos_zero {θ : ℝ} (hcos : Real.cos θ = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ (rotVec θ v) = -v := by
  have hsin2 : Real.sin θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  ext i; fin_cases i
  · dsimp only [rotVec]
    simp only [PiLp.neg_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hcos]
    ring_nf; rw [hsin2]; ring
  · dsimp only [rotVec]
    simp only [PiLp.neg_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hcos]
    ring_nf; rw [hsin2]; ring

private lemma rotVec_add_rotVec_of_cos_half {θ : ℝ} (hcos : Real.cos θ = 1 / 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ (rotVec θ v) = rotVec θ v - v := by
  have hsin2 : Real.sin θ ^ 2 = 3 / 4 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  ext i; fin_cases i
  · dsimp only [rotVec]
    simp only [PiLp.sub_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hcos]
    ring_nf; rw [hsin2]; ring
  · dsimp only [rotVec]
    simp only [PiLp.sub_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hcos]
    ring_nf; rw [hsin2]; ring

private lemma card_insert4_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 6 := by
  calc ({a, b, c, d} : Finset α).card
      ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c, d} : Finset α).card + 2 := by linarith [Finset.card_insert_le b {c, d}]
    _ ≤ ({d} : Finset α).card + 3 := by linarith [Finset.card_insert_le c {d}]
    _ ≤ 6 := by simp

private lemma card_insert6_le {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, d, e, f} : Finset α).card ≤ 6 := by
  calc ({a, b, c, d, e, f} : Finset α).card
      ≤ ({b, c, d, e, f} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c, d, e, f} : Finset α).card + 2 := by linarith [Finset.card_insert_le b {c, d, e, f}]
    _ ≤ ({d, e, f} : Finset α).card + 3 := by linarith [Finset.card_insert_le c {d, e, f}]
    _ ≤ ({e, f} : Finset α).card + 4 := by linarith [Finset.card_insert_le d {e, f}]
    _ ≤ ({f} : Finset α).card + 5 := by linarith [Finset.card_insert_le e {f}]
    _ ≤ 6 := by simp

private lemma square_lattice_circle_card_le
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr_pos : 0 < r)
    (hp₀_norm : p₀ 0 ^ 2 + p₀ 1 ^ 2 = r ^ 2)
    (hp₁_norm : p₁ 0 ^ 2 + p₁ 1 ^ 2 = r ^ 2)
    (hdot : p₀ 0 * p₁ 0 + p₀ 1 * p₁ 1 = 0)
    (hw : p₂ - p₁ = -p₀ - p₁) :
    ({q : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2}).ncard ≤ 6 := by
  let pts : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {p₀, p₀ + (p₁ - p₀), p₀ + (p₁ - p₀) + (p₂ - p₁), p₀ + (p₂ - p₁)}
  have hsub : {q : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2} ⊆
      (pts : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro q ⟨⟨m, n, rfl⟩, hq_rad⟩
    have hq_exp : p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁) =
        ((1 - (m : ℝ) - (n : ℝ))) • p₀ + ((m : ℝ) - (n : ℝ)) • p₁ := by
      rw [hw]; module
    have hnorm_q : (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)) 0 ^ 2 +
        (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)) 1 ^ 2 =
        ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + ((m : ℝ) - (n : ℝ)) ^ 2) * r ^ 2 := by
      rw [hq_exp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc ((1 - (m : ℝ) - (n : ℝ)) * p₀ 0 + ((m : ℝ) - (n : ℝ)) * p₁ 0) ^ 2 +
            ((1 - (m : ℝ) - (n : ℝ)) * p₀ 1 + ((m : ℝ) - (n : ℝ)) * p₁ 1) ^ 2
          = (1 - (m : ℝ) - (n : ℝ)) ^ 2 * (p₀ 0 ^ 2 + p₀ 1 ^ 2) +
            ((m : ℝ) - (n : ℝ)) ^ 2 * (p₁ 0 ^ 2 + p₁ 1 ^ 2) +
            2 * (1 - (m : ℝ) - (n : ℝ)) * ((m : ℝ) - (n : ℝ)) *
              (p₀ 0 * p₁ 0 + p₀ 1 * p₁ 1) := by ring
        _ = ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + ((m : ℝ) - (n : ℝ)) ^ 2) * r ^ 2 := by
            rw [hp₀_norm, hp₁_norm, hdot]; ring
    simp only [mem_ofPred_eq] at hq_rad
    rw [hnorm_q] at hq_rad
    have hmul_eq : ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + ((m : ℝ) - (n : ℝ)) ^ 2) * r ^ 2 =
        1 * r ^ 2 := hq_rad.trans (one_mul _).symm
    have hsum1 : ((1 - m - n) ^ 2 + (m - n) ^ 2 : ℤ) = 1 := by
      exact_mod_cast mul_right_cancel₀ (pow_ne_zero 2 hr_pos.ne') hmul_eq
    have hbound1 : -1 ≤ 1 - m - n ∧ 1 - m - n ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hbound2 : -1 ≤ m - n ∧ m - n ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hm_lo : -1 ≤ m := by omega
    have hm_hi : m ≤ 1 := by omega
    have hn_lo : -1 ≤ n := by omega
    have hn_hi : n ≤ 1 := by omega
    dsimp only [pts]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    interval_cases m <;> interval_cases n <;> simp at hsum1
    · left; simp
    · right; right; right; simp
    · right; left; simp
    · right; right; left; simp
  calc ({q : EuclideanSpace ℝ (Fin 2) |
          ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2}).ncard
      ≤ (pts : Set (EuclideanSpace ℝ (Fin 2))).ncard := Set.ncard_le_ncard hsub
    _ = pts.card := Set.ncard_coe_finset pts
    _ ≤ 6 := card_insert4_le _ _ _ _

private lemma hexagonal_lattice_circle_card_le
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr_pos : 0 < r)
    (hp₀_norm : p₀ 0 ^ 2 + p₀ 1 ^ 2 = r ^ 2)
    (hp₁_norm : p₁ 0 ^ 2 + p₁ 1 ^ 2 = r ^ 2)
    (hdot : p₀ 0 * p₁ 0 + p₀ 1 * p₁ 1 = (1 / 2 : ℝ) * r ^ 2)
    (hw : p₂ - p₁ = -p₀) :
    ({q : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2}).ncard ≤ 6 := by
  let pts : Finset (EuclideanSpace ℝ (Fin 2)) :=
    {p₀ - (p₁ - p₀) + (p₂ - p₁), p₀ - (p₁ - p₀) + (2 : ℝ) • (p₂ - p₁),
     p₀, p₀ + (2 : ℝ) • (p₂ - p₁), p₀ + (p₁ - p₀), p₀ + (p₁ - p₀) + (p₂ - p₁)}
  have hsub : {q : EuclideanSpace ℝ (Fin 2) |
        ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2} ⊆
      (pts : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro q ⟨⟨m, n, rfl⟩, hq_rad⟩
    have hq_exp : p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁) =
        ((1 - (m : ℝ) - (n : ℝ))) • p₀ + (m : ℝ) • p₁ := by
      rw [hw]; module
    have hnorm_q : (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)) 0 ^ 2 +
        (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)) 1 ^ 2 =
        ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + (1 - (m : ℝ) - (n : ℝ)) * (m : ℝ) +
          (m : ℝ) ^ 2) * r ^ 2 := by
      rw [hq_exp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc ((1 - (m : ℝ) - (n : ℝ)) * p₀ 0 + (m : ℝ) * p₁ 0) ^ 2 +
            ((1 - (m : ℝ) - (n : ℝ)) * p₀ 1 + (m : ℝ) * p₁ 1) ^ 2
          = (1 - (m : ℝ) - (n : ℝ)) ^ 2 * (p₀ 0 ^ 2 + p₀ 1 ^ 2) +
            (m : ℝ) ^ 2 * (p₁ 0 ^ 2 + p₁ 1 ^ 2) +
            2 * (1 - (m : ℝ) - (n : ℝ)) * (m : ℝ) * (p₀ 0 * p₁ 0 + p₀ 1 * p₁ 1) := by ring
        _ = ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + (1 - (m : ℝ) - (n : ℝ)) * (m : ℝ) +
              (m : ℝ) ^ 2) * r ^ 2 := by
            rw [hp₀_norm, hp₁_norm, hdot]; ring
    simp only [mem_ofPred_eq] at hq_rad
    rw [hnorm_q] at hq_rad
    have hmul_eq : ((1 - (m : ℝ) - (n : ℝ)) ^ 2 + (1 - (m : ℝ) - (n : ℝ)) * (m : ℝ) +
        (m : ℝ) ^ 2) * r ^ 2 = 1 * r ^ 2 := hq_rad.trans (one_mul _).symm
    have hsum1 : ((1 - m - n) ^ 2 + (1 - m - n) * m + m ^ 2 : ℤ) = 1 := by
      exact_mod_cast mul_right_cancel₀ (pow_ne_zero 2 hr_pos.ne') hmul_eq
    have hq1 : 0 ≤ (2 * (1 - m - n) + m) ^ 2 := sq_nonneg _
    have hq2 : 0 ≤ (2 * m + (1 - m - n)) ^ 2 := sq_nonneg _
    have hm_lo : -1 ≤ m := by nlinarith [hq1]
    have hm_hi : m ≤ 1 := by nlinarith [hq1]
    have hmn_b : -1 ≤ 1 - m - n ∧ 1 - m - n ≤ 1 := ⟨by nlinarith [hq2], by nlinarith [hq2]⟩
    have hn_lo : -1 ≤ n := by omega
    have hn_hi : n ≤ 3 := by omega
    dsimp only [pts]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    interval_cases m <;> interval_cases n <;> simp at hsum1
    · left; simp [sub_eq_add_neg]; abel
    · right; left; simp [sub_eq_add_neg]; abel
    · right; right; left; simp
    · right; right; right; left; simp
    · right; right; right; right; left; simp
    · right; right; right; right; right; simp
  calc ({q : EuclideanSpace ℝ (Fin 2) |
          ∃ m n : ℤ, q = p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₁)} ∩
        {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2}).ncard
      ≤ (pts : Set (EuclideanSpace ℝ (Fin 2))).ncard := Set.ncard_le_ncard hsub
    _ = pts.card := Set.ncard_coe_finset pts
    _ ≤ 6 := card_insert6_le _ _ _ _ _ _

/-- **Section 7.4 (`\label{subsec:k>0}`, `affine_lattice.tex`, lines 2067–2096):**
Suppose $k_0 > 0$, $L > 0$, $\Lambda$ is a planar lattice, and four distinct equally spaced points
$p_0, p_1, p_2, p_3 \in \Lambda$ ($p_0 \ne p_3$) lie on the constant-curvature circle
$c(s) = (r\cos(\sqrt{k_0}\,s), r\sin(\sqrt{k_0}\,s))$ ($r = k_0^{-3/4}$) at $s = 0, L, 2L, 3L$
with $\mathrm{area}(\triangle p_1 p_2 p_3) = A_\Lambda / 2$. Then:
1. The lattice-preserving special affine motion $\phi$ from Proposition 7.2 is the Euclidean
   rotation by $\theta = \sqrt{k_0}\,L$ around the origin, with $\cos\theta \in \{0, 1/2\}$.
2. The total number of lattice points on the entire circle $\mathcal{C}$ of radius $r = k_0^{-3/4}$
   satisfies $\#(\Lambda \cap \mathcal{C}) \le 6$. -/
theorem circlePosCurv_four_equally_spaced_crystal_bound
    {k₀ L : ℝ} (hk₀ : 0 < k₀) (hL : 0 < L) (Λ : PlaneLattice)
    (hp0 : circlePosCurv k₀ 0 ∈ Λ.carrier)
    (hp1 : circlePosCurv k₀ L ∈ Λ.carrier)
    (hp2 : circlePosCurv k₀ (2 * L) ∈ Λ.carrier)
    (hp3 : circlePosCurv k₀ (3 * L) ∈ Λ.carrier)
    (hp03_ne : circlePosCurv k₀ 0 ≠ circlePosCurv k₀ (3 * L))
    (harea : triangleArea (circlePosCurv k₀ L) (circlePosCurv k₀ (2 * L))
      (circlePosCurv k₀ (3 * L)) = Λ.fundamentalArea / 2) :
    let θ := Real.sqrt k₀ * L
    let r := k₀ ^ (-(3 / 4 : ℝ))
    (Real.cos θ = 0 ∨ Real.cos θ = 1 / 2) ∧
    (Λ.carrier ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 ^ 2 + q 1 ^ 2 = r ^ 2}).ncard ≤ 6 := by
  set r : ℝ := k₀ ^ (-(3 / 4 : ℝ))
  set ω : ℝ := Real.sqrt k₀
  set θ : ℝ := ω * L
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hk₀ _
  have hω_pos : 0 < ω := Real.sqrt_pos.2 hk₀
  obtain ⟨hcd, hunit, hcurv, hrad⟩ := circlePosCurv_unit_curv hk₀
  obtain ⟨⟨φ, ⟨hφ, hφ_eq⟩, _⟩, hprop⟩ := prop_equal_spaced hL
    (hcd.of_le (by norm_num)) hunit hcurv Λ hp0 hp1 hp2 hp3 harea
  obtain ⟨hφ_lat, _, _⟩ := hprop φ hφ hφ_eq
  -- Identify φ with the rotation rotVec θ on all of ℝ²
  have hφ_shift : ∀ s : ℝ, φ (circlePosCurv k₀ s) = rotVec θ (circlePosCurv k₀ s) := by
    intro s
    rw [hφ_eq s, circlePosCurv_add_eq_rotVec]
  have hc0 : circlePosCurv k₀ 0 = WithLp.toLp 2 ![r, 0] := by
    ext i; fin_cases i <;> simp [circlePosCurv, r]
  have hc_pi : circlePosCurv k₀ (Real.pi / ω) = WithLp.toLp 2 ![-r, 0] := by
    ext i; fin_cases i
    · dsimp only [circlePosCurv]
      simp only [Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      rw [mul_div_cancel₀ _ hω_pos.ne', Real.cos_pi]; ring
    · dsimp only [circlePosCurv]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue]
      rw [mul_div_cancel₀ _ hω_pos.ne', Real.sin_pi]; ring
  have hc_half_pi : circlePosCurv k₀ (Real.pi / (2 * ω)) = WithLp.toLp 2 ![0, r] := by
    ext i; fin_cases i
    · dsimp only [circlePosCurv]
      simp only [Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω_pos.ne']
      rw [harg, Real.cos_pi_div_two]; ring
    · dsimp only [circlePosCurv]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue]
      have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω_pos.ne']
      rw [harg, Real.sin_pi_div_two]; ring
  have hφ_decomp : ∀ x, φ x = φ.linear x + φ 0 := fun x ↦ by rw [AffineMap.decomp φ]; simp
  have hφ_zero : φ 0 = 0 := by
    have h0 := hφ_shift 0
    have hpi := hφ_shift (Real.pi / ω)
    rw [hφ_decomp, hc0] at h0
    rw [hφ_decomp, hc_pi] at hpi
    have hsum : φ.linear (WithLp.toLp 2 ![r, 0]) + φ 0 +
        (φ.linear (WithLp.toLp 2 ![-r, 0]) + φ 0) =
        rotVec θ (WithLp.toLp 2 ![r, 0]) + rotVec θ (WithLp.toLp 2 ![-r, 0]) := by
      rw [h0, hpi]
    have hlin_zero : φ.linear (WithLp.toLp 2 ![r, 0]) +
        φ.linear (WithLp.toLp 2 ![-r, 0]) = 0 := by
      rw [← map_add]
      have hvec0 : (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) +
          WithLp.toLp 2 ![-r, 0] = 0 := by
        ext i; fin_cases i <;> simp
      rw [hvec0, map_zero]
    have hrot_zero : rotVec θ (WithLp.toLp 2 ![r, 0]) +
        rotVec θ (WithLp.toLp 2 ![-r, 0]) = 0 := by
      ext i; fin_cases i <;> (dsimp only [rotVec]; simp)
    have h2φ : (2 : ℝ) • φ 0 = 0 := by
      calc (2 : ℝ) • φ 0
          = (φ.linear (WithLp.toLp 2 ![r, 0]) + φ.linear (WithLp.toLp 2 ![-r, 0])) +
              (φ 0 + φ 0) := by rw [hlin_zero, zero_add, two_smul]
        _ = φ.linear (WithLp.toLp 2 ![r, 0]) + φ 0 +
              (φ.linear (WithLp.toLp 2 ![-r, 0]) + φ 0) := by abel
        _ = rotVec θ (WithLp.toLp 2 ![r, 0]) + rotVec θ (WithLp.toLp 2 ![-r, 0]) := hsum
        _ = 0 := hrot_zero
    exact (smul_eq_zero.1 h2φ).resolve_left (by norm_num)
  have hφ_lin : ∀ x, φ x = φ.linear x := fun x ↦ by rw [hφ_decomp, hφ_zero, add_zero]
  have hφ_e0 : φ (WithLp.toLp 2 ![1, 0]) = rotVec θ (WithLp.toLp 2 ![1, 0]) := by
    have hsc : WithLp.toLp 2 ![1, 0] = (1 / r) • circlePosCurv k₀ 0 := by
      rw [hc0]; ext i; fin_cases i <;> simp [hr_pos.ne']
    rw [hsc, hφ_lin, map_smul, ← hφ_lin, hφ_shift 0, hc0]
    ext i; fin_cases i <;> (dsimp only [rotVec]; simp; ring)
  have hφ_e1 : φ (WithLp.toLp 2 ![0, 1]) = rotVec θ (WithLp.toLp 2 ![0, 1]) := by
    have hsc : WithLp.toLp 2 ![0, 1] = (1 / r) • circlePosCurv k₀ (Real.pi / (2 * ω)) := by
      rw [hc_half_pi]; ext i; fin_cases i <;> simp [hr_pos.ne']
    rw [hsc, hφ_lin, map_smul, ← hφ_lin, hφ_shift (Real.pi / (2 * ω)), hc_half_pi]
    ext i; fin_cases i <;> (dsimp only [rotVec]; simp; ring)
  have hφ_all : ∀ v : EuclideanSpace ℝ (Fin 2), φ v = rotVec θ v := by
    intro v
    have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hv, hφ_lin, map_add, map_smul, map_smul, ← hφ_lin, ← hφ_lin, hφ_e0, hφ_e1]
    ext i; fin_cases i <;> (dsimp only [rotVec]; simp; ring)
  -- Since φ = rotVec θ preserves Λ.carrier, it preserves difference vectors Λ.gen₁, Λ.gen₂
  have horig_mem : Λ.origin ∈ Λ.carrier := ⟨0, 0, by simp⟩
  have hgen1_mem : Λ.origin + Λ.gen₁ ∈ Λ.carrier := ⟨1, 0, by simp⟩
  have hgen2_mem : Λ.origin + Λ.gen₂ ∈ Λ.carrier := ⟨0, 1, by simp⟩
  have hφ_orig : φ Λ.origin ∈ Λ.carrier := by rw [← hφ_lat]; exact ⟨Λ.origin, horig_mem, rfl⟩
  have hφ_g1 : φ (Λ.origin + Λ.gen₁) ∈ Λ.carrier := by
    rw [← hφ_lat]; exact ⟨Λ.origin + Λ.gen₁, hgen1_mem, rfl⟩
  have hφ_g2 : φ (Λ.origin + Λ.gen₂) ∈ Λ.carrier := by
    rw [← hφ_lat]; exact ⟨Λ.origin + Λ.gen₂, hgen2_mem, rfl⟩
  rcases hφ_orig with ⟨m₀, n₀, hm₀⟩
  rcases hφ_g1 with ⟨m₁, n₁, hm₁⟩
  rcases hφ_g2 with ⟨m₂, n₂, hm₂⟩
  have hrot_g1 : rotVec θ Λ.gen₁ = ((m₁ - m₀ : ℤ) : ℝ) • Λ.gen₁ + ((n₁ - n₀ : ℤ) : ℝ) • Λ.gen₂ := by
    have hlin : rotVec θ Λ.gen₁ = φ (Λ.origin + Λ.gen₁) - φ Λ.origin := by
      rw [hφ_all, hφ_all]; ext i; fin_cases i <;> simp [rotVec] <;> ring
    rw [hlin, hm₁, hm₀]; push_cast; module
  have hrot_g2 : rotVec θ Λ.gen₂ = ((m₂ - m₀ : ℤ) : ℝ) • Λ.gen₁ + ((n₂ - n₀ : ℤ) : ℝ) • Λ.gen₂ := by
    have hlin : rotVec θ Λ.gen₂ = φ (Λ.origin + Λ.gen₂) - φ Λ.origin := by
      rw [hφ_all, hφ_all]; ext i; fin_cases i <;> simp [rotVec] <;> ring
    rw [hlin, hm₂, hm₀]; push_cast; module
  have h2cos := rotation_preserving_lattice_two_cos_int θ Λ.gen₁ Λ.gen₂ Λ.det_ne_zero
    (m₁ - m₀) (n₁ - n₀) (m₂ - m₀) (n₂ - n₀) hrot_g1 hrot_g2
  obtain ⟨_, hcos_cases⟩ := crystallographic_two_cos_int_classification h2cos
  -- Non-degeneracy: p₀, p₁, p₂ are distinct because area(△ p₁ p₂ p₃) = A_Λ / 2 > 0
  have harea_pos : 0 < triangleArea (circlePosCurv k₀ L) (circlePosCurv k₀ (2 * L))
      (circlePosCurv k₀ (3 * L)) := by
    rw [harea]; exact half_pos Λ.fundamentalArea_pos
  have hp12_ne : circlePosCurv k₀ L ≠ circlePosCurv k₀ (2 * L) := by
    intro h; rw [h, triangleArea_def] at harea_pos; simp at harea_pos
  have hp01_ne : circlePosCurv k₀ 0 ≠ circlePosCurv k₀ L := by
    intro h
    have h1 := congrArg φ h
    rw [hφ_eq 0, hφ_eq L, zero_add, show L + L = 2 * L by ring] at h1
    exact hp12_ne h1
  have hp02_ne : circlePosCurv k₀ 0 ≠ circlePosCurv k₀ (2 * L) := by
    intro h
    have h1 := congrArg φ h
    rw [hφ_eq 0, hφ_eq (2 * L), zero_add, show 2 * L + L = 3 * L by ring] at h1
    rw [← h1, triangleArea_def] at harea_pos; simp at harea_pos
  -- Rule out cos θ = 1, cos θ = -1, cos θ = -1/2
  have hc_L : circlePosCurv k₀ L = rotVec θ (circlePosCurv k₀ 0) := by
    rw [← zero_add L, circlePosCurv_add_eq_rotVec]
  have hc_2L : circlePosCurv k₀ (2 * L) = rotVec θ (rotVec θ (circlePosCurv k₀ 0)) := by
    rw [show (2 * L : ℝ) = L + L by ring, circlePosCurv_add_eq_rotVec, hc_L]
  have hc_3L : circlePosCurv k₀ (3 * L) = rotVec θ (rotVec θ (rotVec θ (circlePosCurv k₀ 0))) := by
    rw [show (3 * L : ℝ) = 2 * L + L by ring, circlePosCurv_add_eq_rotVec, hc_2L]
  have hcos_restricted : Real.cos θ = 0 ∨ Real.cos θ = 1 / 2 := by
    rcases hcos_cases with hc_m1 | hc_mh | hc_0 | hc_h | hc_1
    · exfalso
      have hsin0 : Real.sin θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
      have hrot2 : rotVec θ (rotVec θ (circlePosCurv k₀ 0)) = circlePosCurv k₀ 0 := by
        ext i; fin_cases i <;> simp [rotVec, hc_m1, hsin0]
      exact hp02_ne (hc_2L.trans hrot2).symm
    · exfalso
      have hsin2 : Real.sin θ ^ 2 = 3 / 4 := by nlinarith [Real.cos_sq_add_sin_sq θ]
      have hsin3 : Real.sin θ ^ 3 = (3 / 4) * Real.sin θ := by
        linear_combination Real.sin θ * hsin2
      have hrot3 : rotVec θ (rotVec θ (rotVec θ (circlePosCurv k₀ 0))) = circlePosCurv k₀ 0 := by
        ext i; fin_cases i
        · dsimp only [rotVec]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hc_mh]
          ring_nf; rw [hsin2, hsin3]; ring
        · dsimp only [rotVec]
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, hc_mh]
          ring_nf; rw [hsin2, hsin3]; ring
      exact hp03_ne (hc_3L.trans hrot3).symm
    · exact Or.inl hc_0
    · exact Or.inr hc_h
    · exfalso
      have hsin0 : Real.sin θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
      have hp1_eq : circlePosCurv k₀ L = circlePosCurv k₀ 0 := by
        rw [hc_L]
        ext i; fin_cases i <;>
          (dsimp only [rotVec]; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc_1, hsin0]; ring)
      exact hp01_ne hp1_eq.symm
  -- Express Λ.carrier via Lemma 7.1 on basis (p₁ - p₀, p₂ - p₁)
  set p₀ := circlePosCurv k₀ 0
  set p₁ := circlePosCurv k₀ L
  set p₂ := circlePosCurv k₀ (2 * L)
  have hp₁_rot : p₁ = rotVec θ p₀ := hc_L
  have hp₂_rot : p₂ = rotVec θ p₁ := by
    dsimp only [p₂, p₁]; rw [show (2 * L : ℝ) = L + L by ring, circlePosCurv_add_eq_rotVec]
  have hp₀_norm : p₀ 0 ^ 2 + p₀ 1 ^ 2 = r ^ 2 := hrad 0
  have hdet012 : |Affine.planarDetForm ![p₁ - p₀, p₂ - p₁]| = Λ.fundamentalArea := by
    have hdet_eq : |Affine.planarDetForm ![p₁ - p₀, p₂ - p₁]| =
        |Affine.planarDetForm ![p₂ - p₁, circlePosCurv k₀ (3 * L) - p₂]| := by
      have h21 : p₂ - p₁ = rotVec θ (p₁ - p₀) := by
        rw [hp₂_rot, hp₁_rot]
        ext i; fin_cases i <;> simp [rotVec] <;> ring
      have h32 : circlePosCurv k₀ (3 * L) - p₂ = rotVec θ (p₂ - p₁) := by
        have hp3_rot : circlePosCurv k₀ (3 * L) = rotVec θ p₂ := by
          rw [show (3 * L : ℝ) = 2 * L + L by ring, circlePosCurv_add_eq_rotVec]
        rw [hp3_rot, hp₂_rot]
        ext i; fin_cases i <;> simp [rotVec] <;> ring
      have hrot_det : Affine.planarDetForm ![rotVec θ (p₁ - p₀), rotVec θ (p₂ - p₁)] =
          Affine.planarDetForm ![p₁ - p₀, p₂ - p₁] := by
        simp only [Affine.planarDetForm_apply, rotVec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        calc (Real.cos θ * (p₁ - p₀) 0 - Real.sin θ * (p₁ - p₀) 1) *
              (Real.sin θ * (p₂ - p₁) 0 + Real.cos θ * (p₂ - p₁) 1) -
            (Real.sin θ * (p₁ - p₀) 0 + Real.cos θ * (p₁ - p₀) 1) *
              (Real.cos θ * (p₂ - p₁) 0 - Real.sin θ * (p₂ - p₁) 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
                ((p₁ - p₀) 0 * (p₂ - p₁) 1 - (p₁ - p₀) 1 * (p₂ - p₁) 0) := by ring
          _ = (p₁ - p₀) 0 * (p₂ - p₁) 1 - (p₁ - p₀) 1 * (p₂ - p₁) 0 := by rw [hcs, one_mul]
      conv_rhs => rw [h21, h32, hrot_det]
    have htri123 : triangleArea p₁ p₂ (circlePosCurv k₀ (3 * L)) =
        |Affine.planarDetForm ![p₂ - p₁, circlePosCurv k₀ (3 * L) - p₂]| / 2 := by
      rw [triangleArea_def]
      congr 1
      simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
      ring_nf
    linarith [harea, hdet_eq, htri123]
  have hdet012_ne : Affine.planarDetForm ![p₁ - p₀, p₂ - p₁] ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet012; linarith [Λ.fundamentalArea_pos]
  let Λ' : PlaneLattice := ⟨p₀, p₁ - p₀, p₂ - p₁, hdet012_ne⟩
  have hsub_lat : Λ'.carrier ⊆ Λ.carrier := by
    rintro _ ⟨m, n, rfl⟩
    rcases hp0 with ⟨m₀', n₀', hm₀'⟩
    rcases hp1 with ⟨m₁', n₁', hm₁'⟩
    rcases hp2 with ⟨m₂', n₂', hm₂'⟩
    refine ⟨m₀' + m * (m₁' - m₀') + n * (m₂' - m₁'),
      n₀' + m * (n₁' - n₀') + n * (n₂' - n₁'), ?_⟩
    dsimp only [Λ']
    rw [hm₀', hm₁', hm₂']; push_cast; module
  have harea_lat : Λ'.fundamentalArea = Λ.fundamentalArea := by
    rw [PlaneLattice.fundamentalArea_def]; exact hdet012
  have hΛ'_eq : Λ'.carrier = Λ.carrier :=
    PlaneLattice.carrier_eq_of_subset_of_fundamentalArea_eq hsub_lat harea_lat.symm
  refine ⟨hcos_restricted, ?_⟩
  rw [← hΛ'_eq]
  have hp1_norm : p₁ 0 ^ 2 + p₁ 1 ^ 2 = r ^ 2 := by
    rw [hp₁_rot, rotVec_norm_sq, hp₀_norm]
  rcases hcos_restricted with hc_0 | hc_h
  · exact square_lattice_circle_card_le p₀ p₁ p₂ hr_pos hp₀_norm hp1_norm
      (by rw [hp₁_rot, rotVec_inner, hc_0, zero_mul])
      (by rw [hp₂_rot, hp₁_rot, rotVec_add_rotVec_of_cos_zero hc_0 p₀])
  · exact hexagonal_lattice_circle_card_le p₀ p₁ p₂ hr_pos hp₀_norm hp1_norm
      (by rw [hp₁_rot, rotVec_inner, hc_h, hp₀_norm])
      (by rw [hp₂_rot, hp₁_rot, rotVec_add_rotVec_of_cos_half hc_h p₀]; module)

/-- **Section 7.4 Figure 3 (`\label{fig:circ_example}`, lines 2036–2095):**
Realization of the square ($4$ lattice points on $x^2 + y^2 = 1$ in the checkerboard lattice
$\Lambda_{\mathrm{sq}} = \Lambda((1,0), (-1,1), (-1,-1))$ of fundamental area $2$, with
$\mathrm{area}(\triangle p_1 p_2 p_3) = 1 = A_{\Lambda_{\mathrm{sq}}}/2$) and hexagonal ($6$
lattice points on $x^2 + y^2 = 1$ in $\Lambda_{\mathrm{hex}} = \Lambda((0,0), (1,0),
(1/2, \sqrt{3}/2))$ of fundamental area $\sqrt{3}/2$, with
$\mathrm{area}(\triangle p_1 p_2 p_3) = \sqrt{3}/4 = A_{\Lambda_{\mathrm{hex}}}/2$) sharp
positive-curvature configurations. -/
theorem circle_square_and_hexagonal_witnesses :
    (let Λsq : PlaneLattice := ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1],
        WithLp.toLp 2 ![-1, -1], by
      rw [Affine.planarDetForm_apply]; simp⟩;
      let pSq : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]];
      (∀ k : Fin 4, (pSq k) 0 ^ 2 + (pSq k) 1 ^ 2 = 1 ∧ pSq k ∈ Λsq.carrier) ∧
      triangleArea (pSq 0) (pSq 1) (pSq 2) = Λsq.fundamentalArea / 2) ∧
    (let Λhex : PlaneLattice := ⟨0, WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2], by
      rw [Affine.planarDetForm_apply]; simp⟩;
      let pHex : Fin 6 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2], WithLp.toLp 2 ![-1, 0],
        WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2],
        WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]];
      (∀ k : Fin 6, (pHex k) 0 ^ 2 + (pHex k) 1 ^ 2 = 1 ∧ pHex k ∈ Λhex.carrier) ∧
      triangleArea (pHex 0) (pHex 1) (pHex 2) = Λhex.fundamentalArea / 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · intro Λsq pSq
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · refine ⟨by dsimp only [pSq]; simp, ⟨0, 0, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λsq, pSq]
      · refine ⟨by dsimp only [pSq]; simp, ⟨1, 0, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λsq, pSq]
      · refine ⟨by dsimp only [pSq]; simp, ⟨1, 1, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λsq, pSq]
      · refine ⟨by dsimp only [pSq]; simp, ⟨0, 1, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λsq, pSq]
    · rw [triangleArea_def, PlaneLattice.fundamentalArea_def]
      simp only [Affine.planarDetForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Λsq, pSq]
      norm_num
  · intro Λhex pHex
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · refine ⟨by dsimp only [pHex]; simp, ⟨1, 0, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λhex, pHex]
      · refine ⟨by dsimp only [pHex]; simp; nlinarith [hsq3], ⟨0, 1, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λhex, pHex]
      · refine ⟨by dsimp only [pHex]; simp; nlinarith [hsq3], ⟨-1, 1, ?_⟩⟩
        ext i; fin_cases i
        · simp [Λhex, pHex]; ring
        · simp [Λhex, pHex]
      · refine ⟨by dsimp only [pHex]; simp, ⟨-1, 0, ?_⟩⟩
        ext i; fin_cases i <;> simp [Λhex, pHex]
      · refine ⟨by dsimp only [pHex]; simp; nlinarith [hsq3], ⟨0, -1, ?_⟩⟩
        ext i; fin_cases i
        · simp [Λhex, pHex]; ring
        · simp [Λhex, pHex]; ring
      · refine ⟨by dsimp only [pHex]; simp; nlinarith [hsq3], ⟨1, -1, ?_⟩⟩
        ext i; fin_cases i
        · simp [Λhex, pHex]; ring
        · simp [Λhex, pHex]; ring
    · rw [triangleArea_def, PlaneLattice.fundamentalArea_def]
      simp [Affine.planarDetForm_apply, Λhex, pHex]
      ring_nf

end CrystallographicPositiveCurvature

end
end Papers.arxiv_2302_03809
