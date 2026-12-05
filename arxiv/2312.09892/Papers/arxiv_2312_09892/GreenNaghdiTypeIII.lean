module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.JeffreysModel

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Green--Naghdi Type III Heat Conductors

Formalization of Section 5.2 of Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models
of heat conduction in continuum thermodynamics* (`arXiv:2312.09892v1`): thermal-displacement
derivation of the Green--Naghdi Type III rate equation (`\eqref{eq:GNIII}`), quadratic free energy
and entropy production, Representation-Lemma derivation, sharp thermodynamic consistency
characterization (`Proposition 5.2`), nondissipative Green--Naghdi Type II boundary counterexample
($\boldsymbol{\kappa} = \mathbf{0}$), temperature evolution PDE (`\eqref{eq:GNIII1}`), separation
of variables (`\eqref{TGNIII}`), Hurwitz exponential stability, and undamped wave oscillations at
$\kappa = 0$, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.gnIII_rate_from_thermal_displacement`: derivation of
  $\dot{\mathbf{q}}_{\mathrm{R}} = -\boldsymbol{\xi}\nabla_{\mathrm{R}}\theta -
  \boldsymbol{\kappa}\nabla_{\mathrm{R}}\dot{\theta}$ (`\eqref{eq:GNIII}`) from
  $\mathbf{q}_{\mathrm{R}} = -\boldsymbol{\kappa}\nabla_{\mathrm{R}}\theta -
  \boldsymbol{\xi}\nabla_{\mathrm{R}}\alpha$ with $\dot{\alpha} = \theta$.
* `Papers.arxiv_2312_09892.gnIIIFreeEnergy`, `Papers.arxiv_2312_09892.gnIIIEntropyProd`,
  `Papers.arxiv_2312_09892.gnIIIFreeEnergy_gradients`,
  `Papers.arxiv_2312_09892.gnIII_dissipation_identity`,
  `Papers.arxiv_2312_09892.gnIII_representation_derivation`,
  `Papers.arxiv_2312_09892.gnIII_heat_rate_satisfaction`: quadratic free energy, entropy
  production, Representation-Lemma derivation, and heat-rate satisfaction.
* `Papers.arxiv_2312_09892.gnIII_consistency_iff`,
  `Papers.arxiv_2312_09892.gnIII_strict_dissipation_iff`,
  `Papers.arxiv_2312_09892.gnIII_zero_kappa_counterexample`: sharp Proposition 5.2 repair and
  nondissipative boundary counterexample ($\boldsymbol{\kappa} = \mathbf{0}$).
* `Papers.arxiv_2312_09892.gnIII_temperature_pde`,
  `Papers.arxiv_2312_09892.gnIII_separation_of_variables`,
  `Papers.arxiv_2312_09892.gnIII_exp_mode_iff`,
  `Papers.arxiv_2312_09892.gnIII_hurwitz_stability_iff`,
  `Papers.arxiv_2312_09892.gnIII_undamped_oscillation_at_zero_kappa`: GN III temperature PDE
  (`\eqref{eq:GNIII1}`), modal ODE (`\eqref{TGNIII}`), Hurwitz stability, and undamped modes.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.2 (`main.tex:927-998`): `\eqref{eq:GNIII}`, Proposition 5.2 (`main.tex:960-963`),
    `\eqref{eq:GNIII1}`, `\eqref{TGNIII}`, `\eqref{wGNIII}`.

## Formalization notes

* **Proposition 5.2 (`main.tex:960-963`)**: Positive definiteness $\boldsymbol{\kappa} \in
  \mathrm{Sym}^+$ characterizes strict dissipation (`gnIII_strict_dissipation_iff`), whereas
  thermodynamic consistency ($\sigma \ge 0$) holds for symmetric $\boldsymbol{\kappa}$ if and only
  if $\boldsymbol{\xi} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa}$ is positive semidefinite
  (`gnIII_consistency_iff`), including the nondissipative Green--Naghdi Type II limit
  $\boldsymbol{\kappa} = \mathbf{0}$ (`gnIII_zero_kappa_counterexample`, cf. `main.tex:996`).
-/

public section

namespace Papers.arxiv_2312_09892

open Filter Topology
open scoped InnerProductSpace Matrix

/-! ### Internal Calculus and Linear Algebra Helpers -/

private lemma gnIII_hasFDerivAt_matAct (A : Mat3) (x : Vec3) :
    HasFDerivAt (matAct A) (Matrix.toEuclideanLin A).toContinuousLinearMap x := by
  have hlin : matAct A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext y i; exact matAct_def A y ▸ rfl
  rw [hlin]; exact (Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt

private lemma gnIII_gradScalar3_eq_of_hasFDerivAt {f : Vec3 → ℝ} {x g : Vec3} {L : Vec3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ v : Vec3, L v = ⟪g, v⟫_ℝ) :
    gradScalar3 f x = g := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradScalar3_left, hf.fderiv, hL]

private lemma gnIII_hasFDerivAt_quad_affine {M B : Mat3} (hM : M.IsSymm) (c : ℝ) (a x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ c * ⟪a + matAct B y, matAct M (a + matAct B y)⟫_ℝ)
      ((2 * c) • (InnerProductSpace.toDual ℝ Vec3
        (matAct Bᵀ (matAct M (a + matAct B x))))) x := by
  have haff : HasFDerivAt (fun y : Vec3 ↦ a + matAct B y)
      (Matrix.toEuclideanLin B).toContinuousLinearMap x := by
    convert (hasFDerivAt_const a x).add (gnIII_hasFDerivAt_matAct B x) using 1; simp
  have hMaff := (gnIII_hasFDerivAt_matAct M (a + matAct B x)).comp x haff
  refine ((haff.inner ℝ hMaff).const_mul c).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Function.comp_apply]
  rw [← matAct_def B v, ← matAct_def M (matAct B v), ← inner_matAct_symm hM (a + matAct B x)]
  have hsym2 : ⟪matAct B v, matAct M (a + matAct B x)⟫_ℝ =
      ⟪matAct Bᵀ (matAct M (a + matAct B x)), v⟫_ℝ := by
    rw [inner_matAct_left B v (matAct M (a + matAct B x)), real_inner_comm]
  have hsym1 : ⟪matAct M (a + matAct B x), matAct B v⟫_ℝ =
      ⟪matAct Bᵀ (matAct M (a + matAct B x)), v⟫_ℝ := by
    rw [real_inner_comm, hsym2]
  rw [hsym1, hsym2]; ring

private lemma gnIII_quad_gradients_aux {M κ : Mat3} (hM : M.IsSymm) (hκ : κ.IsSymm)
    (c₀ c : ℝ) (qR gradθ : Vec3) :
    let F := fun q g ↦ c₀ + c * ⟪q + matAct κ g, matAct M (q + matAct κ g)⟫_ℝ
    gradScalar3 (fun q ↦ F q gradθ) qR = (2 * c) • matAct M (qR + matAct κ gradθ) ∧
      gradScalar3 (fun g ↦ F qR g) gradθ =
        (2 * c) • matAct κ (matAct M (qR + matAct κ gradθ)) ∧
      Differentiable ℝ (fun p : Vec3 × Vec3 ↦ F p.1 p.2) := by
  intro F
  have hfn_q : (fun q ↦ F q gradθ) = fun q ↦
      c₀ + c * ⟪matAct κ gradθ + matAct 1 q, matAct M (matAct κ gradθ + matAct 1 q)⟫_ℝ := by
    ext q; dsimp only [F]; rw [matAct_one, add_comm (matAct κ gradθ) q]
  have hfq : HasFDerivAt (fun q ↦ F q gradθ)
      (InnerProductSpace.toDual ℝ Vec3 ((2 * c) • matAct M (qR + matAct κ gradθ))) qR := by
    rw [hfn_q]
    refine ((hasFDerivAt_const c₀ qR).add
      (gnIII_hasFDerivAt_quad_affine hM c (matAct κ gradθ) qR)).congr_fderiv ?_
    ext v; simp [add_comm (matAct κ gradθ) qR]
  have hfg : HasFDerivAt (fun g ↦ F qR g)
      (InnerProductSpace.toDual ℝ Vec3
        ((2 * c) • matAct κ (matAct M (qR + matAct κ gradθ)))) gradθ := by
    refine ((hasFDerivAt_const c₀ gradθ).add
      (gnIII_hasFDerivAt_quad_affine hM c qR gradθ)).congr_fderiv ?_
    ext v; simp [hκ.eq]
  have hdiff : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ F p.1 p.2) := by
    let L : Vec3 × Vec3 →L[ℝ] Vec3 := ContinuousLinearMap.fst ℝ Vec3 Vec3 +
      (Matrix.toEuclideanLin κ).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)
    have hfn : (fun p : Vec3 × Vec3 ↦ F p.1 p.2) = fun p ↦
        c₀ + c * ⟪L p, (Matrix.toEuclideanLin M).toContinuousLinearMap (L p)⟫_ℝ := by
      ext p; simp [F, L, matAct_def]
    rw [hfn]; intro p
    exact ((hasFDerivAt_const c₀ p).add ((L.hasFDerivAt.inner ℝ
      (((Matrix.toEuclideanLin M).toContinuousLinearMap.comp L).hasFDerivAt)).const_mul
        c)).differentiableAt
  exact ⟨gnIII_gradScalar3_eq_of_hasFDerivAt hfq fun _ ↦ rfl,
    gnIII_gradScalar3_eq_of_hasFDerivAt hfg fun _ ↦ rfl, hdiff⟩

private lemma gnIII_isUnit_of_surj {A : Mat3} (hsurj : Function.Surjective (matAct A)) :
    IsUnit A := by
  choose y hy using fun k : Fin 3 ↦ hsurj (EuclideanSpace.single k 1)
  let R : Mat3 := Matrix.of fun j k ↦ y k j
  have hAR : A * R = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [matAct_apply, R, Pi.single_apply, eq_comm] using congrArg (fun v : Vec3 ↦ v i) (hy k)
  have hdet : A.det * R.det = 1 := by rw [← Matrix.det_mul, hAR, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.of_mul_eq_one R.det hdet)

private lemma gnIII_isSymmNonSingular_of_grad {f : Vec3 → ℝ} {ξ : Mat3} {θ : ℝ}
    (hf : Differentiable ℝ f) (hθ : θ ≠ 0)
    (hgrad : ∀ u : Vec3, matAct ξᵀ (gradScalar3 f u) = θ⁻¹ • u) :
    IsSymmNonSingular ξ := by
  have hsurj : Function.Surjective (matAct ξᵀ) := fun w ↦
    ⟨gradScalar3 f (θ • w), by rw [hgrad, smul_smul, inv_mul_cancel₀ hθ, one_smul]⟩
  have hdet_ne : ξ.det ≠ 0 := by
    have h1 : IsUnit ξᵀ.det := (Matrix.isUnit_iff_isUnit_det ξᵀ).mp (gnIII_isUnit_of_surj hsurj)
    rw [Matrix.det_transpose] at h1; exact isUnit_iff_ne_zero.mp h1
  let A : Mat3 := (ξ⁻¹)ᵀ
  have hAT_mul : A * ξᵀ = 1 := by
    dsimp only [A]
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv ξ hdet_ne.isUnit, Matrix.transpose_one]
  have hgrad_eq : ∀ u : Vec3, gradScalar3 f u = θ⁻¹ • matAct A u := fun u ↦ by
    have := congrArg (matAct A) (hgrad u)
    rwa [← matAct_mul, hAT_mul, matAct_one, matAct_smul_right] at this
  have hf_quad : ∀ u : Vec3, f u = f 0 + (2 * θ)⁻¹ * ⟪u, matAct A u⟫_ℝ := by
    intro u
    let g : ℝ → ℝ := fun s ↦ f (s • u) - s ^ 2 * ((2 * θ)⁻¹ * ⟪u, matAct A u⟫_ℝ)
    have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have hsu : HasDerivAt (fun r : ℝ ↦ r • u) u s := by
        simpa using (hasDerivAt_id' s).smul_const u
      refine (((hf (s • u)).hasFDerivAt.comp_hasDerivAt s hsu).sub
        ((hasDerivAt_pow 2 s).mul_const ((2 * θ)⁻¹ * ⟪u, matAct A u⟫_ℝ))).congr_deriv ?_
      rw [← inner_gradScalar3_left, hgrad_eq (s • u), matAct_smul_right, smul_smul,
        real_inner_smul_left, real_inner_comm (matAct A u) u]
      push_cast; field_simp [hθ]; ring
    have h10 : f u - (2 * θ)⁻¹ * ⟪u, matAct A u⟫_ℝ = f 0 := by
      simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
        (fun s ↦ (hg s).deriv) 1 0
    linarith
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm]; ext i j
    let ei : Vec3 := EuclideanSpace.single i 1
    let ej : Vec3 := EuclideanSpace.single j 1
    have hid : HasFDerivAt (fun x : Vec3 ↦ x) (ContinuousLinearMap.id ℝ Vec3) ei :=
      hasFDerivAt_id ei
    have hq := (hid.inner ℝ (gnIII_hasFDerivAt_matAct A ei)).const_mul (2 * θ)⁻¹
    have hadd := (hasFDerivAt_const (f 0) ei).add hq
    have hfd : fderiv ℝ f ei ej = (2 * θ)⁻¹ * (⟪ej, matAct A ei⟫_ℝ + ⟪ei, matAct A ej⟫_ℝ) := by
      rw [show f = (fun _ : Vec3 ↦ f 0) + (fun x : Vec3 ↦ (2 * θ)⁻¹ * ⟪x, matAct A x⟫_ℝ) from
        funext hf_quad, hadd.fderiv]
      simp only [zero_add, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap']
      rw [← matAct_def A ej]
      change (2 * θ)⁻¹ * (⟪ei, matAct A ej⟫_ℝ + ⟪ej, matAct A ei⟫_ℝ) = _; ring
    have hfd2 : fderiv ℝ f ei ej = θ⁻¹ * ⟪matAct A ei, ej⟫_ℝ := by
      rw [← inner_gradScalar3_left, hgrad_eq ei, real_inner_smul_left]
    have heq : ⟪matAct A ei, ej⟫_ℝ = ⟪ei, matAct A ej⟫_ℝ := by
      rw [hfd2, real_inner_comm (matAct A ei) ej] at hfd
      have hmul := congrArg (fun z ↦ 2 * θ * z) hfd
      have h1 : 2 * θ * (θ⁻¹ * ⟪matAct A ei, ej⟫_ℝ) = 2 * ⟪matAct A ei, ej⟫_ℝ := by
        field_simp [hθ]
      have h2 : 2 * θ * ((2 * θ)⁻¹ * (⟪matAct A ei, ej⟫_ℝ + ⟪ei, matAct A ej⟫_ℝ)) =
          ⟪matAct A ei, ej⟫_ℝ + ⟪ei, matAct A ej⟫_ℝ := by
        have h2θ : 2 * θ ≠ 0 := mul_ne_zero two_ne_zero hθ; field_simp [h2θ]
      linarith
    have hL : ⟪matAct A ei, ej⟫_ℝ = A j i := by
      simp [ei, ej, EuclideanSpace.inner_single_right, matAct_apply]
    have hR : ⟪ei, matAct A ej⟫_ℝ = A i j := by
      simp [ei, ej, EuclideanSpace.inner_single_left, matAct_apply]
    rw [Matrix.transpose_apply, ← hL, ← hR, heq]
  have hξ_symm : ξ.IsSymm := by
    have hinv_symm : (ξ⁻¹).IsSymm := by rw [Matrix.IsSymm]; exact hA_symm.eq.symm
    have h := congrArg Matrix.transpose (Matrix.mul_nonsing_inv ξ hdet_ne.isUnit)
    rw [Matrix.transpose_mul, Matrix.transpose_one, hinv_symm.eq] at h
    have h3 : ξ * (ξ⁻¹ * ξᵀ) = ξ * 1 := congrArg (fun M ↦ ξ * M) h
    rwa [← mul_assoc, Matrix.mul_nonsing_inv ξ hdet_ne.isUnit, one_mul, mul_one] at h3
  exact isSymmNonSingular_iff.mpr ⟨hξ_symm, hdet_ne⟩

private lemma gnIII_const_along_characteristic {Φ : Vec3 → Vec3 → ℝ} {B : Mat3}
    (hΦ : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ Φ p.1 p.2))
    (hgrad : ∀ q g : Vec3,
      gradScalar3 (fun g' ↦ Φ q g') g = matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q))
    (u g : Vec3) :
    Φ (u - matAct B g) g = Φ u 0 := by
  let P : Vec3 × Vec3 → ℝ := fun p ↦ Φ p.1 p.2
  let γ : ℝ → Vec3 × Vec3 := fun s ↦ (u - s • matAct B g, s • g)
  have hderiv : ∀ s : ℝ, HasDerivAt (P ∘ γ) 0 s := by
    intro s
    have hγ1 : HasDerivAt (fun r : ℝ ↦ u - r • matAct B g) (-matAct B g) s := by
      simpa using (hasDerivAt_const s u).fun_sub ((hasDerivAt_id' s).smul_const (matAct B g))
    have hγ2 : HasDerivAt (fun r : ℝ ↦ r • g) g s := by
      simpa using (hasDerivAt_id' s).smul_const g
    have hγs : HasDerivAt γ (-matAct B g, g) s := hγ1.prodMk hγ2
    refine ((hΦ (γ s)).hasFDerivAt.comp_hasDerivAt s hγs).congr_deriv ?_
    have h1 := (hΦ (γ s)).hasFDerivAt.comp (u - s • matAct B g)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (u - s • matAct B g) (s • g))
    have h2 := (hΦ (γ s)).hasFDerivAt.comp (s • g)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (u - s • matAct B g) (s • g))
    have hsplit : (-matAct B g, g) =
        ContinuousLinearMap.inl ℝ Vec3 Vec3 (-matAct B g) +
          ContinuousLinearMap.inr ℝ Vec3 Vec3 g := by ext <;> simp
    rw [hsplit, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← h1.fderiv, ← h2.fderiv, ← inner_gradScalar3_left, ← inner_gradScalar3_left]
    change ⟪gradScalar3 (fun q' ↦ Φ q' (s • g)) (u - s • matAct B g), -matAct B g⟫_ℝ +
      ⟪gradScalar3 (fun g' ↦ Φ (u - s • matAct B g) g') (s • g), g⟫_ℝ = 0
    have hsym : ⟪gradScalar3 (fun q' ↦ Φ q' (s • g)) (u - s • matAct B g), matAct B g⟫_ℝ =
        ⟪matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' (s • g)) (u - s • matAct B g)), g⟫_ℝ :=
      (real_inner_comm _ _).trans ((inner_matAct_left B g _).trans
        (real_inner_comm (matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' (s • g)) (u - s • matAct B g))) g))
    rw [hgrad (u - s • matAct B g) (s • g), inner_neg_right, hsym]; simp
  simpa [P, γ] using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) 1 0

private lemma gnIII_characteristic_reduction
    {ψ : Vec3 → Vec3 → ℝ} {ξ κ : Mat3} {ρR θ : ℝ}
    (hψ_diff : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2))
    (hineq : ∀ q g gdot : Vec3,
      ρR * ⟪gradScalar3 (fun q' ↦ ψ q' g) q, -matAct ξ g - matAct κ gdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ q g') g, gdot⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ ≤ 0) :
    let f : Vec3 → ℝ := fun u ↦ ρR * ψ u 0
    Differentiable ℝ f ∧
      ∀ u g : Vec3,
        ⟪gradScalar3 f u, -matAct ξ g⟫_ℝ + θ⁻¹ * ⟪u - matAct κ g, g⟫_ℝ ≤ 0 := by
  intro f
  let Φ : Vec3 → Vec3 → ℝ := fun q g ↦ ρR * ψ q g
  have hΦ_diff : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ Φ p.1 p.2) := hψ_diff.const_mul ρR
  have hgrad_scale : ∀ q g : Vec3,
      gradScalar3 (fun q' ↦ Φ q' g) q = ρR • gradScalar3 (fun q' ↦ ψ q' g) q ∧
      gradScalar3 (fun g' ↦ Φ q g') g = ρR • gradScalar3 (fun g' ↦ ψ q g') g := by
    intro q g
    have hq : DifferentiableAt ℝ (fun q' ↦ ψ q' g) q := by
      change DifferentiableAt ℝ ((fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∘ fun q' ↦ (q', g)) q
      exact (hψ_diff (q, g)).comp q (differentiableAt_id.prodMk (differentiableAt_const g))
    have hg : DifferentiableAt ℝ (fun g' ↦ ψ q g') g := by
      change DifferentiableAt ℝ ((fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∘ fun g' ↦ (q, g')) g
      exact (hψ_diff (q, g)).comp g ((differentiableAt_const q).prodMk differentiableAt_id)
    refine ⟨gnIII_gradScalar3_eq_of_hasFDerivAt (hq.hasFDerivAt.const_mul ρR) fun v ↦ ?_,
      gnIII_gradScalar3_eq_of_hasFDerivAt (hg.hasFDerivAt.const_mul ρR) fun v ↦ ?_⟩ <;>
      rw [smul_apply, smul_eq_mul, ← inner_gradScalar3_left, real_inner_smul_left]
  have hgrad_rel : ∀ q g : Vec3,
      gradScalar3 (fun g' ↦ Φ q g') g = matAct κᵀ (gradScalar3 (fun q' ↦ Φ q' g) q) := by
    intro q g; apply ext_inner_right ℝ; intro v; by_contra hne
    let w : Vec3 := gradScalar3 (fun g' ↦ Φ q g') g - matAct κᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)
    have hw_ne : w ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (by simpa [w, inner_sub_left] using congrArg (⟪·, v⟫_ℝ) h0))
    have hw_pos : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw_ne
    let C0 : ℝ := ⟪gradScalar3 (fun q' ↦ Φ q' g) q, -matAct ξ g⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ
    let s : ℝ := (|C0| + 1) / ⟪w, w⟫_ℝ
    have hs := hineq q g (s • w)
    have hcomm1 : ⟪gradScalar3 (fun q' ↦ Φ q' g) q, matAct κ (s • w)⟫_ℝ =
        ⟪s • w, matAct κᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)⟫_ℝ :=
      (real_inner_comm _ _).trans (inner_matAct_left κ (s • w) _)
    have hsw_comm : ⟪gradScalar3 (fun g' ↦ Φ q g') g, s • w⟫_ℝ =
        ⟪s • w, gradScalar3 (fun g' ↦ Φ q g') g⟫_ℝ := real_inner_comm _ _
    have hdiff_in : ⟪s • w, gradScalar3 (fun g' ↦ Φ q g') g⟫_ℝ -
        ⟪s • w, matAct κᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)⟫_ℝ = s * ⟪w, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_smul_left]
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← (hgrad_scale q g).1,
      ← (hgrad_scale q g).2, inner_sub_right, hcomm1, hsw_comm] at hs
    have hs' : C0 + s * ⟪w, w⟫_ℝ ≤ 0 := by
      dsimp only [C0]; rw [← hdiff_in]; linarith
    have hsw : s * ⟪w, w⟫_ℝ = |C0| + 1 := div_mul_cancel₀ (|C0| + 1) (ne_of_gt hw_pos)
    linarith [neg_abs_le C0]
  have hconst := gnIII_const_along_characteristic hΦ_diff hgrad_rel
  have hf_diff : Differentiable ℝ f := fun u ↦ by
    have h1 := ((hΦ_diff (u, (0 : Vec3))).hasFDerivAt).comp u
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) u (0 : Vec3))
    exact h1.differentiableAt
  have hgrad_u : ∀ u g : Vec3,
      gradScalar3 (fun q' ↦ Φ q' g) (u - matAct κ g) = gradScalar3 f u := by
    intro u g; apply ext_inner_right ℝ; intro d
    have hfn : (fun q' ↦ Φ q' g) = fun q' ↦ f (q' + matAct κ g) := by
      ext q'; have hc := hconst (q' + matAct κ g) g; rwa [add_sub_cancel_right] at hc
    have htrans : HasFDerivAt (fun q' : Vec3 ↦ q' + matAct κ g)
        (ContinuousLinearMap.id ℝ Vec3) (u - matAct κ g) :=
      (hasFDerivAt_id (u - matAct κ g)).add_const (matAct κ g)
    have hcomp : HasFDerivAt (fun q' ↦ f (q' + matAct κ g)) (fderiv ℝ f u) (u - matAct κ g) := by
      have hueq : u - matAct κ g + matAct κ g = u := sub_add_cancel u (matAct κ g)
      have hf' : HasFDerivAt f (fderiv ℝ f u) (u - matAct κ g + matAct κ g) := by
        rw [hueq]; exact (hf_diff u).hasFDerivAt
      change HasFDerivAt (f ∘ fun q' ↦ q' + matAct κ g) (fderiv ℝ f u) (u - matAct κ g)
      exact (hf'.comp (u - matAct κ g) htrans).congr_fderiv (ContinuousLinearMap.comp_id _)
    rw [inner_gradScalar3_left, hfn, hcomp.fderiv, ← inner_gradScalar3_left]
  refine ⟨hf_diff, fun u g ↦ ?_⟩
  have h0 := hineq (u - matAct κ g) g 0
  rw [matAct_zero_right, sub_zero, inner_zero_right, mul_zero, add_zero, ← real_inner_smul_left,
    ← (hgrad_scale (u - matAct κ g) g).1, hgrad_u u g] at h0
  exact h0

/-! ### Section 5.2: Green--Naghdi Type III Constitutive Equation and Free Energy -/

/-- **Thermal-displacement derivation of Green--Naghdi Type III** (`\eqref{eq:GNIII}`,
`main.tex:930-935`): differentiating $\mathbf{q}_{\mathrm{R}} = -\boldsymbol{\kappa}
\nabla_{\mathrm{R}}\theta - \boldsymbol{\xi}\nabla_{\mathrm{R}}\alpha$ with respect to time
when $\dot{\alpha} = \theta$ ($\partial_t \nabla_{\mathrm{R}}\alpha = \nabla_{\mathrm{R}}\theta$)
and $\boldsymbol{\xi}, \boldsymbol{\kappa}$ are constant yields
$\dot{\mathbf{q}}_{\mathrm{R}} = -\boldsymbol{\xi}\nabla_{\mathrm{R}}\theta -
\boldsymbol{\kappa}\nabla_{\mathrm{R}}\dot{\theta}$. -/
theorem gnIII_rate_from_thermal_displacement
    {qR gradθ gradα : ℝ → Vec3} {ξ κ : Mat3} {t : ℝ}
    (hqR : ∀ s, qR s = -matAct κ (gradθ s) - matAct ξ (gradα s))
    (hgradθ : DifferentiableAt ℝ gradθ t)
    (hgradα : HasDerivAt gradα (gradθ t) t) :
    DifferentiableAt ℝ qR t ∧
      deriv qR t = -matAct ξ (gradθ t) - matAct κ (deriv gradθ t) := by
  have hdκ : HasDerivAt (fun s ↦ matAct κ (gradθ s)) (matAct κ (deriv gradθ t)) t :=
    ((gnIII_hasFDerivAt_matAct κ (gradθ t)).comp_hasDerivAt t hgradθ.hasDerivAt).congr_deriv
      (matAct_def κ (deriv gradθ t)).symm
  have hdξ : HasDerivAt (fun s ↦ matAct ξ (gradα s)) (matAct ξ (gradθ t)) t :=
    ((gnIII_hasFDerivAt_matAct ξ (gradα t)).comp_hasDerivAt t hgradα).congr_deriv
      (matAct_def ξ (gradθ t)).symm
  have hdq : HasDerivAt qR (-matAct κ (deriv gradθ t) - matAct ξ (gradθ t)) t := by
    rw [funext hqR]; exact hdκ.neg.sub hdξ
  refine ⟨hdq.differentiableAt, ?_⟩
  rw [hdq.deriv]; abel

/-- Quadratic Helmholtz free energy density $\psi$ for a Green--Naghdi Type III conductor with
$\boldsymbol{\xi} \in \mathrm{Sym}^*$ (`main.tex:940-941`). -/
noncomputable def gnIIIFreeEnergy
    (ρR : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) : ℝ :=
  ψ₀ θ + (2 * ρR * θ)⁻¹ *
    ⟪qR + matAct κ gradθ, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ

lemma gnIIIFreeEnergy_def
    (ρR : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) :
    gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR gradθ =
      ψ₀ θ + (2 * ρR * θ)⁻¹ *
        ⟪qR + matAct κ gradθ, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by rfl

/-- Entropy production density $\sigma = (\rho_{\mathrm{R}}\theta^2)^{-1} \nabla_{\mathrm{R}}
\theta \cdot \boldsymbol{\kappa}\nabla_{\mathrm{R}}\theta$ associated with `gnIIIFreeEnergy`
(`main.tex:945-946`). -/
noncomputable def gnIIIEntropyProd
    (ρR : ℝ) (κ : Mat3) (θ : ℝ) (gradθ : Vec3) : ℝ :=
  (ρR * θ ^ 2)⁻¹ * ⟪gradθ, matAct κ gradθ⟫_ℝ

lemma gnIIIEntropyProd_def
    (ρR : ℝ) (κ : Mat3) (θ : ℝ) (gradθ : Vec3) :
    gnIIIEntropyProd ρR κ θ gradθ = (ρR * θ ^ 2)⁻¹ * ⟪gradθ, matAct κ gradθ⟫_ℝ := by rfl

/-- Partial gradients of `gnIIIFreeEnergy` with respect to $\mathbf{q}_{\mathrm{R}}$ and
$\nabla_{\mathrm{R}}\theta$ (`main.tex:943-944`). -/
theorem gnIIIFreeEnergy_gradients
    {ρR θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ : Vec3}
    (hρR : ρR ≠ 0) (hξ : IsSymmNonSingular ξ) (hκ : κ.IsSymm) :
    ρR • gradScalar3 (fun q ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ q gradθ) qR =
        θ⁻¹ • matAct ξ⁻¹ (qR + matAct κ gradθ) ∧
      ρR • gradScalar3 (fun g ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR g) gradθ =
        θ⁻¹ • matAct κ (matAct ξ⁻¹ (qR + matAct κ gradθ)) := by
  obtain ⟨hgq, hgg, _⟩ := gnIII_quad_gradients_aux hξ.inv.isSymm hκ (ψ₀ θ)
    (2 * ρR * θ)⁻¹ qR gradθ
  simp_rw [gnIIIFreeEnergy_def]
  refine ⟨?_, ?_⟩ <;> [rw [hgq]; rw [hgg]] <;>
    (rw [smul_smul]; congr 1; field_simp [hρR])

/-- Algebraic dissipation factorization for `gnIIIFreeEnergy` and `gnIIIEntropyProd`
(`main.tex:948-950`). -/
theorem gnIII_dissipation_identity
    {ρR θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ gradθdot : Vec3}
    (hρR : ρR ≠ 0) (hθ : θ ≠ 0) (hξ : IsSymmNonSingular ξ) (hκ : κ.IsSymm) :
    θ⁻¹ * ⟪qR, gradθ⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
        ρR * θ * gnIIIEntropyProd ρR κ θ gradθ =
      θ⁻¹ * ⟪matAct ξ gradθ + matAct κ gradθdot, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by
  have hgrad := (gnIIIFreeEnergy_gradients (ψ₀ := ψ₀) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξ hκ).2
  have hterm2 : ρR * ⟪gradScalar3 (fun g ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR g) gradθ,
      gradθdot⟫_ℝ =
      θ⁻¹ * ⟪matAct κ gradθdot, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by
    rw [← real_inner_smul_left, hgrad, real_inner_smul_left, inner_matAct_symm hκ,
      real_inner_comm (matAct ξ⁻¹ (qR + matAct κ gradθ))]
  have hterm3 : ρR * θ * gnIIIEntropyProd ρR κ θ gradθ =
      θ⁻¹ * ⟪gradθ, matAct κ gradθ⟫_ℝ := by
    rw [gnIIIEntropyProd_def]; field_simp [hρR, hθ]
  have hfirst : ⟪qR, gradθ⟫_ℝ + ⟪gradθ, matAct κ gradθ⟫_ℝ =
      ⟪matAct ξ gradθ, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by
    rw [real_inner_comm (matAct κ gradθ) gradθ, ← inner_add_left,
      ← inner_matAct_symm hξ.inv.isSymm, ← matAct_mul, hξ.inv_mul_cancel, matAct_one,
      real_inner_comm]
  rw [hterm2, hterm3, inner_add_left]
  linarith [congrArg (fun z ↦ θ⁻¹ * z) hfirst]

/-- Representation-Lemma derivation of the Green--Naghdi Type III rate equation `\eqref{eq:GNIII}`
from `gnIIIFreeEnergy` and `gnIIIEntropyProd` upon choosing
$\mathbf{G} = -\boldsymbol{\xi}\nabla_{\mathrm{R}}\theta - \boldsymbol{\kappa}
\nabla_{\mathrm{R}}\dot{\theta}$ (`main.tex:951-958`). -/
theorem gnIII_representation_derivation
    {ρR θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ gradθdot : Vec3}
    (hρR : ρR ≠ 0) (hθ : θ ≠ 0) (hξ : IsSymmNonSingular ξ) (hκ : κ.IsSymm)
    (hQ : matAct ξ⁻¹ (qR + matAct κ gradθ) ≠ 0) :
    let ψ := gnIIIFreeEnergy ρR ψ₀ ξ κ
    let σ := gnIIIEntropyProd ρR κ θ gradθ
    let dqψ := gradScalar3 (fun q ↦ ψ θ q gradθ) qR
    let dgψ := gradScalar3 (fun g ↦ ψ θ qR g) gradθ
    let N := ‖dqψ‖⁻¹ • dqψ
    let G := -matAct ξ gradθ - matAct κ gradθdot
    let qRdot := -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * ⟪dgψ, gradθdot⟫_ℝ + ρR * θ * σ) /
        (ρR * ‖dqψ‖ ^ 2)) • dqψ + matAct (1 - vecOuter N N) G
    qRdot = -matAct ξ gradθ - matAct κ gradθdot := by
  intro ψ σ dqψ dgψ N G qRdot
  have hgrad_q := (gnIIIFreeEnergy_gradients (ψ₀ := ψ₀) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξ hκ).1
  have hdqψ_eq : dqψ = (ρR * θ)⁻¹ • matAct ξ⁻¹ (qR + matAct κ gradθ) := by
    have := congrArg (fun v ↦ ρR⁻¹ • v) hgrad_q
    dsimp only [dqψ, ψ] at this ⊢
    rw [smul_smul, inv_mul_cancel₀ hρR, one_smul, smul_smul] at this
    rw [this]; congr 1; ring
  have hdiss := gnIII_dissipation_identity (ψ₀ := ψ₀) (θ := θ) (qR := qR) (gradθ := gradθ)
    (gradθdot := gradθdot) hρR hθ hξ hκ
  have hQnorm : ‖matAct ξ⁻¹ (qR + matAct κ gradθ)‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  have hdq_norm_ne : ‖dqψ‖ ≠ 0 := by
    rw [hdqψ_eq, norm_smul, Real.norm_eq_abs]
    exact mul_ne_zero (abs_ne_zero.mpr (inv_ne_zero (mul_ne_zero hρR hθ))) hQnorm
  have hfirst : -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * ⟪dgψ, gradθdot⟫_ℝ + ρR * θ * σ) /
      (ρR * ‖dqψ‖ ^ 2)) • dqψ = ⟪N, G⟫_ℝ • N := by
    dsimp only [dgψ, ψ, σ, N, G]
    have hneg : -matAct ξ gradθ - matAct κ gradθdot = -(matAct ξ gradθ + matAct κ gradθdot) := by
      abel
    have hNG : ⟪‖dqψ‖⁻¹ • dqψ, -(matAct ξ gradθ + matAct κ gradθdot)⟫_ℝ =
        -(‖dqψ‖⁻¹ * (ρR * θ)⁻¹ *
          ⟪matAct ξ gradθ + matAct κ gradθdot, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ) := by
      rw [real_inner_smul_left, inner_neg_right, hdqψ_eq, real_inner_smul_left,
        real_inner_comm (matAct ξ gradθ + matAct κ gradθdot)]
      ring
    rw [hdiss, hneg, hNG, smul_smul]
    congr 1; field_simp [hρR, hθ, hdq_norm_ne]
  dsimp only [qRdot]
  rw [hfirst, ← orthogProjCompl_vec3_eq, orthogProjCompl_def, add_sub_cancel]

/-- Every solution of the Green--Naghdi Type III rate equation satisfies the first-order
heat-rate dissipation equation with `gnIIIFreeEnergy` and `gnIIIEntropyProd` whenever
$\boldsymbol{\xi} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa}$ is symmetric. -/
theorem gnIII_heat_rate_satisfaction
    {ρR θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR qRdot gradθ gradθdot : Vec3}
    (hρR : ρR ≠ 0) (hθ : θ ≠ 0) (hξ : IsSymmNonSingular ξ) (hκ : κ.IsSymm)
    (hGN : qRdot = -matAct ξ gradθ - matAct κ gradθdot) :
    ρR * ⟪gradScalar3 (fun q ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun g ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
      θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * gnIIIEntropyProd ρR κ θ gradθ := by
  have hgrad_q := (gnIIIFreeEnergy_gradients (ψ₀ := ψ₀) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξ hκ).1
  have hdiss := gnIII_dissipation_identity (ψ₀ := ψ₀) (θ := θ) (qR := qR) (gradθ := gradθ)
    (gradθdot := gradθdot) hρR hθ hξ hκ
  have hterm1 : ρR * ⟪gradScalar3 (fun q ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ =
      -(θ⁻¹ * ⟪matAct ξ gradθ + matAct κ gradθdot, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ) := by
    rw [← real_inner_smul_left, hgrad_q, real_inner_smul_left, hGN]
    have hneg : -matAct ξ gradθ - matAct κ gradθdot = -(matAct ξ gradθ + matAct κ gradθdot) := by
      abel
    rw [hneg, inner_neg_right, real_inner_comm (matAct ξ⁻¹ (qR + matAct κ gradθ))]
    ring
  linarith

/-! ### Sharp Proposition 5.2 and Nondissipative Boundary Counterexample -/

/-- **Sharp thermodynamic consistency of Green--Naghdi Type III** (`Proposition 5.2`,
`main.tex:960-963`): for $\rho_{\mathrm{R}} > 0$, $\theta > 0$, symmetric $\boldsymbol{\kappa}$,
and $\boldsymbol{\xi} \in \mathbb{R}^{3 \times 3}$, there exists a differentiable free energy
$\psi(\mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta)$ satisfying the first-order heat-rate
dissipation inequality with $\sigma \ge 0$ if and only if $\boldsymbol{\xi} \in \mathrm{Sym}^*$
and $\boldsymbol{\kappa}$ is positive semidefinite. -/
theorem gnIII_consistency_iff
    {ρR θ : ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hκ_symm : κ.IsSymm) :
    (∃ ψ : Vec3 → Vec3 → ℝ,
        Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∧
        ∀ qR gradθ gradθdot : Vec3,
          let qRdot := -matAct ξ gradθ - matAct κ gradθdot
          ρR * ⟪gradScalar3 (fun q ↦ ψ q gradθ) qR, qRdot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun g ↦ ψ qR g) gradθ, gradθdot⟫_ℝ +
            θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      IsSymmNonSingular ξ ∧ κ.PosSemidef := by
  have hρR_ne : ρR ≠ 0 := ne_of_gt hρR
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  constructor
  · rintro ⟨ψ, hψ_diff, hineq⟩
    obtain ⟨hf_diff, hraw⟩ := gnIII_characteristic_reduction hψ_diff hineq
    let f : Vec3 → ℝ := fun u ↦ ρR * ψ u 0
    have hmaster : ∀ u g : Vec3,
        0 ≤ θ⁻¹ * ⟪g, matAct κ g⟫_ℝ + ⟪matAct ξᵀ (gradScalar3 f u) - θ⁻¹ • u, g⟫_ℝ := by
      intro u g
      have hm : ⟪gradScalar3 f u, -matAct ξ g⟫_ℝ + θ⁻¹ * ⟪u - matAct κ g, g⟫_ℝ ≤ 0 := hraw u g
      have h1 : ⟪gradScalar3 f u, -matAct ξ g⟫_ℝ = -⟪matAct ξᵀ (gradScalar3 f u), g⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm (matAct ξ g) (gradScalar3 f u),
          inner_matAct_left ξ g, real_inner_comm (matAct ξᵀ (gradScalar3 f u)) g]
      have h2 : ⟪u - matAct κ g, g⟫_ℝ = ⟪u, g⟫_ℝ - ⟪g, matAct κ g⟫_ℝ := by
        rw [inner_sub_left, real_inner_comm g (matAct κ g)]
      rw [h1, h2] at hm
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    have hκ_psd : κ.PosSemidef := by
      rw [posSemidef_iff_inner_matAct]
      refine ⟨hκ_symm, fun v ↦ ?_⟩
      by_contra hneg; push Not at hneg
      let a : ℝ := θ⁻¹ * ⟪v, matAct κ v⟫_ℝ
      have ha_neg : a < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hθ) hneg
      let b : ℝ := ⟪matAct ξᵀ (gradScalar3 f 0) - θ⁻¹ • (0 : Vec3), v⟫_ℝ
      let s : ℝ := (|b| + 1) / (-a)
      have hs_pos : 0 < s := div_pos (by positivity) (neg_pos.mpr ha_neg)
      have hm := hmaster 0 (s • v)
      rw [matAct_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right] at hm
      have has : a * s = -(|b| + 1) := by dsimp only [s]; field_simp [ne_of_lt ha_neg]
      have hq : θ⁻¹ * (s * (s * ⟪v, matAct κ v⟫_ℝ)) + s * b = s * (-(|b| + 1) + b) := by
        calc θ⁻¹ * (s * (s * ⟪v, matAct κ v⟫_ℝ)) + s * b
            = s * (a * s + b) := by dsimp only [a]; ring
          _ = s * (-(|b| + 1) + b) := by rw [has]
      rw [hq] at hm
      have hneg_fac : -(|b| + 1) + b < 0 := by linarith [le_abs_self b]
      linarith [mul_neg_of_pos_of_neg hs_pos hneg_fac]
    have hgrad_eq : ∀ u : Vec3, matAct ξᵀ (gradScalar3 f u) = θ⁻¹ • u := by
      intro u
      apply sub_eq_zero.mp
      let w : Vec3 := matAct ξᵀ (gradScalar3 f u) - θ⁻¹ • u
      by_contra hw0
      have hww : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw0
      have hkw_nn : 0 ≤ ⟪w, matAct κ w⟫_ℝ := (posSemidef_iff_inner_matAct.mp hκ_psd).2 w
      rcases eq_or_lt_of_le hkw_nn with hkw0 | hkw_pos
      · have hm := hmaster u (-w)
        rw [matAct_neg_right, inner_neg_left, inner_neg_right, neg_neg, ← hkw0, mul_zero, zero_add,
          inner_neg_right] at hm
        linarith
      · let a : ℝ := θ⁻¹ * ⟪w, matAct κ w⟫_ℝ
        have ha_pos : 0 < a := mul_pos (inv_pos.mpr hθ) hkw_pos
        let s : ℝ := ⟪w, w⟫_ℝ / (2 * a)
        have hm := hmaster u ((-s) • w)
        rw [matAct_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right] at hm
        have hcalc : θ⁻¹ * (-s * (-s * ⟪w, matAct κ w⟫_ℝ)) + -s * ⟪w, w⟫_ℝ =
            -(⟪w, w⟫_ℝ ^ 2 / (4 * a)) := by
          dsimp only [s, a]; field_simp [ne_of_gt ha_pos, hθ_ne]; ring
        rw [hcalc] at hm
        have hpos : 0 < ⟪w, w⟫_ℝ ^ 2 / (4 * a) := div_pos (sq_pos_of_pos hww) (by positivity)
        linarith
    exact ⟨gnIII_isSymmNonSingular_of_grad hf_diff hθ_ne hgrad_eq, hκ_psd⟩
  · rintro ⟨hξ, hκ_psd⟩
    obtain ⟨_, _, hdiff⟩ := gnIII_quad_gradients_aux hξ.inv.isSymm hκ_symm 0 (2 * ρR * θ)⁻¹ 0 0
    refine ⟨fun q g ↦ gnIIIFreeEnergy ρR (fun _ ↦ 0) ξ κ θ q g, hdiff,
      fun qR gradθ gradθdot ↦ ?_⟩
    intro qRdot
    rw [gnIII_heat_rate_satisfaction (ψ₀ := fun _ ↦ 0) hρR_ne hθ_ne hξ hκ_symm rfl]
    have hσ_nn : 0 ≤ gnIIIEntropyProd ρR κ θ gradθ := by
      rw [gnIIIEntropyProd_def]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        ((posSemidef_iff_inner_matAct.mp hκ_psd).2 _)
    have hprod : 0 ≤ ρR * θ * gnIIIEntropyProd ρR κ θ gradθ :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hσ_nn
    linarith

/-- **Strict dissipation regime**: for $\rho_{\mathrm{R}} > 0$, $\theta > 0$, and symmetric
$\boldsymbol{\kappa}$, `gnIIIEntropyProd` is strictly positive for all nonzero temperature
gradients if and only if $\boldsymbol{\kappa} \in \mathrm{Sym}^+$. -/
theorem gnIII_strict_dissipation_iff
    {ρR θ : ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hκ_symm : κ.IsSymm) :
    (IsSymmNonSingular ξ ∧ ∀ gradθ : Vec3, gradθ ≠ 0 → 0 < gnIIIEntropyProd ρR κ θ gradθ) ↔
      IsSymmNonSingular ξ ∧ κ.PosDef := by
  rw [posDef_iff_inner_matAct]
  refine and_congr Iff.rfl ⟨fun h ↦ ⟨hκ_symm, fun u hu ↦ ?_⟩,
    fun ⟨_, h⟩ u hu ↦ mul_pos (inv_pos.mpr (by positivity)) (h u hu)⟩
  have hu_pos := h u hu
  rw [gnIIIEntropyProd_def] at hu_pos
  exact pos_of_mul_pos_right hu_pos (inv_nonneg.mpr (by positivity))

/-- **Nondissipative Green--Naghdi Type II boundary counterexample**: setting
$\boldsymbol{\kappa} = \mathbf{0}$ and $\boldsymbol{\xi} = \mathbf{1} \in \mathrm{Sym}^*$
violates $\boldsymbol{\kappa} \in \mathrm{Sym}^+$, yet $\boldsymbol{\kappa}$ is positive
semidefinite and the Green--Naghdi Type III model is thermodynamically consistent with identically
vanishing entropy production $\sigma = 0$ (recovering Green--Naghdi Type II). -/
theorem gnIII_zero_kappa_counterexample :
    let ξ : Mat3 := 1
    let κ : Mat3 := 0
    IsSymmNonSingular ξ ∧ ¬ κ.PosDef ∧ κ.PosSemidef ∧
      ∀ {ρR θ : ℝ} (ψ₀ : ℝ → ℝ) (qR gradθ gradθdot : Vec3),
        0 < ρR → 0 < θ →
        let qRdot := -matAct ξ gradθ - matAct κ gradθdot
        ρR * ⟪gradScalar3 (fun q ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g ↦ gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * gnIIIEntropyProd ρR κ θ gradθ ∧
        gnIIIEntropyProd ρR κ θ gradθ = 0 := by
  intro ξ κ
  have hξ : IsSymmNonSingular ξ :=
    isSymmNonSingular_iff.mpr ⟨Matrix.isSymm_one, by simp [ξ]⟩
  have hκ_not_pd : ¬ κ.PosDef := by
    intro hpd
    have h0 := (posDef_iff_inner_matAct.mp hpd).2 (EuclideanSpace.single 0 1)
      (by simp)
    simp [κ] at h0
  have hκ_psd : κ.PosSemidef := posSemidef_iff_inner_matAct.mpr ⟨Matrix.isSymm_zero, by simp [κ]⟩
  refine ⟨hξ, hκ_not_pd, hκ_psd, fun ψ₀ qR gradθ gradθdot hρR hθ ↦ ?_⟩
  intro qRdot
  exact ⟨gnIII_heat_rate_satisfaction (ne_of_gt hρR) (ne_of_gt hθ) hξ Matrix.isSymm_zero rfl,
    by simp [gnIIIEntropyProd_def, κ]⟩

/-! ### Green--Naghdi Type III Temperature Equation and Spectral Behavior -/

private lemma gnIII_deriv_divVec3_comm {q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hq : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ q p.1 p.2 j)) :
    deriv (fun s ↦ divVec3 (fun Y ↦ q Y s) X) t =
      divVec3 (fun Y ↦ deriv (fun s ↦ q Y s) t) X := by
  have hpart_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) t := by
    intro j
    let Gj : Vec3 × ℝ → ℝ := fun p ↦ q p.1 p.2 j
    let ej : Vec3 × ℝ := (EuclideanSpace.single j 1, 0)
    have hGj : ContDiffAt ℝ 2 Gj (X, t) := (hq j).contDiffAt
    have hfn : (fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) =
        fun s ↦ fderiv ℝ Gj (X, s) ej := by
      ext s
      have hs : DifferentiableAt ℝ Gj (X, s) := ((hq j).contDiffAt).differentiableAt (by simp)
      have h1 := hs.hasFDerivAt.comp X (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
      rw [partialScalar3_def]
      change fderiv ℝ (Gj ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single j 1) = _
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hfn]
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact ((hGj.hasFDerivAt_fderiv_apply le_rfl ej).comp_hasDerivAt t hp).differentiableAt
  have hq_coord_deriv : ∀ (Y : Vec3) (j : Fin 3),
      (deriv (fun s ↦ q Y s) t) j = deriv (fun s ↦ q Y s j) t := by
    intro Y j
    have hcoord_t : ∀ k : Fin 3, HasDerivAt (fun s ↦ q Y s k)
        (deriv (fun s ↦ q Y s k) t) t := by
      intro k
      have hk : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q p.1 p.2 k) (Y, t) :=
        (hq k).contDiffAt.differentiableAt (by simp)
      have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
        (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
      exact (hk.hasFDerivAt.comp_hasDerivAt t hp).differentiableAt.hasDerivAt
    have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 3, q Y s k • (EuclideanSpace.single k 1 : Vec3))
        (∑ k : Fin 3, deriv (fun s ↦ q Y s k) t • (EuclideanSpace.single k 1 : Vec3)) t := by
      have hs0 := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
        (A := fun k s ↦ q Y s k • (EuclideanSpace.single k 1 : Vec3))
        fun k _ ↦ (hcoord_t k).smul_const (EuclideanSpace.single k 1)
      convert hs0 using 1; ext s; simp
    have hq_eq : (fun s ↦ q Y s) =
        fun s ↦ ∑ k : Fin 3, q Y s k • (EuclideanSpace.single k 1 : Vec3) := by
      ext s i; simp [Pi.single_apply]
    rw [hq_eq, hsum.deriv]; simp [Pi.single_apply]
  have hdiv_fn : (fun s ↦ divVec3 (fun Y ↦ q Y s) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X :=
    funext fun s ↦ divVec3_apply (fun Y ↦ q Y s) X
  have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun j s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) fun j _ ↦ (hpart_diff j).hasDerivAt
  have hsum_fn : (∑ j ∈ (Finset.univ : Finset (Fin 3)),
      fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X := by ext s; simp
  rw [hsum_fn] at hsum_d; rw [hdiv_fn, hsum_d.deriv, divVec3_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← partialScalar3_deriv_comm (hq j).contDiffAt j]
  congr 1; ext Y; exact (hq_coord_deriv Y j).symm

private lemma gnIII_contDiff_time_deriv_spatial {k : ℕ} {θ : Vec3 → ℝ → ℝ}
    (hθ : ContDiff ℝ (k + 1) (fun p : Vec3 × ℝ ↦ θ p.1 p.2)) (t : ℝ) :
    ContDiff ℝ k (fun Y ↦ deriv (fun s ↦ θ Y s) t) := by
  let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
  have hfn : (fun Y ↦ deriv (fun s ↦ θ Y s) t) =
      fun Y ↦ ContinuousLinearMap.apply ℝ ℝ (0, 1) (fderiv ℝ G (Y, t)) := by
    ext Y
    have hθ1 : ContDiff ℝ 1 G := hθ.of_le (by exact_mod_cast Nat.le_add_left 1 k)
    have hY : DifferentiableAt ℝ G (Y, t) := hθ1.contDiffAt.differentiableAt (by decide)
    have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
      (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
    exact (hY.hasFDerivAt.comp_hasDerivAt t hp).deriv
  rw [hfn]
  have hfderiv : ContDiff ℝ k (fderiv ℝ G) := hθ.fderiv_right (by exact_mod_cast le_rfl)
  have hinl : ContDiff ℝ k (fun Y : Vec3 ↦ (Y, t)) := contDiff_id.prodMk contDiff_const
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hfderiv.comp hinl)

private lemma gnIII_divVec3_smul_gradScalar3 {f : Vec3 →
    ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (X : Vec3) :
    divVec3 (fun Y ↦ c • gradScalar3 f Y) X = c * laplacianScalar3 f X := by
  rw [divVec3_apply, laplacianScalar3_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : (fun Y ↦ (c • gradScalar3 f Y) j) = fun Y ↦ c * partialScalar3 j f Y := by
    ext Y; simp [gradScalar3_apply]
  have hfc : ContDiffAt ℝ 2 f X := hf.contDiffAt
  have hdiff : DifferentiableAt ℝ (partialScalar3 j f) X := by
    rw [funext (partialScalar3_def j f)]
    exact (hfc.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt
  rw [hfn, partialScalar3_smul j c hdiff]

/-- **Isotropic Green--Naghdi Type III temperature equation** (`\eqref{eq:GNIII1}`,
`main.tex:970-972`): combining the rigid-body energy balance $\rho_{\mathrm{R}} c_v \dot{\theta}
= -\nabla_{\mathrm{R}} \cdot \mathbf{q}_{\mathrm{R}} + \rho_{\mathrm{R}} r$ with
$\dot{\mathbf{q}}_{\mathrm{R}} = -\xi \nabla_{\mathrm{R}}\theta - \kappa
\nabla_{\mathrm{R}}\dot{\theta}$ yields
$\rho_{\mathrm{R}} c_v \ddot{\theta} = \xi \nabla_{\mathrm{R}}^2 \theta + \kappa
\nabla_{\mathrm{R}}^2 \dot{\theta} + \rho_{\mathrm{R}} \dot{r}$. -/
theorem gnIII_temperature_pde
    {θ r : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3} {ξ κ ρR cv : ℝ}
    (hθ : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ θ p.1 p.2))
    (hqR : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j))
    (hr : ∀ X t, DifferentiableAt ℝ (fun s ↦ r X s) t)
    (henergy : ∀ X t, ρR * cv * deriv (fun s ↦ θ X s) t =
      -divVec3 (fun Y ↦ qR Y t) X + ρR * r X t)
    (hGN : ∀ X t, deriv (fun s ↦ qR X s) t =
      -ξ • gradScalar3 (fun Y ↦ θ Y t) X -
        κ • gradScalar3 (fun Y ↦ deriv (fun u ↦ θ Y u) t) X)
    (X : Vec3) (t : ℝ) :
    let θdot := fun Y s ↦ deriv (fun u ↦ θ Y u) s
    ρR * cv * deriv (fun s ↦ θdot X s) t =
      ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        κ * laplacianScalar3 (fun Z ↦ θdot Z t) X +
        ρR * deriv (fun s ↦ r X s) t := by
  intro θdot
  have hθ_C2 : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) := hθ.of_le (by norm_num)
  have hθc : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t) := hθ_C2.contDiffAt
  have hθdot_t : DifferentiableAt ℝ (fun s ↦ θdot X s) t := by
    let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
    have hfn : (fun s ↦ θdot X s) = fun s ↦ fderiv ℝ G (X, s) (0, 1) := by
      ext s
      have hs : DifferentiableAt ℝ G (X, s) := hθ_C2.contDiffAt.differentiableAt (by simp)
      have hp : HasDerivAt (fun u : ℝ ↦ (X, u)) (0, 1) s :=
        (hasDerivAt_const s X).prodMk (hasDerivAt_id s)
      exact (hs.hasFDerivAt.comp_hasDerivAt s hp).deriv
    rw [hfn]
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact ((hθc.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt t hp).differentiableAt
  have hdiv_diff : DifferentiableAt ℝ (fun s ↦ divVec3 (fun Y ↦ qR Y s) X) t := by
    have hfn : (fun s ↦ divVec3 (fun Y ↦ qR Y s) X) =
        fun s ↦ ρR * r X s - ρR * cv * θdot X s := by ext s; linarith [henergy X s]
    rw [hfn]; exact ((hr X t).const_mul ρR).sub (hθdot_t.const_mul (ρR * cv))
  have hd_energy : ρR * cv * deriv (fun s ↦ θdot X s) t =
      -deriv (fun s ↦ divVec3 (fun Y ↦ qR Y s) X) t + ρR * deriv (fun s ↦ r X s) t := by
    have hfn : (fun s ↦ ρR * cv * θdot X s) = fun s ↦ -divVec3 (fun Y ↦ qR Y s) X + ρR * r X s :=
      funext (henergy X)
    have h1 := (hθdot_t.hasDerivAt.const_mul (ρR * cv)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun hfn.symm))
    have h2 := hdiv_diff.hasDerivAt.neg.add ((hr X t).hasDerivAt.const_mul ρR)
    exact h1.unique h2
  rw [gnIII_deriv_divVec3_comm hqR] at hd_energy
  have hθ_sp : ContDiff ℝ 2 (fun Z ↦ θ Z t) :=
    hθ_C2.comp (contDiff_id.prodMk contDiff_const)
  have hθd_sp : ContDiff ℝ 2 (fun Z ↦ θdot Z t) := gnIII_contDiff_time_deriv_spatial (k := 2) hθ t
  have hg1 : ∀ k : Fin 3, DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θ Z t) Y k) X := by
    intro k; rw [funext fun Y ↦ gradScalar3_apply _ Y k, funext (partialScalar3_def k _)]
    exact (hθ_sp.contDiffAt.hasFDerivAt_fderiv_apply le_rfl
      (EuclideanSpace.single k 1)).differentiableAt
  have hg2 : ∀ k : Fin 3, DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θdot Z t) Y k) X := by
    intro k; rw [funext fun Y ↦ gradScalar3_apply _ Y k, funext (partialScalar3_def k _)]
    exact (hθd_sp.contDiffAt.hasFDerivAt_fderiv_apply le_rfl
      (EuclideanSpace.single k 1)).differentiableAt
  have hdiv_rhs : divVec3 (fun Y ↦ deriv (fun s ↦ qR Y s) t) X =
      -ξ * laplacianScalar3 (fun Z ↦ θ Z t) X - κ * laplacianScalar3 (fun Z ↦ θdot Z t) X := by
    have hfn : (fun Y ↦ deriv (fun s ↦ qR Y s) t) =
        fun Y ↦ (-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y + (-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y := by
      ext Y i; have hY := congrArg (fun v : Vec3 ↦ v i) (hGN Y t)
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hY ⊢
      dsimp only [θdot]; linarith
    have hsum_j : ∀ j : Fin 3,
        partialScalar3 j (fun Y ↦ ((-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y +
          (-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y) j) X =
        partialScalar3 j (fun Y ↦ ((-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y) j) X +
          partialScalar3 j (fun Y ↦ ((-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y) j) X := by
      intro j
      have hj : (fun Y ↦ ((-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y +
            (-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y) j) =
          fun Y ↦ ((-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y) j +
            ((-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y) j := by ext Y; simp
      have h1 : DifferentiableAt ℝ (fun Y ↦ ((-ξ) • gradScalar3 (fun Z ↦ θ Z t) Y) j) X := by
        simpa using (hg1 j).const_mul (-ξ)
      have h2 : DifferentiableAt ℝ (fun Y ↦ ((-κ) • gradScalar3 (fun Z ↦ θdot Z t) Y) j) X := by
        simpa using (hg2 j).const_mul (-κ)
      rw [hj, partialScalar3_add j h1 h2]
    rw [hfn, divVec3_apply]
    simp_rw [hsum_j]
    rw [Finset.sum_add_distrib, ← divVec3_apply, ← divVec3_apply,
      gnIII_divVec3_smul_gradScalar3 hθ_sp (-ξ) X,
      gnIII_divVec3_smul_gradScalar3 hθd_sp (-κ) X]
    ring
  rw [hdiv_rhs] at hd_energy
  linarith

/-- **Separation of variables for the Green--Naghdi Type III PDE** (`\eqref{TGNIII}`,
`main.tex:987-990`): for source-free $\theta(\mathbf{X}, t) = T(t) Y(\mathbf{X})$ with
$-\nabla_{\mathrm{R}}^2 Y(\mathbf{X}) = \Lambda Y(\mathbf{X})$ and $Y(\mathbf{X}) \neq 0$, the
GN III temperature PDE holds if and only if
$\ddot{T}(t) = -\tilde{\Lambda}(\xi T(t) + \kappa \dot{T}(t))$ with
$\tilde{\Lambda} = \Lambda / (\rho_{\mathrm{R}} c_v)$. -/
theorem gnIII_separation_of_variables
    {T : ℝ → ℝ} {Y_sp : Vec3 → ℝ} {ξ κ ρR cv Λ : ℝ} {X : Vec3} {t : ℝ}
    (hρcv : ρR * cv ≠ 0)
    (hY0 : Y_sp X ≠ 0)
    (hT : ContDiff ℝ 2 T)
    (hY : ContDiff ℝ 2 Y_sp)
    (heig : -laplacianScalar3 Y_sp X = Λ * Y_sp X) :
    let θ := fun Z s ↦ T s * Y_sp Z
    let θdot := fun Z s ↦ deriv (fun u ↦ θ Z u) s
    let Λ_tilde := Λ / (ρR * cv)
    (ρR * cv * deriv (fun s ↦ θdot X s) t =
      ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        κ * laplacianScalar3 (fun Z ↦ θdot Z t) X) ↔
      deriv (deriv T) t = -Λ_tilde * (ξ * T t + κ * deriv T t) := by
  intro θ θdot Λ_tilde
  have hT1 : ∀ s, DifferentiableAt ℝ T s := fun s ↦ (hT.differentiable (by decide)) s
  have hT2 : DifferentiableAt ℝ (deriv T) t :=
    (hT.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hY1 : ∀ Z, DifferentiableAt ℝ Y_sp Z := fun Z ↦ (hY.differentiable (by decide)) Z
  have hd1 : ∀ s, θdot X s = deriv T s * Y_sp X := fun s ↦
    ((hT1 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd2 : deriv (fun s ↦ θdot X s) t = deriv (deriv T) t * Y_sp X := by
    rw [funext hd1]; exact (hT2.hasDerivAt.mul_const (Y_sp X)).deriv
  have hgrad_scale : ∀ c : ℝ, gradScalar3 (fun Z ↦ c * Y_sp Z) =
    fun Z ↦ c • gradScalar3 Y_sp Z := by
    intro c; ext Z j
    rw [gradScalar3_apply, partialScalar3_smul j c (hY1 Z), PiLp.smul_apply, smul_eq_mul,
      gradScalar3_apply]
  have hlap_t : laplacianScalar3 (fun Z ↦ θ Z t) X = T t * laplacianScalar3 Y_sp X := by
    rw [laplacianScalar3_def, hgrad_scale (T t)]
    exact gnIII_divVec3_smul_gradScalar3 hY (T t) X
  have hlap_dt : laplacianScalar3 (fun Z ↦ θdot Z t) X = deriv T t * laplacianScalar3 Y_sp X := by
    have hfn : (fun Z ↦ θdot Z t) = fun Z ↦ deriv T t * Y_sp Z := by
      ext Z; exact ((hT1 t).hasDerivAt.mul_const (Y_sp Z)).deriv
    rw [laplacianScalar3_def, hfn, hgrad_scale (deriv T t)]
    exact gnIII_divVec3_smul_gradScalar3 hY (deriv T t) X
  have hlapY : laplacianScalar3 Y_sp X = -(Λ * Y_sp X) := by linarith
  rw [hd2, hlap_t, hlap_dt, hlapY]
  have hlhs_eq : ρR * cv * (deriv (deriv T) t * Y_sp X) =
      (ρR * cv * deriv (deriv T) t) * Y_sp X := by ring
  have hrhs_eq : ξ * (T t * -(Λ * Y_sp X)) + κ * (deriv T t * -(Λ * Y_sp X)) =
      (-Λ * (ξ * T t + κ * deriv T t)) * Y_sp X := by ring
  rw [hlhs_eq, hrhs_eq]
  constructor
  · intro h
    have h1 : ρR * cv * deriv (deriv T) t = -Λ * (ξ * T t + κ * deriv T t) :=
      mul_right_cancel₀ hY0 h
    dsimp only [Λ_tilde]
    have h2 : deriv (deriv T) t = (-Λ * (ξ * T t + κ * deriv T t)) / (ρR * cv) :=
      (eq_div_iff hρcv).mpr (by linarith)
    rw [h2]; ring
  · intro h
    congr 1
    dsimp only [Λ_tilde] at h
    rw [h]
    field_simp [left_ne_zero_of_mul hρcv, right_ne_zero_of_mul hρcv]

/-- **Exponential mode quadratic dispersion relation** (`\eqref{wGNIII}`, `main.tex:992-995`):
$T(t) = e^{wt}$ ($w \in \mathbb{C}$) solves the separated GN III ODE
$\ddot{T} = -\tilde{\Lambda}(\xi T + \kappa \dot{T})$ at time $t$ if and only if
$w^2 + \tilde{\Lambda}\kappa w + \tilde{\Lambda}\xi = 0$. -/
theorem gnIII_exp_mode_iff (ξ κ Λ_tilde t : ℝ) (w : ℂ) :
    let T : ℝ → ℂ := fun s ↦ Complex.exp (w * (s : ℂ))
    (deriv (deriv T) t = -((Λ_tilde : ℂ) * ((ξ : ℂ) * T t + (κ : ℂ) * deriv T t))) ↔
      w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ) = 0 := by
  intro T
  have hd1 : ∀ s : ℝ, deriv T s = w * T s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
      simpa using (hasDerivAt_id' s).ofReal_comp.const_mul w
    have h2 : HasDerivAt T (Complex.exp (w * (s : ℂ)) * w) s :=
      (Complex.hasDerivAt_exp (w * (s : ℂ))).comp s h1
    simpa [T, mul_comm] using h2.deriv
  have hd2 : deriv (deriv T) t = w ^ 2 * T t := by
    rw [funext hd1]
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun s : ℝ ↦ w * T s) (w * (Complex.exp (w * (t : ℂ)) * w)) t :=
      ((Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h1).const_mul w
    rw [h2.deriv]; dsimp only [T]; ring
  rw [hd2, hd1 t]
  have hexp_ne : T t ≠ 0 := Complex.exp_ne_zero _
  have hfac : w ^ 2 * T t + (Λ_tilde : ℂ) * ((ξ : ℂ) * T t + (κ : ℂ) * (w * T t)) =
      (w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ)) * T t := by
    push_cast; ring
  constructor
  · intro h
    have h0 : (w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ)) * T t = 0 := by
      rw [← hfac]; linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right hexp_ne
  · intro h
    have h0 : (w ^ 2 + ((Λ_tilde * κ : ℝ) : ℂ) * w + ((Λ_tilde * ξ : ℝ) : ℂ)) * T t = 0 := by
      rw [h, zero_mul]
    rw [← hfac] at h0
    linear_combination h0

/-- **Hurwitz exponential stability for Green--Naghdi Type III** (`main.tex:996`): for
$\rho_{\mathrm{R}} c_v > 0$ and a sequence of Laplacian eigenvalues $\Lambda_n$ containing at least
one positive eigenvalue, all roots $w \in \mathbb{C}$ of $w^2 + \tilde{\Lambda}_n \kappa w +
\tilde{\Lambda}_n \xi = 0$ have $\mathrm{Re}(w) < 0$ for all $n \in \mathbb{N}$ if and only
if $\Lambda_n > 0$ for all $n$, $\kappa > 0$, and $\xi > 0$. -/
theorem gnIII_hurwitz_stability_iff
    {ξ κ ρR cv : ℝ} {Λ : ℕ → ℝ}
    (hρcv : 0 < ρR * cv)
    (hΛ_ex : ∃ n₀ : ℕ, 0 < Λ n₀) :
    let Λ_tilde := fun n : ℕ ↦ Λ n / (ρR * cv)
    (∀ n : ℕ, ∀ w : ℂ,
        w ^ 2 + ((Λ_tilde n * κ : ℝ) : ℂ) * w + ((Λ_tilde n * ξ : ℝ) : ℂ) = 0 → w.re < 0) ↔
      (∀ n : ℕ, 0 < Λ n) ∧ 0 < κ ∧ 0 < ξ := by
  intro Λ_tilde
  simp_rw [ODE.forall_re_neg_of_quadratic_iff]
  constructor
  · intro hall
    rcases hΛ_ex with ⟨n₀, hn₀⟩
    have hΛt₀ : 0 < Λ_tilde n₀ := div_pos hn₀ hρcv
    obtain ⟨hκ0, hξ0⟩ := hall n₀
    have hκ_pos : 0 < κ := pos_of_mul_pos_right hκ0 (le_of_lt hΛt₀)
    have hξ_pos : 0 < ξ := pos_of_mul_pos_right hξ0 (le_of_lt hΛt₀)
    refine ⟨fun n ↦ ?_, hκ_pos, hξ_pos⟩
    have hΛtn : 0 < Λ_tilde n := pos_of_mul_pos_left (hall n).1 (le_of_lt hκ_pos)
    exact (div_pos_iff_of_pos_right hρcv).mp hΛtn
  · rintro ⟨hΛ_pos, hκ_pos, hξ_pos⟩ n
    have hΛtn : 0 < Λ_tilde n := div_pos (hΛ_pos n) hρcv
    exact ⟨mul_pos hΛtn hκ_pos, mul_pos hΛtn hξ_pos⟩

/-- **Undamped purely imaginary oscillations at $\kappa = 0$** (`main.tex:996`): when $\kappa = 0$,
$\xi > 0$, $\Lambda_n > 0$, and $\rho_{\mathrm{R}} c_v > 0$, the characteristic equation
$w^2 + \tilde{\Lambda}_n \xi = 0$ admits conjugate purely imaginary roots $w_{\pm} = \pm i
\sqrt{\tilde{\Lambda}_n \xi}$, recovering the undamped Green--Naghdi Type II wave behavior. -/
theorem gnIII_undamped_oscillation_at_zero_kappa
    {ξ ρR cv Λ_n : ℝ}
    (hξ : 0 < ξ) (hρcv : 0 < ρR * cv) (hΛ : 0 < Λ_n) :
    let Λ_tilde := Λ_n / (ρR * cv)
    let ω := Real.sqrt (Λ_tilde * ξ)
    let w_plus : ℂ := (ω : ℂ) * Complex.I
    let w_minus : ℂ := -((ω : ℂ) * Complex.I)
    w_plus.re = 0 ∧ w_minus.re = 0 ∧ 0 < w_plus.im ∧ w_minus.im < 0 ∧
      w_plus ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * w_plus + ((Λ_tilde * ξ : ℝ) : ℂ) = 0 ∧
      w_minus ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * w_minus + ((Λ_tilde * ξ : ℝ) : ℂ) = 0 := by
  intro Λ_tilde ω w_plus w_minus
  have hprod_pos : 0 < Λ_tilde * ξ := mul_pos (div_pos hΛ hρcv) hξ
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hprod_pos
  have hω_sq : ω ^ 2 = Λ_tilde * ξ := Real.sq_sqrt (le_of_lt hprod_pos)
  have hplus_eq : w_plus ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * w_plus + ((Λ_tilde * ξ : ℝ) : ℂ) = 0 := by
    dsimp only [w_plus]
    calc ((ω : ℂ) * Complex.I) ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * ((ω : ℂ) * Complex.I) +
          ((Λ_tilde * ξ : ℝ) : ℂ)
        = ((ω ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 + ((Λ_tilde * ξ : ℝ) : ℂ) := by push_cast; ring
      _ = 0 := by rw [hω_sq, Complex.I_sq]; ring
  have hminus_eq : w_minus ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * w_minus +
      ((Λ_tilde * ξ : ℝ) : ℂ) = 0 := by
    dsimp only [w_minus]
    calc (-((ω : ℂ) * Complex.I)) ^ 2 +
          ((Λ_tilde * 0 : ℝ) : ℂ) * (-((ω : ℂ) * Complex.I)) + ((Λ_tilde * ξ : ℝ) : ℂ)
        = ((ω : ℂ) * Complex.I) ^ 2 + ((Λ_tilde * 0 : ℝ) : ℂ) * ((ω : ℂ) * Complex.I) +
            ((Λ_tilde * ξ : ℝ) : ℂ) := by push_cast; ring
      _ = 0 := hplus_eq
  refine ⟨?_, ?_, ?_, ?_, hplus_eq, hminus_eq⟩
  · simp [w_plus]
  · simp [w_minus]
  · simpa [w_plus] using hω_pos
  · simpa [w_minus] using neg_lt_zero.mpr hω_pos

end Papers.arxiv_2312_09892
