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

public import Papers.arxiv_2312_09892.BalanceLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Higher-Order Coleman--Noll Reduction and Representation Formula

Higher-order Clausius--Duhem chain-rule expansion, Coleman--Noll thermodynamic reduction
(`\eqref{eq:ine1}`), first-order rate reduction (`\eqref{eq:heat_rate}`), orthogonal
Representation-Lemma rate formula (`\eqref{eq:OG}`), and shared spatial/quadratic calculus
infrastructure for Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models of heat
conduction in continuum thermodynamics* (`arXiv:2312.09892v1`), verified under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2312_09892.higher_order_psi_time_deriv`: six-variable chain-rule expansion of
  the local Clausius--Duhem dissipation identity along a $C^1$ trajectory in
  $(\theta, \dot{\theta}, \mathbf{q}_{\mathrm{R}}, \dot{\mathbf{q}}_{\mathrm{R}},
  \nabla_{\mathrm{R}}\theta, \nabla_{\mathrm{R}}\dot{\theta})$.
* `Papers.arxiv_2312_09892.higher_order_coleman_noll_iff`: higher-order Coleman--Noll
  equivalence showing $\psi$ is independent of $(\dot{\theta}, \nabla_{\mathrm{R}}\dot{\theta})$,
  $\eta = -\partial_\theta \psi$, and the reduced dissipation inequality holds.
* `Papers.arxiv_2312_09892.higher_order_heat_rate_reduction`: simplification to the first-order
  heat-rate dissipation relation when $\psi$ is independent of $\dot{\mathbf{q}}_{\mathrm{R}}$.
* `Papers.arxiv_2312_09892.higher_order_representation_formula`: orthogonal decomposition of
  $\dot{\mathbf{q}}_{\mathrm{R}}$ along $\partial_{\mathbf{q}_{\mathrm{R}}} \psi$ via the
  Representation Lemma.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5 (`main.tex:776-794, 814-825`): `\eqref{eq:ine1}`, `\eqref{eq:heat_rate}`,
    `\eqref{eq:OG}`.
-/

public section

namespace Papers.arxiv_2312_09892

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix

/-! ### Shared Calculus, Quadratic Free-Energy, and Spatial Operator Helpers -/

lemma hasFDerivAt_matAct (A : Mat3) (x : Vec3) :
    HasFDerivAt (matAct A) (Matrix.toEuclideanLin A).toContinuousLinearMap x := by
  have hlin : matAct A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext y i; exact matAct_def A y ▸ rfl
  rw [hlin]; exact (Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt

lemma hasDerivAt_matAct_comp {A : Mat3} {w : ℝ → Vec3} {t : ℝ}
    (hw : DifferentiableAt ℝ w t) :
    HasDerivAt (fun s ↦ matAct A (w s)) (matAct A (deriv w t)) t :=
  ((hasFDerivAt_matAct A (w t)).comp_hasDerivAt t hw.hasDerivAt).congr_deriv
    (matAct_def A (deriv w t)).symm

lemma gradScalar3_eq_of_hasFDerivAt {f : Vec3 → ℝ} {x g : Vec3} {L : Vec3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ v : Vec3, L v = ⟪g, v⟫_ℝ) :
    gradScalar3 f x = g := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradScalar3_left, hf.fderiv, hL]

lemma hasFDerivAt_quad_affine {M B : Mat3} (hM : M.IsSymm) (c : ℝ) (a x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ c * ⟪a + matAct B y, matAct M (a + matAct B y)⟫_ℝ)
      ((2 * c) • (InnerProductSpace.toDual ℝ Vec3
        (matAct Bᵀ (matAct M (a + matAct B x))))) x := by
  have haff : HasFDerivAt (fun y : Vec3 ↦ a + matAct B y)
      (Matrix.toEuclideanLin B).toContinuousLinearMap x := by
    convert (hasFDerivAt_const a x).add (hasFDerivAt_matAct B x) using 1; simp
  refine ((haff.inner ℝ ((hasFDerivAt_matAct M (a + matAct B x)).comp x haff)).const_mul
    c).congr_fderiv ?_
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

lemma quadFreeEnergy_gradients_aux {M κ : Mat3} (hM : M.IsSymm) (hκ : κ.IsSymm)
    (c₀ c : ℝ) (qR gradθ : Vec3) :
    let F := fun q g ↦ c₀ + c * ⟪q + matAct κ g, matAct M (q + matAct κ g)⟫_ℝ
    HasFDerivAt (fun q ↦ F q gradθ)
        (InnerProductSpace.toDual ℝ Vec3 ((2 * c) • matAct M (qR + matAct κ gradθ))) qR ∧
      HasFDerivAt (fun g ↦ F qR g)
        (InnerProductSpace.toDual ℝ Vec3
          ((2 * c) • matAct κ (matAct M (qR + matAct κ gradθ)))) gradθ ∧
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
      (hasFDerivAt_quad_affine hM c (matAct κ gradθ) qR)).congr_fderiv ?_
    ext v; simp [add_comm (matAct κ gradθ) qR]
  have hfg : HasFDerivAt (fun g ↦ F qR g)
      (InnerProductSpace.toDual ℝ Vec3
        ((2 * c) • matAct κ (matAct M (qR + matAct κ gradθ)))) gradθ := by
    refine ((hasFDerivAt_const c₀ gradθ).add
      (hasFDerivAt_quad_affine hM c qR gradθ)).congr_fderiv ?_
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
  exact ⟨hfq, hfg, gradScalar3_eq_of_hasFDerivAt hfq fun _ ↦ rfl,
    gradScalar3_eq_of_hasFDerivAt hfg fun _ ↦ rfl, hdiff⟩

lemma posDef_add_posSemidef {A B : Mat3} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  rw [posDef_iff_inner_matAct] at hA ⊢; rw [posSemidef_iff_inner_matAct] at hB
  refine ⟨hA.1.add hB.1, fun u hu ↦ ?_⟩
  rw [matAct_add_left, inner_add_right]; exact add_pos_of_pos_of_nonneg (hA.2 u hu) (hB.2 u)

lemma jeffreys_parallel_quad_identity {ξ κ : Mat3}
    (hξκ : IsSymmNonSingular (ξ + κ)) (g : Vec3) :
    let w := matAct (ξ + κ)⁻¹ (matAct κ g)
    ⟪g, matAct (κ * (ξ + κ)⁻¹ * ξ) g⟫_ℝ =
      ⟪g - w, matAct κ (g - w)⟫_ℝ + ⟪w, matAct ξ w⟫_ℝ := by
  intro w
  have hsum_w : matAct (ξ + κ) w = matAct κ g := by
    dsimp only [w]; rw [← matAct_mul, hξκ.mul_inv_cancel, matAct_one]
  have hrel : matAct κ (g - w) = matAct ξ w := by
    rw [matAct_sub_right, ← hsum_w, matAct_add_left]; abel
  have hinv_ξ : matAct (ξ + κ)⁻¹ (matAct ξ g) = g - w := by
    have hsplit : matAct ξ g = matAct (ξ + κ) g - matAct κ g := by
      rw [← matAct_sub_left]; congr 1; abel
    rw [hsplit, matAct_sub_right, ← matAct_mul, hξκ.inv_mul_cancel, matAct_one]
  calc ⟪g, matAct (κ * (ξ + κ)⁻¹ * ξ) g⟫_ℝ
      = ⟪g, matAct κ (matAct (ξ + κ)⁻¹ (matAct ξ g))⟫_ℝ := by
          rw [mul_assoc, matAct_mul, matAct_mul]
    _ = ⟪(g - w) + w, matAct κ (g - w)⟫_ℝ := by rw [hinv_ξ, sub_add_cancel]
    _ = ⟪g - w, matAct κ (g - w)⟫_ℝ + ⟪w, matAct ξ w⟫_ℝ := by rw [inner_add_left, hrel]


lemma posDef_diagonal3 {d0 d1 d2 : ℝ} (h0 : 0 < d0) (h1 : 0 < d1) (h2 : 0 < d2) :
    (Matrix.diagonal ![d0, d1, d2]).PosDef := by
  rw [posDef_iff_inner_matAct]
  refine ⟨Matrix.isSymm_diagonal ![d0, d1, d2], fun u hu ↦ ?_⟩
  have hsum : ⟪u, matAct (Matrix.diagonal ![d0, d1, d2]) u⟫_ℝ =
      d0 * u 0 ^ 2 + d1 * u 1 ^ 2 + d2 * u 2 ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [matAct_apply, Matrix.diagonal_apply]; ring
  rw [hsum]; by_contra hle; push Not at hle
  have h0_nn : 0 ≤ d0 * u 0 ^ 2 := mul_nonneg (le_of_lt h0) (sq_nonneg _)
  have h1_nn : 0 ≤ d1 * u 1 ^ 2 := mul_nonneg (le_of_lt h1) (sq_nonneg _)
  have h2_nn : 0 ≤ d2 * u 2 ^ 2 := mul_nonneg (le_of_lt h2) (sq_nonneg _)
  have hu0 : u 0 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt h0))
  have hu1 : u 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt h1))
  have hu2 : u 2 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt h2))
  exact hu (by ext i; fin_cases i <;> assumption)

lemma quad_nonneg_props {a b c : ℝ} (h : ∀ s : ℝ, 0 ≤ a * s ^ 2 + b * s + c) :
    0 ≤ a ∧ (a = 0 → b = 0 ∧ 0 ≤ c) ∧ (0 < a → b ^ 2 ≤ 4 * a * c) := by
  have hc : 0 ≤ c := by simpa using h 0
  have ha : 0 ≤ a := by
    by_contra ha_neg; push Not at ha_neg
    let s : ℝ := (|b| + |c| + 1) / (-a) + 1
    have hpos : 0 < (|b| + |c| + 1) / (-a) := div_pos (by positivity) (neg_pos.mpr ha_neg)
    have hs1 : 1 < s := by dsimp only [s]; linarith
    have has : a * s = -(|b| + |c| + 1) + a := by dsimp only [s]; field_simp [ne_of_lt ha_neg]
    have hlin : a * s + b < -(|c| + 1) := by linarith [le_abs_self b, abs_nonneg c]
    have hneg : s * (a * s + b) < -(|c| + 1) := by
      have hm := mul_lt_mul_of_neg_right hs1 (by linarith [abs_nonneg c] : a * s + b < 0)
      linarith
    have hs0 := h s
    have hval : a * s ^ 2 + b * s + c = s * (a * s + b) + c := by ring
    rw [hval] at hs0
    linarith [le_abs_self c]
  refine ⟨ha, fun ha0 ↦ ?_, fun ha_pos ↦ ?_⟩
  · refine ⟨?_, hc⟩
    by_contra hb0
    have h1 := h (-(c + 1) / b)
    rw [ha0, zero_mul, zero_add] at h1
    have hsimp : b * (-(c + 1) / b) + c = -1 := by field_simp [hb0]; ring
    linarith
  · have hmin := h (-b / (2 * a))
    have hsimp : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c =
        (4 * a * c - b ^ 2) / (4 * a) := by
      field_simp [ne_of_gt ha_pos]; ring
    rw [hsimp] at hmin
    have hnum : 0 ≤ 4 * a * c - b ^ 2 :=
      (div_nonneg_iff.mp hmin).resolve_right (fun hbad ↦ by linarith [hbad.2]) |>.1
    linarith

private lemma const_along_characteristic {Φ : Vec3 → Vec3 → ℝ} {B : Mat3}
    (hΦ : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ Φ p.1 p.2))
    (hgrad : ∀ q g : Vec3,
      gradScalar3 (fun g' ↦ Φ q g') g = matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q))
    (u g : Vec3) :
    Φ (u - matAct B g) g = Φ u 0 := by
  let P : Vec3 × Vec3 → ℝ := fun p ↦ Φ p.1 p.2
  let γ : ℝ → Vec3 × Vec3 := fun s ↦ (u - s • matAct B g, s • g)
  have hderiv : ∀ s : ℝ, HasDerivAt (P ∘ γ) 0 s := fun s ↦ by
    have hγ1 : HasDerivAt (fun r : ℝ ↦ u - r • matAct B g) (-matAct B g) s := by
      simpa using (hasDerivAt_const s u).fun_sub ((hasDerivAt_id' s).smul_const (matAct B g))
    have hγ2 : HasDerivAt (fun r : ℝ ↦ r • g) g s := by
      simpa using (hasDerivAt_id' s).smul_const g
    refine ((hΦ (γ s)).hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk hγ1 hγ2)).congr_deriv ?_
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

lemma heat_rate_characteristic_reduction
    {ψ : Vec3 → Vec3 → ℝ} {V : Vec3 → Vec3 → Vec3} {B : Mat3} {ρR θ : ℝ}
    (hψ_diff : Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2))
    (hineq : ∀ q g gdot : Vec3,
      ρR * ⟪gradScalar3 (fun q' ↦ ψ q' g) q, V q g - matAct B gdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g' ↦ ψ q g') g, gdot⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ ≤ 0) :
    let f : Vec3 → ℝ := fun u ↦ ρR * ψ u 0
    Differentiable ℝ f ∧
      (∀ u g : Vec3, ρR * ψ (u - matAct B g) g = f u) ∧
      (∀ u g : Vec3,
        ⟪gradScalar3 f u, V (u - matAct B g) g⟫_ℝ + θ⁻¹ * ⟪u - matAct B g, g⟫_ℝ ≤ 0) := by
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
    refine ⟨gradScalar3_eq_of_hasFDerivAt (hq.hasFDerivAt.const_mul ρR) fun v ↦ ?_,
      gradScalar3_eq_of_hasFDerivAt (hg.hasFDerivAt.const_mul ρR) fun v ↦ ?_⟩ <;>
      rw [smul_apply, smul_eq_mul, ← inner_gradScalar3_left, real_inner_smul_left]
  have hgrad_rel : ∀ q g : Vec3,
      gradScalar3 (fun g' ↦ Φ q g') g = matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q) := by
    intro q g; apply ext_inner_right ℝ; intro v; by_contra hne
    let w : Vec3 := gradScalar3 (fun g' ↦ Φ q g') g - matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)
    have hw_ne : w ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (by simpa [w, inner_sub_left] using congrArg (⟪·, v⟫_ℝ) h0))
    have hw_pos : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw_ne
    let C0 : ℝ := ⟪gradScalar3 (fun q' ↦ Φ q' g) q, V q g⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ
    let s : ℝ := (|C0| + 1) / ⟪w, w⟫_ℝ
    have hs := hineq q g (s • w)
    have hcomm1 : ⟪gradScalar3 (fun q' ↦ Φ q' g) q, matAct B (s • w)⟫_ℝ =
        ⟪s • w, matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)⟫_ℝ :=
      (real_inner_comm _ _).trans (inner_matAct_left B (s • w) _)
    have hsw_comm : ⟪gradScalar3 (fun g' ↦ Φ q g') g, s • w⟫_ℝ =
        ⟪s • w, gradScalar3 (fun g' ↦ Φ q g') g⟫_ℝ := real_inner_comm _ _
    have hdiff_in : ⟪s • w, gradScalar3 (fun g' ↦ Φ q g') g⟫_ℝ -
        ⟪s • w, matAct Bᵀ (gradScalar3 (fun q' ↦ Φ q' g) q)⟫_ℝ = s * ⟪w, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_smul_left]
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← (hgrad_scale q g).1,
      ← (hgrad_scale q g).2, inner_sub_right, hcomm1, hsw_comm] at hs
    have hs' : C0 + s * ⟪w, w⟫_ℝ ≤ 0 := by
      dsimp only [C0]; rw [← hdiff_in]; linarith
    have hsw : s * ⟪w, w⟫_ℝ = |C0| + 1 := div_mul_cancel₀ (|C0| + 1) (ne_of_gt hw_pos)
    linarith [neg_abs_le C0]
  have hconst := const_along_characteristic hΦ_diff hgrad_rel
  have hf_diff : Differentiable ℝ f := fun u ↦ by
    have h1 := ((hΦ_diff (u, (0 : Vec3))).hasFDerivAt).comp u
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) u (0 : Vec3))
    exact h1.differentiableAt
  have hgrad_u : ∀ u g : Vec3,
      gradScalar3 (fun q' ↦ Φ q' g) (u - matAct B g) = gradScalar3 f u := by
    intro u g; apply ext_inner_right ℝ; intro d
    have hfn : (fun q' ↦ Φ q' g) = fun q' ↦ f (q' + matAct B g) := by
      ext q'; have hc := hconst (q' + matAct B g) g; rwa [add_sub_cancel_right] at hc
    have htrans : HasFDerivAt (fun q' : Vec3 ↦ q' + matAct B g)
        (ContinuousLinearMap.id ℝ Vec3) (u - matAct B g) :=
      (hasFDerivAt_id (u - matAct B g)).add_const (matAct B g)
    have hfu : HasFDerivAt f (fderiv ℝ f u) (u - matAct B g + matAct B g) := by
      rw [sub_add_cancel]; exact (hf_diff u).hasFDerivAt
    have hcomp0 := HasFDerivAt.comp (u - matAct B g) hfu htrans
    have hcomp : HasFDerivAt (fun q' ↦ f (q' + matAct B g)) (fderiv ℝ f u) (u - matAct B g) :=
      hcomp0.congr_fderiv (ContinuousLinearMap.comp_id (fderiv ℝ f u))
    rw [inner_gradScalar3_left, hfn, hcomp.fderiv, ← inner_gradScalar3_left]
  refine ⟨hf_diff, hconst, fun u g ↦ ?_⟩
  have h0 := hineq (u - matAct B g) g 0
  rw [matAct_zero_right, sub_zero, inner_zero_right, mul_zero, add_zero, ← real_inner_smul_left,
    ← (hgrad_scale (u - matAct B g) g).1, hgrad_u u g] at h0
  exact h0

lemma deriv_coord3 {q : Vec3 → ℝ → Vec3} {Y : Vec3} {t : ℝ}
    (hq : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ q Y s j) t) (j : Fin 3) :
    (deriv (fun s ↦ q Y s) t) j = deriv (fun s ↦ q Y s j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 3, q Y s k • (EuclideanSpace.single k 1 : Vec3))
      (∑ k : Fin 3, deriv (fun s ↦ q Y s k) t • (EuclideanSpace.single k 1 : Vec3)) t := by
    convert HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) (x := t)
      (A := fun k s ↦ q Y s k • (EuclideanSpace.single k 1 : Vec3))
      (fun k _ ↦ (hq k).hasDerivAt.smul_const _) using 1; ext s; simp
  have hq_eq : (fun s ↦ q Y s) =
      fun s ↦ ∑ k : Fin 3, q Y s k • (EuclideanSpace.single k 1 : Vec3) := by
    ext s i; simp [Pi.single_apply]
  rw [hq_eq, hsum.deriv]; simp [Pi.single_apply]

lemma contDiff_time_deriv_spatial {θ : Vec3 → ℝ → ℝ} {m : ℕ}
    (hθ : ContDiff ℝ (m + 1) (fun p : Vec3 × ℝ ↦ θ p.1 p.2)) (t : ℝ) :
    ContDiff ℝ m (fun Y ↦ deriv (fun s ↦ θ Y s) t) := by
  let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
  have hfn : (fun Y ↦ deriv (fun s ↦ θ Y s) t) =
      fun Y ↦ ContinuousLinearMap.apply ℝ ℝ (0, 1) (fderiv ℝ G (Y, t)) := by
    ext Y
    have hY : DifferentiableAt ℝ G (Y, t) := hθ.contDiffAt.differentiableAt (by simp)
    have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) (0, 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t Y) (hasDerivAt_id' t)
    exact (hY.hasFDerivAt.comp_hasDerivAt t hp).deriv
  rw [hfn]
  have hfderiv : ContDiff ℝ m (fderiv ℝ G) := hθ.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
    (hfderiv.comp (contDiff_id.prodMk contDiff_const))

lemma diffAt_partialScalar3_time {f : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hf : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ f p.1 p.2)) (j : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ partialScalar3 j (fun Y ↦ f Y s) X) t := by
  let G : Vec3 × ℝ → ℝ := fun p ↦ f p.1 p.2
  let ej : Vec3 × ℝ := (EuclideanSpace.single j 1, 0)
  have hfn : (fun s ↦ partialScalar3 j (fun Y ↦ f Y s) X) = fun s ↦ fderiv ℝ G (X, s) ej := by
    ext s
    have hs : DifferentiableAt ℝ G (X, s) := hf.contDiffAt.differentiableAt (by decide)
    have h1 := hs.hasFDerivAt.comp X (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
    rw [partialScalar3_def]
    change fderiv ℝ (G ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single j 1) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [hfn]
  have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
    HasDerivAt.prodMk (hasDerivAt_const t X) (hasDerivAt_id' t)
  exact ((hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl ej).comp_hasDerivAt t hp).differentiableAt

lemma diffAt_gradScalar3_coord {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (X : Vec3) (k : Fin 3) :
    DifferentiableAt ℝ (fun Y ↦ gradScalar3 f Y k) X := by
  rw [funext fun Y ↦ gradScalar3_apply f Y k, funext (partialScalar3_def k f)]
  exact (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl
    (EuclideanSpace.single k 1)).differentiableAt

lemma deriv_divVec3_comm {q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hq : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ q p.1 p.2 j)) :
    deriv (fun s ↦ divVec3 (fun Y ↦ q Y s) X) t =
      divVec3 (fun Y ↦ deriv (fun s ↦ q Y s) t) X := by
  have hdiv_fn : (fun s ↦ divVec3 (fun Y ↦ q Y s) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X :=
    funext fun s ↦ divVec3_apply (fun Y ↦ q Y s) X
  have hsum_d := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) (x := t)
    (A := fun j s ↦ partialScalar3 j (fun Y ↦ q Y s j) X)
    fun j _ ↦ (diffAt_partialScalar3_time (hq j) j).hasDerivAt
  have hsum_fn : (∑ j ∈ (Finset.univ : Finset (Fin 3)),
      fun s ↦ partialScalar3 j (fun Y ↦ q Y s j) X) =
      fun s ↦ ∑ j : Fin 3, partialScalar3 j (fun Y ↦ q Y s j) X := by ext s; simp
  rw [hsum_fn] at hsum_d; rw [hdiv_fn, hsum_d.deriv, divVec3_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← partialScalar3_deriv_comm (hq j).contDiffAt j]
  congr 1; ext Y
  refine (deriv_coord3 (fun k ↦ ?_) j).symm
  have hk : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q p.1 p.2 k) (Y, t) :=
    (hq k).contDiffAt.differentiableAt (by decide)
  exact (hk.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t Y) (hasDerivAt_id' t))).differentiableAt

lemma divVec3_linear_comb {u v : Vec3 → Vec3} {X : Vec3} (a b : ℝ)
    (hu : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ u Y j) X)
    (hv : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ v Y j) X) :
    divVec3 (fun Y ↦ a • u Y + b • v Y) X = a * divVec3 u X + b * divVec3 v X := by
  rw [divVec3_apply, divVec3_apply, divVec3_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : (fun Y ↦ (a • u Y + b • v Y) j) = fun Y ↦ a * u Y j + b * v Y j := by ext Y; simp
  rw [hfn, partialScalar3_add j ((hu j).const_mul a) ((hv j).const_mul b),
    partialScalar3_smul j a (hu j), partialScalar3_smul j b (hv j)]

lemma divVec3_smul_gradScalar3 {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (X : Vec3) :
    divVec3 (fun Y ↦ c • gradScalar3 f Y) X = c * laplacianScalar3 f X := by
  rw [divVec3_apply, laplacianScalar3_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : (fun Y ↦ (c • gradScalar3 f Y) j) = fun Y ↦ c * partialScalar3 j f Y := by
    ext Y; simp [gradScalar3_apply]
  have hdiff : DifferentiableAt ℝ (partialScalar3 j f) X := by
    rw [funext (partialScalar3_def j f)]
    exact (hf.contDiffAt.hasFDerivAt_fderiv_apply le_rfl
      (EuclideanSpace.single j 1)).differentiableAt
  rw [hfn, partialScalar3_smul j c hdiff]

lemma gradScalar3_deriv_comm {θ : Vec3 → ℝ → ℝ}
    (hθ : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2)) (X : Vec3) (t : ℝ) :
    gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X =
      deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ k : Fin 3, partialScalar3 k (fun Y ↦ θ Y s) X •
        (EuclideanSpace.single k 1 : Vec3))
      (∑ k : Fin 3, deriv (fun s ↦ partialScalar3 k (fun Y ↦ θ Y s) X) t •
        (EuclideanSpace.single k 1 : Vec3)) t := by
    convert HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3))) (x := t)
      (A := fun k s ↦ partialScalar3 k (fun Y ↦ θ Y s) X • (EuclideanSpace.single k 1 : Vec3))
      (fun k _ ↦ (diffAt_partialScalar3_time hθ k).hasDerivAt.smul_const _) using 1; ext s; simp
  have hgrad_eq : (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) =
      fun s ↦ ∑ k : Fin 3, partialScalar3 k (fun Y ↦ θ Y s) X •
        (EuclideanSpace.single k 1 : Vec3) := by
    ext s j; simp [gradScalar3_apply, Pi.single_apply]
  ext j
  rw [gradScalar3_apply, partialScalar3_deriv_comm hθ.contDiffAt j, hgrad_eq, hsum.deriv]
  simp [Pi.single_apply]

/-! ### Higher-Order Coleman--Noll Reduction and Representation Formula -/

/-- Chain-rule expansion of the local Clausius--Duhem dissipation identity along a $C^1$ trajectory
in the six-component thermal state space $(\theta, \dot{\theta}, \mathbf{q}_{\mathrm{R}},
\dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta, \nabla_{\mathrm{R}}\dot{\theta})$ when
mechanical stress-strain power is absent. -/
theorem higher_order_psi_time_deriv
    {ψ : ℝ → ℝ → Vec3 → Vec3 → Vec3 → Vec3 → ℝ}
    {θ θ1 : ℝ → ℝ} {qR qR1 g g1 : ℝ → Vec3}
    {ρR η σ t : ℝ}
    (hψ : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Vec3 × Vec3 × Vec3 × Vec3 ↦
        ψ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (θ t, θ1 t, qR t, qR1 t, g t, g1 t))
    (hθ : DifferentiableAt ℝ θ t) (hθ1 : DifferentiableAt ℝ θ1 t)
    (hqR : DifferentiableAt ℝ qR t) (hqR1 : DifferentiableAt ℝ qR1 t)
    (hg : DifferentiableAt ℝ g t) (hg1 : DifferentiableAt ℝ g1 t)
    (hCD : -ρR * (deriv (fun s ↦ ψ (θ s) (θ1 s) (qR s) (qR1 s) (g s) (g1 s)) t +
        η * deriv θ t) - (θ t)⁻¹ * ⟪qR t, g t⟫_ℝ = ρR * θ t * σ) :
    ρR * (deriv (fun a ↦ ψ a (θ1 t) (qR t) (qR1 t) (g t) (g1 t)) (θ t) + η) * deriv θ t +
      ρR * deriv (fun b ↦ ψ (θ t) b (qR t) (qR1 t) (g t) (g1 t)) (θ1 t) * deriv θ1 t +
      ρR * ⟪gradScalar3 (fun q ↦ ψ (θ t) (θ1 t) q (qR1 t) (g t) (g1 t)) (qR t),
        deriv qR t⟫_ℝ +
      ρR * ⟪gradScalar3 (fun q1 ↦ ψ (θ t) (θ1 t) (qR t) q1 (g t) (g1 t)) (qR1 t),
        deriv qR1 t⟫_ℝ +
      ρR * ⟪gradScalar3 (fun u ↦ ψ (θ t) (θ1 t) (qR t) (qR1 t) u (g1 t)) (g t),
        deriv g t⟫_ℝ +
      ρR * ⟪gradScalar3 (fun u1 ↦ ψ (θ t) (θ1 t) (qR t) (qR1 t) (g t) u1) (g1 t),
        deriv g1 t⟫_ℝ +
      (θ t)⁻¹ * ⟪qR t, g t⟫_ℝ = -ρR * θ t * σ := by
  let P : ℝ × ℝ × Vec3 × Vec3 × Vec3 × Vec3 → ℝ :=
    fun x ↦ ψ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  have hcomp := hψ.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hθ.hasDerivAt
    (HasDerivAt.prodMk hθ1.hasDerivAt (HasDerivAt.prodMk hqR.hasDerivAt
      (HasDerivAt.prodMk hqR1.hasDerivAt (HasDerivAt.prodMk hg.hasDerivAt hg1.hasDerivAt)))))
  have hd1 := hψ.hasFDerivAt.comp_hasDerivAt (θ t)
    (HasDerivAt.prodMk (hasDerivAt_id' (θ t))
      (hasDerivAt_const (θ t) (θ1 t, qR t, qR1 t, g t, g1 t)))
  have hd2 := hψ.hasFDerivAt.comp_hasDerivAt (θ1 t)
    (HasDerivAt.prodMk (hasDerivAt_const (θ1 t) (θ t))
      (HasDerivAt.prodMk (hasDerivAt_id' (θ1 t))
        (hasDerivAt_const (θ1 t) (qR t, qR1 t, g t, g1 t))))
  have hf3 := hψ.hasFDerivAt.comp (qR t) ((hasFDerivAt_const (θ t) (qR t)).prodMk
    ((hasFDerivAt_const (θ1 t) (qR t)).prodMk
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (qR t) (qR1 t, g t, g1 t))))
  have hf4 := hψ.hasFDerivAt.comp (qR1 t) ((hasFDerivAt_const (θ t) (qR1 t)).prodMk
    ((hasFDerivAt_const (θ1 t) (qR1 t)).prodMk ((hasFDerivAt_const (qR t) (qR1 t)).prodMk
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (qR1 t) (g t, g1 t)))))
  have hf5 := hψ.hasFDerivAt.comp (g t) ((hasFDerivAt_const (θ t) (g t)).prodMk
    ((hasFDerivAt_const (θ1 t) (g t)).prodMk ((hasFDerivAt_const (qR t) (g t)).prodMk
      ((hasFDerivAt_const (qR1 t) (g t)).prodMk
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (g t) (g1 t))))))
  have hf6 := hψ.hasFDerivAt.comp (g1 t) ((hasFDerivAt_const (θ t) (g1 t)).prodMk
    ((hasFDerivAt_const (θ1 t) (g1 t)).prodMk ((hasFDerivAt_const (qR t) (g1 t)).prodMk
      ((hasFDerivAt_const (qR1 t) (g1 t)).prodMk
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (g t) (g1 t))))))
  have hdecomp :
      (deriv θ t, deriv θ1 t, deriv qR t, deriv qR1 t, deriv g t, deriv g1 t) =
        deriv θ t • ((1 : ℝ), (0 : ℝ), (0 : Vec3), (0 : Vec3), (0 : Vec3), (0 : Vec3)) +
        deriv θ1 t • ((0 : ℝ), (1 : ℝ), (0 : Vec3), (0 : Vec3), (0 : Vec3), (0 : Vec3)) +
        ((0 : ℝ), (0 : ℝ), deriv qR t, (0 : Vec3 × Vec3 × Vec3)) +
        ((0 : ℝ), (0 : ℝ), (0 : Vec3), deriv qR1 t, (0 : Vec3 × Vec3)) +
        ((0 : ℝ), (0 : ℝ), (0 : Vec3), (0 : Vec3), deriv g t, (0 : Vec3)) +
        ((0 : ℝ), (0 : ℝ), (0 : Vec3), (0 : Vec3), (0 : Vec3), deriv g1 t) := by ext <;> simp
  have hpsi_dot : deriv (P ∘ fun s ↦ (θ s, θ1 s, qR s, qR1 s, g s, g1 s)) t =
      deriv (P ∘ fun a ↦ (a, θ1 t, qR t, qR1 t, g t, g1 t)) (θ t) * deriv θ t +
      deriv (P ∘ fun b ↦ (θ t, b, qR t, qR1 t, g t, g1 t)) (θ1 t) * deriv θ1 t +
      ⟪gradScalar3 (P ∘ fun q ↦ (θ t, θ1 t, q, qR1 t, g t, g1 t)) (qR t), deriv qR t⟫_ℝ +
      ⟪gradScalar3 (P ∘ fun q1 ↦ (θ t, θ1 t, qR t, q1, g t, g1 t)) (qR1 t), deriv qR1 t⟫_ℝ +
      ⟪gradScalar3 (P ∘ fun u ↦ (θ t, θ1 t, qR t, qR1 t, u, g1 t)) (g t), deriv g t⟫_ℝ +
      ⟪gradScalar3 (P ∘ fun u1 ↦ (θ t, θ1 t, qR t, qR1 t, g t, u1)) (g1 t), deriv g1 t⟫_ℝ := by
    rw [hcomp.deriv, hd1.deriv, hd2.deriv, inner_gradScalar3_left, inner_gradScalar3_left,
      inner_gradScalar3_left, inner_gradScalar3_left, hf3.fderiv, hf4.fderiv, hf5.fderiv,
      hf6.fderiv]
    conv_lhs => rw [hdecomp]
    simp only [map_add, ContinuousLinearMap.map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, zero_apply, Prod.mk_zero_zero]
    ring
  change -ρR * (deriv (P ∘ fun s ↦ (θ s, θ1 s, qR s, qR1 s, g s, g1 s)) t + η * deriv θ t) -
    (θ t)⁻¹ * ⟪qR t, g t⟫_ℝ = ρR * θ t * σ at hCD
  rw [hpsi_dot] at hCD
  change ρR * (deriv (P ∘ fun a ↦ (a, θ1 t, qR t, qR1 t, g t, g1 t)) (θ t) + η) * deriv θ t +
    ρR * deriv (P ∘ fun b ↦ (θ t, b, qR t, qR1 t, g t, g1 t)) (θ1 t) * deriv θ1 t +
    ρR * ⟪gradScalar3 (P ∘ fun q ↦ (θ t, θ1 t, q, qR1 t, g t, g1 t)) (qR t), deriv qR t⟫_ℝ +
    ρR * ⟪gradScalar3 (P ∘ fun q1 ↦ (θ t, θ1 t, qR t, q1, g t, g1 t)) (qR1 t), deriv qR1 t⟫_ℝ +
    ρR * ⟪gradScalar3 (P ∘ fun u ↦ (θ t, θ1 t, qR t, qR1 t, u, g1 t)) (g t), deriv g t⟫_ℝ +
    ρR * ⟪gradScalar3 (P ∘ fun u1 ↦ (θ t, θ1 t, qR t, qR1 t, g t, u1)) (g1 t), deriv g1 t⟫_ℝ +
    (θ t)⁻¹ * ⟪qR t, g t⟫_ℝ = -ρR * θ t * σ
  linarith

/-- **Higher-order Coleman--Noll reduction**: for $\rho_{\mathrm{R}} > 0$ and $\theta > 0$, when
the entropy production $\sigma$ and second-order flux rate $\Phi$ are independent of
$(\dot{\theta}, \ddot{\theta}, \nabla_{\mathrm{R}}\ddot{\theta})$ and $\eta$ is continuous in
$\dot{\theta}$, the expanded Clausius--Duhem relation holds with $\sigma \ge 0$ for all rates
$(\dot{\theta}, \ddot{\theta}, \nabla_{\mathrm{R}}\ddot{\theta})$ if and only if $\psi$ is
independent of $(\dot{\theta}, \nabla_{\mathrm{R}}\dot{\theta})$, $\eta = -\partial_\theta \psi$,
and the reduced thermodynamic inequality holds. -/
theorem higher_order_coleman_noll_iff
    {ψ η : ℝ → ℝ → Vec3 → Vec3 → Vec3 → Vec3 → ℝ}
    {σ : ℝ → Vec3 → Vec3 → Vec3 → Vec3 → ℝ}
    {Φ : ℝ → Vec3 → Vec3 → Vec3 → Vec3 → Vec3}
    {ρR : ℝ} (hρR : 0 < ρR)
    (hψ_θdot : ∀ θ > 0, ∀ qR qRdot g gdot,
      Differentiable ℝ (fun θdot ↦ ψ θ θdot qR qRdot g gdot))
    (hψ_gdot : ∀ θ > 0, ∀ θdot qR qRdot g,
      Differentiable ℝ (fun gdot ↦ ψ θ θdot qR qRdot g gdot))
    (hη_cont : ∀ θ > 0, ∀ qR qRdot g gdot,
      Continuous (fun θdot ↦ η θ θdot qR qRdot g gdot)) :
    (∀ θ > 0, ∀ (θdot θddot : ℝ) (qR qRdot g gdot gddot : Vec3),
      ρR * (deriv (fun a ↦ ψ a θdot qR qRdot g gdot) θ + η θ θdot qR qRdot g gdot) * θdot +
        ρR * deriv (fun b ↦ ψ θ b qR qRdot g gdot) θdot * θddot +
        ρR * ⟪gradScalar3 (fun q ↦ ψ θ θdot q qRdot g gdot) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun q1 ↦ ψ θ θdot qR q1 g gdot) qRdot, Φ θ qR qRdot g gdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun u ↦ ψ θ θdot qR qRdot u gdot) g, gdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun u1 ↦ ψ θ θdot qR qRdot g u1) gdot, gddot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ θ qR qRdot g gdot ∧
      0 ≤ σ θ qR qRdot g gdot) ↔
    ((∀ θ > 0, ∀ θdot qR qRdot g gdot, ψ θ θdot qR qRdot g gdot = ψ θ 0 qR qRdot g 0) ∧
      (∀ θ > 0, ∀ θdot qR qRdot g gdot,
        η θ θdot qR qRdot g gdot = -deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ) ∧
      (∀ θ > 0, ∀ qR qRdot g gdot,
        ρR * ⟪gradScalar3 (fun q ↦ ψ θ 0 q qRdot g 0) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun q1 ↦ ψ θ 0 qR q1 g 0) qRdot, Φ θ qR qRdot g gdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun u ↦ ψ θ 0 qR qRdot u 0) g, gdot⟫_ℝ +
          θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ θ qR qRdot g gdot ∧
        0 ≤ σ θ qR qRdot g gdot ∧
        -ρR * θ * σ θ qR qRdot g gdot ≤ 0)) := by
  have hρR_ne : ρR ≠ 0 := ne_of_gt hρR
  constructor
  · intro hAll
    have h_dθdot : ∀ θ > 0, ∀ θdot qR qRdot g gdot,
        deriv (fun b ↦ ψ θ b qR qRdot g gdot) θdot = 0 := fun θ hθ θdot qR qRdot g gdot ↦ by
      have h0 := (hAll θ hθ θdot 0 qR qRdot g gdot 0).1
      have h1 := (hAll θ hθ θdot 1 qR qRdot g gdot 0).1
      exact (mul_eq_zero.mp (by linarith : ρR * deriv _ θdot = 0)).resolve_left hρR_ne
    have h_dgdot : ∀ θ > 0, ∀ θdot qR qRdot g gdot,
        gradScalar3 (fun u1 ↦ ψ θ θdot qR qRdot g u1) gdot = 0 := by
      intro θ hθ θdot qR qRdot g gdot; apply ext_inner_right ℝ; intro v; rw [inner_zero_left]
      have h0 := (hAll θ hθ θdot 0 qR qRdot g gdot 0).1; rw [inner_zero_right] at h0
      have hv := (hAll θ hθ θdot 0 qR qRdot g gdot v).1
      exact (mul_eq_zero.mp (by linarith : ρR * ⟪_, v⟫_ℝ = 0)).resolve_left hρR_ne
    have hψ_indep : ∀ θ > 0, ∀ θdot qR qRdot g gdot,
        ψ θ θdot qR qRdot g gdot = ψ θ 0 qR qRdot g 0 := fun θ hθ θdot qR qRdot g gdot ↦ by
      have h1 := is_const_of_deriv_eq_zero (fun b ↦ hψ_θdot θ hθ qR qRdot g gdot b)
        (fun b ↦ h_dθdot θ hθ b qR qRdot g gdot) θdot 0
      have hfd0 : ∀ u1 : Vec3, fderiv ℝ (fun w ↦ ψ θ 0 qR qRdot g w) u1 = 0 := fun u1 ↦ by
        ext v
        rw [← inner_gradScalar3_left, h_dgdot θ hθ 0 qR qRdot g u1, inner_zero_left, zero_apply]
      exact h1.trans (is_const_of_fderiv_eq_zero (hψ_gdot θ hθ 0 qR qRdot g) hfd0 gdot 0)
    have hderiv_θ_eq : ∀ θ > 0, ∀ θdot qR qRdot g gdot,
        deriv (fun a ↦ ψ a θdot qR qRdot g gdot) θ =
          deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ := fun θ hθ θdot qR qRdot g gdot ↦ by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hθ] with a ha; exact hψ_indep a ha θdot qR qRdot g gdot
    have hred : ∀ θ > 0, ∀ qR qRdot g gdot,
        ρR * ⟪gradScalar3 (fun q ↦ ψ θ 0 q qRdot g 0) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun q1 ↦ ψ θ 0 qR q1 g 0) qRdot, Φ θ qR qRdot g gdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun u ↦ ψ θ 0 qR qRdot u 0) g, gdot⟫_ℝ +
          θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ θ qR qRdot g gdot ∧
        0 ≤ σ θ qR qRdot g gdot ∧ -ρR * θ * σ θ qR qRdot g gdot ≤ 0 := by
      intro θ hθ qR qRdot g gdot
      obtain ⟨heq0, hσ0⟩ := hAll θ hθ 0 0 qR qRdot g gdot 0
      rw [inner_zero_right] at heq0; simp_rw [hψ_indep θ hθ 0 _ _ _ gdot] at heq0
      have hpos : 0 ≤ ρR * θ * σ θ qR qRdot g gdot :=
        mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hσ0
      exact ⟨by linarith, hσ0, by linarith⟩
    have hη_eq : ∀ θ > 0, ∀ θdot qR qRdot g gdot,
        η θ θdot qR qRdot g gdot = -deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ := by
      intro θ hθ θdot qR qRdot g gdot
      have hne0 : ∀ s : ℝ, s ≠ 0 →
          η θ s qR qRdot g gdot = -deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ := fun s hs ↦ by
        have heq_s := (hAll θ hθ s 0 qR qRdot g gdot 0).1
        have heq_red := (hred θ hθ qR qRdot g gdot).1
        rw [inner_zero_right, hderiv_θ_eq θ hθ s qR qRdot g gdot] at heq_s
        simp_rw [hψ_indep θ hθ s _ _ _ gdot] at heq_s
        have hprod : ρR * (deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ +
            η θ s qR qRdot g gdot) * s = 0 := by linarith
        have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hs)).resolve_left hρR_ne
        linarith
      by_cases h0 : θdot = 0
      · subst h0
        have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hseq := ((hη_cont θ hθ qR qRdot g gdot).continuousAt (x := 0)).tendsto.comp htend
        have hconst_seq : ((fun θdot ↦ η θ θdot qR qRdot g gdot) ∘ fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) =
            fun _ : ℕ ↦ -deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ := by
          ext n; exact hne0 (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity))
        rw [hconst_seq] at hseq
        exact tendsto_nhds_unique hseq tendsto_const_nhds
      · exact hne0 θdot h0
    exact ⟨hψ_indep, hη_eq, hred⟩
  · rintro ⟨hψ_indep, hη_eq, hred⟩ θ hθ θdot θddot qR qRdot g gdot gddot
    have hderiv_θ_eq : deriv (fun a ↦ ψ a θdot qR qRdot g gdot) θ =
        deriv (fun a ↦ ψ a 0 qR qRdot g 0) θ := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hθ] with a ha; exact hψ_indep a ha θdot qR qRdot g gdot
    have hd_θdot : deriv (fun b ↦ ψ θ b qR qRdot g gdot) θdot = 0 := by
      rw [funext fun b ↦ hψ_indep θ hθ b qR qRdot g gdot]; exact deriv_const θdot _
    have hd_gdot : gradScalar3 (fun u1 ↦ ψ θ θdot qR qRdot g u1) gdot = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradScalar3_left, funext fun u1 ↦ hψ_indep θ hθ θdot qR qRdot g u1]; simp
    obtain ⟨heq_red, hσ_nn, _⟩ := hred θ hθ qR qRdot g gdot
    refine ⟨?_, hσ_nn⟩
    rw [hderiv_θ_eq, hη_eq θ hθ θdot qR qRdot g gdot, hd_θdot, hd_gdot, inner_zero_left]
    simp_rw [hψ_indep θ hθ θdot _ _ _ gdot]; linarith

/-- First-order rate reduction: when the reduced free energy $\psi$ does not depend on
$\dot{\mathbf{q}}_{\mathrm{R}}$, the reduced thermodynamic relation simplifies to the first-order
heat-rate dissipation equation. -/
theorem higher_order_heat_rate_reduction
    {ψ : ℝ → Vec3 → Vec3 → ℝ} {ρR θ σ : ℝ} {qR qRdot Φ g gdot : Vec3} :
    (ρR * ⟪gradScalar3 (fun q ↦ ψ θ q g) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun _ : Vec3 ↦ ψ θ qR g) qRdot, Φ⟫_ℝ +
        ρR * ⟪gradScalar3 (fun u ↦ ψ θ qR u) g, gdot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) ↔
      (ρR * ⟪gradScalar3 (fun q ↦ ψ θ q g) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun u ↦ ψ θ qR u) g, gdot⟫_ℝ +
        θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) := by
  have hzero : gradScalar3 (fun _ : Vec3 ↦ ψ θ qR g) qRdot = 0 := by
    apply ext_inner_right ℝ; intro v; rw [inner_gradScalar3_left]; simp
  rw [hzero, inner_zero_left, mul_zero, add_zero]

/-- **Orthogonal Representation-Lemma rate formula**: when $\rho_{\mathrm{R}} \neq 0$ and
$\partial_{\mathbf{q}_{\mathrm{R}}} \psi \neq \mathbf{0}$ with unit direction
$\mathbf{N} = \partial_{\mathbf{q}_{\mathrm{R}}} \psi / \|\partial_{\mathbf{q}_{\mathrm{R}}}
\psi\|$,
a flux rate $\dot{\mathbf{q}}_{\mathrm{R}}$ satisfies the first-order heat-rate dissipation
equation if and only if there exists $\mathbf{G} \in \mathbb{R}^3$ decomposing
$\dot{\mathbf{q}}_{\mathrm{R}}$ along $\partial_{\mathbf{q}_{\mathrm{R}}} \psi$ and
$(\mathbf{1} - \mathbf{N} \otimes \mathbf{N}) \mathbf{G}$. -/
theorem higher_order_representation_formula
    {ψ : ℝ → Vec3 → Vec3 → ℝ} {ρR θ σ : ℝ} {qR qRdot g gdot : Vec3}
    (hρR : ρR ≠ 0)
    (hgrad_ne : gradScalar3 (fun q ↦ ψ θ q g) qR ≠ 0) :
    let dqψ := gradScalar3 (fun q ↦ ψ θ q g) qR
    let dgψ := gradScalar3 (fun u ↦ ψ θ qR u) g
    let N := ‖dqψ‖⁻¹ • dqψ
    (ρR * ⟪dqψ, qRdot⟫_ℝ + ρR * ⟪dgψ, gdot⟫_ℝ + θ⁻¹ * ⟪qR, g⟫_ℝ = -ρR * θ * σ) ↔
      ∃ G : Vec3,
        qRdot = -((θ⁻¹ * ⟪qR, g⟫_ℝ + ρR * ⟪dgψ, gdot⟫_ℝ + ρR * θ * σ) /
            (ρR * ‖dqψ‖ ^ 2)) • dqψ +
          matAct (1 - vecOuter N N) G := by
  intro dqψ dgψ N
  have hnorm : ‖dqψ‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad_ne
  let scalar_g : ℝ := -(θ⁻¹ * ⟪qR, g⟫_ℝ + ρR * ⟪dgψ, gdot⟫_ℝ + ρR * θ * σ) / (ρR * ‖dqψ‖)
  have hrep := (representation_lemma_vec3 (A := dqψ) (Z := qRdot) (g := scalar_g) hgrad_ne).1
  have hsmul : scalar_g • N = -((θ⁻¹ * ⟪qR, g⟫_ℝ + ρR * ⟪dgψ, gdot⟫_ℝ + ρR * θ * σ) /
      (ρR * ‖dqψ‖ ^ 2)) • dqψ := by
    ext i; simp only [N, scalar_g, PiLp.smul_apply, smul_eq_mul]; field_simp [hρR, hnorm]
  rw [← hsmul, ← hrep]
  have hprod : ρR * ‖dqψ‖ ≠ 0 := mul_ne_zero hρR hnorm
  dsimp only [N, scalar_g]
  rw [real_inner_smul_right, eq_div_iff hprod]
  have hmul : (‖dqψ‖⁻¹ * ⟪qRdot, dqψ⟫_ℝ) * (ρR * ‖dqψ‖) = ρR * ⟪dqψ, qRdot⟫_ℝ := by
    calc (‖dqψ‖⁻¹ * ⟪qRdot, dqψ⟫_ℝ) * (ρR * ‖dqψ‖)
        = (‖dqψ‖⁻¹ * ‖dqψ‖) * (ρR * ⟪dqψ, qRdot⟫_ℝ) := by rw [real_inner_comm qRdot dqψ]; ring
      _ = ρR * ⟪dqψ, qRdot⟫_ℝ := by rw [inv_mul_cancel₀ hnorm, one_mul]
  rw [hmul]; constructor <;> intro h <;> linarith

end Papers.arxiv_2312_09892
