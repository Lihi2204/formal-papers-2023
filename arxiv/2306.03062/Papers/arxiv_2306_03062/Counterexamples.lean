module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.WeakParaC

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Concrete Smooth-Manifold Instantiations and Formalization-Note Counterexamples

Constructs concrete non-degenerate smooth manifolds inhabiting every structural class of
Vladimir Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062v1`) — including the
curved 3D Heisenberg family of weak almost para-`S`-manifolds and classical para-`S`-manifolds —
and proves formal standard-Lean-axioms counterexamples for all five compiled-source discrepancies
documented in `README.md` (`## Formalization Notes`):

1. **Proposition 1.1(a) without metric compatibility (`disproof_nonmetric_prop_1_1a`)**: on `ℝ³`
   (`2n + p = 3`, `n = 1`, `p = 1`), eqs. `\eqref{E-fQ-1}` and `\eqref{2.1}` with nonsingular `Q`
   do not imply `η^i ∘ f = 0`, `η^i ∘ Q = η^i`, or `[Q, f] = 0` without `\eqref{2.2}` or
   `η^i|_{f(TM)} = 0`.
2. **Remark 1.4 (`disproof_remark_1_4_prodBarFPaper`)**: the printed product endomorphism
   `prodBarFPaper` with `-∑ a^i ξ_i` satisfies neither `bar_f² = -bar_Q` nor `bar_f² = +bar_Q` on a
   metric weak para-`f`-manifold (`p = 1`), whereas `prodBarF` (`+∑ a^i ξ_i`) satisfies
   `bar_f² = +bar_Q`.
3. **Uncorrected `N^(5)` (`disproof_N5Paper_formulas`, `disproof_N5Paper_non_tensorial`)**: on the
   curved 3D weak almost para-`S`-manifold `heisenbergExp` (`μ(x, y, z) = exp z`), omitting
   `+ X(g(f Y, Q̃ Z))` from `N^(5)` (`main.tex:616-617`) breaks `C^∞`-tensoriality in `Z` and
   falsifies eqs. `\eqref{3.1}` (Proposition 2.2), `\eqref{3.1A}` and `\eqref{3.1AA}`
   (Corollary 2.1), and `\eqref{E-31}` (Proposition 3.1).
4. **Proposition 3.1, eq. `\eqref{E-31A}` sign (`disproof_prop_3_1_E31A_neg_sign`)**: on
   `heisenbergExp`, `h_1 f + f h_1 ≠ -(1 / 2) 𝓛_{ξ_1} Q̃` (holding instead with `+(1 / 2)`).
5. **Eq. `\eqref{4.NNxi}` and Theorem 5.1 for `p = 2`
   (`disproof_eq_4_NNxi_and_theorem_5_1`)**: on flat `ℝ⁴` (`n = 1`, `p = 2`) with `∇f = 0`,
   `Q = id`, and rotated characteristic frame `ξ_0, ξ_1` satisfying `[ξ_i, ξ_j] = 0`, both the
   uncorrected eq. `\eqref{4.NNxi}` (`main.tex:285`) and the uncorrected Theorem 5.1
   (`main.tex:1102-1104`) fail (`¬ IsClosedEta`, `¬ IsNormal`, `¬ IsWeakParaC`).

## Main declarations

- `disproof_nonmetric_prop_1_1a`: counterexample to non-metric Proposition 1.1(a) without
  `η^i ∘ f = 0`.
- `disproof_remark_1_4_prodBarFPaper`: counterexample to Remark 1.4 (`prodBarFPaper`).
- `heisenbergWeakParaS`, `isWeakAlmostParaS_heisenberg`: smooth 3D Heisenberg family of weak
  almost para-`S`-manifolds (`dη^0 = Φ ≠ 0`).
- `heisenbergParaS`, `heisenbergParaS_witness`: concrete curved 3D para-`S`-manifold (`μ = 1`)
  inhabiting `IsParaS`, `IsWeakParaS`, `IsWeakAlmostParaS`, `IsWeakParaK`, `IsNormal`,
  `IsClosedPhi`, `IsTotallyGeodesicDist`, and `IsRiemannianFoliation`.
- `heisenbergExp`, `disproof_prop_3_1_E31A_neg_sign`, `disproof_N5Paper_formulas`,
  `disproof_N5Paper_non_tensorial`: counterexamples on `heisenbergExp` (`μ(x) = exp(x_2)`).
- `rotatedFlat4`, `disproof_eq_4_NNxi_and_theorem_5_1`: `p = 2` smooth manifold counterexample to
  uncorrected `\eqref{4.NNxi}` and Theorem 5.1.

## Source correspondence

- `main.tex` (`arXiv:2306.03062v1`): Proposition 1.1(a),
  Remark 1.4, eq. `\eqref{4.NNxi}`, Proposition 2.2, Corollary 2.1, Proposition 3.1, Theorem 5.1.

## Formalization notes

Formalizes the disproofs and concrete non-vacuity witnesses for all five statement discrepancies
recorded in `Papers/arxiv_2306_03062/README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

/-! ### 1. Disproof of Non-Metric Proposition 1.1(a) Without `η^i ∘ f = 0` and Remark 1.4 -/

section AlgebraicCounterexamples

private lemma euclideanBasisFun_ofLp {k : ℕ} (j m : Fin k) :
    (EuclideanSpace.basisFun (Fin k) ℝ j).ofLp m = if m = j then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma ite_true_of_eq {α : Type*} [DecidableEq α] {β : Type*} {a b : α}
    (h : a = b) (x y : β) : (if a = b then x else y) = x := by
  subst h; simp

private lemma ite_false_of_ne {α : Type*} [DecidableEq α] {β : Type*} {a b : α}
    (h : a ≠ b) (x y : β) : (if a = b then x else y) = y := by
  simp [h]

/-- **Disproof 1 (Non-metric Proposition 1.1(a), `main.tex:141, 204-208`)**: On `ℝ³` (`n = 1`,
`p = 1`), there exist linear maps `f, Q : ℝ³ →ₗ[ℝ] ℝ³`, a vector `ξ ∈ ker f` spanning `ker f`,
and a `1`-form `η` with `η(ξ) = 1` such that `Q` is bijective, `f³ = f ∘ Q`, `Q|_{ker f} = id`,
`Q ξ = ξ`, and `f² u = Q u - η(u) • ξ` (`\eqref{E-fQ-1}` and `\eqref{2.1}`), yet `η ∘ f ≠ 0`,
`η ∘ Q ≠ η`, and `Q ∘ f ≠ f ∘ Q`. -/
theorem disproof_nonmetric_prop_1_1a :
    ∃ (f Q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (ξ : Fin 3 → ℝ) (η : Module.Dual ℝ (Fin 3 → ℝ)),
      Function.Bijective Q ∧
      (∀ u, f (f (f u)) = f (Q u)) ∧
      (∀ u, f u = 0 → Q u = u) ∧
      Q ξ = ξ ∧
      f ξ = 0 ∧
      (∀ u, f u = 0 → ∃ c : ℝ, u = c • ξ) ∧
      (∀ u, f (f u) = Q u - η u • ξ) ∧
      η ξ = 1 ∧
      (∃ u, η (f u) ≠ 0) ∧
      (∃ u, η (Q u) ≠ η u) ∧
      (∃ u, Q (f u) ≠ f (Q u)) := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ ![u 1, u 0, u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let Q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ ![u 0, u 1, u 0 + u 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
  let Qinv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 0, u 1, u 2 - u 0]
  let ξ : Fin 3 → ℝ := ![0, 0, 1]
  let η : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj 2
  refine ⟨f, Q, ξ, η, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨Qinv, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
      { ext i; fin_cases i <;> simp [Q, Qinv] }
  · intro u; ext i; fin_cases i <;> simp [f, Q]
  · intro u hu
    have h0 : u 1 = 0 := by simpa [f] using congrFun hu 0
    have h1 : u 0 = 0 := by simpa [f] using congrFun hu 1
    ext i; fin_cases i <;> simp [Q, h0, h1]
  · ext i; fin_cases i <;> simp [Q, ξ]
  · ext i; fin_cases i <;> simp [f, ξ]
  · intro u hu
    have h0 : u 1 = 0 := by simpa [f] using congrFun hu 0
    have h1 : u 0 = 0 := by simpa [f] using congrFun hu 1
    refine ⟨u 2, by ext i; fin_cases i <;> simp [ξ, h0, h1]⟩
  · intro u; ext i; fin_cases i <;> simp [f, Q, ξ, η]
  · simp [ξ, η]
  · refine ⟨![0, 1, 0], ?_⟩; simp [f, η]
  · refine ⟨![1, 0, 0], ?_⟩; simp [Q, η]
  · refine ⟨![0, 1, 0], fun h ↦ ?_⟩
    have h2 := congrFun h 2
    simp [f, Q] at h2

/-- **Disproof 2 (Remark 1.4, `main.tex:355, 363`)**: For the pointwise structure of
`example5_1 1 1` at `0`, the printed product endomorphism `prodBarFPaper` (`-∑ a^i ξ_i`) satisfies
neither `bar_f² = -bar_Q` nor `bar_f² = +bar_Q`, whereas the repaired `prodBarF` (`+∑ a^i ξ_i`)
satisfies `bar_f² = +bar_Q` identically. -/
theorem disproof_remark_1_4_prodBarFPaper :
    let S := example5_1 1 1 one_ne_zero
    let P : WeakAlmostParaFPointwise
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
          (0 : EuclideanSpace ℝ (Fin (2 + 1)))) 1 :=
      { f := (S.fCLM 0).toLinearMap
        Q := (S.QCLM 0).toLinearMap
        ξ := fun i ↦ S.ξ i 0
        η := fun i ↦ S.η i 0
        Q_bijective := S.Q_bijective 0
        f_cube := S.f_cube 0
        Q_ker := S.Q_ker 0
        f_sq := S.f_sq 0
        η_ξ := S.η_ξ 0
        η_f := fun i u ↦ by simpa [S.f_apply] using S.η_f 0 i u }
    (∃ v, P.prodBarFPaper (P.prodBarFPaper v) ≠ -P.prodBarQ v) ∧
    (∃ v, P.prodBarFPaper (P.prodBarFPaper v) ≠ P.prodBarQ v) ∧
    (∀ v, P.prodBarF (P.prodBarF v) = P.prodBarQ v) := by
  intro S P
  let b0E : EuclideanSpace ℝ (Fin (2 + 1)) := EuclideanSpace.basisFun (Fin (2 + 1)) ℝ 0
  let b0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (0 : EuclideanSpace ℝ (Fin (2 + 1))) := b0E
  let qE : EuclideanSpace ℝ (Fin (2 + 1)) := P.Q b0
  refine ⟨⟨(b0, 0), ?_⟩, ⟨(0, fun _ ↦ 1), ?_⟩, P.prodBarF_sq_eq_prodBarQ⟩
  · intro h
    have hQ0 : qE.ofLp 0 = 1 := by
      have hq := example5_1_Q_zero_coord 1 1 one_ne_zero 0 b0
      have hq_eq : (S.Q 0 b0 : EuclideanSpace ℝ (Fin (2 + 1))) = qE := S.Q_apply 0 b0
      rw [hq_eq] at hq
      change qE.ofLp 0 = 1 ^ 2 * b0E.ofLp 0 at hq
      rw [euclideanBasisFun_ofLp, ite_true_of_eq rfl] at hq
      linarith
    have hη0 : P.η 0 b0 = 0 := by
      have hη := example5_1_η_apply 1 1 one_ne_zero 0 0 b0E
      change S.η 0 0 b0 = b0E.ofLp 2 at hη
      rw [euclideanBasisFun_ofLp, ite_false_of_ne (by decide)] at hη
      exact hη
    have hLHS : (P.prodBarFPaper (P.prodBarFPaper (b0, 0))).1 = P.Q b0 := by
      rw [WeakAlmostParaFPointwise.prodBarFPaper_apply,
        WeakAlmostParaFPointwise.prodBarFPaper_apply]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero, P.f_sq, hη0,
        Fin.sum_univ_one]
    have hRHS : (-P.prodBarQ (b0, 0)).1 = -P.Q b0 := by
      rw [WeakAlmostParaFPointwise.prodBarQ_apply]; rfl
    have hqE_eq : qE = -qE := by
      have hpair := congrArg Prod.fst h
      rw [hLHS, hRHS] at hpair
      exact hpair
    have h1' := congrArg (fun w : EuclideanSpace ℝ (Fin (2 + 1)) ↦ w.ofLp 0) hqE_eq
    rw [PiLp.neg_apply] at h1'
    linarith
  · intro h
    have h2 := congrArg Prod.snd h
    have h20 := congrFun h2 0
    simp only [WeakAlmostParaFPointwise.prodBarFPaper_apply,
      WeakAlmostParaFPointwise.prodBarQ_apply, map_zero, zero_sub, one_smul, Fin.sum_univ_one,
      map_neg, P.f_ξ, neg_zero, P.η_ξ, ↓reduceIte] at h20
    linarith

end AlgebraicCounterexamples

/-! ### 2. Curved 3D Heisenberg Family (`IsParaS`, `IsWeakAlmostParaS`) and Discrepancies 3–4 -/

section Heisenberg3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Standard basis vector `e_k` of `ℝ³`. -/
def e3 (k : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ k
private def pr3 (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

private lemma pr3_apply (k : Fin 3) (u : E3) : pr3 k u = u.ofLp k := rfl

private lemma e3_ofLp (j k : Fin 3) : (e3 j).ofLp k = if k = j then 1 else 0 :=
  euclideanBasisFun_ofLp j k

private def B00_sub_B11 : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (pr3 0).smulRight (pr3 0) - (pr3 1).smulRight (pr3 1)

private def B11 : E3 →L[ℝ] E3 →L[ℝ] ℝ := (pr3 1).smulRight (pr3 1)

private def B12_sym : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (pr3 1).smulRight (pr3 2) + (pr3 2).smulRight (pr3 1)

private def B22 : E3 →L[ℝ] E3 →L[ℝ] ℝ := (pr3 2).smulRight (pr3 2)

private def heisenbergMetricCLM (μ : E3 → ℝ) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (μ x)⁻¹ • B00_sub_B11 + (4 * (x.ofLp 0) ^ 2) • B11 + (2 * x.ofLp 0) • B12_sym + B22

private lemma heisenbergMetricCLM_apply (μ : E3 → ℝ) (x u v : E3) :
    heisenbergMetricCLM μ x u v =
      (μ x)⁻¹ * (u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1) +
        (2 * x.ofLp 0 * u.ofLp 1 + u.ofLp 2) * (2 * x.ofLp 0 * v.ofLp 1 + v.ofLp 2) := by
  simp only [heisenbergMetricCLM, B00_sub_B11, B11, B12_sym, B22, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, pr3_apply, smul_eq_mul]
  ring

private lemma const_bilin_contMDiff (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E3) (𝓘(ℝ, E3).prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun x : E3 ↦ TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun y : E3 ↦ TangentSpace 𝓘(ℝ, E3) y →L[ℝ] TangentSpace 𝓘(ℝ, E3) y →L[ℝ] ℝ) x B) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E3) (V := TangentSpace 𝓘(ℝ, E3))
    (F₂ := E3 →L[ℝ] ℝ) (W := fun x ↦ TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ)
    (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
  ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ := B u
  change ((trivializationAt (E3 →L[ℝ] ℝ)
      (fun y ↦ TangentSpace 𝓘(ℝ, E3) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

/-- Smooth pseudo-Riemannian metric on `ℝ³` for the curved Heisenberg weak almost para-`S` family:
`g_x(u, v) = μ(x)⁻¹ (u₀ v₀ - u₁ v₁) + (2 x₀ u₁ + u₂)(2 x₀ v₁ + v₂)`. -/
def heisenbergMetric (μ : E3 → ℝ) (hμ_smooth : ContDiff ℝ ∞ μ) (hμ_pos : ∀ x, 0 < μ x) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E3)) (M := E3) where
  toContMDiffSection :=
    ⟨heisenbergMetricCLM μ, by
      have : ∀ y : E3, ContinuousAdd (TangentSpace 𝓘(ℝ, E3) y →L[ℝ] ℝ) := fun _ ↦ inferInstance
      have hx0 : ContDiff ℝ ∞ (fun x : E3 ↦ x.ofLp 0) := (pr3 0).contDiff
      have hc1 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ (μ x)⁻¹) :=
        (hμ_smooth.inv fun x ↦ (hμ_pos x).ne').contMDiff
      have hc2 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ 4 * (x.ofLp 0) ^ 2) :=
        (contDiff_const.mul (hx0.pow 2)).contMDiff
      have hc3 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ 2 * x.ofLp 0) :=
        (contDiff_const.mul hx0).contMDiff
      exact (((hc1.smul_section (const_bilin_contMDiff B00_sub_B11)).add_section
        (hc2.smul_section (const_bilin_contMDiff B11))).add_section
        (hc3.smul_section (const_bilin_contMDiff B12_sym))).add_section
        (const_bilin_contMDiff B22)⟩
  symm x := ⟨fun u v ↦ by
    let u' : E3 := u
    let v' : E3 := v
    change heisenbergMetricCLM μ x u' v' = heisenbergMetricCLM μ x v' u'
    simp only [heisenbergMetricCLM_apply]; ring⟩
  nondegenerate x := by
    have hμ0 : (μ x)⁻¹ ≠ 0 := inv_ne_zero (hμ_pos x).ne'
    have hsep : ∀ u : E3, (∀ v : E3, heisenbergMetricCLM μ x u v = 0) → u = 0 := fun u hu ↦ by
      have h0 := hu (e3 0)
      have h1 := hu (e3 1 - (2 * x.ofLp 0) • e3 2)
      have h2 := hu (e3 2)
      simp only [heisenbergMetricCLM_apply, PiLp.sub_apply, PiLp.smul_apply, e3_ofLp,
        smul_eq_mul, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide,
        show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide] at h0 h1 h2
      have hu0 : u.ofLp 0 = 0 := by
        have : (μ x)⁻¹ * u.ofLp 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hμ0
      have hu1 : u.ofLp 1 = 0 := by
        have : (μ x)⁻¹ * u.ofLp 1 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hμ0
      have hu2 : u.ofLp 2 = 0 := by rw [hu1] at h2; linarith
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      let v' : E3 := v
      have hs : heisenbergMetricCLM μ x v' u = heisenbergMetricCLM μ x u v' := by
        simp only [heisenbergMetricCLM_apply]; ring
      exact hs.trans (hv u)⟩

private def AF_swap : E3 →L[ℝ] E3 := (pr3 1).smulRight (e3 0) + (pr3 0).smulRight (e3 1)
private def AF_02 : E3 →L[ℝ] E3 := (pr3 0).smulRight (e3 2)
private def AQ_diag : E3 →L[ℝ] E3 := (pr3 0).smulRight (e3 0) + (pr3 1).smulRight (e3 1)
private def AQ_12 : E3 →L[ℝ] E3 := (pr3 1).smulRight (e3 2)
private def AQ_22 : E3 →L[ℝ] E3 := (pr3 2).smulRight (e3 2)

private def heisenbergFCLM (μ : E3 → ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  μ x • AF_swap + (-2 * x.ofLp 0 * μ x) • AF_02

private def heisenbergQCLM (μ : E3 → ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  (μ x ^ 2) • AQ_diag + (2 * x.ofLp 0 * (1 - μ x ^ 2)) • AQ_12 + AQ_22

private lemma heisenbergFCLM_coords (μ : E3 → ℝ) (x u : E3) :
    (heisenbergFCLM μ x u).ofLp 0 = μ x * u.ofLp 1 ∧
    (heisenbergFCLM μ x u).ofLp 1 = μ x * u.ofLp 0 ∧
    (heisenbergFCLM μ x u).ofLp 2 = -2 * x.ofLp 0 * μ x * u.ofLp 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change μ x * (u.ofLp 1 * (e3 0).ofLp 0 + u.ofLp 0 * (e3 1).ofLp 0) +
      (-2 * x.ofLp 0 * μ x) * (u.ofLp 0 * (e3 2).ofLp 0) = _
    rw [e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
      ite_false_of_ne (by decide)]
    ring
  · change μ x * (u.ofLp 1 * (e3 0).ofLp 1 + u.ofLp 0 * (e3 1).ofLp 1) +
      (-2 * x.ofLp 0 * μ x) * (u.ofLp 0 * (e3 2).ofLp 1) = _
    rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl, e3_ofLp,
      ite_false_of_ne (by decide)]
    ring
  · change μ x * (u.ofLp 1 * (e3 0).ofLp 2 + u.ofLp 0 * (e3 1).ofLp 2) +
      (-2 * x.ofLp 0 * μ x) * (u.ofLp 0 * (e3 2).ofLp 2) = _
    rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
      ite_true_of_eq rfl]
    ring

private lemma heisenbergQCLM_coords (μ : E3 → ℝ) (x u : E3) :
    (heisenbergQCLM μ x u).ofLp 0 = μ x ^ 2 * u.ofLp 0 ∧
    (heisenbergQCLM μ x u).ofLp 1 = μ x ^ 2 * u.ofLp 1 ∧
    (heisenbergQCLM μ x u).ofLp 2 = 2 * x.ofLp 0 * (1 - μ x ^ 2) * u.ofLp 1 + u.ofLp 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change μ x ^ 2 * (u.ofLp 0 * (e3 0).ofLp 0 + u.ofLp 1 * (e3 1).ofLp 0) +
      (2 * x.ofLp 0 * (1 - μ x ^ 2)) * (u.ofLp 1 * (e3 2).ofLp 0) +
      u.ofLp 2 * (e3 2).ofLp 0 = _
    rw [e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
      ite_false_of_ne (by decide)]
    ring
  · change μ x ^ 2 * (u.ofLp 0 * (e3 0).ofLp 1 + u.ofLp 1 * (e3 1).ofLp 1) +
      (2 * x.ofLp 0 * (1 - μ x ^ 2)) * (u.ofLp 1 * (e3 2).ofLp 1) +
      u.ofLp 2 * (e3 2).ofLp 1 = _
    rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl, e3_ofLp,
      ite_false_of_ne (by decide)]
    ring
  · change μ x ^ 2 * (u.ofLp 0 * (e3 0).ofLp 2 + u.ofLp 1 * (e3 1).ofLp 2) +
      (2 * x.ofLp 0 * (1 - μ x ^ 2)) * (u.ofLp 1 * (e3 2).ofLp 2) +
      u.ofLp 2 * (e3 2).ofLp 2 = _
    rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
      ite_true_of_eq rfl]
    ring

private lemma e3_ext {u v : E3} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1)
    (h2 : u.ofLp 2 = v.ofLp 2) : u = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma heisenberg_Q_bijective (μ : E3 → ℝ) (hμ_pos : ∀ x, 0 < μ x) (x : E3) :
    Function.Bijective (heisenbergQCLM μ x) := by
  have hμ2 : μ x ^ 2 ≠ 0 := pow_ne_zero 2 (hμ_pos x).ne'
  let Qinv : E3 → E3 := fun u ↦
    ((μ x ^ 2)⁻¹ * u.ofLp 0) • e3 0 + ((μ x ^ 2)⁻¹ * u.ofLp 1) • e3 1 +
      (u.ofLp 2 - 2 * x.ofLp 0 * ((μ x ^ 2)⁻¹ - 1) * u.ofLp 1) • e3 2
  have hQinv : ∀ u : E3,
      (Qinv u).ofLp 0 = (μ x ^ 2)⁻¹ * u.ofLp 0 ∧
      (Qinv u).ofLp 1 = (μ x ^ 2)⁻¹ * u.ofLp 1 ∧
      (Qinv u).ofLp 2 = u.ofLp 2 - 2 * x.ofLp 0 * ((μ x ^ 2)⁻¹ - 1) * u.ofLp 1 := fun u ↦ by
    refine ⟨?_, ?_, ?_⟩
    · change ((μ x ^ 2)⁻¹ * u.ofLp 0) * (e3 0).ofLp 0 +
        ((μ x ^ 2)⁻¹ * u.ofLp 1) * (e3 1).ofLp 0 +
        (u.ofLp 2 - 2 * x.ofLp 0 * ((μ x ^ 2)⁻¹ - 1) * u.ofLp 1) * (e3 2).ofLp 0 = _
      rw [e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
        ite_false_of_ne (by decide)]
      ring
    · change ((μ x ^ 2)⁻¹ * u.ofLp 0) * (e3 0).ofLp 1 +
        ((μ x ^ 2)⁻¹ * u.ofLp 1) * (e3 1).ofLp 1 +
        (u.ofLp 2 - 2 * x.ofLp 0 * ((μ x ^ 2)⁻¹ - 1) * u.ofLp 1) * (e3 2).ofLp 1 = _
      rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl, e3_ofLp,
        ite_false_of_ne (by decide)]
      ring
    · change ((μ x ^ 2)⁻¹ * u.ofLp 0) * (e3 0).ofLp 2 +
        ((μ x ^ 2)⁻¹ * u.ofLp 1) * (e3 1).ofLp 2 +
        (u.ofLp 2 - 2 * x.ofLp 0 * ((μ x ^ 2)⁻¹ - 1) * u.ofLp 1) * (e3 2).ofLp 2 = _
      rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
        ite_true_of_eq rfl]
      ring
  have hμ0 : μ x ≠ 0 := (hμ_pos x).ne'
  refine Function.bijective_iff_has_inverse.mpr ⟨Qinv, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨q0, q1, q2⟩ := heisenbergQCLM_coords μ x u
    obtain ⟨i0, i1, i2⟩ := hQinv (heisenbergQCLM μ x u)
    refine e3_ext ?_ ?_ ?_
    · rw [i0, q0]; exact inv_mul_cancel_left₀ hμ2 _
    · rw [i1, q1]; exact inv_mul_cancel_left₀ hμ2 _
    · rw [i2, q1, q2]; field_simp [hμ0]; ring
  · obtain ⟨i0, i1, i2⟩ := hQinv u
    obtain ⟨q0, q1, q2⟩ := heisenbergQCLM_coords μ x (Qinv u)
    refine e3_ext ?_ ?_ ?_
    · rw [q0, i0]; exact mul_inv_cancel_left₀ hμ2 _
    · rw [q1, i1]; exact mul_inv_cancel_left₀ hμ2 _
    · rw [q2, i1, i2]; field_simp [hμ0]; ring

private lemma heisenberg_f_cube (μ : E3 → ℝ) (x u : E3) :
    heisenbergFCLM μ x (heisenbergFCLM μ x (heisenbergFCLM μ x u)) =
      heisenbergFCLM μ x (heisenbergQCLM μ x u) := by
  obtain ⟨f10, f11, _⟩ := heisenbergFCLM_coords μ x u
  obtain ⟨f20, f21, _⟩ := heisenbergFCLM_coords μ x (heisenbergFCLM μ x u)
  obtain ⟨f30, f31, f32⟩ := heisenbergFCLM_coords μ x (heisenbergFCLM μ x (heisenbergFCLM μ x u))
  obtain ⟨q0, q1, _⟩ := heisenbergQCLM_coords μ x u
  obtain ⟨fq0, fq1, fq2⟩ := heisenbergFCLM_coords μ x (heisenbergQCLM μ x u)
  refine e3_ext ?_ ?_ ?_
  · rw [f30, f21, f10, fq0, q1]; ring
  · rw [f31, f20, f11, fq1, q0]; ring
  · rw [f32, f20, f11, fq2, q0]; ring

private lemma heisenberg_Q_ker (μ : E3 → ℝ) (hμ_pos : ∀ x, 0 < μ x) (x u : E3)
    (hu : heisenbergFCLM μ x u = 0) : heisenbergQCLM μ x u = u := by
  obtain ⟨f0, f1, _⟩ := heisenbergFCLM_coords μ x u
  rw [hu, PiLp.zero_apply] at f0 f1
  have hu1 : u.ofLp 1 = 0 := (mul_eq_zero.mp f0.symm).resolve_left (hμ_pos x).ne'
  have hu0 : u.ofLp 0 = 0 := (mul_eq_zero.mp f1.symm).resolve_left (hμ_pos x).ne'
  obtain ⟨q0, q1, q2⟩ := heisenbergQCLM_coords μ x u
  refine e3_ext ?_ ?_ ?_
  · rw [q0, hu0, mul_zero]
  · rw [q1, hu1, mul_zero]
  · rw [q2, hu1]; ring

private lemma heisenberg_f_sq (μ : E3 → ℝ) (x u : E3) :
    heisenbergFCLM μ x (heisenbergFCLM μ x u) =
      heisenbergQCLM μ x u - ∑ _i : Fin 1, (2 * x.ofLp 0 * u.ofLp 1 + u.ofLp 2) • e3 2 := by
  obtain ⟨f10, f11, _⟩ := heisenbergFCLM_coords μ x u
  obtain ⟨f20, f21, f22⟩ := heisenbergFCLM_coords μ x (heisenbergFCLM μ x u)
  obtain ⟨q0, q1, q2⟩ := heisenbergQCLM_coords μ x u
  rw [Fin.sum_univ_one]
  refine e3_ext ?_ ?_ ?_
  · rw [f20, f11, PiLp.sub_apply, q0, PiLp.smul_apply, e3_ofLp, ite_false_of_ne (by decide)]; ring
  · rw [f21, f10, PiLp.sub_apply, q1, PiLp.smul_apply, e3_ofLp, ite_false_of_ne (by decide)]; ring
  · rw [f22, f10, PiLp.sub_apply, q2, PiLp.smul_apply, smul_eq_mul, e3_ofLp, ite_true_of_eq rfl]
    ring

private lemma heisenberg_metric_f_f (μ : E3 → ℝ) (hμ_pos : ∀ x, 0 < μ x) (x u v : E3) :
    heisenbergMetricCLM μ x (heisenbergFCLM μ x u) (heisenbergFCLM μ x v) =
      -heisenbergMetricCLM μ x u (heisenbergQCLM μ x v) +
        ∑ _i : Fin 1, (2 * x.ofLp 0 * u.ofLp 1 + u.ofLp 2) *
          (2 * x.ofLp 0 * v.ofLp 1 + v.ofLp 2) := by
  have hμ0 : μ x ≠ 0 := (hμ_pos x).ne'
  obtain ⟨fu0, fu1, fu2⟩ := heisenbergFCLM_coords μ x u
  obtain ⟨fv0, fv1, fv2⟩ := heisenbergFCLM_coords μ x v
  obtain ⟨qv0, qv1, qv2⟩ := heisenbergQCLM_coords μ x v
  rw [Fin.sum_univ_one, heisenbergMetricCLM_apply, heisenbergMetricCLM_apply,
    fu0, fu1, fu2, fv0, fv1, fv2, qv0, qv1, qv2]
  field_simp [hμ0]
  ring

/-- Smooth 3D Heisenberg family of metric weak para-`f`-structures (`p = 1`) parameterized by a
smooth positive function `μ : ℝ³ → (0, ∞)`. -/
def heisenbergWeakParaS (μ : E3 → ℝ) (hμ_smooth : ContDiff ℝ ∞ μ) (hμ_pos : ∀ x, 0 < μ x) :
    MetricWeakParaF 𝓘(ℝ, E3) E3 1 where
  metric := heisenbergMetric μ hμ_smooth hμ_pos
  fCLM := heisenbergFCLM μ
  QCLM := heisenbergQCLM μ
  ξ _ _ := e3 2
  η _ x := (2 * x.ofLp 0) • (pr3 1).toLinearMap + (pr3 2).toLinearMap
  contMDiff_f := by
    have hx0 : ContDiff ℝ ∞ (fun x : E3 ↦ x.ofLp 0) := (pr3 0).contDiff
    exact (hμ_smooth.contMDiff.smul_section (contMDiff_const_endSection AF_swap)).add_section
      (((contDiff_const.mul hx0).mul hμ_smooth).contMDiff.smul_section
        (contMDiff_const_endSection AF_02))
  contMDiff_Q := by
    have hx0 : ContDiff ℝ ∞ (fun x : E3 ↦ x.ofLp 0) := (pr3 0).contDiff
    exact (((hμ_smooth.pow 2).contMDiff.smul_section
        (contMDiff_const_endSection AQ_diag)).add_section
      (((contDiff_const.mul hx0).mul (contDiff_const.sub (hμ_smooth.pow 2))).contMDiff.smul_section
        (contMDiff_const_endSection AQ_12))).add_section
      (contMDiff_const_endSection AQ_22)
  contMDiff_ξ _ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  Q_bijective x := heisenberg_Q_bijective μ hμ_pos x
  f_cube x u := heisenberg_f_cube μ x u
  Q_ker x u hu := heisenberg_Q_ker μ hμ_pos x u hu
  f_sq x u := heisenberg_f_sq μ x u
  η_ξ x i j := by
    fin_cases i; fin_cases j
    change 2 * x.ofLp 0 * (e3 2).ofLp 1 + (e3 2).ofLp 2 = 1
    rw [e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl]; ring
  metric_f_f x u v := heisenberg_metric_f_f μ hμ_pos x u v

/-- Every member of the curved 3D Heisenberg family `heisenbergWeakParaS μ` is a weak almost
para-`S`-structure (`dη^0 = Φ` everywhere on `ℝ³`). -/
theorem isWeakAlmostParaS_heisenberg (μ : E3 → ℝ) (hμ_smooth : ContDiff ℝ ∞ μ)
    (hμ_pos : ∀ x, 0 < μ x) :
    (heisenbergWeakParaS μ hμ_smooth hμ_pos).IsWeakAlmostParaS := by
  let S := heisenbergWeakParaS μ hμ_smooth hμ_pos
  rw [S.isWeakAlmostParaS_def]
  intro i X Y hX hY x
  rcases Subsingleton.elim i 0 with rfl
  let X' : E3 → E3 := X
  let Y' : E3 → E3 := Y
  have hdX : DifferentiableAt ℝ X' x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 ((hX x).mdifferentiableAt (by simp))
  have hdY : DifferentiableAt ℝ Y' x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.1 ((hY x).mdifferentiableAt (by simp))
  have hmvEta : ∀ {W : Π y : E3, TangentSpace 𝓘(ℝ, E3) y},
      DifferentiableAt ℝ (W : E3 → E3) x → ∀ v : TangentSpace 𝓘(ℝ, E3) x,
      let W' : E3 → E3 := W
      let v' : E3 := v
      mvfderiv 𝓘(ℝ, E3) (fun y ↦ S.η 0 y (W y)) x v =
        2 * v'.ofLp 0 * (W' x).ofLp 1 +
          2 * x.ofLp 0 * (fderiv ℝ W' x v').ofLp 1 +
          (fderiv ℝ W' x v').ofLp 2 :=
    fun {W} hdW v ↦ by
      intro W' v'
      have hfun : (fun y ↦ S.η 0 y (W y)) = fun y ↦ (2 * pr3 0 y) * pr3 1 (W' y) + pr3 2 (W' y) :=
        funext fun _ ↦ rfl
      have hd1 : HasFDerivAt (fun y : E3 ↦ 2 * pr3 0 y) ((2 : ℝ) • pr3 0) x :=
        (pr3 0).hasFDerivAt.const_mul 2
      have hd2 : HasFDerivAt (fun y : E3 ↦ pr3 1 (W' y)) ((pr3 1).comp (fderiv ℝ W' x)) x :=
        (pr3 1).hasFDerivAt.comp x hdW.hasFDerivAt
      have hd3 : HasFDerivAt (fun y : E3 ↦ pr3 2 (W' y)) ((pr3 2).comp (fderiv ℝ W' x)) x :=
        (pr3 2).hasFDerivAt.comp x hdW.hasFDerivAt
      have hstep1 : mvfderiv 𝓘(ℝ, E3) (fun y ↦ S.η 0 y (W y)) x v =
          fderiv ℝ (fun y ↦ (2 * pr3 0 y) * pr3 1 (W' y) + pr3 2 (W' y)) x v' :=
        (DFunLike.congr_fun mvfderiv_eq_fderiv v).trans (congrArg (fun g ↦ fderiv ℝ g x v') hfun)
      have hstep3 := DFunLike.congr_fun ((hd1.mul hd2).add hd3).fderiv v'
      rw [hstep1.trans hstep3]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pr3_apply, smul_eq_mul]
      ring
  have hbr : S.η 0 x (mlieBracket 𝓘(ℝ, E3) X Y x) =
      2 * x.ofLp 0 * ((fderiv ℝ Y' x (X' x)).ofLp 1 - (fderiv ℝ X' x (Y' x)).ofLp 1) +
        ((fderiv ℝ Y' x (X' x)).ofLp 2 - (fderiv ℝ X' x (Y' x)).ofLp 2) := by
    let dXY : E3 := fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x)
    have hlb : mlieBracket 𝓘(ℝ, E3) X Y x = (dXY : TangentSpace 𝓘(ℝ, E3) x) :=
      congrFun mlieBracket_eq_lieBracket x
    rw [hlb]
    change 2 * x.ofLp 0 * dXY.ofLp 1 + dXY.ofLp 2 = _
    simp only [dXY, PiLp.sub_apply]
  have hPhi : S.Phi x (X x) (Y x) = (X' x).ofLp 0 * (Y' x).ofLp 1 -
      (X' x).ofLp 1 * (Y' x).ofLp 0 := by
    have hμ0 : μ x ≠ 0 := (hμ_pos x).ne'
    obtain ⟨fy0, fy1, fy2⟩ := heisenbergFCLM_coords μ x (Y' x)
    rw [MetricWeakParaF.Phi_def, S.f_apply]
    change heisenbergMetricCLM μ x (X' x) (heisenbergFCLM μ x (Y' x)) = _
    rw [heisenbergMetricCLM_apply, fy0, fy1, fy2]
    field_simp [hμ0]
    ring
  rw [MetricWeakParaF.dEta_def, hmvEta hdY (X x), hmvEta hdX (Y x), hbr, hPhi]
  dsimp [X', Y']
  ring

/-- The canonical curved 3D Heisenberg para-Sasakian (`IsParaS`) manifold (`μ ≡ 1`). -/
def heisenbergParaS : MetricWeakParaF 𝓘(ℝ, E3) E3 1 :=
  heisenbergWeakParaS (fun _ ↦ 1) contDiff_const (fun _ ↦ one_pos)

/-- Concrete non-degenerate witness for `IsParaS`, `IsWeakParaS`, `IsWeakAlmostParaS`,
`IsWeakParaK`, `IsNormal`, `IsClosedPhi`, `IsTotallyGeodesicDist`, and `IsRiemannianFoliation`
on the curved 3D Heisenberg manifold `heisenbergParaS` (where `dη^0 ≠ 0`). -/
theorem heisenbergParaS_witness :
    heisenbergParaS.IsParaS ∧
    heisenbergParaS.IsWeakParaS ∧
    heisenbergParaS.IsWeakAlmostParaS ∧
    heisenbergParaS.IsWeakParaK ∧
    heisenbergParaS.IsNormal ∧
    heisenbergParaS.IsClosedPhi ∧
    heisenbergParaS.IsTotallyGeodesicDist heisenbergParaS.kerDist ∧
    heisenbergParaS.IsRiemannianFoliation ∧
    ¬ heisenbergParaS.IsClosedEta := by
  have hWAS : heisenbergParaS.IsWeakAlmostParaS :=
    isWeakAlmostParaS_heisenberg (fun _ ↦ 1) contDiff_const (fun _ ↦ one_pos)
  have hN : heisenbergParaS.IsNormal := by
    rw [heisenbergParaS.isNormal_def]
    intro X Y hX hY x
    let X' : E3 → E3 := X
    let Y' : E3 → E3 := Y
    have hdX : DifferentiableAt ℝ X' x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.1 ((hX x).mdifferentiableAt (by simp))
    have hdY : DifferentiableAt ℝ Y' x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.1 ((hY x).mdifferentiableAt (by simp))
    have hf_val : ∀ w : E3, heisenbergFCLM (fun _ ↦ 1) x w =
        (w.ofLp 1) • e3 0 + (w.ofLp 0) • e3 1 + (-2 * x.ofLp 0 * w.ofLp 0) • e3 2 := fun w ↦ by
      obtain ⟨c0, c1, c2⟩ := heisenbergFCLM_coords (fun _ ↦ 1) x w
      refine e3_ext ?_ ?_ ?_
      · change (heisenbergFCLM (fun _ ↦ 1) x w).ofLp 0 =
          w.ofLp 1 * (e3 0).ofLp 0 + w.ofLp 0 * (e3 1).ofLp 0 +
            (-2 * x.ofLp 0 * w.ofLp 0) * (e3 2).ofLp 0
        rw [c0, e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
          ite_false_of_ne (by decide)]
        ring
      · change (heisenbergFCLM (fun _ ↦ 1) x w).ofLp 1 =
          w.ofLp 1 * (e3 0).ofLp 1 + w.ofLp 0 * (e3 1).ofLp 1 +
            (-2 * x.ofLp 0 * w.ofLp 0) * (e3 2).ofLp 1
        rw [c1, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl, e3_ofLp,
          ite_false_of_ne (by decide)]
        ring
      · change (heisenbergFCLM (fun _ ↦ 1) x w).ofLp 2 =
          w.ofLp 1 * (e3 0).ofLp 2 + w.ofLp 0 * (e3 1).ofLp 2 +
            (-2 * x.ofLp 0 * w.ofLp 0) * (e3 2).ofLp 2
        rw [c2, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
          ite_true_of_eq rfl]
        ring
    have hf_fderiv : ∀ {W : Π y : E3, TangentSpace 𝓘(ℝ, E3) y},
        DifferentiableAt ℝ (W : E3 → E3) x →
        ∀ v : E3,
        let W' : E3 → E3 := W
        fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (W y) : E3)) x v =
          ((fderiv ℝ W' x v).ofLp 1) • e3 0 +
            ((fderiv ℝ W' x v).ofLp 0) • e3 1 +
            (-(2 * v.ofLp 0 * (W' x).ofLp 0 +
              2 * x.ofLp 0 * (fderiv ℝ W' x v).ofLp 0)) • e3 2 :=
      fun {W} hdW v ↦ by
        intro W'
        have hfun : (fun y : E3 ↦ (heisenbergParaS.f y (W y) : E3)) =
            fun y ↦ pr3 1 (W' y) • e3 0 + pr3 0 (W' y) • e3 1 +
              (-(2 * pr3 0 y * pr3 0 (W' y))) • e3 2 := by
          funext y
          obtain ⟨c0, c1, c2⟩ := heisenbergFCLM_coords (fun _ ↦ 1) y (W' y)
          have hfy : (heisenbergParaS.f y (W y) : E3) = heisenbergFCLM (fun _ ↦ 1) y (W' y) :=
            heisenbergParaS.f_apply y (W y)
          rw [hfy]
          refine e3_ext ?_ ?_ ?_
          · change (heisenbergFCLM (fun _ ↦ 1) y (W' y)).ofLp 0 =
              (W' y).ofLp 1 * (e3 0).ofLp 0 + (W' y).ofLp 0 * (e3 1).ofLp 0 +
                (-(2 * y.ofLp 0 * (W' y).ofLp 0)) * (e3 2).ofLp 0
            rw [c0, e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp,
              ite_false_of_ne (by decide)]
            ring
          · change (heisenbergFCLM (fun _ ↦ 1) y (W' y)).ofLp 1 =
              (W' y).ofLp 1 * (e3 0).ofLp 1 + (W' y).ofLp 0 * (e3 1).ofLp 1 +
                (-(2 * y.ofLp 0 * (W' y).ofLp 0)) * (e3 2).ofLp 1
            rw [c1, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_true_of_eq rfl, e3_ofLp,
              ite_false_of_ne (by decide)]
            ring
          · change (heisenbergFCLM (fun _ ↦ 1) y (W' y)).ofLp 2 =
              (W' y).ofLp 1 * (e3 0).ofLp 2 + (W' y).ofLp 0 * (e3 1).ofLp 2 +
                (-(2 * y.ofLp 0 * (W' y).ofLp 0)) * (e3 2).ofLp 2
            rw [c2, e3_ofLp, ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide),
              e3_ofLp, ite_true_of_eq rfl]
            ring
        have hd0 : HasFDerivAt (fun y : E3 ↦ pr3 1 (W' y) • e3 0)
            (((pr3 1).comp (fderiv ℝ W' x)).smulRight (e3 0)) x :=
          ((pr3 1).hasFDerivAt.comp x hdW.hasFDerivAt).smul_const (e3 0)
        have hd1 : HasFDerivAt (fun y : E3 ↦ pr3 0 (W' y) • e3 1)
            (((pr3 0).comp (fderiv ℝ W' x)).smulRight (e3 1)) x :=
          ((pr3 0).hasFDerivAt.comp x hdW.hasFDerivAt).smul_const (e3 1)
        have hd2 := (((pr3 0).hasFDerivAt.const_mul 2).mul
          ((pr3 0).hasFDerivAt.comp x hdW.hasFDerivAt)).neg.smul_const (e3 2)
        have htot := (hd0.add hd1).add hd2
        have hs1 := congrArg (fun g ↦ fderiv ℝ g x v) hfun
        have hs2 := DFunLike.congr_fun htot.fderiv v
        rw [hs1.trans hs2]
        change (pr3 1 (fderiv ℝ W' x v)) • e3 0 + (pr3 0 (fderiv ℝ W' x v)) • e3 1 +
          (-((2 * pr3 0 x) * pr3 0 (fderiv ℝ W' x v) + pr3 0 (W' x) * (2 * pr3 0 v))) • e3 2 = _
        simp only [pr3_apply]
        congr 2; ring
    have hfdX := hf_fderiv hdX
    have hfdY := hf_fderiv hdY
    let fXx : E3 := heisenbergFCLM (fun _ ↦ 1) x (X' x)
    let fYx : E3 := heisenbergFCLM (fun _ ↦ 1) x (Y' x)
    have hfX_eq : (heisenbergParaS.f x (X x) : E3) = fXx := heisenbergParaS.f_apply x (X x)
    have hfY_eq : (heisenbergParaS.f x (Y x) : E3) = fYx := heisenbergParaS.f_apply x (Y x)
    have hbr_XY : (mlieBracket 𝓘(ℝ, E3) X Y x : E3) = fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x) :=
      congrFun mlieBracket_eq_lieBracket x
    have hbr_fXfY : (mlieBracket 𝓘(ℝ, E3)
        (fun y ↦ heisenbergParaS.f y (X y)) (fun y ↦ heisenbergParaS.f y (Y y)) x : E3) =
        fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x fXx -
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x fYx := by
      have hlb : (mlieBracket 𝓘(ℝ, E3)
          (fun y ↦ heisenbergParaS.f y (X y)) (fun y ↦ heisenbergParaS.f y (Y y)) x : E3) =
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x
            (heisenbergParaS.f x (X x) : E3) -
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x
            (heisenbergParaS.f x (Y x) : E3) :=
        congrFun mlieBracket_eq_lieBracket x
      rw [hlb, hfX_eq, hfY_eq]
    have hbr_fXY : (mlieBracket 𝓘(ℝ, E3) (fun y ↦ heisenbergParaS.f y (X y)) Y x : E3) =
        fderiv ℝ Y' x fXx -
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x (Y' x) := by
      have hlb : (mlieBracket 𝓘(ℝ, E3) (fun y ↦ heisenbergParaS.f y (X y)) Y x : E3) =
          fderiv ℝ Y' x (heisenbergParaS.f x (X x) : E3) -
            fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x (Y' x) :=
        congrFun mlieBracket_eq_lieBracket x
      rw [hlb, hfX_eq]
    have hbr_XfY : (mlieBracket 𝓘(ℝ, E3) X (fun y ↦ heisenbergParaS.f y (Y y)) x : E3) =
        fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x (X' x) -
          fderiv ℝ X' x fYx := by
      have hlb : (mlieBracket 𝓘(ℝ, E3) X (fun y ↦ heisenbergParaS.f y (Y y)) x : E3) =
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x (X' x) -
            fderiv ℝ X' x (heisenbergParaS.f x (Y x) : E3) :=
        congrFun mlieBracket_eq_lieBracket x
      rw [hlb, hfY_eq]
    have hdEta_eq : heisenbergParaS.dEta 0 X Y x =
        (X' x).ofLp 0 * (Y' x).ofLp 1 - (X' x).ofLp 1 * (Y' x).ofLp 0 := by
      obtain ⟨fy0, fy1, fy2⟩ := heisenbergFCLM_coords (fun _ ↦ 1) x (Y' x)
      rw [heisenbergParaS.isWeakAlmostParaS_def.mp hWAS 0 hX hY x, MetricWeakParaF.Phi_def,
        heisenbergParaS.f_apply]
      change heisenbergMetricCLM (fun _ ↦ 1) x (X' x) (heisenbergFCLM (fun _ ↦ 1) x (Y' x)) = _
      rw [heisenbergMetricCLM_apply, fy0, fy1, fy2]
      ring
    have hN1_E3 : (heisenbergParaS.N1 X Y x : E3) =
        heisenbergFCLM (fun _ ↦ 1) x
          (heisenbergFCLM (fun _ ↦ 1) x (fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x))) +
        (fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x fXx -
          fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x fYx) -
        heisenbergFCLM (fun _ ↦ 1) x
          (fderiv ℝ Y' x fXx -
            fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (X y) : E3)) x (Y' x)) -
        heisenbergFCLM (fun _ ↦ 1) x
          (fderiv ℝ (fun y : E3 ↦ (heisenbergParaS.f y (Y y) : E3)) x (X' x) -
            fderiv ℝ X' x fYx) -
        (2 * ((X' x).ofLp 0 * (Y' x).ofLp 1 - (X' x).ofLp 1 * (Y' x).ofLp 0)) • e3 2 := by
      have hfE : ∀ u : TangentSpace 𝓘(ℝ, E3) x,
          (heisenbergParaS.f x u : E3) = heisenbergFCLM (fun _ ↦ 1) x (u : E3) :=
        fun u ↦ heisenbergParaS.f_apply x u
      have hf_outer :
          heisenbergParaS.f x
            (heisenbergFCLM (fun _ ↦ 1) x (fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x))) =
          (heisenbergFCLM (fun _ ↦ 1) x
            (heisenbergFCLM (fun _ ↦ 1) x (fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x))) :
              TangentSpace 𝓘(ℝ, E3) x) :=
        heisenbergParaS.f_apply x _
      have hN1_tan : heisenbergParaS.N1 X Y x =
          heisenbergParaS.f x (heisenbergParaS.f x (mlieBracket 𝓘(ℝ, E3) X Y x)) +
            mlieBracket 𝓘(ℝ, E3)
              (fun y ↦ heisenbergParaS.f y (X y)) (fun y ↦ heisenbergParaS.f y (Y y)) x -
            heisenbergParaS.f x
              (mlieBracket 𝓘(ℝ, E3) (fun y ↦ heisenbergParaS.f y (X y)) Y x) -
            heisenbergParaS.f x
              (mlieBracket 𝓘(ℝ, E3) X (fun y ↦ heisenbergParaS.f y (Y y)) x) -
            (2 * ((X' x).ofLp 0 * (Y' x).ofLp 1 - (X' x).ofLp 1 * (Y' x).ofLp 0)) •
              heisenbergParaS.ξ 0 x := by
        rw [MetricWeakParaF.N1_def, MetricWeakParaF.nijenhuis_def, Fin.sum_univ_one, hdEta_eq]
      have hN1_cast := congrArg (fun u : TangentSpace 𝓘(ℝ, E3) x ↦ (u : E3)) hN1_tan
      simp only [hfE] at hN1_cast
      rw [hN1_cast, hbr_XY, hbr_fXfY, hbr_fXY, hbr_XfY, hf_outer]
      rfl
    change (heisenbergParaS.N1 X Y x : E3) = 0
    rw [hN1_E3, hfdY fXx, hfdX fYx, hfdX (Y' x), hfdY (X' x)]
    obtain ⟨fx0, _, _⟩ := heisenbergFCLM_coords (fun _ ↦ 1) x (X' x)
    obtain ⟨fy0, _, _⟩ := heisenbergFCLM_coords (fun _ ↦ 1) x (Y' x)
    change fXx.ofLp 0 = 1 * (X' x).ofLp 1 at fx0
    change fYx.ofLp 0 = 1 * (Y' x).ofLp 1 at fy0
    change heisenbergFCLM (fun _ ↦ 1) x
        (heisenbergFCLM (fun _ ↦ 1) x (fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x))) +
      (((fderiv ℝ Y' x fXx).ofLp 1 • e3 0 +
          (fderiv ℝ Y' x fXx).ofLp 0 • e3 1 +
          (-(2 * fXx.ofLp 0 * (Y' x).ofLp 0 +
            2 * x.ofLp 0 * (fderiv ℝ Y' x fXx).ofLp 0)) • e3 2) -
        ((fderiv ℝ X' x fYx).ofLp 1 • e3 0 +
          (fderiv ℝ X' x fYx).ofLp 0 • e3 1 +
          (-(2 * fYx.ofLp 0 * (X' x).ofLp 0 +
            2 * x.ofLp 0 * (fderiv ℝ X' x fYx).ofLp 0)) • e3 2)) -
      heisenbergFCLM (fun _ ↦ 1) x
        (fderiv ℝ Y' x fXx -
          ((fderiv ℝ X' x (Y' x)).ofLp 1 • e3 0 + (fderiv ℝ X' x (Y' x)).ofLp 0 • e3 1 +
            (-(2 * (Y' x).ofLp 0 * (X' x).ofLp 0 +
              2 * x.ofLp 0 * (fderiv ℝ X' x (Y' x)).ofLp 0)) • e3 2)) -
      heisenbergFCLM (fun _ ↦ 1) x
        (((fderiv ℝ Y' x (X' x)).ofLp 1 • e3 0 + (fderiv ℝ Y' x (X' x)).ofLp 0 • e3 1 +
            (-(2 * (X' x).ofLp 0 * (Y' x).ofLp 0 +
              2 * x.ofLp 0 * (fderiv ℝ Y' x (X' x)).ofLp 0)) • e3 2) -
          fderiv ℝ X' x fYx) -
      (2 * ((X' x).ofLp 0 * (Y' x).ofLp 1 - (X' x).ofLp 1 * (Y' x).ofLp 0)) • e3 2 = 0
    simp only [hf_val, fx0, fy0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      e3_ofLp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide]
    refine e3_ext ?_ ?_ ?_ <;>
      { simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          e3_ofLp, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
        ring }
  have hWS : heisenbergParaS.IsWeakParaS :=
    heisenbergParaS.isWeakParaS_iff_isNormal_and_isWeakAlmostParaS.mpr ⟨hN, hWAS⟩
  have hPS : heisenbergParaS.IsParaS := heisenbergParaS.theorem_4_1.mp hWS
  obtain ⟨hWK, _⟩ := heisenbergParaS.isWeakParaS_iff.mp hWS
  obtain ⟨_, hdPhi⟩ := heisenbergParaS.isWeakParaK_iff.mp hWK
  have ht21 := heisenbergParaS.theorem_2_1 hWK
  refine ⟨hPS, hWS, hWAS, hWK, hN, hdPhi, ht21.2.2.2.1, ht21.2.2.2.2.1, fun hCE ↦ ?_⟩
  let X0 : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 0
  let X1 : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 1
  have hX0 : CMDiff ∞ (T% X0) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hX1 : CMDiff ∞ (T% X1) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have h0 := heisenbergParaS.isClosedEta_def.mp hCE 0 hX0 hX1 0
  rw [heisenbergParaS.isWeakAlmostParaS_def.mp hWAS 0 hX0 hX1 0, MetricWeakParaF.Phi_def,
    heisenbergParaS.f_apply] at h0
  change heisenbergMetricCLM (fun _ ↦ 1) 0 (e3 0) (heisenbergFCLM (fun _ ↦ 1) 0 (e3 1)) = 0 at h0
  obtain ⟨c0, c1, c2⟩ := heisenbergFCLM_coords (fun _ ↦ 1) 0 (e3 1)
  rw [heisenbergMetricCLM_apply, c0, c1, c2] at h0
  simp only [PiLp.zero_apply, e3_ofLp, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 0 by decide] at h0
  norm_num at h0

/-- The curved 3D weak almost para-`S`-manifold with `μ(x) = exp(x_2)` (`Q ≠ id`), used to disprove
the `-1/2` sign in Proposition 3.1 `\eqref{E-31A}` and the uncorrected `N^(5)` formula. -/
def heisenbergExp : MetricWeakParaF 𝓘(ℝ, E3) E3 1 :=
  heisenbergWeakParaS (fun x ↦ Real.exp (x.ofLp 2))
    (Real.contDiff_exp.comp (pr3 2).contDiff) (fun x ↦ Real.exp_pos (x.ofLp 2))

/-- `heisenbergExp` is a weak almost para-`S`-structure with `Q ≠ id`. -/
theorem isWeakAlmostParaS_heisenbergExp :
    heisenbergExp.IsWeakAlmostParaS ∧
    ∃ (x : E3) (u : TangentSpace 𝓘(ℝ, E3) x), heisenbergExp.Q x u ≠ u := by
  let u0 : TangentSpace 𝓘(ℝ, E3) (e3 2) := e3 0
  refine ⟨isWeakAlmostParaS_heisenberg _ _ _, e3 2, u0, fun h ↦ ?_⟩
  have h0 : (heisenbergQCLM (fun y ↦ Real.exp (y.ofLp 2)) (e3 2) (e3 0)).ofLp 0 =
      (e3 0).ofLp 0 :=
    congrArg (fun w : E3 ↦ w.ofLp 0) ((heisenbergExp.Q_apply (e3 2) u0).symm.trans h)
  obtain ⟨q0, _, _⟩ := heisenbergQCLM_coords (fun y ↦ Real.exp (y.ofLp 2)) (e3 2) (e3 0)
  rw [q0, e3_ofLp, ite_true_of_eq rfl, e3_ofLp, ite_true_of_eq rfl] at h0
  have hexp : Real.exp 1 > 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

/-- **Disproof 4 (Proposition 3.1, eq. `\eqref{E-31A}` sign, `main.tex:753`)**: On the weak almost
para-`S`-manifold `heisenbergExp`, `(h_0 f + f h_0) X` does NOT equal `-(1 / 2) • (𝓛_{ξ_0} Q̃) X`
at `x = 0` for `X = e_0` (it equals `+(1 / 2) • (𝓛_{ξ_0} Q̃) X = +e_0 ≠ -e_0`). -/
theorem disproof_prop_3_1_E31A_neg_sign :
    heisenbergExp.IsWeakAlmostParaS ∧
    ∃ (X : Π y : E3, TangentSpace 𝓘(ℝ, E3) y), CMDiff ∞ (T% X) ∧
      heisenbergExp.hOp 0 (fun y ↦ heisenbergExp.f y (X y)) 0 +
        heisenbergExp.f 0 (heisenbergExp.hOp 0 X 0) ≠
        -((1 / 2 : ℝ) • lieDerivEnd 𝓘(ℝ, E3) heisenbergExp.Qtilde (heisenbergExp.ξ 0) X 0) := by
  have hS : heisenbergExp.IsWeakAlmostParaS := isWeakAlmostParaS_heisenbergExp.1
  let X : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 0
  have hX : CMDiff ∞ (T% X) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  refine ⟨hS, X, hX, fun hbad ↦ ?_⟩
  have hgood := heisenbergExp.hOp_f_add_f_hOp_of_isWeakAlmostParaS hS 0 hX 0
  rw [hgood] at hbad
  have hLQ0 : (lieDerivEnd 𝓘(ℝ, E3) heisenbergExp.Qtilde (heisenbergExp.ξ 0) X 0 : E3).ofLp 0 =
      2 := by
    rw [lieDerivEnd_def]
    have hbrX : mlieBracket 𝓘(ℝ, E3) (heisenbergExp.ξ 0) X 0 = 0 :=
      mlieBracket_const_model_space (e3 2) (e3 0) 0
    have hQt_eq : (fun y : E3 ↦ (heisenbergExp.Qtilde y (X y) : E3)) =
        fun y : E3 ↦ (Real.exp (y.ofLp 2) ^ 2 - 1) • e3 0 := by
      funext y
      rw [heisenbergExp.Qtilde_apply, heisenbergExp.Q_apply]
      obtain ⟨q0, q1, q2⟩ := heisenbergQCLM_coords (fun z ↦ Real.exp (z.ofLp 2)) y (e3 0)
      change heisenbergQCLM (fun z ↦ Real.exp (z.ofLp 2)) y (e3 0) - e3 0 = _
      refine e3_ext ?_ ?_ ?_
      · rw [PiLp.sub_apply, q0, PiLp.smul_apply, smul_eq_mul, e3_ofLp, ite_true_of_eq rfl]; ring
      · rw [PiLp.sub_apply, q1, PiLp.smul_apply, smul_eq_mul, e3_ofLp,
          ite_false_of_ne (by decide)]
        ring
      · rw [PiLp.sub_apply, q2, PiLp.smul_apply, smul_eq_mul, e3_ofLp,
          ite_false_of_ne (by decide), e3_ofLp, ite_false_of_ne (by decide)]
        ring
    have hbrQt : (mlieBracket 𝓘(ℝ, E3) (heisenbergExp.ξ 0)
        (fun y ↦ heisenbergExp.Qtilde y (X y)) 0 : E3) = (2 : ℝ) • e3 0 := by
      change (mlieBracket 𝓘(ℝ, E3) (fun _ : E3 ↦ e3 2)
        (fun y ↦ heisenbergExp.Qtilde y (X y)) 0 : E3) = (2 : ℝ) • e3 0
      rw [mlieBracket_const_left_model_space]
      change fderiv ℝ (fun y : E3 ↦ (heisenbergExp.Qtilde y (X y) : E3)) 0 (e3 2) = (2 : ℝ) • e3 0
      rw [hQt_eq]
      have hd : HasFDerivAt (fun y : E3 ↦ (Real.exp (y.ofLp 2) ^ 2 - 1) • e3 0)
          (((2 : ℝ) • pr3 2).smulRight (e3 0)) (0 : E3) := by
        have hexp2 : HasFDerivAt (fun y : E3 ↦ Real.exp (pr3 2 y) ^ 2 - 1)
            ((2 : ℝ) • pr3 2) (0 : E3) := by
          have h1 : HasFDerivAt (fun y : E3 ↦ Real.exp (pr3 2 y))
              (Real.exp (pr3 2 (0 : E3)) • pr3 2) (0 : E3) :=
            (Real.hasDerivAt_exp (pr3 2 (0 : E3))).comp_hasFDerivAt (0 : E3) (pr3 2).hasFDerivAt
          have hsq := (h1.mul h1).sub_const 1
          simp_rw [← sq] at hsq
          convert hsq using 1
          ext v
          simp only [add_apply, smul_apply, pr3_apply, PiLp.zero_apply, Real.exp_zero, smul_eq_mul]
          ring
        exact hexp2.smul_const (e3 0)
      rw [hd.fderiv]
      change ((2 : ℝ) * (e3 2).ofLp 2) • e3 0 = (2 : ℝ) • e3 0
      rw [e3_ofLp, ite_true_of_eq rfl, mul_one]
    rw [hbrX, map_zero, sub_zero, hbrQt, PiLp.smul_apply, smul_eq_mul, e3_ofLp,
      ite_true_of_eq rfl, mul_one]
  let wE : E3 := lieDerivEnd 𝓘(ℝ, E3) heisenbergExp.Qtilde (heisenbergExp.ξ 0) X 0
  have hbad' : (1 / 2 : ℝ) • wE = -((1 / 2 : ℝ) • wE) := hbad
  have h0 := congrArg (fun w : E3 ↦ w.ofLp 0) hbad'
  rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at h0
  change (1 / 2 : ℝ) * wE.ofLp 0 = -((1 / 2 : ℝ) * wE.ofLp 0) at h0
  rw [hLQ0] at h0
  linarith

/-- **Disproof 3a (Uncorrected `N^(5)` in Proposition 2.2 `\eqref{3.1}`, Corollary 2.1
`\eqref{3.1A}` & `\eqref{3.1AA}`, and Proposition 3.1 `\eqref{E-31}`, `main.tex:610-617, 681, 689,
745`)**: On `heisenbergExp` at `x = 0`, replacing `N5` by the printed `N5Paper` (which omits
`+ X(g(f Y, Q̃ Z))`) falsifies all four equations simultaneously. -/
theorem disproof_N5Paper_formulas :
    let S := heisenbergExp
    let X : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := S.ξ 0
    let Y : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 0
    let Z : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ e3 1 - (2 * y.ofLp 0) • e3 2
    S.IsWeakAlmostParaS ∧
    S.N5 X Y Z 0 ≠ S.N5Paper X Y Z 0 ∧
    2 * S.metric 0 (S.covDerivF X Y 0) (Z 0) ≠
      -3 * S.dPhi X (fun y ↦ S.f y (Y y)) (fun y ↦ S.f y (Z y)) 0 - 3 * S.dPhi X Y Z 0 -
        S.metric 0 (S.N1 Y Z 0) (S.f 0 (X 0)) +
        (∑ i : Fin 1, (S.N2 i Y Z 0 * S.η i 0 (X 0) +
          2 * S.dEta i (fun y ↦ S.f y (Y y)) X 0 * S.η i 0 (Z 0) -
          2 * S.dEta i (fun y ↦ S.f y (Z y)) X 0 * S.η i 0 (Y 0))) +
        S.N5Paper X Y Z 0 ∧
    2 * S.metric 0 (S.covDerivF (S.ξ 0) Y 0) (Z 0) ≠ S.N5Paper (S.ξ 0) Y Z 0 ∧
    S.metric 0 (S.hOp 0 Y 0 - S.hOpStar 0 0 (Y 0)) (Z 0) ≠
      (1 / 2 : ℝ) * S.N5Paper (S.ξ 0) Y Z 0 := by
  intro S X Y Z
  have hS : S.IsWeakAlmostParaS := isWeakAlmostParaS_heisenbergExp.1
  have hX : CMDiff ∞ (T% X) := S.contMDiff_ξ 0
  have hY : CMDiff ∞ (T% Y) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hZ : CMDiff ∞ (T% Z) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (contDiff_const.sub ((contDiff_const.mul (pr3 0).contDiff).smul contDiff_const))
  have hdiff : mvfderiv 𝓘(ℝ, E3) (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y)))
      (0 : E3) (X 0) = (-2 : ℝ) := by
    have hfun : (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) =
        fun y : E3 ↦ 1 - Real.exp (y.ofLp 2) ^ 2 := by
      funext y
      rw [S.f_apply, S.Qtilde_apply, S.Q_apply]
      have hexp : Real.exp (y.ofLp 2) ≠ 0 := (Real.exp_pos (y.ofLp 2)).ne'
      let Zy : E3 := e3 1 - (2 * y.ofLp 0) • e3 2
      obtain ⟨fy0, fy1, fy2⟩ := heisenbergFCLM_coords (fun w ↦ Real.exp (w.ofLp 2)) y (e3 0)
      obtain ⟨qz0, qz1, qz2⟩ := heisenbergQCLM_coords (fun w ↦ Real.exp (w.ofLp 2)) y Zy
      change heisenbergMetricCLM (fun w ↦ Real.exp (w.ofLp 2)) y
        (heisenbergFCLM (fun w ↦ Real.exp (w.ofLp 2)) y (e3 0))
        (heisenbergQCLM (fun w ↦ Real.exp (w.ofLp 2)) y Zy - Zy) = _
      rw [heisenbergMetricCLM_apply, fy0, fy1, fy2]
      simp only [PiLp.sub_apply, qz0, qz1, qz2]
      simp only [Zy, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_ofLp, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      field_simp [hexp]
      ring
    have hd : HasFDerivAt (fun y : E3 ↦ 1 - Real.exp (pr3 2 y) ^ 2)
        (-((2 : ℝ) • pr3 2)) (0 : E3) := by
      have h1 : HasFDerivAt (fun y : E3 ↦ Real.exp (pr3 2 y))
          (Real.exp (pr3 2 (0 : E3)) • pr3 2) (0 : E3) :=
        (Real.hasDerivAt_exp (pr3 2 (0 : E3))).comp_hasFDerivAt (0 : E3) (pr3 2).hasFDerivAt
      have hsub := (h1.mul h1).const_sub 1
      simp_rw [← sq] at hsub
      convert hsub using 1
      ext v
      simp only [neg_apply, add_apply, smul_apply, pr3_apply, PiLp.zero_apply, Real.exp_zero,
        smul_eq_mul]
      ring
    have hstep : mvfderiv 𝓘(ℝ, E3)
        (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) (0 : E3) (X 0) =
        (-((2 : ℝ) • pr3 2)) (e3 2) :=
      (DFunLike.congr_fun mvfderiv_eq_fderiv (X 0)).trans
        ((congrArg (fun g ↦ fderiv ℝ g (0 : E3) (e3 2)) hfun).trans
          (DFunLike.congr_fun hd.fderiv (e3 2)))
    rw [hstep]
    change -((2 : ℝ) * (e3 2).ofLp 2) = -2
    rw [e3_ofLp, ite_true_of_eq rfl]
    ring
  have hN5_val : S.N5 X Y Z 0 = S.N5Paper X Y Z 0 + (-2) := by
    rw [MetricWeakParaF.N5_def, hdiff]
  have hN5_ne : S.N5 X Y Z 0 ≠ S.N5Paper X Y Z 0 := by linarith
  have hp22 := S.proposition_2_2 ((hX 0).mdifferentiableAt (by simp))
    ((hY 0).mdifferentiableAt (by simp)) ((hZ 0).mdifferentiableAt (by simp))
  have hc21 := S.corollary_2_1_covDerivF_xi hS 0 hY hZ 0
  have hp31 := S.metric_hOp_sub_hOpStar_of_isWeakAlmostParaS hS 0 hY hZ 0
  change 2 * S.metric 0 (S.covDerivF X Y 0) (Z 0) = S.N5 X Y Z 0 at hc21
  change S.metric 0 (S.hOp 0 Y 0 - S.hOpStar 0 0 (Y 0)) (Z 0) = (1 / 2 : ℝ) * S.N5 X Y Z 0 at hp31
  refine ⟨hS, hN5_ne, ?_, ?_, ?_⟩
  · intro heq; linarith
  · intro heq; change 2 * S.metric 0 (S.covDerivF X Y 0) (Z 0) = S.N5Paper X Y Z 0 at heq
    linarith
  · intro heq; change S.metric 0 (S.hOp 0 Y 0 - S.hOpStar 0 0 (Y 0)) (Z 0) =
      (1 / 2 : ℝ) * S.N5Paper X Y Z 0 at heq
    linarith

/-- **Disproof 3b (Non-tensoriality of `N5Paper`)**: On `heisenbergExp`, the uncorrected expression
`N5Paper(X', Y, Z)` fails `C^∞`-linearity in `Z`: for `φ(y) = y_0`, at `x₁ = e_2` where
`φ(x₁) = 0`, `N5Paper(e_0, e_0, φ • Z) x₁ ≠ φ(x₁) * N5Paper(e_0, e_0, Z) x₁`. -/
theorem disproof_N5Paper_non_tensorial :
    let S := heisenbergExp
    let X' : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 0
    let Y : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun _ ↦ e3 0
    let Z : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦ e3 1 - (2 * y.ofLp 0) • e3 2
    let φ : E3 → ℝ := fun y ↦ y.ofLp 0
    let x₁ : E3 := e3 2
    S.N5Paper X' Y (φ • Z) x₁ ≠ φ x₁ * S.N5Paper X' Y Z x₁ := by
  intro S X' Y Z φ x₁
  have hX' : MDiffAt (T% X') x₁ :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
  have hY : MDiffAt (T% Y) x₁ := hX'
  have hZ : MDiffAt (T% Z) x₁ :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (contDiff_const.sub ((contDiff_const.mul (pr3 0).contDiff).smul
        contDiff_const))).mdifferentiableAt (by simp)
  have hφ : MDiffAt φ x₁ := ((pr3 0).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have hφ0 : φ x₁ = 0 := by
    change (e3 2).ofLp 0 = 0
    rw [e3_ofLp, ite_false_of_ne (by decide)]
  have hN5_zero : S.N5 X' Y (φ • Z) x₁ = 0 := by
    rw [S.N5_smul_third hφ hX' hY hZ, hφ0, zero_mul]
  have hderiv : mvfderiv 𝓘(ℝ, E3)
      (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y ((φ • Z) y))) x₁ (X' x₁) =
      1 - Real.exp 1 ^ 2 := by
    have hfun : (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y ((φ • Z) y))) =
        fun y : E3 ↦ pr3 0 y * (1 - Real.exp (pr3 2 y) ^ 2) := by
      funext y
      rw [S.f_apply, S.Qtilde_apply, S.Q_apply]
      have hexp : Real.exp (y.ofLp 2) ≠ 0 := (Real.exp_pos (y.ofLp 2)).ne'
      let Zy : E3 := y.ofLp 0 • (e3 1 - (2 * y.ofLp 0) • e3 2)
      obtain ⟨fy0, fy1, fy2⟩ := heisenbergFCLM_coords (fun w ↦ Real.exp (w.ofLp 2)) y (e3 0)
      obtain ⟨qz0, qz1, qz2⟩ := heisenbergQCLM_coords (fun w ↦ Real.exp (w.ofLp 2)) y Zy
      change heisenbergMetricCLM (fun w ↦ Real.exp (w.ofLp 2)) y
        (heisenbergFCLM (fun w ↦ Real.exp (w.ofLp 2)) y (e3 0))
        (heisenbergQCLM (fun w ↦ Real.exp (w.ofLp 2)) y Zy - Zy) = _
      rw [heisenbergMetricCLM_apply, fy0, fy1, fy2]
      simp only [PiLp.sub_apply, qz0, qz1, qz2]
      dsimp [pr3]
      simp only [Zy, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_ofLp, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
      field_simp [hexp]
      ring
    have hd1 : HasFDerivAt (fun y : E3 ↦ pr3 0 y) (pr3 0) x₁ := (pr3 0).hasFDerivAt
    have hd2 : HasFDerivAt (fun y : E3 ↦ 1 - Real.exp (pr3 2 y) ^ 2)
        (-((2 * Real.exp (pr3 2 x₁) ^ 2) • pr3 2)) x₁ := by
      have h1 : HasFDerivAt (fun y : E3 ↦ Real.exp (pr3 2 y))
          (Real.exp (pr3 2 x₁) • pr3 2) x₁ :=
        (Real.hasDerivAt_exp (pr3 2 x₁)).comp_hasFDerivAt x₁ (pr3 2).hasFDerivAt
      have hsub := (h1.mul h1).const_sub 1
      simp_rw [← sq] at hsub
      convert hsub using 1
      ext v
      simp only [neg_apply, add_apply, smul_apply, pr3_apply, smul_eq_mul]
      ring
    have hstep : mvfderiv 𝓘(ℝ, E3)
        (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y ((φ • Z) y))) x₁ (X' x₁) =
        ((pr3 0 x₁) • (-((2 * Real.exp (pr3 2 x₁) ^ 2) • pr3 2)) +
          (1 - Real.exp (pr3 2 x₁) ^ 2) • pr3 0) (e3 0) :=
      (DFunLike.congr_fun mvfderiv_eq_fderiv (X' x₁)).trans
        ((congrArg (fun g ↦ fderiv ℝ g x₁ (e3 0)) hfun).trans
          (DFunLike.congr_fun (hd1.mul hd2).fderiv (e3 0)))
    rw [hstep]
    change pr3 0 x₁ * (-((2 * Real.exp (pr3 2 x₁) ^ 2) * pr3 2 (e3 0))) +
      (1 - Real.exp (pr3 2 x₁) ^ 2) * pr3 0 (e3 0) = 1 - Real.exp 1 ^ 2
    have hx1_0 : pr3 0 x₁ = 0 := by
      change (e3 2).ofLp 0 = 0; rw [e3_ofLp, ite_false_of_ne (by decide)]
    have hx1_2 : pr3 2 x₁ = 1 := by
      change (e3 2).ofLp 2 = 1; rw [e3_ofLp, ite_true_of_eq rfl]
    have he0_0 : pr3 0 (e3 0) = 1 := by
      change (e3 0).ofLp 0 = 1; rw [e3_ofLp, ite_true_of_eq rfl]
    rw [hx1_0, hx1_2, he0_0]
    ring
  intro hbad
  rw [hφ0, zero_mul] at hbad
  have hN5_eq := S.N5_def X' Y (φ • Z) x₁
  rw [hN5_zero, hbad, zero_add, hderiv] at hN5_eq
  have hexp : Real.exp 1 > 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

end Heisenberg3D

/-! ### 3. Disproof of Uncorrected Eq. `\eqref{4.NNxi}` and Theorem 5.1 (`p = 2` on Flat `ℝ⁴`) -/

section RotatedFlat4

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Standard basis vector `e_k` of `ℝ⁴`. -/
def e4 (k : Fin 4) : E4 := EuclideanSpace.basisFun (Fin 4) ℝ k
private def pr4 (k : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj k

private lemma pr4_apply (k : Fin 4) (u : E4) : pr4 k u = u.ofLp k := rfl

private lemma e4_ext {u v : E4} (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1)
    (h2 : u.ofLp 2 = v.ofLp 2) (h3 : u.ofLp 3 = v.ofLp 3) : u = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma e4_ofLp (j k : Fin 4) : (e4 j).ofLp k = if k = j then 1 else 0 :=
  euclideanBasisFun_ofLp j k

private def flat4BilinCLM : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  (pr4 0).smulRight (pr4 0) - (pr4 1).smulRight (pr4 1) +
    (pr4 2).smulRight (pr4 2) + (pr4 3).smulRight (pr4 3)

private lemma flat4BilinCLM_apply (u v : E4) :
    flat4BilinCLM u v =
      u.ofLp 0 * v.ofLp 0 - u.ofLp 1 * v.ofLp 1 +
        u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 := by
  rfl

private lemma flat4BilinCLM_isSymm : flat4BilinCLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change flat4BilinCLM u v = flat4BilinCLM v u
    simp only [flat4BilinCLM_apply]; ring⟩

private lemma flat4BilinCLM_nondegenerate : flat4BilinCLM.toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v : E4, flat4BilinCLM.toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
    have h0 : flat4BilinCLM u (e4 0) = 0 := hu (e4 0)
    have h1 : flat4BilinCLM u (e4 1) = 0 := hu (e4 1)
    have h2 : flat4BilinCLM u (e4 2) = 0 := hu (e4 2)
    have h3 : flat4BilinCLM u (e4 3) = 0 := hu (e4 3)
    simp only [flat4BilinCLM_apply, e4_ofLp, ↓reduceIte,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (0 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide] at h0 h1 h2 h3
    have hu0 : u.ofLp 0 = 0 := by linarith
    have hu1 : u.ofLp 1 = 0 := by linarith
    have hu2 : u.ofLp 2 = 0 := by linarith
    have hu3 : u.ofLp 3 = 0 := by linarith
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [flat4BilinCLM_isSymm.eq]; exact hv u⟩

private def flat4FCLM : E4 →L[ℝ] E4 :=
  (pr4 1).smulRight (e4 0) + (pr4 0).smulRight (e4 1)

private lemma flat4FCLM_coords (u : E4) :
    (flat4FCLM u).ofLp 0 = u.ofLp 1 ∧
    (flat4FCLM u).ofLp 1 = u.ofLp 0 ∧
    (flat4FCLM u).ofLp 2 = 0 ∧
    (flat4FCLM u).ofLp 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change u.ofLp 1 * (e4 0).ofLp 0 + u.ofLp 0 * (e4 1).ofLp 0 = u.ofLp 1
    rw [e4_ofLp, ite_true_of_eq rfl, e4_ofLp, ite_false_of_ne (by decide)]; ring
  · change u.ofLp 1 * (e4 0).ofLp 1 + u.ofLp 0 * (e4 1).ofLp 1 = u.ofLp 0
    rw [e4_ofLp, ite_false_of_ne (by decide), e4_ofLp, ite_true_of_eq rfl]; ring
  · change u.ofLp 1 * (e4 0).ofLp 2 + u.ofLp 0 * (e4 1).ofLp 2 = 0
    rw [e4_ofLp, ite_false_of_ne (by decide), e4_ofLp, ite_false_of_ne (by decide)]; ring
  · change u.ofLp 1 * (e4 0).ofLp 3 + u.ofLp 0 * (e4 1).ofLp 3 = 0
    rw [e4_ofLp, ite_false_of_ne (by decide), e4_ofLp, ite_false_of_ne (by decide)]; ring

private def rotXi (i : Fin 2) (x : E4) : E4 :=
  if i = 0 then Real.cos (x.ofLp 0) • e4 2 + Real.sin (x.ofLp 0) • e4 3
  else (-Real.sin (x.ofLp 0)) • e4 2 + Real.cos (x.ofLp 0) • e4 3

private def rotEta (i : Fin 2) (x : E4) : Module.Dual ℝ E4 :=
  if i = 0 then
    Real.cos (x.ofLp 0) • (pr4 2).toLinearMap + Real.sin (x.ofLp 0) • (pr4 3).toLinearMap
  else
    (-Real.sin (x.ofLp 0)) • (pr4 2).toLinearMap + Real.cos (x.ofLp 0) • (pr4 3).toLinearMap

private lemma rotEta_apply_zero (x u : E4) :
    rotEta 0 x u = Real.cos (x.ofLp 0) * u.ofLp 2 + Real.sin (x.ofLp 0) * u.ofLp 3 := rfl

private lemma rotEta_apply_one (x u : E4) :
    rotEta 1 x u = -Real.sin (x.ofLp 0) * u.ofLp 2 + Real.cos (x.ofLp 0) * u.ofLp 3 := by
  change (-Real.sin (x.ofLp 0)) * u.ofLp 2 + Real.cos (x.ofLp 0) * u.ofLp 3 = _
  ring

private lemma flat4_f_cube (u : E4) : flat4FCLM (flat4FCLM (flat4FCLM u)) = flat4FCLM u := by
  obtain ⟨f10, f11, _, _⟩ := flat4FCLM_coords u
  obtain ⟨f20, f21, _, _⟩ := flat4FCLM_coords (flat4FCLM u)
  obtain ⟨f30, f31, f32, f33⟩ := flat4FCLM_coords (flat4FCLM (flat4FCLM u))
  obtain ⟨_, _, c2, c3⟩ := flat4FCLM_coords u
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · change (flat4FCLM (flat4FCLM (flat4FCLM u))).ofLp 0 = (flat4FCLM u).ofLp 0
    rw [f30, f21, f10]
  · change (flat4FCLM (flat4FCLM (flat4FCLM u))).ofLp 1 = (flat4FCLM u).ofLp 1
    rw [f31, f20, f11]
  · change (flat4FCLM (flat4FCLM (flat4FCLM u))).ofLp 2 = (flat4FCLM u).ofLp 2
    rw [f32, c2]
  · change (flat4FCLM (flat4FCLM (flat4FCLM u))).ofLp 3 = (flat4FCLM u).ofLp 3
    rw [f33, c3]

private lemma flat4_f_sq (x u : E4) :
    flat4FCLM (flat4FCLM u) = u - ∑ i : Fin 2, rotEta i x u • rotXi i x := by
  have htrig := Real.cos_sq_add_sin_sq (x.ofLp 0)
  obtain ⟨f10, f11, _, _⟩ := flat4FCLM_coords u
  obtain ⟨f20, f21, f22, f23⟩ := flat4FCLM_coords (flat4FCLM u)
  rw [Fin.sum_univ_two, rotEta_apply_zero, rotEta_apply_one]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · change (flat4FCLM (flat4FCLM u)).ofLp 0 = (u - _).ofLp 0
    rw [f20, f11, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [rotXi, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide]
    ring
  · change (flat4FCLM (flat4FCLM u)).ofLp 1 = (u - _).ofLp 1
    rw [f21, f10, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [rotXi, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (1 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 3 by decide]
    ring
  · change (flat4FCLM (flat4FCLM u)).ofLp 2 = (u - _).ofLp 2
    rw [f22, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [rotXi, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (2 : Fin 4) ≠ 3 by decide]
    linear_combination u.ofLp 2 * htrig
  · change (flat4FCLM (flat4FCLM u)).ofLp 3 = (u - _).ofLp 3
    rw [f23, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [rotXi, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (3 : Fin 4) ≠ 2 by decide]
    linear_combination u.ofLp 3 * htrig

private lemma flat4_η_ξ (x : E4) :
    ∀ i j : Fin 2, rotEta i x (rotXi j x) = if i = j then 1 else 0 := by
  have htrig := Real.cos_sq_add_sin_sq (x.ofLp 0)
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [ite_true_of_eq rfl, rotEta_apply_zero]
    simp only [rotXi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e4_ofLp,
      show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide]
    linear_combination htrig
  · rw [ite_false_of_ne (by decide), rotEta_apply_zero]
    simp only [rotXi, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 2 by decide]
    ring
  · rw [ite_false_of_ne (by decide), rotEta_apply_one]
    simp only [rotXi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e4_ofLp,
      show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide]
    ring
  · rw [ite_true_of_eq rfl, rotEta_apply_one]
    simp only [rotXi, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 2 by decide]
    linear_combination htrig

private lemma flat4_metric_f_f (x u v : E4) :
    flat4BilinCLM (flat4FCLM u) (flat4FCLM v) =
      -flat4BilinCLM u v + ∑ i : Fin 2, rotEta i x u * rotEta i x v := by
  have htrig := Real.cos_sq_add_sin_sq (x.ofLp 0)
  obtain ⟨fu0, fu1, fu2, fu3⟩ := flat4FCLM_coords u
  obtain ⟨fv0, fv1, fv2, fv3⟩ := flat4FCLM_coords v
  rw [Fin.sum_univ_two, flat4BilinCLM_apply, flat4BilinCLM_apply, fu0, fu1, fu2, fu3,
    fv0, fv1, fv2, fv3, rotEta_apply_zero, rotEta_apply_zero, rotEta_apply_one, rotEta_apply_one]
  linear_combination -(u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3) * htrig

/-- Smooth metric weak para-`f`-structure of corank `p = 2` on flat `ℝ⁴` with constant `f`,
`Q = id`, and `x_0`-rotated characteristic frame `ξ_0, ξ_1`. -/
def rotatedFlat4 : MetricWeakParaF 𝓘(ℝ, E4) E4 2 where
  metric := constNondegenerateMetric flat4BilinCLM flat4BilinCLM_isSymm flat4BilinCLM_nondegenerate
  fCLM _ := flat4FCLM
  QCLM _ := ContinuousLinearMap.id ℝ E4
  ξ := rotXi
  η := rotEta
  contMDiff_f := contMDiff_const_endSection flat4FCLM
  contMDiff_Q := contMDiff_const_endSection (ContinuousLinearMap.id ℝ E4)
  contMDiff_ξ := Fin.forall_fin_two.mpr
    ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (((Real.contDiff_cos.comp (pr4 0).contDiff).smul contDiff_const).add
        ((Real.contDiff_sin.comp (pr4 0).contDiff).smul contDiff_const)),
     (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      (((Real.contDiff_sin.comp (pr4 0).contDiff).neg.smul contDiff_const).add
        ((Real.contDiff_cos.comp (pr4 0).contDiff).smul contDiff_const))⟩
  Q_bijective _ := Function.bijective_id
  f_cube _ u := flat4_f_cube u
  Q_ker _ _ _ := rfl
  f_sq x u := flat4_f_sq x u
  η_ξ x i j := flat4_η_ξ x i j
  metric_f_f x u v := by
    simp only [constNondegenerateMetric_apply]
    exact flat4_metric_f_f x u v

/-- **Disproof 5 (Uncorrected eq. `\eqref{4.NNxi}` and Theorem 5.1, `main.tex:285, 1102-1104`)**:
On `rotatedFlat4` (`p = 2` on flat `ℝ⁴`), `∇f = 0` (`IsParallelF`) and `[ξ_i, ξ_j] = 0` (hence
`[ξ_i, ξ_j]^⊥ = 0`, `\eqref{E-xi31}`), YET:
1. Uncorrected `\eqref{4.NNxi}` fails:
   `[f, f](X, ξ_0) ≠ f((∇_{ξ_0} f) X) + ∇_{f X} ξ_0 - f(∇_X ξ_0)`
   at `x = 0` for `X = e_1`.
2. Uncorrected Theorem 5.1 fails: `¬ rotatedFlat4.IsClosedEta`, `¬ rotatedFlat4.IsNormal`, and
   `¬ rotatedFlat4.IsWeakParaC`. -/
theorem disproof_eq_4_NNxi_and_theorem_5_1 :
    rotatedFlat4.IsParallelF ∧
    (∀ (i j : Fin 2) (x : E4),
      rotatedFlat4.vertProj x (mlieBracket 𝓘(ℝ, E4) (rotatedFlat4.ξ i) (rotatedFlat4.ξ j) x) =
        0) ∧
    (∃ (X : Π y : E4, TangentSpace 𝓘(ℝ, E4) y), CMDiff ∞ (T% X) ∧
      rotatedFlat4.nijenhuis X (rotatedFlat4.ξ 0) 0 ≠
        rotatedFlat4.f 0 (rotatedFlat4.covDerivF (rotatedFlat4.ξ 0) X 0) +
          rotatedFlat4.cov (rotatedFlat4.ξ 0) 0 (rotatedFlat4.f 0 (X 0)) -
          rotatedFlat4.f 0 (rotatedFlat4.cov (rotatedFlat4.ξ 0) 0 (X 0))) ∧
    ¬ rotatedFlat4.IsClosedEta ∧
    ¬ rotatedFlat4.IsNormal ∧
    ¬ rotatedFlat4.IsWeakParaC := by
  have hpar : rotatedFlat4.IsParallelF := by
    rw [rotatedFlat4.isParallelF_def]
    intro X Y _ hY x
    have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
    have hfYat : MDiffAt (T% fun y ↦ rotatedFlat4.f y (Y y)) x :=
      rotatedFlat4.mdifferentiableAt_f_apply hYat
    have hdY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hYat
    let Xx : E4 := X x
    have h1 : rotatedFlat4.cov (fun y ↦ rotatedFlat4.f y (Y y)) x (X x) =
        fderiv ℝ (fun y : E4 ↦ flat4FCLM (Y y)) x Xx := by
      rw [MetricWeakParaF.cov_def]
      have hcov := leviCivitaConnection_const_metric_eq_fderiv flat4BilinCLM
        rotatedFlat4.metric (constNondegenerateMetric_apply _ _ _) hfYat (X x)
      have hfeq : (fun y : E4 ↦ (rotatedFlat4.f y (Y y) : E4)) = fun y ↦ flat4FCLM (Y y) :=
        funext fun y ↦ rotatedFlat4.f_apply y (Y y)
      exact hcov.trans (congrArg (fun g ↦ fderiv ℝ g x Xx) hfeq)
    have h2 : rotatedFlat4.f x (rotatedFlat4.cov Y x (X x)) = flat4FCLM (fderiv ℝ Y x Xx) := by
      rw [rotatedFlat4.f_apply, MetricWeakParaF.cov_def]
      exact congrArg flat4FCLM
        (leviCivitaConnection_const_metric_eq_fderiv flat4BilinCLM
          rotatedFlat4.metric (constNondegenerateMetric_apply _ _ _) hYat (X x))
    have hfderiv : fderiv ℝ (fun y : E4 ↦ flat4FCLM (Y y)) x Xx = flat4FCLM (fderiv ℝ Y x Xx) :=
      DFunLike.congr_fun (flat4FCLM.hasFDerivAt.comp x hdY.hasFDerivAt).fderiv Xx
    exact (rotatedFlat4.covDerivF_def X Y x).trans
      (sub_eq_zero.mpr (h1.trans (hfderiv.trans h2.symm)))
  have hfderiv_xi0 : ∀ x : E4,
      fderiv ℝ (fun y : E4 ↦ rotXi 0 y) x =
        ((-Real.sin (x.ofLp 0)) • pr4 0).smulRight (e4 2) +
          (Real.cos (x.ofLp 0) • pr4 0).smulRight (e4 3) := fun x ↦ by
    have hd : HasFDerivAt (fun y : E4 ↦ Real.cos (pr4 0 y) • e4 2 + Real.sin (pr4 0 y) • e4 3)
        (((-Real.sin (pr4 0 x)) • pr4 0).smulRight (e4 2) +
          (Real.cos (pr4 0 x) • pr4 0).smulRight (e4 3)) x :=
      (((Real.hasDerivAt_cos (pr4 0 x)).comp_hasFDerivAt x (pr4 0).hasFDerivAt).smul_const
        (e4 2)).add
      (((Real.hasDerivAt_sin (pr4 0 x)).comp_hasFDerivAt x (pr4 0).hasFDerivAt).smul_const (e4 3))
    exact hd.fderiv
  have hfderiv_xi1 : ∀ x : E4,
      fderiv ℝ (fun y : E4 ↦ rotXi 1 y) x =
        ((-Real.cos (x.ofLp 0)) • pr4 0).smulRight (e4 2) +
          ((-Real.sin (x.ofLp 0)) • pr4 0).smulRight (e4 3) := fun x ↦ by
    have hd : HasFDerivAt (fun y : E4 ↦ (-Real.sin (pr4 0 y)) • e4 2 + Real.cos (pr4 0 y) • e4 3)
        (((-Real.cos (pr4 0 x)) • pr4 0).smulRight (e4 2) +
          ((-Real.sin (pr4 0 x)) • pr4 0).smulRight (e4 3)) x := by
      have h1 := ((Real.hasDerivAt_sin (pr4 0 x)).comp_hasFDerivAt x
        (pr4 0).hasFDerivAt).neg.smul_const (e4 2)
      have h2 := ((Real.hasDerivAt_cos (pr4 0 x)).comp_hasFDerivAt x
        (pr4 0).hasFDerivAt).smul_const (e4 3)
      convert h1.add h2 using 1
      · rfl
      · rw [neg_smul]
    exact hd.fderiv
  have hxi_0_coord : ∀ (i : Fin 2) (x : E4), (rotXi i x).ofLp 0 = 0 := by
    refine Fin.forall_fin_two.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [rotXi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e4_ofLp,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide]
      ring
    · simp only [rotXi, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, e4_ofLp, show (0 : Fin 4) ≠ 2 by decide,
        show (0 : Fin 4) ≠ 3 by decide]
      ring
  have hbr_zero : ∀ (i j : Fin 2) (x : E4),
      mlieBracket 𝓘(ℝ, E4) (rotatedFlat4.ξ i) (rotatedFlat4.ξ j) x = 0 := by
    have hstep : ∀ (i j : Fin 2) (x : E4),
        (mlieBracket 𝓘(ℝ, E4) (rotatedFlat4.ξ i) (rotatedFlat4.ξ j) x : E4) =
          fderiv ℝ (fun y : E4 ↦ rotXi j y) x (rotXi i x) -
            fderiv ℝ (fun y : E4 ↦ rotXi i y) x (rotXi j x) :=
      fun _ _ x ↦ congrFun mlieBracket_eq_lieBracket x
    refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
       Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    { intro x
      rw [hstep]
      simp [hfderiv_xi0, hfderiv_xi1, pr4, hxi_0_coord]
      rfl }
  have hbr_vert : ∀ (i j : Fin 2) (x : E4),
      rotatedFlat4.vertProj x (mlieBracket 𝓘(ℝ, E4) (rotatedFlat4.ξ i) (rotatedFlat4.ξ j) x) = 0 :=
    fun i j x ↦ by rw [hbr_zero, map_zero]
  have hcov_val : ∀ v : E4,
      (rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4) (v : TangentSpace 𝓘(ℝ, E4) (0 : E4)) : E4) =
        v.ofLp 0 • e4 3 := fun v ↦ by
    rw [MetricWeakParaF.cov_def]
    have hc := leviCivitaConnection_const_metric_eq_fderiv flat4BilinCLM
      rotatedFlat4.metric (constNondegenerateMetric_apply _ _ _)
      (rotatedFlat4.mdifferentiableAt_ξ 0 (0 : E4)) (v : TangentSpace 𝓘(ℝ, E4) (0 : E4))
    have hstep := hc.trans (DFunLike.congr_fun (hfderiv_xi0 0) v)
    rw [hstep]
    change (-Real.sin ((0 : E4).ofLp 0) * pr4 0 v) • e4 2 +
      (Real.cos ((0 : E4).ofLp 0) * pr4 0 v) • e4 3 = v.ofLp 0 • e4 3
    rw [PiLp.zero_apply, Real.sin_zero, Real.cos_zero, pr4_apply, neg_zero, zero_mul, zero_smul,
      zero_add, one_mul]
  have h4NNxi_false : ∃ (X : Π y : E4, TangentSpace 𝓘(ℝ, E4) y), CMDiff ∞ (T% X) ∧
      rotatedFlat4.nijenhuis X (rotatedFlat4.ξ 0) 0 ≠
        rotatedFlat4.f 0 (rotatedFlat4.covDerivF (rotatedFlat4.ξ 0) X 0) +
          rotatedFlat4.cov (rotatedFlat4.ξ 0) 0 (rotatedFlat4.f 0 (X 0)) -
          rotatedFlat4.f 0 (rotatedFlat4.cov (rotatedFlat4.ξ 0) 0 (X 0)) := by
    let X : Π y : E4, TangentSpace 𝓘(ℝ, E4) y := fun _ ↦ e4 1
    have hX : CMDiff ∞ (T% X) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
    refine ⟨X, hX, fun hbad ↦ ?_⟩
    rw [rotatedFlat4.nijenhuis_eq_zero_of_isParallelF hpar hX (rotatedFlat4.contMDiff_ξ 0) 0,
      rotatedFlat4.isParallelF_def.mp hpar (rotatedFlat4.contMDiff_ξ 0) hX 0, map_zero,
      zero_add] at hbad
    have hfX : rotatedFlat4.f (0 : E4) (X 0) = (e4 0 : TangentSpace 𝓘(ℝ, E4) (0 : E4)) := by
      have hf0 : (rotatedFlat4.f 0 (X 0) : E4) = flat4FCLM (e4 1) := rotatedFlat4.f_apply 0 (X 0)
      have heq : flat4FCLM (e4 1) = e4 0 := by
        obtain ⟨c0, c1, c2, c3⟩ := flat4FCLM_coords (e4 1)
        refine e4_ext ?_ ?_ ?_ ?_
        · rw [c0, e4_ofLp, ite_true_of_eq rfl, e4_ofLp, ite_true_of_eq rfl]
        · rw [c1, e4_ofLp, ite_false_of_ne (by decide), e4_ofLp, ite_false_of_ne (by decide)]
        · rw [c2, e4_ofLp, ite_false_of_ne (by decide)]
        · rw [c3, e4_ofLp, ite_false_of_ne (by decide)]
      exact hf0.trans heq
    have hc_e0 : (rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4)
        (e4 0 : TangentSpace 𝓘(ℝ, E4) (0 : E4)) : E4) = e4 3 := by
      rw [hcov_val (e4 0), e4_ofLp, ite_true_of_eq rfl, one_smul]
    have hc_e1 : rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4) (X 0) = 0 := by
      change (rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4)
        ((e4 1 : E4) : TangentSpace 𝓘(ℝ, E4) (0 : E4)) : E4) = 0
      rw [hcov_val (e4 1), e4_ofLp, ite_false_of_ne (by decide), zero_smul]; rfl
    rw [hfX, hc_e1, map_zero, sub_zero] at hbad
    have hbad' : (0 : E4) = e4 3 := hbad.trans hc_e0
    have h3 := congrArg (fun w : E4 ↦ w.ofLp 3) hbad'
    rw [PiLp.zero_apply, e4_ofLp, ite_true_of_eq rfl] at h3
    norm_num at h3
  have hdEta_ne : rotatedFlat4.dEta 0 (fun _ ↦ e4 0) (fun _ ↦ e4 3) 0 ≠ 0 := by
    let U : Π y : E4, TangentSpace 𝓘(ℝ, E4) y := fun _ ↦ e4 0
    let V : Π y : E4, TangentSpace 𝓘(ℝ, E4) y := fun _ ↦ e4 3
    have hUat : MDiffAt (T% U) 0 :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    have hVat : MDiffAt (T% V) 0 :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    have h2 := rotatedFlat4.two_mul_dEta_eq_cov 0 hUat hVat
    have hcU : rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4) (U 0) =
        (e4 3 : TangentSpace 𝓘(ℝ, E4) (0 : E4)) := by
      change (rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4)
        ((e4 0 : E4) : TangentSpace 𝓘(ℝ, E4) (0 : E4)) : E4) = e4 3
      rw [hcov_val (e4 0), e4_ofLp, ite_true_of_eq rfl, one_smul]
    have hcV : rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4) (V 0) = 0 := by
      change (rotatedFlat4.cov (rotatedFlat4.ξ 0) (0 : E4)
        ((e4 3 : E4) : TangentSpace 𝓘(ℝ, E4) (0 : E4)) : E4) = 0
      rw [hcov_val (e4 3), e4_ofLp, ite_false_of_ne (by decide), zero_smul]; rfl
    rw [hcU, hcV, map_zero, zero_apply, sub_zero] at h2
    have hm : rotatedFlat4.metric (0 : E4) (e4 3 : TangentSpace 𝓘(ℝ, E4) (0 : E4)) (V 0) = 1 := by
      have hm1 : rotatedFlat4.metric (0 : E4) (e4 3 : TangentSpace 𝓘(ℝ, E4) (0 : E4)) (V 0) =
          flat4BilinCLM (e4 3) (e4 3) :=
        constNondegenerateMetric_apply _ _ _ (0 : E4) _ _
      rw [hm1, flat4BilinCLM_apply]
      simp only [e4_ofLp, ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
      ring
    rw [hm] at h2
    intro h0; rw [h0] at h2; norm_num at h2
  have hnotCE : ¬ rotatedFlat4.IsClosedEta := fun hCE ↦
    hdEta_ne (rotatedFlat4.isClosedEta_def.mp hCE 0
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const) 0)
  have hnotN : ¬ rotatedFlat4.IsNormal := fun hN ↦
    hnotCE (rotatedFlat4.isWeakAlmostParaC_iff.mp
      (rotatedFlat4.isWeakParaC_iff.mp (rotatedFlat4.corollary_5_1 hN hpar).1).2).2
  have hnotWC : ¬ rotatedFlat4.IsWeakParaC := fun hWC ↦
    hnotN (rotatedFlat4.isWeakParaC_iff.mp hWC).1
  exact ⟨hpar, hbr_vert, h4NNxi_false, hnotCE, hnotN, hnotWC⟩

end RotatedFlat4

end Papers.arxiv_2306_03062
