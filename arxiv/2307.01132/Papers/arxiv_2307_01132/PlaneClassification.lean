module

public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.JordanBlock
public import Papers.arxiv_2307_01132.MainTheorem
public import Papers.arxiv_2307_01132.PlaneCases
public import Papers.arxiv_2307_01132.PlaneOperators
public import PaperLib.Probability.Distributions.CramerDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Basis-Free Spectral Classification of Heyde's Characterization Theorem in `ℝ²`

This module combines the normal-form operators (`PlaneOperators.lean`) and case-by-case analyses
(`PlaneCases.lean`) to prove the basis-free spectral classification of distributions `μ₁, μ₂` on
`ℝ²` (`EuclideanSpace ℝ (Fin 2)`) satisfying Heyde's conditional symmetry condition for
`L₂ = ξ₁ + α ξ₂` given `L₁ = ξ₁ + ξ₂`, following G.M. Feldman, *On a characterization theorem in
the space `ℝⁿ`* (`arXiv:2307.01132`, Section 2, pp. 13–15):

* `exists_real_normal_form_two`: every invertible
  `α : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`
  is conjugate to a distinct-eigenvalue diagonal matrix `diag(d₀, d₁)`, a Jordan block
  `[[lam₀, 1], [0, lam₀]]`, a scalar `lam₀ • 1`, or a rotation-scaling `[[x₀, y₀], [-y₀, x₀]]`.
* `plane_spectral_classification`: complete basis-free classification of `(P.map ξ₁, P.map ξ₂)`
  across all five regimes of Feldman's `ℝ²` analysis (`main.tex:494-554`).
* `exists_plane_case1A_nondegenerate_witness`: concrete non-Gaussian, non-Dirac witness in Case 1A
  (`α = diag(-1, -2)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma diagEquiv₂_apply_coord (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (diagEquiv₂ d₀ d₁ hd₀ hd₁ x) i = if i = 0 then d₀ * x 0 else d₁ * x 1 := by
  fin_cases i <;> rfl

private lemma jordanEquiv₂_apply_coord (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (jordanEquiv₂ lam₀ hlam₀ x) i = if i = 0 then lam₀ * x 0 + x 1 else lam₀ * x 1 := by
  fin_cases i <;> rfl

private lemma rotScaleEquiv₂_apply_coord (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (rotScaleEquiv₂ x₀ y₀ hy₀ x) i =
      if i = 0 then x₀ * x 0 + y₀ * x 1 else -y₀ * x 0 + x₀ * x 1 := by
  fin_cases i <;> rfl

private lemma jordanNegOneEquiv_apply_coord (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (jordanNegOneEquiv n x) i =
      if h : (i : ℕ) + 1 < n then -x i + x ⟨(i : ℕ) + 1, h⟩ else -x i := rfl

section BasisFreeClassification

private noncomputable def basisEquiv₂
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let d : ℝ := v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0
  let fwd : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun c ↦ vec₂ (c 0 * v₀ 0 + c 1 * v₁ 0) (c 0 * v₀ 1 + c 1 * v₁ 1)
      map_add' := fun x y ↦ ext_fin2 (by simp; ring) (by simp; ring)
      map_smul' := fun r x ↦ ext_fin2 (by simp; ring) (by simp; ring) }
  let inv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦
        vec₂ ((v₁ 1 * x 0 - v₁ 0 * x 1) / d) ((-v₀ 1 * x 0 + v₀ 0 * x 1) / d)
      map_add' := fun x y ↦ ext_fin2
        (by simp; field_simp [hdet]; ring) (by simp; field_simp [hdet]; ring)
      map_smul' := fun r x ↦ ext_fin2 (by simp; ring) (by simp; ring) }
  have hd_rev : v₁ 1 * v₀ 0 - v₁ 0 * v₀ 1 ≠ 0 := fun h ↦ hdet (by linarith)
  LinearEquiv.ofLinearMap fwd inv
    (by ext x i; fin_cases i <;> dsimp [fwd, inv, d] <;> field_simp [hd_rev] <;> ring)
    (by ext x i; fin_cases i <;> dsimp [fwd, inv, d] <;> field_simp [hd_rev] <;> ring)

private lemma basisEquiv₂_apply_basisE₀
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    basisEquiv₂ v₀ v₁ hdet basisE₀ = v₀ :=
  ext_fin2
    (by change basisE₀ 0 * v₀ 0 + basisE₀ 1 * v₁ 0 = v₀ 0; simp)
    (by change basisE₀ 0 * v₀ 1 + basisE₀ 1 * v₁ 1 = v₀ 1; simp)

private lemma basisEquiv₂_apply_basisE₁
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    basisEquiv₂ v₀ v₁ hdet basisE₁ = v₁ :=
  ext_fin2
    (by change basisE₁ 0 * v₀ 0 + basisE₁ 1 * v₁ 0 = v₁ 0; simp)
    (by change basisE₁ 0 * v₀ 1 + basisE₁ 1 * v₁ 1 = v₁ 1; simp)

private lemma basisEquiv₂_apply_expand
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0)
    (c : EuclideanSpace ℝ (Fin 2)) :
    basisEquiv₂ v₀ v₁ hdet c = c 0 • v₀ + c 1 • v₁ :=
  ext_fin2
    (by change c 0 * v₀ 0 + c 1 * v₁ 0 = (c 0 • v₀ + c 1 • v₁) 0; simp)
    (by change c 0 * v₀ 1 + c 1 * v₁ 1 = (c 0 • v₀ + c 1 • v₁) 1; simp)

private lemma conj_basisEquiv₂_eq
    (α : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v₀ v₁ : EuclideanSpace ℝ (Fin 2)) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0)
    (β : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h0 : α v₀ = (β basisE₀) 0 • v₀ + (β basisE₀) 1 • v₁)
    (h1 : α v₁ = (β basisE₁) 0 • v₀ + (β basisE₁) 1 • v₁) :
    (basisEquiv₂ v₀ v₁ hdet).trans (α.trans (basisEquiv₂ v₀ v₁ hdet).symm) = β := by
  ext c : 1
  apply (basisEquiv₂ v₀ v₁ hdet).injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hc : c = c 0 • basisE₀ + c 1 • basisE₁ := by rw [← vec₂_eq_smul_add_smul, ← eq_vec₂]
  rw [basisEquiv₂_apply_expand, map_add, map_smul, map_smul, h0, h1]
  conv_rhs => rw [hc, map_add, map_smul, map_smul, basisEquiv₂_apply_expand]
  ext i; fin_cases i <;> simp <;> ring

/-- **Real normal-form similarity in `ℝ²`.** Every invertible real linear operator `α` on
`EuclideanSpace ℝ (Fin 2)` is conjugate via a linear equivalence `P_bas` to either a diagonal
operator `diag(d₀, d₁)` with `d₀ ≠ d₁` (`d₀, d₁ ≠ 0`), a Jordan block `[[lam₀, 1], [0, lam₀]]`
(`lam₀ ≠ 0`), a scalar operator `lam₀ • 1` (`lam₀ ≠ 0`), or a rotation-scaling operator
`[[x₀, y₀], [-y₀, x₀]]` with `y₀ ≠ 0`. -/
theorem exists_real_normal_form_two
    (α : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ P_bas : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      let α' := P_bas.trans (α.trans P_bas.symm)
      (∃ (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0), d₀ ≠ d₁ ∧ α' = diagEquiv₂ d₀ d₁ hd₀ hd₁) ∨
      (∃ (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0), α' = jordanEquiv₂ lam₀ hlam₀) ∨
      (∃ (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0), α' = diagEquiv₂ lam₀ lam₀ hlam₀ hlam₀) ∨
      (∃ (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0), α' = rotScaleEquiv₂ x₀ y₀ hy₀) := by
  let p : ℝ := (α basisE₀) 0
  let q : ℝ := (α basisE₀) 1
  let r : ℝ := (α basisE₁) 0
  let s : ℝ := (α basisE₁) 1
  have hα_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      α x = vec₂ (p * x 0 + r * x 1) (q * x 0 + s * x 1) := fun x ↦ by
    have hx : x = x 0 • basisE₀ + x 1 • basisE₁ := by rw [← vec₂_eq_smul_add_smul, ← eq_vec₂]
    rw [hx, map_add, map_smul, map_smul]
    exact ext_fin2 (by simp [p, r]; ring) (by simp [q, s]; ring)
  let tr : ℝ := p + s
  let det : ℝ := p * s - q * r
  have hdet_ne : det ≠ 0 := by
    intro hdet0
    by_cases hpq : p = 0 ∧ q = 0
    · have h0 : α basisE₀ = 0 := by
        rw [hα_apply]; exact ext_fin2 (by simp [hpq.1]) (by simp [hpq.2])
      have hb0 := α.injective (h0.trans (map_zero α).symm)
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb0; simp at h1
    · rcases not_and_or.mp hpq with hp | hq
      · have h0 : α (vec₂ (-r) p) = 0 := by
          rw [hα_apply]; refine ext_fin2 (by simp; ring)
            (by simp; linarith [show p * s - q * r = 0 from hdet0])
        have hv0 := α.injective (h0.trans (map_zero α).symm)
        have h1 : p = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv0
        exact hp h1
      · have h0 : α (vec₂ (-s) q) = 0 := by
          rw [hα_apply]; refine ext_fin2
            (by simp; linarith [show p * s - q * r = 0 from hdet0]) (by simp; ring)
        have hv0 := α.injective (h0.trans (map_zero α).symm)
        have h1 : q = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv0
        exact hq h1
  let Δ : ℝ := tr ^ 2 - 4 * det
  have hΔ_id : Δ = (p - s) ^ 2 + 4 * q * r := by dsimp [Δ, tr, det]; ring
  rcases lt_trichotomy 0 Δ with hΔ_pos | hΔ_zero | hΔ_neg
  · let d : ℝ := Real.sqrt Δ
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ_pos
    have hd_sq : d ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    let lam₁ : ℝ := (tr - d) / 2
    let lam₂ : ℝ := (tr + d) / 2
    have hlam_ne : lam₁ ≠ lam₂ := by dsimp [lam₁, lam₂]; linarith
    have hlam_prod : lam₁ * lam₂ = det := by
      dsimp [lam₁, lam₂]; nlinarith [show (tr - d) * (tr + d) = tr ^ 2 - d ^ 2 by ring, hd_sq]
    have hlam₁_ne : lam₁ ≠ 0 := fun h ↦ hdet_ne (by rw [← hlam_prod, h, zero_mul])
    have hlam₂_ne : lam₂ ≠ 0 := fun h ↦ hdet_ne (by rw [← hlam_prod, h, mul_zero])
    by_cases hq : q = 0
    · have hps : p ≠ s := fun h ↦ by rw [hΔ_id, h, hq] at hΔ_pos; norm_num at hΔ_pos
      have hp_ne : p ≠ 0 := fun h ↦ hdet_ne (by dsimp [det]; rw [h, hq]; ring)
      have hs_ne : s ≠ 0 := fun h ↦ hdet_ne (by dsimp [det]; rw [h, hq]; ring)
      let v₀ := basisE₀
      let v₁ := vec₂ r (s - p)
      have hv_det : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by
        simp only [v₀, v₁, basisE₀_zero, basisE₀_one, vec₂_zero, vec₂_one,
          one_mul, zero_mul, sub_zero]
        exact sub_ne_zero.mpr (Ne.symm hps)
      refine ⟨basisEquiv₂ v₀ v₁ hv_det, Or.inl ⟨p, s, hp_ne, hs_ne, hps, ?_⟩⟩
      refine conj_basisEquiv₂_eq α v₀ v₁ hv_det (diagEquiv₂ p s hp_ne hs_ne) ?_ ?_
      · rw [hα_apply]; exact ext_fin2
          (by simp [v₀, v₁, diagEquiv₂_apply_coord])
          (by simp [v₀, v₁, diagEquiv₂_apply_coord, hq])
      · rw [hα_apply]; exact ext_fin2
          (by simp [v₀, v₁, diagEquiv₂_apply_coord]; ring)
          (by simp [v₀, v₁, diagEquiv₂_apply_coord, hq])
    · let v₀ := vec₂ (lam₁ - s) q
      let v₁ := vec₂ (lam₂ - s) q
      have hv_det : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by
        simp only [v₀, v₁, vec₂_zero, vec₂_one]
        have hfac : (lam₁ - s) * q - q * (lam₂ - s) = (lam₁ - lam₂) * q := by ring
        rw [hfac]; exact mul_ne_zero (sub_ne_zero.mpr hlam_ne) hq
      have hchar : ∀ lam : ℝ, (lam = lam₁ ∨ lam = lam₂) → (p - lam) * (s - lam) = q * r := by
        intro lam hlam
        have hquad : lam ^ 2 - tr * lam + det = 0 := by
          rcases hlam with rfl | rfl <;> [dsimp [lam₁, tr]; dsimp [lam₂, tr]] <;> nlinarith [hd_sq]
        dsimp [tr, det] at hquad; linarith
      refine ⟨basisEquiv₂ v₀ v₁ hv_det, Or.inl ⟨lam₁, lam₂, hlam₁_ne, hlam₂_ne, hlam_ne, ?_⟩⟩
      refine conj_basisEquiv₂_eq α v₀ v₁ hv_det (diagEquiv₂ lam₁ lam₂ hlam₁_ne hlam₂_ne) ?_ ?_
      · rw [hα_apply]; exact ext_fin2
          (by simp [v₀, v₁, diagEquiv₂_apply_coord]; linarith [hchar lam₁ (Or.inl rfl)])
          (by simp [v₀, v₁, diagEquiv₂_apply_coord]; ring)
      · rw [hα_apply]; exact ext_fin2
          (by simp [v₀, v₁, diagEquiv₂_apply_coord]; linarith [hchar lam₂ (Or.inr rfl)])
          (by simp [v₀, v₁, diagEquiv₂_apply_coord]; ring)
  · let lam₀ : ℝ := tr / 2
    have hlam₀_sq : lam₀ ^ 2 = det := by dsimp [lam₀]; nlinarith [show Δ = 0 from hΔ_zero.symm]
    have hlam₀_ne : lam₀ ≠ 0 := fun h ↦ hdet_ne (by rw [← hlam₀_sq, h]; norm_num)
    by_cases hscalar : p = lam₀ ∧ s = lam₀ ∧ q = 0 ∧ r = 0
    · refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)),
        Or.inr (Or.inr (Or.inl ⟨lam₀, hlam₀_ne, ?_⟩))⟩
      ext x i; fin_cases i <;>
        simp [hα_apply, diagEquiv₂_apply_coord,
          hscalar.1, hscalar.2.1, hscalar.2.2.1, hscalar.2.2.2]
    · have hquad_zero : (p - lam₀) * (s - lam₀) - q * r = 0 := by
        dsimp [lam₀, tr, det] at hΔ_zero ⊢; linarith
      have htrace_zero : (p - lam₀) + (s - lam₀) = 0 := by dsimp [lam₀, tr]; ring
      let N : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        α.toLinearMap - lam₀ • LinearMap.id
      have hN_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
          N x = vec₂ ((p - lam₀) * x 0 + r * x 1) (q * x 0 + (s - lam₀) * x 1) := fun x ↦ by
        simp only [N, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
          LinearMap.id_apply, hα_apply]
        exact ext_fin2 (by simp; ring) (by simp; ring)
      have hN_sq : ∀ x : EuclideanSpace ℝ (Fin 2), N (N x) = 0 := fun x ↦ by
        rw [hN_apply, hN_apply]; refine ext_fin2 ?_ ?_
        · simp only [vec₂_zero, vec₂_one, PiLp.zero_apply]
          calc (p - lam₀) * ((p - lam₀) * x 0 + r * x 1) + r * (q * x 0 + (s - lam₀) * x 1)
              = (x 0 * (p - lam₀) + x 1 * r) * ((p - lam₀) + (s - lam₀)) -
                  x 0 * ((p - lam₀) * (s - lam₀) - q * r) := by ring
            _ = 0 := by rw [hquad_zero, htrace_zero]; ring
        · simp only [vec₂_zero, vec₂_one, PiLp.zero_apply]
          calc q * ((p - lam₀) * x 0 + r * x 1) + (s - lam₀) * (q * x 0 + (s - lam₀) * x 1)
              = (x 0 * q + x 1 * (s - lam₀)) * ((p - lam₀) + (s - lam₀)) -
                  x 1 * ((p - lam₀) * (s - lam₀) - q * r) := by ring
            _ = 0 := by rw [hquad_zero, htrace_zero]; ring
      have hexists_w : ∃ w : EuclideanSpace ℝ (Fin 2), N w ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 := hall basisE₀; have h1 := hall basisE₁
        rw [hN_apply] at h0 h1
        have hp0 : p = lam₀ := sub_eq_zero.mp (by simpa using congrArg (fun v ↦ v 0) h0)
        have hq0 : q = 0 := by simpa using congrArg (fun v ↦ v 1) h0
        have hr0 : r = 0 := by simpa using congrArg (fun v ↦ v 0) h1
        have hs0 : s = lam₀ := sub_eq_zero.mp (by simpa using congrArg (fun v ↦ v 1) h1)
        exact hscalar ⟨hp0, hs0, hq0, hr0⟩
      obtain ⟨w, hw⟩ := hexists_w
      let v₀ := N w
      let v₁ := w
      have hv_det : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by
        intro hdet0
        have hcol : ∃ c : ℝ, v₀ = c • v₁ := by
          by_cases hv1 : v₁ 1 = 0
          · have hv0 : v₁ 0 ≠ 0 := fun h0 ↦ hw (by
              have hw0 : v₁ = 0 := ext_fin2 h0 hv1
              dsimp [v₀, v₁] at hw0 ⊢; rw [hw0, map_zero])
            have hv01 : v₀ 1 = 0 := by
              rw [hv1, mul_zero, zero_sub, neg_eq_zero] at hdet0
              exact (mul_eq_zero.mp hdet0).resolve_right hv0
            refine ⟨v₀ 0 / v₁ 0, ext_fin2 ?_ ?_⟩
            · simp [div_mul_cancel₀ _ hv0]
            · simp [hv1, hv01]
          · refine ⟨v₀ 1 / v₁ 1, ext_fin2 ?_ ?_⟩
            · simp only [PiLp.smul_apply, smul_eq_mul]
              rw [div_mul_eq_mul_div, eq_div_iff hv1]; linarith
            · simp [div_mul_cancel₀ _ hv1]
        obtain ⟨c, hc⟩ := hcol
        have hNv₀ : N v₀ = 0 := hN_sq w
        rw [hc, map_smul] at hNv₀
        rcases smul_eq_zero.mp hNv₀ with rfl | hNv₁
        · rw [zero_smul] at hc; exact hw hc
        · exact hw hNv₁
      have hα_v₀ : α v₀ = lam₀ • v₀ := by
        have h0 := hN_sq w; dsimp [v₀, N] at h0 ⊢
        exact sub_eq_zero.mp h0
      have hα_v₁ : α v₁ = lam₀ • v₁ + v₀ := by
        dsimp [v₀, v₁, N]
        abel
      refine ⟨basisEquiv₂ v₀ v₁ hv_det, Or.inr (Or.inl ⟨lam₀, hlam₀_ne, ?_⟩)⟩
      refine conj_basisEquiv₂_eq α v₀ v₁ hv_det (jordanEquiv₂ lam₀ hlam₀_ne) ?_ ?_
      · rw [hα_v₀]; ext i; fin_cases i <;>
          simp [jordanEquiv₂_apply_coord]
      · rw [hα_v₁]; ext i; fin_cases i <;>
          simp [jordanEquiv₂_apply_coord] <;> ring
  · let x₀ : ℝ := tr / 2
    have hy_sq_pos : 0 < -Δ / 4 := by linarith
    let y₀ : ℝ := Real.sqrt (-Δ / 4)
    have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hy_sq_pos
    have hy₀_sq : y₀ ^ 2 = -Δ / 4 := Real.sq_sqrt hy_sq_pos.le
    have hq_ne : q ≠ 0 := fun hq0 ↦ by rw [hΔ_id, hq0] at hΔ_neg; nlinarith [sq_nonneg (p - s)]
    let v₀ := basisE₀
    let v₁ := vec₂ ((x₀ - p) / y₀) (-q / y₀)
    have hv_det : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by
      simp only [v₀, v₁, vec₂_zero, vec₂_one, basisE₀_zero, basisE₀_one,
        one_mul, zero_mul, sub_zero]
      exact div_ne_zero (neg_ne_zero.mpr hq_ne) hy₀_pos.ne'
    have hchar_complex : (p - x₀) ^ 2 + q * r = -y₀ ^ 2 := by
      dsimp [x₀, tr, det] at hy₀_sq ⊢; linarith
    refine ⟨basisEquiv₂ v₀ v₁ hv_det, Or.inr (Or.inr (Or.inr ⟨x₀, y₀, hy₀_pos.ne', ?_⟩))⟩
    refine conj_basisEquiv₂_eq α v₀ v₁ hv_det (rotScaleEquiv₂ x₀ y₀ hy₀_pos.ne') ?_ ?_
    · rw [hα_apply]; exact ext_fin2
        (by simp [v₀, v₁, rotScaleEquiv₂_apply_coord]; field_simp [hy₀_pos.ne']; ring)
        (by simp [v₀, v₁, rotScaleEquiv₂_apply_coord]; field_simp [hy₀_pos.ne'])
    · rw [hα_apply]; exact ext_fin2
        (by simp [v₀, v₁, rotScaleEquiv₂_apply_coord]; field_simp [hy₀_pos.ne']; linarith)
        (by simp [v₀, v₁, rotScaleEquiv₂_apply_coord]; field_simp [hy₀_pos.ne']; ring)

private lemma push_shifted_supp
    (P_bas : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin 2)) :
    (ν ∗ Measure.dirac x).map P_bas = (ν.map P_bas) ∗ Measure.dirac (P_bas x) := by
  apply Measure.ext_of_charFun; ext y
  have hmeas : Measurable P_bas := P_bas.toLinearMap.continuous_of_finiteDimensional.measurable
  have hcf_push : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))),
      charFun (μ.map P_bas) y = charFun μ (LinearMap.adjoint P_bas.toLinearMap y) := fun μ ↦ by
    rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change cexp (↑⟪P_bas.toLinearMap z, y⟫ * I) =
        cexp (↑⟪z, (LinearMap.adjoint P_bas.toLinearMap) y⟫ * I)
      rw [← LinearMap.adjoint_inner_right])
  rw [hcf_push, charFun_conv, charFun_conv, hcf_push, charFun_dirac, charFun_dirac]
  congr 4
  change ⟪x, (LinearMap.adjoint P_bas.toLinearMap) y⟫ = ⟪P_bas.toLinearMap x, y⟫
  rw [LinearMap.adjoint_inner_right]

/-- **Basis-free spectral classification in `ℝ²` (`arXiv:2307.01132`, Section 2, pp. 13–15).**
For any invertible linear operator `α` on `EuclideanSpace ℝ (Fin 2)` and independent random
vectors `ξ₁, ξ₂` such that `L₂ = ξ₁ + α ξ₂` has symmetric conditional distribution given
`L₁ = ξ₁ + ξ₂`, `(P.map ξ₁, P.map ξ₂)` falls into one of Feldman's spectral regimes:
1. Degenerate Dirac laws `P.map ξ₁ = dirac x₁`, `P.map ξ₂ = dirac x₂`;
2. Identical laws `P.map ξ₁ = P.map ξ₂` (when `α = -1`);
3. Shifted common law `P.map ξ₁ = ω ∗ dirac x₁`, `P.map ξ₂ = ω ∗ dirac x₂` with `ω` supported in
   `K = ker(I + α)` (`finrank K = 1`) and `x₁ + α x₂ = 0`;
4. Convolution `P.map ξ₁ = γ₁ ∗ ω`, `P.map ξ₂ = γ₂ ∗ ω` with `γ₁, γ₂` Gaussian supported in a
   1-dimensional negative eigenspace of `α` and `ω` supported in `K` (`finrank K = 1`);
5. Shifted symmetric Gaussians `P.map ξ₁ = γ₁ ∗ dirac x₁`, `P.map ξ₂ = γ₂ ∗ dirac x₂` where
   `γ₁, γ₂` are either both supported in a common 1-dimensional subspace `W` (`finrank W = 1`) or
   both have full support (`∀ W < ⊤, γⱼ Wᶜ ≠ 0`). -/
theorem plane_spectral_classification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin 2)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P)
    (hsymm : IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      P.map ξ₁ = Measure.dirac x₁ ∧ P.map ξ₂ = Measure.dirac x₂) ∨
    (P.map ξ₁ = P.map ξ₂) ∨
    (Module.finrank ℝ (LinearMap.ker
      ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        α.toLinearMap)) = 1 ∧
      ∃ (ω : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ω ∧
        ω ((LinearMap.ker
          ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
            α.toLinearMap) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
        x₁ + α x₂ = 0 ∧
        P.map ξ₁ = ω ∗ Measure.dirac x₁ ∧
        P.map ξ₂ = ω ∗ Measure.dirac x₂) ∨
    (∃ (γ₁ γ₂ ω : Measure (EuclideanSpace ℝ (Fin 2))) (lam₀ : ℝ),
      lam₀ < 0 ∧ lam₀ ≠ -1 ∧
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧ IsProbabilityMeasure ω ∧
      γ₁ ((Module.End.eigenspace α.toLinearMap lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      γ₂ ((Module.End.eigenspace α.toLinearMap lam₀ :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      ω ((LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          α.toLinearMap) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
      P.map ξ₁ = γ₁ ∗ ω ∧
      P.map ξ₂ = γ₂ ∗ ω) ∨
    (∃ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ ∧ IsGaussian γ₂ ∧
      γ₁.map (-id) = γ₁ ∧ γ₂.map (-id) = γ₂ ∧
      P.map ξ₁ = γ₁ ∗ Measure.dirac x₁ ∧
      P.map ξ₂ = γ₂ ∗ Measure.dirac x₂ ∧
      ((∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
          Module.finrank ℝ W = 1 ∧
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) ∨
        (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W < ⊤ →
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0))) := by
  obtain ⟨P_bas₀, hnf₀⟩ := exists_real_normal_form_two α
  let sw := basisEquiv₂ basisE₁ basisE₀ (by simp)
  have hsw_conj : ∀ {d₀ d₁ : ℝ} (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0),
      sw.trans ((diagEquiv₂ d₀ d₁ hd₀ hd₁).trans sw.symm) = diagEquiv₂ d₁ d₀ hd₁ hd₀ := by
    intro d₀ d₁ hd₀ hd₁
    refine conj_basisEquiv₂_eq _ basisE₁ basisE₀ (by simp)
      (diagEquiv₂ d₁ d₀ hd₁ hd₀)
      (ext_fin2 (by simp [diagEquiv₂_apply_coord]) (by simp [diagEquiv₂_apply_coord]))
      (ext_fin2 (by simp [diagEquiv₂_apply_coord]) (by simp [diagEquiv₂_apply_coord]))
  obtain ⟨P_bas, hnf⟩ : ∃ P_bas : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      let α' := P_bas.trans (α.trans P_bas.symm)
      (∃ (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0),
        d₀ ≠ d₁ ∧ d₁ ≠ -1 ∧ α' = diagEquiv₂ d₀ d₁ hd₀ hd₁) ∨
      (∃ (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0), α' = jordanEquiv₂ lam₀ hlam₀) ∨
      (∃ (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0), α' = diagEquiv₂ lam₀ lam₀ hlam₀ hlam₀) ∨
      (∃ (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0), α' = rotScaleEquiv₂ x₀ y₀ hy₀) := by
    rcases hnf₀ with ⟨d₀, d₁, hd₀, hd₁, hne, hα'⟩ | h | h | h
    · by_cases hd₁_neg1 : d₁ = -1
      · subst hd₁_neg1
        have hsw_symm : sw.symm = sw := by
          ext x i; fin_cases i <;> simp [sw, basisEquiv₂]
        refine ⟨sw.symm.trans P_bas₀, Or.inl ⟨-1, d₀, by norm_num, hd₀, hne.symm, hne, ?_⟩⟩
        have hconj_eq : (sw.symm.trans P_bas₀).trans (α.trans (sw.symm.trans P_bas₀).symm) =
            sw.trans ((P_bas₀.trans (α.trans P_bas₀.symm)).trans sw.symm) := by
          ext x; simp [hsw_symm]
        rw [hconj_eq, hα', hsw_conj hd₀ (by norm_num)]
      · exact ⟨P_bas₀, Or.inl ⟨d₀, d₁, hd₀, hd₁, hne, hd₁_neg1, hα'⟩⟩
    · exact ⟨P_bas₀, Or.inr (Or.inl h)⟩
    · exact ⟨P_bas₀, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨P_bas₀, Or.inr (Or.inr (Or.inr h))⟩
  let α' := P_bas.trans (α.trans P_bas.symm)
  have hP_meas : Measurable P_bas := P_bas.toLinearMap.continuous_of_finiteDimensional.measurable
  have hPsymm_meas : Measurable P_bas.symm :=
    P_bas.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  let η₁ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ P_bas.symm (ξ₁ ω)
  let η₂ : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ P_bas.symm (ξ₂ ω)
  have hη₁ : Measurable η₁ := hPsymm_meas.comp hξ₁
  have hη₂ : Measurable η₂ := hPsymm_meas.comp hξ₂
  have hind' : IndepFun η₁ η₂ P := hind.comp hPsymm_meas hPsymm_meas
  have hsymm' : IsCondDistribSymmetric (fun ω ↦ η₁ ω + α' (η₂ ω)) (fun ω ↦ η₁ ω + η₂ ω) P := by
    rw [isCondDistribSymmetric_iff_satisfiesHeydeEq α' hη₁ hη₂ hind', satisfiesHeydeEq_iff]
    have hheyde := (isCondDistribSymmetric_iff_satisfiesHeydeEq α hξ₁ hξ₂ hind).mp hsymm
    rw [satisfiesHeydeEq_iff] at hheyde
    have hadj_symm : ∀ w : EuclideanSpace ℝ (Fin 2),
        LinearMap.adjoint P_bas.symm.toLinearMap
          (LinearMap.adjoint α'.toLinearMap w) =
        LinearMap.adjoint α.toLinearMap (LinearMap.adjoint P_bas.symm.toLinearMap w) := by
      intro w; apply ext_inner_left ℝ; intro z
      rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
        LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
      simp [α']
    intro u v
    have hmap_cf : ∀ (ξ : Ω → EuclideanSpace ℝ (Fin 2)) (hξ : Measurable ξ)
        (w : EuclideanSpace ℝ (Fin 2)),
        charFun (P.map (fun ω ↦ P_bas.symm (ξ ω))) w =
          charFun (P.map ξ) (LinearMap.adjoint P_bas.symm.toLinearMap w) := fun ξ hξ w ↦ by
      change charFun (P.map (⇑P_bas.symm ∘ ξ)) w = _
      rw [← Measure.map_map hPsymm_meas hξ, charFun_apply,
        integral_map hPsymm_meas.aemeasurable (by fun_prop), charFun_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp [LinearMap.adjoint_inner_right])
    dsimp [η₁, η₂]
    rw [hmap_cf ξ₁ hξ₁, hmap_cf ξ₂ hξ₂, hmap_cf ξ₁ hξ₁, hmap_cf ξ₂ hξ₂,
      map_add, map_add, map_sub, map_sub, hadj_symm]
    exact hheyde _ _
  have hback_map : ∀ ξ : Ω → EuclideanSpace ℝ (Fin 2), Measurable ξ →
      (P.map (fun ω ↦ P_bas.symm (ξ ω))).map P_bas = P.map ξ := fun ξ hξ ↦ by
    change (P.map (⇑P_bas.symm ∘ ξ)).map P_bas = P.map ξ
    rw [← Measure.map_map hPsymm_meas hξ, Measure.map_map hP_meas hPsymm_meas]
    have hid : (P_bas ∘ P_bas.symm) = id := funext fun x ↦ P_bas.apply_symm_apply x
    rw [hid, Measure.map_id]
  have hmap_dirac_P : ∀ z : EuclideanSpace ℝ (Fin 2),
      (Measure.dirac z).map P_bas = Measure.dirac (P_bas z) := fun z ↦ by
    apply Measure.ext_of_charFun; ext w
    rw [charFun_apply, integral_map hP_meas.aemeasurable (by fun_prop),
      integral_dirac, charFun_dirac]
  have hdirac_back : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      P.map η₁ = Measure.dirac x₁ → P.map η₂ = Measure.dirac x₂ →
      P.map ξ₁ = Measure.dirac (P_bas x₁) ∧ P.map ξ₂ = Measure.dirac (P_bas x₂) := fun x₁ x₂ h1 h2 ↦
    ⟨by rw [← hback_map ξ₁ hξ₁, h1, hmap_dirac_P],
     by rw [← hback_map ξ₂ hξ₂, h2, hmap_dirac_P]⟩
  have hgauss_back : ∀ (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      IsGaussian γ₁ → IsGaussian γ₂ →
      γ₁.map (-id) = γ₁ → γ₂.map (-id) = γ₂ →
      P.map η₁ = γ₁ ∗ Measure.dirac x₁ → P.map η₂ = γ₂ ∗ Measure.dirac x₂ →
      ((γ₁ = Measure.dirac 0 ∧ γ₂ = Measure.dirac 0) ∨
        (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
          Module.finrank ℝ W = 1 ∧
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) ∨
        (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W < ⊤ →
          γ₁ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 ∧
          γ₂ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0)) →
      (∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        P.map ξ₁ = Measure.dirac y₁ ∧ P.map ξ₂ = Measure.dirac y₂) ∨
      (∃ (γ₁' γ₂' : Measure (EuclideanSpace ℝ (Fin 2))) (y₁ y₂ : EuclideanSpace ℝ (Fin 2)),
        IsGaussian γ₁' ∧ IsGaussian γ₂' ∧
        γ₁'.map (-id) = γ₁' ∧ γ₂'.map (-id) = γ₂' ∧
        P.map ξ₁ = γ₁' ∗ Measure.dirac y₁ ∧
        P.map ξ₂ = γ₂' ∗ Measure.dirac y₂ ∧
        ((∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
            Module.finrank ℝ W = 1 ∧
            γ₁' (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 ∧
            γ₂' (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0) ∨
          (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W < ⊤ →
            γ₁' (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 ∧
            γ₂' (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0))) := by
    intro γ₁ γ₂ x₁ x₂ _ _ hs₁ hs₂ h1 h2 hbranch
    rcases hbranch with ⟨rfl, rfl⟩ | h1d | hfull
    · refine Or.inl ⟨P_bas x₁, P_bas x₂, hdirac_back x₁ x₂ ?_ ?_⟩
      · rw [h1]; apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp
      · rw [h2]; apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp
    · right
      have hsym_push : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ],
          γ.map (-id) = γ → (γ.map P_bas).map (-id) = γ.map P_bas := fun γ _ hs ↦ by
        rw [Measure.map_map (by fun_prop) hP_meas]
        have hcomm : ((-id) ∘ P_bas) = (P_bas ∘ (-id)) := funext fun z ↦ by simp
        rw [hcomm, ← Measure.map_map hP_meas (by fun_prop), hs]
      refine ⟨γ₁.map P_bas, γ₂.map P_bas, P_bas x₁, P_bas x₂,
        isGaussian_map P_bas.toLinearMap.toContinuousLinearMap,
        isGaussian_map P_bas.toLinearMap.toContinuousLinearMap,
        hsym_push γ₁ hs₁, hsym_push γ₂ hs₂,
        (hback_map ξ₁ hξ₁).symm.trans ((congrArg (·.map P_bas) h1).trans
          (push_shifted_supp P_bas γ₁ x₁)),
        (hback_map ξ₂ hξ₂).symm.trans ((congrArg (·.map P_bas) h2).trans
          (push_shifted_supp P_bas γ₂ x₂)), ?_⟩
      rcases h1d with ⟨W, hWfin, hWs₁, hWs₂⟩
      · left; refine ⟨W.map P_bas.toLinearMap, ?_, ?_, ?_⟩
        · rw [LinearEquiv.finrank_map_eq]; exact hWfin
        · rw [Measure.map_apply hP_meas
            (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet]
          exact measure_mono_null
            (show ⇑P_bas ⁻¹' ((W.map P_bas.toLinearMap : Submodule ℝ _) : Set _)ᶜ ⊆ (W : Set _)ᶜ
              from fun y hy hm ↦ hy ⟨y, hm, rfl⟩) hWs₁
        · rw [Measure.map_apply hP_meas
            (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet]
          exact measure_mono_null
            (show ⇑P_bas ⁻¹' ((W.map P_bas.toLinearMap : Submodule ℝ _) : Set _)ᶜ ⊆ (W : Set _)ᶜ
              from fun y hy hm ↦ hy ⟨y, hm, rfl⟩) hWs₂
    · right
      have hsym_push : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ],
          γ.map (-id) = γ → (γ.map P_bas).map (-id) = γ.map P_bas := fun γ _ hs ↦ by
        rw [Measure.map_map (by fun_prop) hP_meas]
        have hcomm : ((-id) ∘ P_bas) = (P_bas ∘ (-id)) := funext fun z ↦ by simp
        rw [hcomm, ← Measure.map_map hP_meas (by fun_prop), hs]
      refine ⟨γ₁.map P_bas, γ₂.map P_bas, P_bas x₁, P_bas x₂,
        isGaussian_map P_bas.toLinearMap.toContinuousLinearMap,
        isGaussian_map P_bas.toLinearMap.toContinuousLinearMap,
        hsym_push γ₁ hs₁, hsym_push γ₂ hs₂,
        (hback_map ξ₁ hξ₁).symm.trans ((congrArg (·.map P_bas) h1).trans
          (push_shifted_supp P_bas γ₁ x₁)),
        (hback_map ξ₂ hξ₂).symm.trans ((congrArg (·.map P_bas) h2).trans
          (push_shifted_supp P_bas γ₂ x₂)),
        Or.inr fun W hW ↦ ?_⟩
      let W' := W.comap P_bas.toLinearMap
      have hW'_lt : W' < ⊤ := by
        rw [lt_top_iff_ne_top] at hW ⊢; intro htop; apply hW
        ext z; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        have hm : P_bas.symm z ∈ W' := htop ▸ trivial
        simpa [W'] using hm
      have hmap_eq : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))),
          (γ.map P_bas) (W : Set _)ᶜ = γ (W' : Set _)ᶜ := fun γ ↦ by
        rw [Measure.map_apply hP_meas
          (Submodule.isClosed_of_finiteDimensional W).isOpen_compl.measurableSet]; rfl
      rw [hmap_eq, hmap_eq]; exact hfull W' hW'_lt
  have hker_back : ∀ (ω : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ω]
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          α'.toLinearMap)) = 1 →
      ω ((LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          α'.toLinearMap) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 →
      x₁ + α' x₂ = 0 →
      P.map η₁ = ω ∗ Measure.dirac x₁ → P.map η₂ = ω ∗ Measure.dirac x₂ →
      Module.finrank ℝ (LinearMap.ker
        ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
          α.toLinearMap)) = 1 ∧
      ∃ (ω₀ : Measure (EuclideanSpace ℝ (Fin 2))) (y₁ y₂ : EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure ω₀ ∧
        ω₀ ((LinearMap.ker
          ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
            α.toLinearMap) : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 ∧
        y₁ + α y₂ = 0 ∧
        P.map ξ₁ = ω₀ ∗ Measure.dirac y₁ ∧ P.map ξ₂ = ω₀ ∗ Measure.dirac y₂ := by
    intro ω _ x₁ x₂ hfin hsupp hx h1 h2
    let K' := LinearMap.ker ((LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) + α'.toLinearMap)
    let K := LinearMap.ker ((LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) + α.toLinearMap)
    have hmapK : K'.map P_bas.toLinearMap = K := by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.add_apply,
        LinearMap.id_apply, LinearEquiv.coe_coe, K', K]
      refine ⟨?_, fun hz ↦ ⟨P_bas.symm z, ?_, P_bas.apply_symm_apply z⟩⟩
      · rintro ⟨y, hy, rfl⟩; have hy' := congrArg P_bas hy; rw [map_add, map_zero] at hy'
        simpa [α'] using hy'
      · have hz' := congrArg P_bas.symm hz; rw [map_add, map_zero] at hz'
        simpa [α'] using hz'
    refine ⟨by change Module.finrank ℝ K = 1; rw [← hmapK, LinearEquiv.finrank_map_eq]; exact hfin,
      ω.map P_bas, P_bas x₁, P_bas x₂, inferInstance, ?_, ?_,
      (hback_map ξ₁ hξ₁).symm.trans ((congrArg (·.map P_bas) h1).trans
        (push_shifted_supp P_bas ω x₁)),
      (hback_map ξ₂ hξ₂).symm.trans ((congrArg (·.map P_bas) h2).trans
        (push_shifted_supp P_bas ω x₂))⟩
    · rw [Measure.map_apply hP_meas
        (Submodule.isClosed_of_finiteDimensional K).isOpen_compl.measurableSet]
      exact measure_mono_null
        (show ⇑P_bas ⁻¹' (K : Set _)ᶜ ⊆ (K' : Set _)ᶜ from
          fun y hy hm ↦ hy (hmapK ▸ ⟨y, hm, rfl⟩)) hsupp
    · have hx' := congrArg P_bas hx; rw [map_add, map_zero] at hx'; simpa [α'] using hx'
  have h1d_wrap : ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
      {γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin 2))},
      Module.finrank ℝ W = 1 → γ₁ (W : Set _)ᶜ = 0 → γ₂ (W : Set _)ᶜ = 0 →
      (γ₁ = Measure.dirac 0 ∧ γ₂ = Measure.dirac 0) ∨
        (∃ W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
          Module.finrank ℝ W₀ = 1 ∧ γ₁ (W₀ : Set _)ᶜ = 0 ∧ γ₂ (W₀ : Set _)ᶜ = 0) ∨
        (∀ W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), W₀ < ⊤ →
          γ₁ (W₀ : Set _)ᶜ ≠ 0 ∧ γ₂ (W₀ : Set _)ᶜ ≠ 0) := fun hW h1 h2 ↦
    Or.inr (Or.inl ⟨_, hW, h1, h2⟩)
  rcases hnf with ⟨d₀, d₁, hd₀, hd₁, hne, hd₁_ne1, hα'⟩ | ⟨lam₀, hlam₀, hα'⟩ |
    ⟨lam₀, hlam₀, hα'⟩ | ⟨x₀, y₀, hy₀, hα'⟩
  · have hsymm_d : IsCondDistribSymmetric
        (fun ω ↦ η₁ ω + diagEquiv₂ d₀ d₁ hd₀ hd₁ (η₂ ω)) (fun ω ↦ η₁ ω + η₂ ω) P := by
      rw [← hα']; exact hsymm'
    by_cases hd₀_neg1 : d₀ = -1
    · subst hd₀_neg1
      rcases lt_trichotomy 0 d₁ with hd₁_pos | rfl | hd₁_neg
      · have hα'_lin : (α' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
            diagOp₂ (-1) d₁ := by
          dsimp only [α']; rw [hα', diagEquiv₂_toLinearMap]
        obtain ⟨hfin, ω, x₁, x₂, _, hsupp, hx, h1, h2⟩ :=
          plane_case1A_pos hd₁_pos hη₁ hη₂ hind' hsymm_d
        exact Or.inr (Or.inr (Or.inl (hker_back ω x₁ x₂
          (by rw [hα'_lin]; exact hfin) (by rw [hα'_lin]; exact hsupp)
          (by change x₁ + α'.toLinearMap x₂ = 0; rw [hα'_lin]; exact hx) h1 h2)))
      · exact absurd rfl hd₁
      · obtain ⟨γ₁, γ₂, ω, hγ₁, hγ₂, _, hsupp₁, hsupp₂, hωs, h1, h2⟩ :=
          plane_case1A_neg hd₁_neg (Ne.symm hne) hη₁ hη₂ hind' hsymm_d
        let L' := Module.End.eigenspace α'.toLinearMap d₁
        let L := Module.End.eigenspace α.toLinearMap d₁
        have hmapL : L'.map P_bas.toLinearMap = L := by
          ext z; simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff,
            LinearEquiv.coe_coe, L', L]
          refine ⟨?_, fun hz ↦ ⟨P_bas.symm z, ?_, P_bas.apply_symm_apply z⟩⟩
          · rintro ⟨y, hy, rfl⟩; have hy' := congrArg P_bas hy; rw [map_smul] at hy'
            simpa [α'] using hy'
          · have hz' := congrArg P_bas.symm hz; rw [map_smul] at hz'
            simpa [α'] using hz'
        let K' := LinearMap.ker ((LinearMap.id :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) + α'.toLinearMap)
        let K := LinearMap.ker ((LinearMap.id :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) + α.toLinearMap)
        have hmapK : K'.map P_bas.toLinearMap = K := by
          ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.add_apply,
            LinearMap.id_apply, LinearEquiv.coe_coe, K', K]
          refine ⟨?_, fun hz ↦ ⟨P_bas.symm z, ?_, P_bas.apply_symm_apply z⟩⟩
          · rintro ⟨y, hy, rfl⟩; have hy' := congrArg P_bas hy; rw [map_add, map_zero] at hy'
            simpa [α'] using hy'
          · have hz' := congrArg P_bas.symm hz; rw [map_add, map_zero] at hz'
            simpa [α'] using hz'
        have hconv_map : ∀ (γ ω : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
            [IsProbabilityMeasure ω], (γ ∗ ω).map P_bas = (γ.map P_bas) ∗ (ω.map P_bas) := by
          intro γ ω _ _; apply Measure.ext_of_charFun; ext y
          have hcf_push : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))),
              charFun (μ.map P_bas) y = charFun μ (LinearMap.adjoint P_bas.toLinearMap y) :=
            fun μ ↦ by
              rw [charFun_apply, integral_map hP_meas.aemeasurable (by fun_prop), charFun_apply]
              exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
                change cexp (↑⟪P_bas.toLinearMap z, y⟫ * I) =
                  cexp (↑⟪z, (LinearMap.adjoint P_bas.toLinearMap) y⟫ * I)
                rw [← LinearMap.adjoint_inner_right])
          rw [hcf_push, charFun_conv, charFun_conv, hcf_push, hcf_push]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨γ₁.map P_bas, γ₂.map P_bas, ω.map P_bas, d₁,
          hd₁_neg, Ne.symm hne, isGaussian_map P_bas.toLinearMap.toContinuousLinearMap,
          isGaussian_map P_bas.toLinearMap.toContinuousLinearMap, inferInstance, ?_, ?_, ?_,
          (hback_map ξ₁ hξ₁).symm.trans ((congrArg (·.map P_bas) h1).trans (hconv_map γ₁ ω)),
          (hback_map ξ₂ hξ₂).symm.trans ((congrArg (·.map P_bas) h2).trans (hconv_map γ₂ ω))⟩)))
        · rw [Measure.map_apply hP_meas
            (Submodule.isClosed_of_finiteDimensional L).isOpen_compl.measurableSet]
          refine measure_mono_null
            (show ⇑P_bas ⁻¹' (L : Set _)ᶜ ⊆ (L' : Set _)ᶜ from
              fun y hy hm ↦ hy (hmapL ▸ ⟨y, hm, rfl⟩)) ?_
          dsimp only [L', α']; rw [hα', diagEquiv₂_toLinearMap]; exact hsupp₁
        · rw [Measure.map_apply hP_meas
            (Submodule.isClosed_of_finiteDimensional L).isOpen_compl.measurableSet]
          refine measure_mono_null
            (show ⇑P_bas ⁻¹' (L : Set _)ᶜ ⊆ (L' : Set _)ᶜ from
              fun y hy hm ↦ hy (hmapL ▸ ⟨y, hm, rfl⟩)) ?_
          dsimp only [L', α']; rw [hα', diagEquiv₂_toLinearMap]; exact hsupp₂
        · rw [Measure.map_apply hP_meas
            (Submodule.isClosed_of_finiteDimensional K).isOpen_compl.measurableSet]
          refine measure_mono_null
            (show ⇑P_bas ⁻¹' (K : Set _)ᶜ ⊆ (K' : Set _)ᶜ from
              fun y hy hm ↦ hy (hmapK ▸ ⟨y, hm, rfl⟩)) ?_
          dsimp only [K', α']; rw [hα', diagEquiv₂_toLinearMap]; exact hωs
    · rcases lt_trichotomy 0 d₀ with hd₀_pos | rfl | hd₀_neg <;>
        rcases lt_trichotomy 0 d₁ with hd₁_pos | rfl | hd₁_neg
      · obtain ⟨x₁, x₂, h1, h2⟩ := plane_case2Ai_pos hd₀_pos hd₁_pos hη₁ hη₂ hind' hsymm_d
        exact Or.inl ⟨P_bas x₁, P_bas x₂, hdirac_back x₁ x₂ h1 h2⟩
      · exact absurd rfl hd₁
      · obtain ⟨γ₁, γ₂, x₁, x₂, hγ₁, hγ₂, hs₁, hs₂, hsp₁, hsp₂, h1, h2⟩ :=
          plane_case2Ai_mixed_right hd₀_pos hd₁_neg hd₁_ne1 hη₁ hη₂ hind' hsymm_d
        rcases hgauss_back γ₁ γ₂ x₁ x₂ hγ₁ hγ₂ hs₁ hs₂ h1 h2
          (h1d_wrap (by rw [eigenspace_diagOp₂_right hne]; exact finrank_axisOneSubmodule)
            hsp₁ hsp₂) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact absurd rfl hd₀
      · exact absurd rfl hd₀
      · exact absurd rfl hd₀
      · obtain ⟨γ₁, γ₂, x₁, x₂, hγ₁, hγ₂, hs₁, hs₂, hsp₁, hsp₂, h1, h2⟩ :=
          plane_case2Ai_mixed hd₀_neg hd₀_neg1 hd₁_pos hη₁ hη₂ hind' hsymm_d
        rcases hgauss_back γ₁ γ₂ x₁ x₂ hγ₁ hγ₂ hs₁ hs₂ h1 h2
          (h1d_wrap (by rw [eigenspace_diagOp₂_left hne]; exact finrank_axisZeroSubmodule)
            hsp₁ hsp₂) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact absurd rfl hd₁
      · obtain ⟨γ₁, γ₂, x₁, x₂, hγ₁, hγ₂, hs₁, hs₂, h1, h2, hbr⟩ :=
          plane_case2Ai_neg hd₀_neg hd₁_neg hne hd₀_neg1 hd₁_ne1 hη₁ hη₂ hind' hsymm_d
        have hbr' : (γ₁ = Measure.dirac 0 ∧ γ₂ = Measure.dirac 0) ∨
            (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
              Module.finrank ℝ W = 1 ∧ γ₁ (W : Set _)ᶜ = 0 ∧ γ₂ (W : Set _)ᶜ = 0) ∨
            (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
              W < ⊤ → γ₁ (W : Set _)ᶜ ≠ 0 ∧ γ₂ (W : Set _)ᶜ ≠ 0) := by
          rcases hbr with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨_,
              by rw [eigenspace_diagOp₂_left hne]; exact finrank_axisZeroSubmodule, h1', h2'⟩)
          · exact Or.inr (Or.inl ⟨_,
              by rw [eigenspace_diagOp₂_right hne]; exact finrank_axisOneSubmodule, h1', h2'⟩)
          · exact Or.inr (Or.inr h)
        rcases hgauss_back γ₁ γ₂ x₁ x₂ hγ₁ hγ₂ hs₁ hs₂ h1 h2 hbr' with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hsymm_j : IsCondDistribSymmetric
        (fun ω ↦ η₁ ω + jordanEquiv₂ lam₀ hlam₀ (η₂ ω)) (fun ω ↦ η₁ ω + η₂ ω) P := by
      rw [← hα']; exact hsymm'
    by_cases hlam₀_neg1 : lam₀ = -1
    · subst hlam₀_neg1
      have hj_eq : jordanEquiv₂ (-1) (by norm_num) = jordanNegOneEquiv 2 := by
        ext x i; fin_cases i <;>
          simp [jordanEquiv₂_apply_coord, jordanNegOneEquiv_apply_coord]
      have hα'_lin : (α' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          jordanNegOneOp 2 := by
        dsimp only [α']; rw [hα']
        ext x i; fin_cases i <;>
          simp [jordanEquiv₂_toLinearMap, jordanNegOneOp_apply]
      obtain ⟨hfin, ω, x₁, x₂, _, hsupp, hx, h1, h2⟩ :=
        plane_case1B_jordan hη₁ hη₂ hind' (by rw [← hj_eq]; exact hsymm_j)
      exact Or.inr (Or.inr (Or.inl (hker_back ω x₁ x₂
        (by rw [hα'_lin]; exact hfin) (by rw [hα'_lin]; exact hsupp)
        (by change x₁ + α'.toLinearMap x₂ = 0; rw [hα'_lin]; exact hx) h1 h2)))
    · rcases lt_trichotomy 0 lam₀ with hpos | rfl | hneg
      · obtain ⟨x₁, x₂, h1, h2⟩ := plane_case2Aii_jordan_pos hpos hη₁ hη₂ hind' hsymm_j
        exact Or.inl ⟨P_bas x₁, P_bas x₂, hdirac_back x₁ x₂ h1 h2⟩
      · exact absurd rfl hlam₀
      · obtain ⟨γ₁, γ₂, x₁, x₂, hγ₁, hγ₂, hs₁, hs₂, hsp₁, hsp₂, h1, h2⟩ :=
          plane_case2Aii_jordan_neg hneg hlam₀_neg1 hη₁ hη₂ hind' hsymm_j
        rcases hgauss_back γ₁ γ₂ x₁ x₂ hγ₁ hγ₂ hs₁ hs₂ h1 h2
          (h1d_wrap (by rw [eigenspace_jordanOp₂]; exact finrank_axisZeroSubmodule)
            hsp₁ hsp₂) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hsymm_s : IsCondDistribSymmetric
        (fun ω ↦ η₁ ω + diagEquiv₂ lam₀ lam₀ hlam₀ hlam₀ (η₂ ω))
        (fun ω ↦ η₁ ω + η₂ ω) P := by
      rw [← hα']; exact hsymm'
    by_cases hlam₀_neg1 : lam₀ = -1
    · subst hlam₀_neg1
      have heq := plane_case1B_scalar hη₁ hη₂ hind' hsymm_s
      exact Or.inr (Or.inl (by rw [← hback_map ξ₁ hξ₁, ← hback_map ξ₂ hξ₂, heq]))
    · rcases lt_trichotomy 0 lam₀ with hpos | rfl | hneg
      · obtain ⟨x₁, x₂, h1, h2⟩ := plane_case2Aii_scalar_pos hpos hη₁ hη₂ hind' hsymm_s
        exact Or.inl ⟨P_bas x₁, P_bas x₂, hdirac_back x₁ x₂ h1 h2⟩
      · exact absurd rfl hlam₀
      · obtain ⟨γ₁, γ₂, x₁, x₂, hγ₁, hγ₂, hs₁, hs₂, h1, h2, hbr⟩ :=
          plane_case2Aii_scalar_neg hneg hlam₀_neg1 hη₁ hη₂ hind' hsymm_s
        rcases hgauss_back γ₁ γ₂ x₁ x₂ hγ₁ hγ₂ hs₁ hs₂ h1 h2 hbr with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hsymm_c : IsCondDistribSymmetric
        (fun ω ↦ η₁ ω + rotScaleEquiv₂ x₀ y₀ hy₀ (η₂ ω)) (fun ω ↦ η₁ ω + η₂ ω) P := by
      rw [← hα']; exact hsymm'
    obtain ⟨x₁, x₂, h1, h2⟩ := plane_case2B_complex hy₀ hη₁ hη₂ hind' hsymm_c
    exact Or.inl ⟨P_bas x₁, P_bas x₂, hdirac_back x₁ x₂ h1 h2⟩

end BasisFreeClassification

section PlaneWitnesses

/-- **Non-vacuity witness for Case 1A (`arXiv:2307.01132`, `main.tex:498`).** For
`α = diag(-1, -2)`, the product distribution `P = (γ₁ ∗ ω).prod (γ₂ ∗ ω)` where `γ₁, γ₂` are
non-degenerate centered Gaussian distributions supported on the `(-2)`-eigenspace and `ω` is a
non-Gaussian symmetric Rademacher distribution supported on `ker(I + α)` satisfies the conditional
symmetry hypothesis of Heyde's characterization theorem in `ℝ²`, while neither marginal is
Gaussian or Dirac. -/
theorem exists_plane_case1A_nondegenerate_witness :
    let α := diagEquiv₂ (-1) (-2) (by norm_num) (by norm_num)
    ∃ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂),
      IsCondDistribSymmetric
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 + α z.2)
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 + z.2)
        (μ₁.prod μ₂) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), μ₁ ≠ Measure.dirac x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), μ₂ ≠ Measure.dirac x) ∧
      ¬ IsGaussian μ₁ ∧ ¬ IsGaussian μ₂ := by
  intro α
  obtain ⟨γ₁, ⟨hγ₁_g, hγ₁_s, hcf₁⟩, _⟩ :=
    ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self
      (diagOp₂ 0 2)
      (fun x y ↦ by simp [inner_vec₂]; ring)
      (fun y ↦ by simp [inner_vec₂]; nlinarith [sq_nonneg (y 1)])
  obtain ⟨γ₂, ⟨hγ₂_g, hγ₂_s, hcf₂⟩, _⟩ :=
    ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self
      (diagOp₂ 0 1)
      (fun x y ↦ by simp [inner_vec₂])
      (fun y ↦ by simp [inner_vec₂]; nlinarith [sq_nonneg (y 1)])
  let ω : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac basisE₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-basisE₀))
  have hω_prob : IsProbabilityMeasure ω :=
    ⟨by dsimp [ω]; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, one_div, smul_eq_mul, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := γ₁ ∗ ω
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := γ₂ ∗ ω
  have hμ₁_prob : IsProbabilityMeasure μ₁ := inferInstanceAs (IsProbabilityMeasure (γ₁ ∗ ω))
  have hμ₂_prob : IsProbabilityMeasure μ₂ := inferInstanceAs (IsProbabilityMeasure (γ₂ ∗ ω))
  have hω_supp : ω ((LinearMap.ker ((LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) + α.toLinearMap) :
      Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 := by
    rw [diagEquiv₂_toLinearMap, ker_one_add_diagOp₂ (by norm_num)]
    have hmeas : MeasurableSet (axisZeroSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ :=
      (Submodule.isClosed_of_finiteDimensional _).isOpen_compl.measurableSet
    dsimp [ω]; rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
    simp [mem_axisZeroSubmodule_iff]
  have hγ_supp : ∀ (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric → (∀ y, 0 ≤ ⟪A y, y⟫) →
      (∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫)) →
      A basisE₀ = 0 →
      γ ((Module.End.eigenspace α.toLinearMap (-2) :
        Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 := by
    intro γ _ A hAsymm hApos hcf hAe₀
    rw [diagEquiv₂_toLinearMap, eigenspace_diagOp₂_right (by norm_num),
      ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff γ A hAsymm hApos hcf]
    intro y hy; rw [Submodule.mem_orthogonal] at hy
    have hy1 : y 1 = 0 := by simpa [inner_vec₂] using hy basisE₁ rfl
    have hy_eq : y = y 0 • basisE₀ := ext_fin2 (by simp) (by simp [hy1])
    rw [hy_eq, map_smul, hAe₀, smul_zero]
  have hconv0 : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ],
      (μ ∗ Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) = μ := fun μ _ ↦ by
    apply Measure.ext_of_charFun; ext y; rw [charFun_conv, charFun_dirac]; simp
  have hheyde_conv := heyde_characterization_rn_converse α
    (Module.End.eigenspace α.toLinearMap (-2))
    (fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      change α.toLinearMap (α.toLinearMap x) = (-2 : ℝ) • α.toLinearMap x
      conv_lhs => rw [hx]
      rw [map_smul])
    γ₁ γ₂ ω hγ₁_s hγ₂_s
    (hγ_supp γ₁ (diagOp₂ 0 2) (fun x y ↦ by simp [inner_vec₂]; ring)
      (fun y ↦ by simp [inner_vec₂]; nlinarith [sq_nonneg (y 1)]) hcf₁
      (ext_fin2 (by simp) (by simp)))
    (hγ_supp γ₂ (diagOp₂ 0 1) (fun x y ↦ by simp [inner_vec₂])
      (fun y ↦ by simp [inner_vec₂]; nlinarith [sq_nonneg (y 1)]) hcf₂
      (ext_fin2 (by simp) (by simp)))
    (diagOp₂ 0 2) (diagOp₂ 0 1)
    (fun x y ↦ by simp [inner_vec₂]; ring)
    (fun x y ↦ by simp [inner_vec₂])
    hcf₁ hcf₂
    (fun u _ v _ ↦ by
      rw [diagEquiv₂_toLinearMap, adjoint_diagOp₂]; simp [inner_vec₂]; ring)
    hω_supp (x₁ := 0) (x₂ := 0) (by simp)
  rw [hconv0 μ₁, hconv0 μ₂] at hheyde_conv
  have hind_prod : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      Prod.snd (μ₁.prod μ₂) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
      show (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (z.1, z.2)) = id
        from rfl,
      Measure.map_id,
      show Measure.map Prod.fst (μ₁.prod μ₂) = (μ₁.prod μ₂).fst from rfl,
      show Measure.map Prod.snd (μ₁.prod μ₂) = (μ₁.prod μ₂).snd from rfl,
      Measure.fst_prod, Measure.snd_prod]
  have hsymm : IsCondDistribSymmetric
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 + α z.2)
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.1 + z.2)
      (μ₁.prod μ₂) := by
    rw [isCondDistribSymmetric_iff_satisfiesHeydeEq α measurable_fst measurable_snd hind_prod,
      show Measure.map Prod.fst (μ₁.prod μ₂) = (μ₁.prod μ₂).fst from rfl,
      show Measure.map Prod.snd (μ₁.prod μ₂) = (μ₁.prod μ₂).snd from rfl,
      Measure.fst_prod, Measure.snd_prod]
    exact hheyde_conv
  have hint_ω : ∀ w : EuclideanSpace ℝ (Fin 2),
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp ((⟪x, w⟫ : ℂ) * I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac basisE₀) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp ((⟪x, w⟫ : ℂ) * I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-basisE₀)) := fun w ↦ by
    have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    exact ⟨(integrable_dirac (a := basisE₀) (by simp)).smul_measure hc,
      (integrable_dirac (a := -basisE₀) (by simp)).smul_measure hc⟩
  have hω_e₁ : charFun ω basisE₁ = 1 := by
    rw [charFun_apply]; dsimp [ω]
    rw [integral_add_measure (hint_ω basisE₁).1 (hint_ω basisE₁).2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [inner_vec₂]; norm_num
  have hω_half_pi : charFun ω ((Real.pi / 2) • basisE₀) = 0 := by
    rw [charFun_apply]; dsimp [ω]
    rw [integral_add_measure (hint_ω _).1 (hint_ω _).2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      real_inner_smul_right, inner_neg_left, inner_vec₂, basisE₀_zero, basisE₀_one,
      mul_one, mul_zero, add_zero]
    have hexp1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]; exact Complex.exp_pi_div_two_mul_I
    have hexp2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hexp1, inv_I]
    rw [hexp1, hexp2, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  have hnot_dirac : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ],
      ‖charFun μ basisE₁‖ < 1 → ∀ x : EuclideanSpace ℝ (Fin 2), μ ≠ Measure.dirac x := by
    intro μ _ hlt x heq
    rw [heq, charFun_dirac, Complex.norm_exp_ofReal_mul_I] at hlt
    linarith
  have hnot_gauss : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ],
      charFun μ ((Real.pi / 2) • basisE₀) = 0 → ¬ IsGaussian μ := by
    intro μ _ h0 hg
    rw [IsGaussian.charFun_eq] at h0
    exact Complex.exp_ne_zero _ h0
  refine ⟨μ₁, μ₂, inferInstance, inferInstance, hsymm,
    hnot_dirac μ₁ ?_, hnot_dirac μ₂ ?_, hnot_gauss μ₁ ?_, hnot_gauss μ₂ ?_⟩
  · dsimp [μ₁]; rw [charFun_conv, hω_e₁, mul_one, hcf₁]
    simp [inner_vec₂, Complex.norm_exp, Real.exp_lt_one_iff]
  · dsimp [μ₂]; rw [charFun_conv, hω_e₁, mul_one, hcf₂]
    simp [inner_vec₂, Complex.norm_exp, Real.exp_lt_one_iff]
  · dsimp [μ₁]; rw [charFun_conv, hω_half_pi, mul_zero]
  · dsimp [μ₂]; rw [charFun_conv, hω_half_pi, mul_zero]

end PlaneWitnesses

end Papers.arxiv_2307_01132
