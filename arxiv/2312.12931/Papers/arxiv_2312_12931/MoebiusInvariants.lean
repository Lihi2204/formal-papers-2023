module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.MoebiusGroup
public import Papers.arxiv_2312_12931.OmegaLaplacian
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Cross-Ratio Orbit Invariant and $\Delta_{zw}$-Invariance under the Möbius Group $\mathcal{M}$

Formalization of the globally nonsingular cross-ratio invariant characterizing simultaneous
$\mathcal{M}$-orbits in $\Omega$ and full $\mathcal{M}$-invariance of the invariant Laplacian
$\Delta_{zw}$ and its eigenspaces $X_\mu(\Omega)$ (`l.1219–1223`) from Annika Moucha, *Spectral
synthesis of the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.omegaCoordProd`, `omegaCrossRatio`,
  `omegaCrossRatio_eq_coordProd_omegaTzw`, `omegaCrossRatio_eq_coordProd_omegaTzwTilde`,
  `omegaCrossRatio_moebius`, `exists_moebius_map_pair_iff`,
  `exists_moebius_map_pair_iff_of_ne_zero_ne_infty`.
* `Papers.arxiv_2312_12931.compOmegaAutCLM`, `laplaceOmega_comp_moebius`,
  `compOmegaAutCLM_mem_eigenspaceOmega`.

## Source correspondence

* `\Delta_{zw}`-invariance (`l.1219–1223`),
  `\label{lem:scalarproductforautomorphisms}` & `\label{rem:scalarproductforM}` (`l.1330–1358`).
* See `Papers/arxiv_2312_12931/README.md` (`## Formalization Notes`) regarding coincidence
  boundary pairs in `\label{lem:scalarproductforautomorphisms}` and `\label{rem:scalarproductforM}`.
-/

public section

open Filter Function Matrix Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Topology

namespace Papers.arxiv_2312_12931

noncomputable section

private lemma omegaDomain_ext_fst_snd {p q : OmegaDomain}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := OmegaDomain.ext (Prod.ext h1 h2)

private lemma mul_ne_one_of_fst_snd_coe {p : OmegaDomain} {z w : ℂ}
    (hz : p.fst = (z : OnePoint ℂ)) (hw : p.snd = (w : OnePoint ℂ)) : z * w ≠ 1 := by
  have hm := p.mem_omegaSet
  rw [show (p : OnePoint ℂ × OnePoint ℂ) = (p.fst, p.snd) from rfl, hz, hw] at hm
  exact mem_omegaSet_coe_coe_iff.mp hm

private lemma one_sub_mul_ne_zero {a b : ℂ} (hab : a * b ≠ 1) : 1 - b * a ≠ 0 :=
  fun h ↦ hab (by linear_combination -h)

/-! ### 4. Cross-ratio invariant and simultaneous $\mathcal{M}$-orbit classification -/

/-- Product of coordinates $p_1 \cdot p_2$ for `p : OmegaDomain` (never hitting `0 * ∞`, since
`(0, ∞)` and `(∞, 0)` lie outside `OmegaDomain`). -/
def omegaCoordProd (p : OmegaDomain) : OnePoint ℂ :=
  p.fst.elim (∞ : OnePoint ℂ) fun z ↦ p.snd.elim (∞ : OnePoint ℂ) fun w ↦ ((z * w : ℂ) : OnePoint ℂ)
theorem omegaCoordProd_def (p : OmegaDomain) :
    omegaCoordProd p =
      p.fst.elim (∞ : OnePoint ℂ) fun z ↦
        p.snd.elim (∞ : OnePoint ℂ) fun w ↦ ((z * w : ℂ) : OnePoint ℂ) := by rw [omegaCoordProd]

private lemma onePoint_elim_coe {α : Type*} (b : α) (f : ℂ → α) (z : ℂ) :
    (z : OnePoint ℂ).elim b f = f z := rfl
private lemma onePoint_elim_infty (x : OnePoint ℂ) :
    x.elim (∞ : OnePoint ℂ) (fun _ ↦ (∞ : OnePoint ℂ)) = (∞ : OnePoint ℂ) := by
  induction x using OnePoint.rec <;> simp

@[simp] theorem omegaCoordProd_coeProd (z w : ℂ) (hzw : z * w ≠ 1) :
    omegaCoordProd (coeProdOmega z w hzw) = ((z * w : ℂ) : OnePoint ℂ) := by
  simp [omegaCoordProd_def]
@[simp] theorem omegaCoordProd_omegaRho (γ : ℂˣ) (p : OmegaDomain) :
    omegaCoordProd (omegaRho γ p) = omegaCoordProd p := by
  rw [omegaCoordProd_def, omegaCoordProd_def, fst_omegaRho, snd_omegaRho]
  generalize p.fst = a; generalize p.snd = b
  induction a using OnePoint.rec with
  | infty => simp
  | coe z =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe w =>
      rw [scaleOnePoint_coe, scaleOnePoint_coe, onePoint_elim_coe, onePoint_elim_coe,
        onePoint_elim_coe, onePoint_elim_coe, OnePoint.coe_eq_coe]
      calc (γ : ℂ) * z * (((γ⁻¹ : ℂˣ) : ℂ) * w)
          = ((γ : ℂ) * ((γ⁻¹ : ℂˣ) : ℂ)) * (z * w) := by ring
        _ = z * w := by rw [Units.mul_inv, one_mul]
@[simp] theorem omegaCoordProd_omegaSwap (p : OmegaDomain) :
    omegaCoordProd (omegaSwap p) = omegaCoordProd p := by
  rw [omegaCoordProd_def, omegaCoordProd_def, fst_omegaSwap, snd_omegaSwap]
  generalize p.fst = a; generalize p.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp [mul_comm]
theorem omegaCoordProd_eq_zero_iff (p : OmegaDomain) :
    omegaCoordProd p = ((0 : ℂ) : OnePoint ℂ) ↔
      p.fst = ((0 : ℂ) : OnePoint ℂ) ∨ p.snd = ((0 : ℂ) : OnePoint ℂ) := by
  have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  rw [omegaCoordProd_def]; generalize p.fst = a at hm ⊢; generalize p.snd = b at hm ⊢
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe w => have hw : w ≠ 0 := mem_omegaSet_infty_coe_iff.mp hm; simp [hw]
  | coe z =>
    induction b using OnePoint.rec with
    | infty => have hz : z ≠ 0 := mem_omegaSet_coe_infty_iff.mp hm; simp [hz]
    | coe w => simp [mul_eq_zero]
theorem omegaCoordProd_eq_infty_iff (p : OmegaDomain) :
    omegaCoordProd p = (∞ : OnePoint ℂ) ↔
      p.fst = (∞ : OnePoint ℂ) ∨ p.snd = (∞ : OnePoint ℂ) := by
  rw [omegaCoordProd_def]; generalize p.fst = a; generalize p.snd = b
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp
@[simp] theorem omegaCoordProd_omegaFlip (p : OmegaDomain) :
    omegaCoordProd (omegaFlip p) = invOnePoint (omegaCoordProd p) := by
  have hm : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
  rw [omegaCoordProd_def, omegaCoordProd_def, fst_omegaFlip, snd_omegaFlip]
  generalize p.fst = a at hm ⊢; generalize p.snd = b at hm ⊢
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe w => have hw : w ≠ 0 := mem_omegaSet_infty_coe_iff.mp hm; simp [invOnePoint_coe hw]
  | coe z =>
    induction b using OnePoint.rec with
    | infty => have hz : z ≠ 0 := mem_omegaSet_coe_infty_iff.mp hm; simp [invOnePoint_coe hz]
    | coe w =>
      by_cases hz : z = 0
      · subst hz; simp [onePoint_elim_infty]
      · by_cases hw : w = 0
        · subst hw; simp [invOnePoint_coe hz]
        · simp [invOnePoint_coe hz, invOnePoint_coe hw, invOnePoint_coe (mul_ne_zero hz hw),
            mul_comm]

/-- Globally nonsingular cross-ratio invariant on `OmegaDomain × OmegaDomain`:
agrees with `[z, 1/w, u, 1/v]` on nondegenerate pairs, equals `0` whenever
`p.fst = q.fst ∨ p.snd = q.snd`, and equals `∞` whenever `p.fst = 1/q.snd ∨ p.snd = 1/q.fst`. -/
def omegaCrossRatio (p q : OmegaDomain) : OnePoint ℂ := by
  classical
  exact if p.fst = q.fst ∨ p.snd = q.snd then ((0 : ℂ) : OnePoint ℂ)
    else if p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst then (∞ : OnePoint ℂ)
    else OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst
theorem omegaCrossRatio_def (p q : OmegaDomain) :
    omegaCrossRatio p q = by
      classical
      exact if p.fst = q.fst ∨ p.snd = q.snd then ((0 : ℂ) : OnePoint ℂ)
        else if p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst then (∞ : OnePoint ℂ)
        else OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst := by
  rw [omegaCrossRatio]

/-- On a generic pair (`p.fst ∉ {q.fst, 1/q.snd}` and `p.snd ∉ {q.snd, 1/q.fst}`), the triple
`(q.fst, 1/p.snd, 1/q.snd)` is pairwise distinct. -/
theorem pairwise_ne_of_crossRatio_generic {p q : OmegaDomain}
    (h0 : ¬ (p.fst = q.fst ∨ p.snd = q.snd))
    (hinf : ¬ (p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst)) :
    q.fst ≠ invOnePoint p.snd ∧ q.fst ≠ invOnePoint q.snd ∧
      invOnePoint p.snd ≠ invOnePoint q.snd := by
  refine ⟨fun h ↦ hinf (Or.inr ?_), q.fst_ne_invOnePoint_snd, fun h ↦ h0 (Or.inr ?_)⟩
  · simpa [invOnePoint_invOnePoint] using congrArg invOnePoint h.symm
  · exact invOnePoint_inj.mp h

theorem omegaCrossRatio_of_generic {p q : OmegaDomain}
    (h0 : ¬ (p.fst = q.fst ∨ p.snd = q.snd))
    (hinf : ¬ (p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst)) :
    omegaCrossRatio p q =
      OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst := by
  classical
  rw [omegaCrossRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hinf]

@[simp] theorem omegaCrossRatio_eq_zero_iff (p q : OmegaDomain) :
    omegaCrossRatio p q = ((0 : ℂ) : OnePoint ℂ) ↔ p.fst = q.fst ∨ p.snd = q.snd := by
  classical
  rw [omegaCrossRatio_def]; split_ifs with h0 hinf
  · exact iff_of_true rfl h0
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h h0⟩
  · exact ⟨fun h ↦ absurd (Or.inl (OnePoint.crossRatio_eq_zero_iff.mp h).2) h0,
      fun h ↦ absurd h h0⟩

@[simp] theorem omegaCrossRatio_eq_infty_iff (p q : OmegaDomain) :
    omegaCrossRatio p q = (∞ : OnePoint ℂ) ↔
      p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst := by
  classical
  rw [omegaCrossRatio_def]; split_ifs with h0 hinf
  · refine ⟨fun h ↦ by simp at h, ?_⟩
    rintro (h | h) <;> rcases h0 with h' | h'
    · exact False.elim (q.fst_ne_invOnePoint_snd (h'.symm.trans h))
    · exact False.elim (p.fst_ne_invOnePoint_snd (by rw [h, h']))
    · exact False.elim (p.snd_ne_invOnePoint_fst (by rw [h, h']))
    · exact False.elim (q.snd_ne_invOnePoint_fst (h'.symm.trans h))
  · exact iff_of_true rfl hinf
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hinf⟩
    rcases OnePoint.crossRatio_eq_infty_iff.mp h with h | h
    · exact absurd (pairwise_ne_of_crossRatio_generic h0 hinf) h
    · exact Or.inl h

theorem omegaCrossRatio_ne_one (p q : OmegaDomain) :
    omegaCrossRatio p q ≠ ((1 : ℂ) : OnePoint ℂ) := by
  classical
  rw [omegaCrossRatio_def]; split_ifs with h0 hinf
  · simp
  · simp
  · exact fun h ↦ p.fst_ne_invOnePoint_snd (OnePoint.crossRatio_eq_one_iff.mp h).2

private lemma psiTzw_eq_iff (a b : ℂ) (hab : a * b ≠ 1) (x y : OnePoint ℂ) :
    psiTzw a b hab x = y ↔ x = psiTzw a b hab y :=
  ⟨fun h ↦ by have h' := congrArg (psiTzw a b hab) h
              rwa [← Diffeomorph.mul_apply, psiTzw_mul_self, Diffeomorph.one_apply] at h',
   fun h ↦ by have h' := congrArg (psiTzw a b hab) h
              rwa [← Diffeomorph.mul_apply, psiTzw_mul_self, Diffeomorph.one_apply] at h'⟩

/-- For `(u, v) ∈ Ω ∩ (ℂ × ℂ)`, the cross ratio equals the coordinate product of `T_{u, v}(p)`:
`omegaCrossRatio p (coeProdOmega u v huv) = omegaCoordProd (omegaTzw u v huv p)`. -/
theorem omegaCrossRatio_eq_coordProd_omegaTzw (p : OmegaDomain) {u v : ℂ} (huv : u * v ≠ 1) :
    omegaCrossRatio p (coeProdOmega u v huv) = omegaCoordProd (omegaTzw u v huv p) := by
  have h0_iff : (p.fst = (u : OnePoint ℂ) ∨ p.snd = (v : OnePoint ℂ)) ↔
      ((omegaTzw u v huv p).fst = ((0 : ℂ) : OnePoint ℂ) ∨
        (omegaTzw u v huv p).snd = ((0 : ℂ) : OnePoint ℂ)) := by
    simp only [fst_omegaTzw, snd_omegaTzw, psiTzw_eq_iff, psiTzw_zero]
  have hinf_iff : (p.fst = invOnePoint (v : OnePoint ℂ) ∨ p.snd = invOnePoint (u : OnePoint ℂ)) ↔
      ((omegaTzw u v huv p).fst = (∞ : OnePoint ℂ) ∨
        (omegaTzw u v huv p).snd = (∞ : OnePoint ℂ)) := by
    simp only [fst_omegaTzw, snd_omegaTzw, psiTzw_eq_iff, psiTzw_infty]
  by_cases h0 : p.fst = (u : OnePoint ℂ) ∨ p.snd = (v : OnePoint ℂ)
  · rw [(omegaCrossRatio_eq_zero_iff p (coeProdOmega u v huv)).mpr (by simpa using h0),
      ((omegaCoordProd_eq_zero_iff (omegaTzw u v huv p)).mpr (h0_iff.mp h0)).symm]
  · by_cases hinf : p.fst = invOnePoint (v : OnePoint ℂ) ∨ p.snd = invOnePoint (u : OnePoint ℂ)
    · rw [(omegaCrossRatio_eq_infty_iff p (coeProdOmega u v huv)).mpr (by simpa using hinf),
        ((omegaCoordProd_eq_infty_iff (omegaTzw u v huv p)).mpr (hinf_iff.mp hinf)).symm]
    · have hTp_ne_zero := mt h0_iff.mpr h0; have hTp_ne_inf := mt hinf_iff.mpr hinf
      rw [not_or] at hTp_ne_zero hTp_ne_inf
      obtain ⟨z', hz'⟩ := OnePoint.ne_infty_iff_exists.mp hTp_ne_inf.1
      obtain ⟨w', hw'⟩ := OnePoint.ne_infty_iff_exists.mp hTp_ne_inf.2
      have hzw' := mul_ne_one_of_fst_snd_coe hz'.symm hw'.symm
      have hw'_ne0 : w' ≠ 0 := fun hw0 ↦ hTp_ne_zero.2 (by rw [← hw', hw0])
      have hTp : omegaTzw u v huv p = coeProdOmega z' w' hzw' :=
        omegaDomain_ext_fst_snd (by simpa using hz'.symm) (by simpa using hw'.symm)
      rw [hTp, omegaCoordProd_coeProd,
        omegaCrossRatio_of_generic (by simpa using h0) (by simpa using hinf)]
      simp only [fst_coeProdOmega, snd_coeProdOmega]
      obtain ⟨g, hg⟩ := psiTzw_exists_gl u v huv
      rw [← OnePoint.crossRatio_gl_smul g]
      have hg2 : g • invOnePoint p.snd = invOnePoint (w' : OnePoint ℂ) := by
        have hi := congrArg (fun f : RiemannSphereAut ↦ invOnePoint (f p.snd))
          (invOnePointAut_mul_psiTzw_mul_invOnePointAut u v huv)
        simp only [Diffeomorph.mul_apply, invOnePointAut_apply, invOnePoint_invOnePoint,
          ← snd_omegaTzw u v huv p, ← hw'] at hi
        rwa [← hg]
      rw [show g • (u : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) by rw [← hg, psiTzw_self], hg2,
        show g • invOnePoint (v : OnePoint ℂ) = (∞ : OnePoint ℂ) by
          rw [← hg, psiTzw_eq_iff, psiTzw_infty],
        show g • p.fst = (z' : OnePoint ℂ) by rw [← hg, ← fst_omegaTzw u v huv p, hz'],
        invOnePoint_coe hw'_ne0, OnePoint.crossRatio_coe_coe_infty_coe (a := 0) (b := w'⁻¹)
          (fun h ↦ inv_ne_zero hw'_ne0 h.symm) z']
      congr 1; field_simp [hw'_ne0]; ring

/-- Explicit affine formula for `omegaCrossRatio` when both points lie in `ℂ × ℂ` and the
denominator `(1 - z * v) * (1 - u * w)` is nonzero. -/
theorem omegaCrossRatio_coeProd_of_ne {z w u v : ℂ} (hzw : z * w ≠ 1) (huv : u * v ≠ 1)
    (hzv : z * v ≠ 1) (huw : u * w ≠ 1) :
    omegaCrossRatio (coeProdOmega z w hzw) (coeProdOmega u v huv) =
      ((((u - z) * (v - w)) / ((1 - z * v) * (1 - u * w)) : ℂ) : OnePoint ℂ) := by
  have hvz := one_sub_mul_ne_zero hzv
  have huw' : 1 - u * w ≠ 0 := sub_ne_zero.mpr huw.symm
  have h1zv : 1 - z * v ≠ 0 := sub_ne_zero.mpr hzv.symm
  have hprod : ((u - z) / (1 - v * z)) * ((v - w) / (1 - u * w)) ≠ 1 := by
    intro h; have hmul := congrArg (· * ((1 - z * v) * (1 - u * w))) h
    rw [show 1 - v * z = 1 - z * v by ring, div_mul_div_comm,
      div_mul_cancel₀ _ (mul_ne_zero h1zv huw'), one_mul] at hmul
    have hid : (1 - z * v) * (1 - u * w) - (u - z) * (v - w) = (1 - u * v) * (1 - z * w) := by
      ring
    rw [hmul, sub_self] at hid
    exact mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr hzw.symm) hid.symm
  have ht : omegaTzw u v huv (coeProdOmega z w hzw) =
      coeProdOmega ((u - z) / (1 - v * z)) ((v - w) / (1 - u * w)) hprod :=
    OmegaDomain.ext (omegaTzw_coeProd_of_ne u v huv hzw hvz huw')
  rw [omegaCrossRatio_eq_coordProd_omegaTzw, ht, omegaCoordProd_coeProd]
  congr 1; rw [div_mul_div_comm, show 1 - v * z = 1 - z * v by ring]

private lemma omegaCrossRatio_congr_of_map (f : OmegaDomain → OmegaDomain)
    (h0_iff : ∀ p q, ((f p).fst = (f q).fst ∨ (f p).snd = (f q).snd) ↔
      (p.fst = q.fst ∨ p.snd = q.snd))
    (hinf_iff : ∀ p q, ((f p).fst = invOnePoint (f q).snd ∨
      (f p).snd = invOnePoint (f q).fst) ↔ (p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst))
    (hgen : ∀ p q, ¬ (p.fst = q.fst ∨ p.snd = q.snd) →
      ¬ (p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst) →
      OnePoint.crossRatio (f q).fst (invOnePoint (f p).snd) (invOnePoint (f q).snd) (f p).fst =
        OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst)
    (p q : OmegaDomain) : omegaCrossRatio (f p) (f q) = omegaCrossRatio p q := by
  by_cases h0 : p.fst = q.fst ∨ p.snd = q.snd
  · rw [(omegaCrossRatio_eq_zero_iff _ _).mpr ((h0_iff p q).mpr h0),
      (omegaCrossRatio_eq_zero_iff p q).mpr h0]
  · by_cases hinf : p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst
    · rw [(omegaCrossRatio_eq_infty_iff _ _).mpr ((hinf_iff p q).mpr hinf),
        (omegaCrossRatio_eq_infty_iff p q).mpr hinf]
    · rw [omegaCrossRatio_of_generic (mt (h0_iff p q).mp h0) (mt (hinf_iff p q).mp hinf),
        omegaCrossRatio_of_generic h0 hinf, hgen p q h0 hinf]

private lemma crossRatio_swap_both {a b c d : OnePoint ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    OnePoint.crossRatio c d a b = OnePoint.crossRatio a b c d := by
  have hcr_ne : OnePoint.crossRatio a b c d ≠ (∞ : OnePoint ℂ) := by
    rw [ne_eq, OnePoint.crossRatio_eq_infty_iff, not_or]
    exact ⟨not_not.mpr ⟨hab, hac, hbc⟩, hcd.symm⟩
  obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hcr_ne
  have ht0 : t ≠ 0 := by
    intro h; have h0 : OnePoint.crossRatio a b c d = ((0 : ℂ) : OnePoint ℂ) := by rw [← ht, h]
    exact had (OnePoint.crossRatio_eq_zero_iff.mp h0).2.symm
  have h1 := OnePoint.crossRatio_swap_first_third ht.symm ht0
  have h2 := OnePoint.crossRatio_swap_second_fourth h1 (inv_ne_zero ht0); rwa [inv_inv, ht] at h2

private lemma invOnePoint_eq_comm (x y : OnePoint ℂ) : invOnePoint x = y ↔ x = invOnePoint y :=
  ⟨fun h ↦ by rw [← h, invOnePoint_invOnePoint], fun h ↦ by rw [h, invOnePoint_invOnePoint]⟩

/-- `omegaCrossRatio` is invariant under `omegaFlip`. -/
theorem omegaCrossRatio_omegaFlip (p q : OmegaDomain) :
    omegaCrossRatio (omegaFlip p) (omegaFlip q) = omegaCrossRatio p q :=
  omegaCrossRatio_congr_of_map omegaFlip
    (fun p q ↦ by simp only [fst_omegaFlip, snd_omegaFlip, invOnePoint_inj]; exact or_comm)
    (fun p q ↦ by
      simp only [fst_omegaFlip, snd_omegaFlip, invOnePoint_invOnePoint, invOnePoint_eq_comm]
      exact or_comm)
    (fun p q h0 hinf ↦ by
      have hne := pairwise_ne_of_crossRatio_generic h0 hinf
      simp only [fst_omegaFlip, snd_omegaFlip, invOnePoint_invOnePoint]
      exact crossRatio_swap_both hne.1 hne.2.1 hne.2.2 (fun h ↦ h0 (Or.inl h.symm))
        (fun h ↦ hinf (Or.inl h.symm))) p q

/-- For `(u, v) ∈ Ω ∩ (widehat{\mathbb{C}}^* × \widehat{\mathbb{C}}^*)`, the cross ratio equals
the coordinate product of $\widetilde{T}_{u, v}(p)$. -/
theorem omegaCrossRatio_eq_coordProd_omegaTzwTilde (p : OmegaDomain) {u v : OnePoint ℂ}
    (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) (hv : v ≠ ((0 : ℂ) : OnePoint ℂ))
    (huv : (u, v) ∈ omegaSet) :
    omegaCrossRatio p (OmegaDomain.mk (u, v) huv) =
      omegaCoordProd (omegaTzwTilde u v hu hv huv p) := by
  rw [omegaTzwTilde_def, Diffeomorph.mul_apply,
    ← omegaCrossRatio_eq_coordProd_omegaTzw (omegaFlip p) (invChart_snd_mul_fst_ne_one hu hv huv),
    ← omegaFlip_mk_eq_coeProd hu hv huv, omegaCrossRatio_omegaFlip]

private lemma sphereAut_apply_eq_iff (ψ : RiemannSphereAut) (x y : OnePoint ℂ) :
    ψ x = ψ y ↔ x = y := ψ.injective.eq_iff

private lemma omegaAut_apply_eq_const_iff (T : OmegaAut) {q c : OmegaDomain} (hq : T q = c)
    (p : OmegaDomain) : T p = c ↔ p = q := by rw [← hq]; exact T.injective.eq_iff

/-- Every `inducedOmegaAut ψ` preserves `omegaCrossRatio`. -/
theorem omegaCrossRatio_inducedOmegaAut (ψ : RiemannSphereAut) (p q : OmegaDomain) :
    omegaCrossRatio (inducedOmegaAut ψ p) (inducedOmegaAut ψ q) = omegaCrossRatio p q := by
  obtain ⟨g, hg⟩ := ψ.exists_coe_eq_smul (by simp)
  exact omegaCrossRatio_congr_of_map (inducedOmegaAut ψ)
    (fun p q ↦ by
      simp only [fst_inducedOmegaAut, snd_inducedOmegaAut, sphereAut_apply_eq_iff, invOnePoint_inj])
    (fun p q ↦ by
      simp only [fst_inducedOmegaAut, snd_inducedOmegaAut, invOnePoint_invOnePoint,
        sphereAut_apply_eq_iff, invOnePoint_eq_comm])
    (fun p q _ _ ↦ by
      simp only [fst_inducedOmegaAut, snd_inducedOmegaAut, invOnePoint_invOnePoint, hg]
      exact OnePoint.crossRatio_gl_smul g _ _ _ _) p q

/-- `omegaSwap` preserves `omegaCrossRatio`. -/
theorem omegaCrossRatio_omegaSwap (p q : OmegaDomain) :
    omegaCrossRatio (omegaSwap p) (omegaSwap q) = omegaCrossRatio p q :=
  omegaCrossRatio_congr_of_map omegaSwap
    (fun p q ↦ by simp only [fst_omegaSwap, snd_omegaSwap]; exact or_comm)
    (fun p q ↦ by simp only [fst_omegaSwap, snd_omegaSwap]; exact or_comm)
    (fun p q h0 hinf ↦ by
      have hne := pairwise_ne_of_crossRatio_generic h0 hinf
      simp only [fst_omegaSwap, snd_omegaSwap]
      rw [← OnePoint.crossRatio_gl_smul invOnePointGL]
      simp only [← invOnePoint_eq_smul, invOnePoint_invOnePoint]
      exact crossRatio_swap_both hne.1 hne.2.1 hne.2.2 (fun h ↦ h0 (Or.inl h.symm))
        (fun h ↦ hinf (Or.inl h.symm))) p q

/-- Invariance of `omegaCrossRatio` under the full Möbius group $\mathcal{M}$. -/
@[simp] theorem omegaCrossRatio_moebius {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (p q : OmegaDomain) : omegaCrossRatio (T p) (T q) = omegaCrossRatio p q := by
  rw [mem_omegaMoebiusSubgroup_iff] at hT
  rcases hT with ⟨ψ, rfl | rfl⟩
  · exact omegaCrossRatio_inducedOmegaAut ψ p q
  · rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, omegaCrossRatio_inducedOmegaAut,
      omegaCrossRatio_omegaSwap]

private lemma exists_moebius_map_to_origin (q : OmegaDomain) :
    ∃ T ∈ omegaMoebiusSubgroup, T q = omegaOrigin := by
  rcases omegaDomain_dichotomy q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h1
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h2
    have huv := mul_ne_one_of_fst_snd_coe hu.symm hv.symm
    have hq : q = coeProdOmega u v huv :=
      omegaDomain_ext_fst_snd (by simpa using hu.symm) (by simpa using hv.symm)
    exact ⟨omegaTzw u v huv, omegaTzw_mem_omegaMoebiusSubgroup u v huv, by rw [hq, omegaTzw_self]⟩
  · exact ⟨omegaTzwTilde q.fst q.snd h1 h2 q.mem_omegaSet,
      omegaTzwTilde_mem_omegaMoebiusSubgroup _ _ h1 h2 q.mem_omegaSet,
      omegaTzwTilde_self q.fst q.snd h1 h2 q.mem_omegaSet⟩

private lemma stabilizer_pre_swap {x target : OmegaDomain}
    (h : ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧ R (omegaSwap x) = target) :
    ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧ R x = target := by
  obtain ⟨R, hR, hR0, hRx⟩ := h
  exact ⟨R * omegaSwap, omegaMoebiusSubgroup.mul_mem hR omegaSwap_mem_omegaMoebiusSubgroup,
    by simp [hR0], by simp [hRx]⟩

private lemma exists_stabilizer_fst_zero {x : OmegaDomain} (hx0 : x ≠ omegaOrigin)
    (h1 : x.fst = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧
      R x = coeProdOmega 1 0 (by simp) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (by
    have hs := x.snd_ne_invOnePoint_fst; rwa [h1, invOnePoint_zero] at hs)
  have hw0 : w ≠ 0 := fun h ↦ hx0 (omegaDomain_ext_fst_snd (h1.trans fst_omegaOrigin.symm)
    (by rw [← hw, h, snd_omegaOrigin]))
  let γ : ℂˣ := (Units.mk0 w hw0)⁻¹
  exact ⟨omegaRho γ * omegaSwap, omegaMoebiusSubgroup.mul_mem
    (omegaRho_mem_omegaMoebiusSubgroup γ) omegaSwap_mem_omegaMoebiusSubgroup,
    by simp, omegaDomain_ext_fst_snd (by simp [γ, ← hw, inv_mul_cancel₀ hw0]) (by simp [h1])⟩

private lemma exists_stabilizer_fst_infty {x : OmegaDomain} (hxi : x ≠ omegaInfty)
    (h1 : x.fst = (∞ : OnePoint ℂ)) :
    ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧
      R x = OmegaDomain.mk ((1 : ℂ), (∞ : OnePoint ℂ)) (by simp) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp fun h ↦
    hxi (omegaDomain_ext_fst_snd (h1.trans fst_omegaInfty.symm) (h.trans snd_omegaInfty.symm))
  have hw0 : w ≠ 0 := mem_omegaSet_infty_coe_iff.mp (by
    have hm := x.mem_omegaSet
    rwa [show (x : OnePoint ℂ × OnePoint ℂ) = (x.fst, x.snd) from rfl, h1, ← hw] at hm)
  let γ : ℂˣ := (Units.mk0 w hw0)⁻¹
  exact ⟨omegaRho γ * omegaSwap, omegaMoebiusSubgroup.mul_mem
    (omegaRho_mem_omegaMoebiusSubgroup γ) omegaSwap_mem_omegaMoebiusSubgroup,
    by simp, omegaDomain_ext_fst_snd (by simp [γ, ← hw, inv_mul_cancel₀ hw0]) (by simp [h1])⟩

private lemma exists_stabilizer_canonical (x : OmegaDomain) (hx0 : x ≠ omegaOrigin)
    (hxi : x ≠ omegaInfty) :
    (omegaCoordProd x = ((0 : ℂ) : OnePoint ℂ) →
      ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧ R x = coeProdOmega 1 0 (by simp)) ∧
    (omegaCoordProd x = (∞ : OnePoint ℂ) →
      ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧
        R x = OmegaDomain.mk ((1 : ℂ), (∞ : OnePoint ℂ)) (by simp)) ∧
    (∀ c : ℂ, c ≠ 0 → (hc1 : c ≠ 1) → omegaCoordProd x = (c : OnePoint ℂ) →
      ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧
        R x = coeProdOmega 1 c (by simpa using hc1)) := by
  refine ⟨fun hcz ↦ ?_, fun hci ↦ ?_, fun c hc hc1 hcc ↦ ?_⟩
  · rcases (omegaCoordProd_eq_zero_iff x).mp hcz with h1 | h2
    · exact exists_stabilizer_fst_zero hx0 h1
    · exact stabilizer_pre_swap (exists_stabilizer_fst_zero
        (fun h ↦ hx0 (by simpa using congrArg omegaSwap h)) h2)
  · rcases (omegaCoordProd_eq_infty_iff x).mp hci with h1 | h2
    · exact exists_stabilizer_fst_infty hxi h1
    · exact stabilizer_pre_swap (exists_stabilizer_fst_infty
        (fun h ↦ hxi (by simpa using congrArg omegaSwap h)) h2)
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp (fun h1 ↦
      (OnePoint.infty_ne_coe c).symm (hcc ▸ (omegaCoordProd_eq_infty_iff x).mpr (Or.inl h1)))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (fun h2 ↦
      (OnePoint.infty_ne_coe c).symm (hcc ▸ (omegaCoordProd_eq_infty_iff x).mpr (Or.inr h2)))
    have hzw_eq : z * w = c := by
      have hxp : x = coeProdOmega z w (mul_ne_one_of_fst_snd_coe hz.symm hw.symm) :=
        omegaDomain_ext_fst_snd hz.symm hw.symm
      rw [hxp, omegaCoordProd_coeProd, OnePoint.coe_eq_coe] at hcc; exact hcc
    have hz0 : z ≠ 0 := fun h ↦ hc (by rw [← hzw_eq, h, zero_mul])
    let γ : ℂˣ := (Units.mk0 z hz0)⁻¹
    exact ⟨omegaRho γ, omegaRho_mem_omegaMoebiusSubgroup γ, omegaRho_omegaOrigin γ,
      omegaDomain_ext_fst_snd (by simp [γ, ← hz, inv_mul_cancel₀ hz0])
        (by simp [γ, ← hw, ← hzw_eq])⟩

private lemma omegaCrossRatio_omegaOrigin_right (x : OmegaDomain) :
    omegaCrossRatio x omegaOrigin = omegaCoordProd x := by
  rw [omegaOrigin_def]
  exact (omegaCrossRatio_eq_coordProd_omegaTzw x (u := 0) (v := 0) (by simp)).trans
    (by rw [omegaTzw_zero_zero, omegaCoordProd_omegaRho])

private lemma exists_stabilizer_map_of_coordProd_eq {r r' : OmegaDomain}
    (hr : omegaCoordProd r = omegaCoordProd r')
    (h0 : r = omegaOrigin ↔ r' = omegaOrigin) (hinf : r = omegaInfty ↔ r' = omegaInfty) :
    ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧ R r = r' := by
  by_cases hr0 : r = omegaOrigin
  · exact ⟨1, omegaMoebiusSubgroup.one_mem, rfl, by rw [hr0, h0.mp hr0]; rfl⟩
  · have hr0' : r' ≠ omegaOrigin := mt h0.mpr hr0
    by_cases hri : r = omegaInfty
    · exact ⟨1, omegaMoebiusSubgroup.one_mem, rfl, by rw [hri, hinf.mp hri]; rfl⟩
    · have hri' : r' ≠ omegaInfty := mt hinf.mpr hri
      have hcombine : ∀ target : OmegaDomain,
          (∃ R₁ ∈ omegaMoebiusSubgroup, R₁ omegaOrigin = omegaOrigin ∧ R₁ r = target) →
          (∃ R₂ ∈ omegaMoebiusSubgroup, R₂ omegaOrigin = omegaOrigin ∧ R₂ r' = target) →
          ∃ R ∈ omegaMoebiusSubgroup, R omegaOrigin = omegaOrigin ∧ R r = r' := by
        rintro target ⟨R₁, hR₁, hR₁0, hR₁r⟩ ⟨R₂, hR₂, hR₂0, hR₂r'⟩
        refine ⟨R₂⁻¹ * R₁, omegaMoebiusSubgroup.mul_mem (omegaMoebiusSubgroup.inv_mem hR₂) hR₁,
          ?_, ?_⟩
        · rw [Diffeomorph.mul_apply, hR₁0, Diffeomorph.inv_apply]
          conv_lhs => rw [← hR₂0]
          exact R₂.symm_apply_apply omegaOrigin
        · rw [Diffeomorph.mul_apply, hR₁r, Diffeomorph.inv_apply]
          conv_lhs => rw [← hR₂r']
          exact R₂.symm_apply_apply r'
      generalize hcr : omegaCoordProd r = v
      have hcr' : omegaCoordProd r' = v := hr.symm.trans hcr
      induction v using OnePoint.rec with
      | infty =>
        exact hcombine _ ((exists_stabilizer_canonical r hr0 hri).2.1 hcr)
          ((exists_stabilizer_canonical r' hr0' hri').2.1 hcr')
      | coe c =>
        by_cases hc : c = 0
        · subst hc
          exact hcombine _ ((exists_stabilizer_canonical r hr0 hri).1 hcr)
            ((exists_stabilizer_canonical r' hr0' hri').1 hcr')
        · have hc1 : c ≠ 1 := fun h1 ↦ omegaCrossRatio_ne_one r omegaOrigin
            ((omegaCrossRatio_omegaOrigin_right r).trans (hcr.trans (by rw [h1])))
          exact hcombine _ ((exists_stabilizer_canonical r hr0 hri).2.2 c hc hc1 hcr)
            ((exists_stabilizer_canonical r' hr0' hri').2.2 c hc hc1 hcr')

/-- Sharp global characterization of simultaneous $\mathcal{M}$-orbits of arbitrary pairs
`(p, q)` and `(p', q')` in $\Omega$:
`∃ T ∈ omegaMoebiusSubgroup, T p = p' ∧ T q = q'` holds iff
`omegaCrossRatio p q = omegaCrossRatio p' q'`, `p = q ↔ p' = q'`, and
`p = omegaFlip q ↔ p' = omegaFlip q'`. -/
theorem exists_moebius_map_pair_iff (p q p' q' : OmegaDomain) :
    (∃ T ∈ omegaMoebiusSubgroup, T p = p' ∧ T q = q') ↔
      omegaCrossRatio p q = omegaCrossRatio p' q' ∧
        (p = q ↔ p' = q') ∧ (p = omegaFlip q ↔ p' = omegaFlip q') := by
  constructor
  · rintro ⟨T, hT, rfl, rfl⟩
    refine ⟨(omegaCrossRatio_moebius hT p q).symm, T.injective.eq_iff.symm, ?_⟩
    have hcomm := congrArg (fun f : OmegaAut ↦ f q) (omegaFlip_mul_comm_of_mem_moebius hT)
    simp only [Diffeomorph.mul_apply] at hcomm; rw [hcomm]; exact T.injective.eq_iff.symm
  · rintro ⟨hcr, hdiag, hfdiag⟩
    obtain ⟨U₁, hU₁, hU₁q⟩ := exists_moebius_map_to_origin q
    obtain ⟨U₂, hU₂, hU₂q'⟩ := exists_moebius_map_to_origin q'
    have hcr_r : omegaCoordProd (U₁ p) = omegaCoordProd (U₂ p') := by
      rw [← omegaCrossRatio_omegaOrigin_right, ← hU₁q, omegaCrossRatio_moebius hU₁ p q, hcr,
        ← omegaCrossRatio_moebius hU₂ p' q', hU₂q', omegaCrossRatio_omegaOrigin_right]
    have h0_r : U₁ p = omegaOrigin ↔ U₂ p' = omegaOrigin := by
      rw [omegaAut_apply_eq_const_iff U₁ hU₁q, omegaAut_apply_eq_const_iff U₂ hU₂q']; exact hdiag
    have hinf_r : U₁ p = omegaInfty ↔ U₂ p' = omegaInfty := by
      have hcomm1 := congrArg (fun f : OmegaAut ↦ f q) (omegaFlip_mul_comm_of_mem_moebius hU₁)
      have hcomm2 := congrArg (fun f : OmegaAut ↦ f q') (omegaFlip_mul_comm_of_mem_moebius hU₂)
      simp only [Diffeomorph.mul_apply, hU₁q, hU₂q', omegaFlip_omegaOrigin] at hcomm1 hcomm2
      rw [omegaAut_apply_eq_const_iff U₁ hcomm1.symm,
        omegaAut_apply_eq_const_iff U₂ hcomm2.symm]; exact hfdiag
    obtain ⟨R, hR, hR0, hRr⟩ := exists_stabilizer_map_of_coordProd_eq hcr_r h0_r hinf_r
    refine ⟨U₂⁻¹ * R * U₁, omegaMoebiusSubgroup.mul_mem
      (omegaMoebiusSubgroup.mul_mem (omegaMoebiusSubgroup.inv_mem hU₂) hR) hU₁,
      by rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, hRr, Diffeomorph.inv_apply,
        U₂.symm_apply_apply],
      by rw [Diffeomorph.mul_apply, Diffeomorph.mul_apply, hU₁q, hR0, ← hU₂q',
        Diffeomorph.inv_apply, U₂.symm_apply_apply]⟩

/-- Generic case of `\label{lem:scalarproductforautomorphisms}` (`l.1334–1339`): when the cross
ratio avoids `0` and `∞`, equality of cross ratios alone is equivalent to the existence of
`T ∈ omegaMoebiusSubgroup` mapping `(p, q)` to `(p', q')`. -/
theorem exists_moebius_map_pair_iff_of_ne_zero_ne_infty {p q : OmegaDomain}
    (hpq0 : omegaCrossRatio p q ≠ ((0 : ℂ) : OnePoint ℂ))
    (hpqinf : omegaCrossRatio p q ≠ (∞ : OnePoint ℂ)) (p' q' : OmegaDomain) :
    (∃ T ∈ omegaMoebiusSubgroup, T p = p' ∧ T q = q') ↔
      omegaCrossRatio p q = omegaCrossRatio p' q' := by
  rw [exists_moebius_map_pair_iff]
  refine ⟨fun h ↦ h.1, fun hcr ↦ ⟨hcr, ?_, ?_⟩⟩
  · have hnpq : p ≠ q := fun h ↦ hpq0 ((omegaCrossRatio_eq_zero_iff p q).mpr (Or.inl (by rw [h])))
    have hnpq' : p' ≠ q' := fun h ↦
      hpq0 (hcr.trans ((omegaCrossRatio_eq_zero_iff p' q').mpr (Or.inl (by rw [h]))))
    exact ⟨fun h ↦ absurd h hnpq, fun h ↦ absurd h hnpq'⟩
  · have hnfpq : p ≠ omegaFlip q := fun h ↦ hpqinf ((omegaCrossRatio_eq_infty_iff p q).mpr
      (Or.inl (by rw [h, fst_omegaFlip])))
    have hnfpq' : p' ≠ omegaFlip q' := fun h ↦ hpqinf (hcr.trans
      ((omegaCrossRatio_eq_infty_iff p' q').mpr (Or.inl (by rw [h, fst_omegaFlip]))))
    exact ⟨fun h ↦ absurd h hnfpq, fun h ↦ absurd h hnfpq'⟩

/-! ### 5. Invariance of $\Delta_{zw}$ and $X_\mu(\Omega)$ under $\mathcal{M}$ (`l.1219–1223`) -/

private lemma continuous_precomp_omegaAut (T : OmegaAut)
    (hhol : ∀ F : holomorphicFunctionsOmega, IsHolomorphicOmega ((F : C(OmegaDomain, ℂ)) ∘ T)) :
    Continuous (fun F : holomorphicFunctionsOmega ↦ mkHolomorphicOmega (hhol F)) := by
  have : FirstCountableTopology C(OmegaDomain, ℂ) :=
    UniformSpace.firstCountableTopology C(OmegaDomain, ℂ)
  refine SeqContinuous.continuous fun u F hu ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have huK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((continuous_subtype_val.tendsto F).comp hu)) (T '' K) (hK.image T.continuous)
  rw [Metric.tendstoUniformlyOn_iff] at huK ⊢
  intro ε hε; filter_upwards [huK ε hε] with n hn q hq
  simp only [Function.comp_apply, coe_mkHolomorphicOmega]; exact hn (T q) ⟨q, hq, rfl⟩

private lemma isHolomorphicOmega_comp_omegaAut (T : OmegaAut) {F : OmegaDomain → ℂ}
    (hF : IsHolomorphicOmega F) : IsHolomorphicOmega (F ∘ T) := by
  rw [isHolomorphicOmega_def] at hF ⊢
  intro p; exact (hF (T p)).comp p (T.contMDiff.mdifferentiable (by simp) p)

private def compOmegaAutLinear (T : OmegaAut) :
    holomorphicFunctionsOmega →ₗ[ℂ] holomorphicFunctionsOmega where
  toFun F := mkHolomorphicOmega
    (isHolomorphicOmega_comp_omegaAut T (mem_holomorphicFunctionsOmega_iff.mp F.2))
  map_add' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]
  map_smul' _ _ := by ext1; ext1 p; simp [coe_mkHolomorphicOmega]

/-- Continuous linear equivalence on $\mathcal{H}(\Omega)$ given by precomposition with any
biholomorphic automorphism $T \in \mathrm{Aut}(\Omega)$. -/
def compOmegaAutCLM (T : OmegaAut) :
    holomorphicFunctionsOmega ≃L[ℂ] holomorphicFunctionsOmega :=
  ContinuousLinearEquiv.equivOfInverse
    ⟨compOmegaAutLinear T, continuous_precomp_omegaAut T fun F ↦
      isHolomorphicOmega_comp_omegaAut T (mem_holomorphicFunctionsOmega_iff.mp F.2)⟩
    ⟨compOmegaAutLinear T⁻¹, continuous_precomp_omegaAut T⁻¹ fun F ↦
      isHolomorphicOmega_comp_omegaAut T⁻¹ (mem_holomorphicFunctionsOmega_iff.mp F.2)⟩
    (fun F ↦ by ext1; ext1 p; simp [compOmegaAutLinear, coe_mkHolomorphicOmega])
    (fun F ↦ by ext1; ext1 p; simp [compOmegaAutLinear, coe_mkHolomorphicOmega])

@[simp] theorem compOmegaAutCLM_apply (T : OmegaAut) (F : holomorphicFunctionsOmega)
    (p : OmegaDomain) :
    ((compOmegaAutCLM T F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (F : C(OmegaDomain, ℂ)) (T p) := by
  rw [compOmegaAutCLM, ContinuousLinearEquiv.equivOfInverse_apply]
  change ((compOmegaAutLinear T F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p = _
  rw [compOmegaAutLinear, LinearMap.coe_mk, AddHom.coe_mk, coe_mkHolomorphicOmega,
    Function.comp_apply]

@[simp] theorem compOmegaAutCLM_one (F : holomorphicFunctionsOmega) :
    compOmegaAutCLM 1 F = F := by ext1; ext1 p; simp
theorem compOmegaAutCLM_mul (T₁ T₂ : OmegaAut) (F : holomorphicFunctionsOmega) :
    compOmegaAutCLM (T₁ * T₂) F = compOmegaAutCLM T₂ (compOmegaAutCLM T₁ F) := by
  ext1; ext1 p; simp
@[simp] theorem compOmegaAutCLM_symm (T : OmegaAut) :
    (compOmegaAutCLM T).symm = compOmegaAutCLM T⁻¹ :=
  DFunLike.ext _ _ fun F ↦ (compOmegaAutCLM T).symm_apply_eq.mpr
    (Subtype.ext <| ContinuousMap.ext fun p ↦ by simp [Diffeomorph.inv_apply])
theorem compOmegaAutCLM_omegaFlip : compOmegaAutCLM omegaFlip = compOmegaFlipCLM :=
  DFunLike.ext _ _ fun F ↦ Subtype.ext <| ContinuousMap.ext fun p ↦ by simp
theorem compOmegaAutCLM_omegaSwap : compOmegaAutCLM omegaSwap = compOmegaSwapCLM :=
  DFunLike.ext _ _ fun F ↦ Subtype.ext <| ContinuousMap.ext fun p ↦ by simp

private lemma mixedPartialZW_comp_diag (φ ψ φ' ψ' : ℂ → ℂ) {W : Set (ℂ × ℂ)}
    (hWo : IsOpen W)
    (hφ : ∀ q ∈ W, HasDerivAt φ (φ' q.1) q.1) (hψ : ∀ q ∈ W, HasDerivAt ψ (ψ' q.2) q.2)
    (hψ'_deriv : ∀ q ∈ W, DifferentiableAt ℂ ψ' q.2)
    {g : ℂ × ℂ → ℂ} (hg : DifferentiableOn ℂ g affineOmegaSet)
    (hmap : ∀ q ∈ W, (φ q.1, ψ q.2) ∈ affineOmegaSet) {p : ℂ × ℂ} (hp : p ∈ W) :
    mixedPartialZW (fun q ↦ g (φ q.1, ψ q.2)) p =
      φ' p.1 * ψ' p.2 * mixedPartialZW g (φ p.1, ψ p.2) := by
  let L : (ℂ × ℂ) → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun q ↦
    (φ' q.1 • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ψ' q.2 • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hL : ∀ q ∈ W, HasFDerivAt (fun r : ℂ × ℂ ↦ (φ r.1, ψ r.2)) (L q) q := fun q hq ↦
    ((hφ q hq).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
      ((hψ q hq).comp_hasFDerivAt q hasFDerivAt_snd)
  have hev_W : (fun q ↦ partialW (fun r ↦ g (φ r.1, ψ r.2)) q) =ᶠ[𝓝 p]
      fun q ↦ ψ' q.2 * partialW g (φ q.1, ψ q.2) := by
    filter_upwards [hWo.mem_nhds hp] with q hq
    have hcomp := ((hg.differentiableAt (isOpen_affineOmegaSet.mem_nhds
      (hmap q hq))).hasFDerivAt).comp q (hL q hq)
    have h01 : L q (0, 1) = ψ' q.2 • ((0, 1) : ℂ × ℂ) := by ext <;> simp [L]
    rw [Function.comp_def] at hcomp
    rw [partialW_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      h01, _root_.map_smul, smul_eq_mul, partialW_def]
  have hcompW := (((differentiableOn_partialW isOpen_affineOmegaSet hg).differentiableAt
    (isOpen_affineOmegaSet.mem_nhds (hmap p hp))).hasFDerivAt).comp p (hL p hp)
  rw [Function.comp_def] at hcompW
  have hprod := ((hψ'_deriv p hp).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd).mul hcompW
  have hfd := congrArg (fun D : (ℂ × ℂ) →L[ℂ] ℂ ↦ D (1, 0)) hprod.fderiv
  have h10 : L p (1, 0) = φ' p.1 • ((1, 0) : ℂ × ℂ) := by ext <;> simp [L]
  rw [mixedPartialZW_def, hev_W.fderiv_eq]
  change (fderiv ℂ ((ψ' ∘ Prod.snd) * (fun x : ℂ × ℂ ↦ partialW g (φ x.1, ψ x.2))) p) (1, 0) = _
  rw [hfd, add_apply, smul_apply, smul_apply, smul_apply, Function.comp_apply,
    show (ContinuousLinearMap.snd ℂ ℂ ℂ) (1, 0) = 0 from rfl]
  simp only [smul_eq_mul, mul_zero, add_zero]
  rw [ContinuousLinearMap.comp_apply, h10, _root_.map_smul, smul_eq_mul, ← mixedPartialZW_def]
  ring

private lemma laplaceOmega_comp_diag (T : OmegaAut) (φ ψ φ' ψ' : ℂ → ℂ) {W : Set (ℂ × ℂ)}
    (hWo : IsOpen W) (hW_sub : W ⊆ affineOmegaSet) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ W)
    (hφ : ∀ q ∈ W, HasDerivAt φ (φ' q.1) q.1) (hψ : ∀ q ∈ W, HasDerivAt ψ (ψ' q.2) q.2)
    (hψ'_deriv : ∀ q ∈ W, DifferentiableAt ℂ ψ' q.2)
    (hmap : ∀ q ∈ W, (φ q.1, ψ q.2) ∈ affineOmegaSet)
    (hT : ∀ (q : ℂ × ℂ) (hq : q ∈ W),
      T (coeProdOmega q.1 q.2 (mem_affineOmegaSet_iff.mp (hW_sub hq))) =
        coeProdOmega (φ q.1) (ψ q.2) (mem_affineOmegaSet_iff.mp (hmap q hq)))
    (hjac : ∀ q ∈ W, (1 - φ q.1 * ψ q.2) ^ 2 = (1 - q.1 * q.2) ^ 2 * (φ' q.1 * ψ' q.2))
    (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaAutCLM T F) = compOmegaAutCLM T (laplaceOmega F) := by
  refine sub_eq_zero.mp (eq_zero_of_eventuallyEq_zero_chart00 _ (hW_sub hp₀) ?_)
  have hf := (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00
  filter_upwards [hWo.mem_nhds hp₀] with q hq
  have hev_F : (((compOmegaAutCLM T F : holomorphicFunctionsOmega) :
      C(OmegaDomain, ℂ)) ∘ chart00Fun) =ᶠ[𝓝 q]
      fun r ↦ ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (φ r.1, ψ r.2) := by
    filter_upwards [hWo.mem_nhds hq] with r hr
    simp only [Function.comp_apply, compOmegaAutCLM_apply, chart00Fun_apply (hW_sub hr),
      chart00Fun_apply (hmap r hr)]
    exact congrArg (F : C(OmegaDomain, ℂ)) (hT r hr)
  have hmix := mixedPartialZW_comp_diag φ ψ φ' ψ' hWo hφ hψ hψ'_deriv hf hmap hq
  simp only [Function.comp_apply, Pi.zero_apply, Subalgebra.coe_sub, ContinuousMap.sub_apply,
    chart00Fun_apply (hW_sub hq)]
  rw [compOmegaAutCLM_apply, hT q hq, laplaceOmega_coeProdOmega, laplaceOmega_coeProdOmega,
    mixedPartialZW_congr_of_eventuallyEq hev_F, hmix, hjac q hq]
  ring

private lemma laplaceOmega_comp_omegaRho (γ : ℂˣ) (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaAutCLM (omegaRho γ) F) =
      compOmegaAutCLM (omegaRho γ) (laplaceOmega F) := by
  have hγ_cancel : ∀ z w : ℂ, ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w) = z * w := fun z w ↦ by
    calc ((γ : ℂ) * z) * (((γ⁻¹ : ℂˣ) : ℂ) * w)
        = ((γ : ℂ) * ((γ⁻¹ : ℂˣ) : ℂ)) * (z * w) := by ring
      _ = z * w := by rw [Units.mul_inv, one_mul]
  refine laplaceOmega_comp_diag (omegaRho γ) (fun z ↦ (γ : ℂ) * z)
    (fun w ↦ ((γ⁻¹ : ℂˣ) : ℂ) * w) (fun _ ↦ (γ : ℂ)) (fun _ ↦ ((γ⁻¹ : ℂˣ) : ℂ))
    isOpen_affineOmegaSet Subset.rfl (p₀ := (0, 0)) (by rw [mem_affineOmegaSet_iff]; norm_num)
    (fun q _ ↦ ((hasDerivAt_id q.1).const_mul (γ : ℂ)).congr_deriv (mul_one _))
    (fun q _ ↦ ((hasDerivAt_id q.2).const_mul ((γ⁻¹ : ℂˣ) : ℂ)).congr_deriv (mul_one _))
    (fun _ _ ↦ differentiableAt_const _)
    (fun q hq ↦ by rw [mem_affineOmegaSet_iff, hγ_cancel]; exact mem_affineOmegaSet_iff.mp hq)
    (fun _ _ ↦ omegaDomain_ext_fst_snd (by simp) (by simp))
    (fun q _ ↦ by rw [hγ_cancel, Units.mul_inv, mul_one]) F

private lemma hasDerivAt_mobius_frac (a b z : ℂ) (hz : 1 - b * z ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ (a - s) / (1 - b * s)) ((a * b - 1) / (1 - b * z) ^ 2) z := by
  have h1 : HasDerivAt (fun s : ℂ ↦ a - s) (-1) z :=
    ((hasDerivAt_const z a).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℂ ↦ 1 - b * s) (-b) z :=
    ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul b)).congr_deriv (by ring)
  exact (h1.div h2 hz).congr_deriv (by ring)

private lemma laplaceOmega_comp_omegaTzw (a b : ℂ) (hab : a * b ≠ 1)
    (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaAutCLM (omegaTzw a b hab) F) =
      compOmegaAutCLM (omegaTzw a b hab) (laplaceOmega F) := by
  let W : Set (ℂ × ℂ) :=
    affineOmegaSet ∩ {q : ℂ × ℂ | 1 - b * q.1 ≠ 0} ∩ {q : ℂ × ℂ | 1 - a * q.2 ≠ 0}
  have hWo : IsOpen W := (isOpen_affineOmegaSet.inter (isOpen_ne.preimage
    (continuous_const.sub (continuous_const.mul continuous_fst)))).inter
    (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_snd)))
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ W :=
    ⟨⟨by rw [mem_affineOmegaSet_iff]; norm_num, by simp⟩, by simp⟩
  have hmap_aff : ∀ q ∈ W,
      ((a - q.1) / (1 - b * q.1), (b - q.2) / (1 - a * q.2)) ∈ affineOmegaSet := by
    intro ⟨z, w⟩ ⟨⟨hzw, hz⟩, hw⟩; rw [mem_affineOmegaSet_iff] at hzw ⊢; intro hmul
    have hnum : (1 - b * z) * (1 - a * w) - (a - z) * (b - w) = (1 - a * b) * (1 - z * w) := by
      ring
    have heq0 : (a - z) * (b - w) = (1 - b * z) * (1 - a * w) := by
      have h' := congrArg (· * ((1 - b * z) * (1 - a * w))) hmul
      rwa [one_mul, div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hz hw)] at h'
    rw [heq0, sub_self] at hnum
    exact mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hzw.symm) hnum.symm
  refine laplaceOmega_comp_diag (omegaTzw a b hab) (fun z ↦ (a - z) / (1 - b * z))
    (fun w ↦ (b - w) / (1 - a * w)) (fun z ↦ (a * b - 1) / (1 - b * z) ^ 2)
    (fun w ↦ (b * a - 1) / (1 - a * w) ^ 2) hWo (fun _ hq ↦ hq.1.1) h00
    (fun q hq ↦ hasDerivAt_mobius_frac a b q.1 hq.1.2)
    (fun q hq ↦ hasDerivAt_mobius_frac b a q.2 hq.2)
    (fun q hq ↦ (differentiableAt_const (b * a - 1)).div
      (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul a)).pow 2)
      (pow_ne_zero 2 hq.2))
    hmap_aff (fun q hq ↦ OmegaDomain.ext
      (omegaTzw_coeProd_of_ne a b hab (mem_affineOmegaSet_iff.mp hq.1.1) hq.1.2 hq.2))
    (fun ⟨z, w⟩ ⟨⟨_, hbz⟩, haw⟩ ↦ ?_) F
  have hfac : 1 - (a - z) / (1 - b * z) * ((b - w) / (1 - a * w)) =
      (1 - a * b) * (1 - z * w) / ((1 - b * z) * (1 - a * w)) := by
    apply (eq_div_iff (mul_ne_zero hbz haw)).mpr
    calc (1 - (a - z) / (1 - b * z) * ((b - w) / (1 - a * w))) * ((1 - b * z) * (1 - a * w))
        = (1 - b * z) * (1 - a * w) -
            ((a - z) / (1 - b * z) * (1 - b * z)) * ((b - w) / (1 - a * w) * (1 - a * w)) := by
            ring
      _ = (1 - a * b) * (1 - z * w) := by rw [div_mul_cancel₀ _ hbz, div_mul_cancel₀ _ haw]; ring
  rw [hfac, div_pow, div_mul_div_comm, mul_div_assoc']; congr 1 <;> ring

/-- Invariance of the canonical Laplacian $\Delta_{zw}$ under the entire Möbius group
$\mathcal{M}$ (`l.1221`): $\Delta_{zw}(F \circ T) = (\Delta_{zw} F) \circ T$ for every
$T \in \mathcal{M}$ and $F \in \mathcal{H}(\Omega)$. -/
theorem laplaceOmega_comp_moebius {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (F : holomorphicFunctionsOmega) :
    laplaceOmega (compOmegaAutCLM T F) = compOmegaAutCLM T (laplaceOmega F) := by
  have hcl : T ∈ Subgroup.closure ({omegaFlip} ∪
      {U : OmegaAut | ∃ (z w : ℂ) (hzw : z * w ≠ 1), U = omegaTzw z w hzw} ∪
      Set.range omegaRho) := by rwa [omegaMoebiusSubgroup_closure_generators]
  revert F
  refine Subgroup.closure_induction (p := fun U _ ↦
    ∀ F : holomorphicFunctionsOmega, laplaceOmega (compOmegaAutCLM U F) =
      compOmegaAutCLM U (laplaceOmega F)) ?_ ?_ ?_ ?_ hcl
  · rintro U ((rfl | ⟨a, b, hab, rfl⟩) | ⟨γ, rfl⟩) F
    · simp [compOmegaAutCLM_omegaFlip, laplaceOmega_comp_omegaFlip]
    · exact laplaceOmega_comp_omegaTzw a b hab F
    · exact laplaceOmega_comp_omegaRho γ F
  · intro F; simp
  · intro U₁ U₂ _ _ ih₁ ih₂ F; rw [compOmegaAutCLM_mul, ih₂, ih₁, compOmegaAutCLM_mul]
  · intro U _ ih F
    have h := ih (compOmegaAutCLM U⁻¹ F)
    rw [← compOmegaAutCLM_mul, inv_mul_cancel, compOmegaAutCLM_one] at h
    have h' := congrArg (compOmegaAutCLM U⁻¹) h
    rwa [← compOmegaAutCLM_mul, mul_inv_cancel, compOmegaAutCLM_one, Eq.comm] at h'

/-- Every eigenspace $X_\mu(\Omega)$ of $\Delta_{zw}$ is invariant under precomposition by any
$T \in \mathcal{M}$ (`l.1222–1223`). -/
theorem compOmegaAutCLM_mem_eigenspaceOmega {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    {μ : ℂ} {F : holomorphicFunctionsOmega} (hF : F ∈ eigenspaceOmega μ) :
    compOmegaAutCLM T F ∈ eigenspaceOmega μ := by
  rw [mem_eigenspaceOmega_iff] at hF ⊢
  rw [laplaceOmega_comp_moebius hT, hF, (compOmegaAutCLM T).map_smul]

end

end Papers.arxiv_2312_12931

end
