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

public import Papers.arxiv_2312_12931.MoebiusInvariants
public import Papers.arxiv_2312_12931.OmegaSpectralSynthesis
public import Papers.arxiv_2312_12931.PFMSchauderBasis
public import Papers.arxiv_2312_12931.SphereMeasureInvariance

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Complex Zonal Harmonics on $\Omega$

Formalization of Section 6.2 (`l.1361–1459`) and Theorem `\label{thm:zonalIntro}` (`l.1224–1226`)
of Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified spherical
harmonics* (`arXiv:2312.12931`), proved under standard Lean axioms.

We establish the symmetry of `omegaCrossRatio` and the coordinate-product invariance of $P_0^{-m}$,
the rotated-diagonal conjugation relation for the orthonormal Poisson Fourier modes $Y_j^{-m}$, the
complex zonal harmonic $Z_m((z,w),(u,v)) = \sum_{j=-m}^m Y_j^{-m}(z,w) Y_{-j}^{-m}(u,v)$, its
exact identification with $(2m+1)(P_0^{-m} \circ T_{u,v})$ and $(2m+1)(P_0^{-m} \circ
\widetilde{T}_{u,v})$ via analytic continuation from $\mathrm{L}_{\widehat{\mathbb{C}}}$, the
Möbius pullback formula for $P_0^{-m} \circ T$ ($T \in \mathcal{M}$), the Möbius-orbit span
theorem for $X_{4m(m+1)}(\Omega)$, full $\mathcal{M}$-invariance and stabilizer uniqueness of
$Z_m(\cdot, q)$, and the symmetry, definiteness, and Fubini–Study reproducing property of $Z_m$.

## Main declarations

* `Papers.arxiv_2312_12931.omegaCrossRatio_symm`, `pfmFun_zero_of_coordProd_eq_infty`,
  `pfmFun_zero_eq_of_coordProd_eq`, `pfmFun_zero_omegaTzw_comm`,
  `pfmFun_zero_omegaTzwTilde_comm`.
* `Papers.arxiv_2312_12931.conj_orthonormalPFMScale`, `conj_orthonormalPFM_ellHatC`,
  `complexZonalHarmonic`, `complexZonalRight`, `complexZonalRight_mem_eigenspaceOmega`.
* `Papers.arxiv_2312_12931.complexZonalHarmonic_eq_pfmZero_omegaTzw`,
  `complexZonalHarmonic_eq_pfmZero_omegaTzwTilde`, `pfmFun_zero_comp_moebius`,
  `pfmFun_zero_comp_moebius_sum`, `pfmFun_zero_comp_inducedOmegaAut`,
  `pfmFun_zero_comp_inducedOmegaAut_mul_omegaSwap`.
* `Papers.arxiv_2312_12931.span_compOmegaAutCLM_moebius_pfmOmega_zero`.
* `Papers.arxiv_2312_12931.complexZonalHarmonic_moebius`, `complexZonalRight_ne_zero`,
  `compOmegaAutCLM_complexZonalRight_eq_self`, `eq_smul_complexZonalRight_iff`,
  `existsUnique_smul_complexZonalRight`, `exists_eigenspaceOmega_moebius_fixed_unique`.
* `Papers.arxiv_2312_12931.complexZonalHarmonic_symm`, `complexZonalHarmonic_self`,
  `reproducing_complexZonalHarmonic`, `reproducing_complexZonalHarmonic_left`.

## Source correspondence

* `\label{thm:zonalIntro}` (`l.1224–1226`): `exists_eigenspaceOmega_moebius_fixed_unique`.
* `\label{lem:Pullbackproposition}` (`l.1361–1370`): `pfmFun_zero_comp_moebius`,
  `pfmFun_zero_comp_moebius_sum`, `pfmFun_zero_comp_inducedOmegaAut`,
  `pfmFun_zero_comp_inducedOmegaAut_mul_omegaSwap`.
* Span remark (`l.1371–1373`): `span_compOmegaAutCLM_moebius_pfmOmega_zero`.
* `\label{def:complexzonal}` (`l.1384–1389`): `complexZonalHarmonic`, `complexZonalRight`.
* `\label{prop:zonaliszeroPoissonForier}` (`l.1395–1404`):
  `complexZonalHarmonic_eq_pfmZero_omegaTzw`, `complexZonalHarmonic_eq_pfmZero_omegaTzwTilde`.
* `\label{thm:zonalinvariance}` (`l.1411–1439`): `complexZonalHarmonic_moebius`,
  `eq_smul_complexZonalRight_iff`, `existsUnique_smul_complexZonalRight`.
* `\label{cor:zonalproperties}` (`l.1444–1459`): `complexZonalHarmonic_symm`,
  `complexZonalHarmonic_self`, `reproducing_complexZonalHarmonic`.

## Formalization Notes

* For $T = T_\psi \circ \mathcal{S}$, the base point in the pullback formula (`l.1367`) is
  $T^{-1}(0,0) = (1/\psi^{-1}(\infty), \psi^{-1}(0))$ rather than
  $(\psi^{-1}(0), 1/\psi^{-1}(\infty))$ (matching `pfmFun_zero_comp_inducedOmegaAut_mul_omegaSwap`;
  see `Papers/arxiv_2312_12931/README.md` under `## Formalization Notes`).
-/

public section

open Filter Finset Function MeasureTheory Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

private lemma omegaDomain_ext_fst_snd {p q : OmegaDomain}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  OmegaDomain.ext (Prod.ext h1 h2)

private lemma mul_ne_one_of_fst_snd_coe {p : OmegaDomain} {z w : ℂ}
    (hz : p.fst = (z : OnePoint ℂ)) (hw : p.snd = (w : OnePoint ℂ)) : z * w ≠ 1 := by
  have hm := p.mem_omegaSet
  rw [show (p : OnePoint ℂ × OnePoint ℂ) = (p.fst, p.snd) from rfl, hz, hw] at hm
  exact mem_omegaSet_coe_coe_iff.mp hm

private lemma invOnePoint_eq_comm (x y : OnePoint ℂ) : invOnePoint x = y ↔ x = invOnePoint y :=
  ⟨fun h ↦ by rw [← h, invOnePoint_invOnePoint], fun h ↦ by rw [h, invOnePoint_invOnePoint]⟩

private lemma two_mul_nat_add_one_ne_zero (m : ℕ) : (2 * (m : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (by positivity : (2 * (m : ℝ) + 1) ≠ 0)

private lemma coe_finset_sum_holomorphic {ι : Type*} (f : ι → holomorphicFunctionsOmega)
    (s : Finset ι) :
    ((∑ i ∈ s, f i : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) =
      ∑ i ∈ s, (f i : C(OmegaDomain, ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a : C(OmegaDomain, ℂ)) + ·) ih

private instance instFintypeDegreePfm (m : ℕ) : Fintype {n : ℤ // n.natAbs ≤ m} :=
  Fintype.ofEquiv {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}
    { toFun := fun n ↦ ⟨n.1, by rcases Finset.mem_Icc.mp n.2 with ⟨h1, h2⟩; omega⟩
      invFun := fun n ↦ ⟨n.1, Finset.mem_Icc.mpr ⟨by have := n.2; omega, by have := n.2; omega⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def mkPfmIdx (m : ℕ) (n : ℤ) (h : n.natAbs ≤ m) : pfmIndex := ⟨(m, n), h⟩

/-! ### 1. Cross-ratio symmetry and coordinate-product invariance of $P_0^{-m}$ -/

/-- Symmetry of the cross-ratio invariant on `OmegaDomain × OmegaDomain`:
`omegaCrossRatio p q = omegaCrossRatio q p`. -/
theorem omegaCrossRatio_symm (p q : OmegaDomain) :
    omegaCrossRatio p q = omegaCrossRatio q p := by
  by_cases h0 : p.fst = q.fst ∨ p.snd = q.snd
  · have h0' : q.fst = p.fst ∨ q.snd = p.snd := h0.imp Eq.symm Eq.symm
    rw [(omegaCrossRatio_eq_zero_iff p q).mpr h0,
      (omegaCrossRatio_eq_zero_iff q p).mpr h0']
  · have h0' : ¬ (q.fst = p.fst ∨ q.snd = p.snd) := fun h ↦ h0 (h.imp Eq.symm Eq.symm)
    by_cases hinf : p.fst = invOnePoint q.snd ∨ p.snd = invOnePoint q.fst
    · have hinf' : q.fst = invOnePoint p.snd ∨ q.snd = invOnePoint p.fst := by
        rcases hinf with h | h
        · exact Or.inr ((invOnePoint_eq_comm q.snd p.fst).mp h.symm)
        · exact Or.inl ((invOnePoint_eq_comm q.fst p.snd).mp h.symm)
      rw [(omegaCrossRatio_eq_infty_iff p q).mpr hinf,
        (omegaCrossRatio_eq_infty_iff q p).mpr hinf']
    · have hinf' : ¬ (q.fst = invOnePoint p.snd ∨ q.snd = invOnePoint p.fst) := by
        rintro (h | h)
        · exact hinf (Or.inr ((invOnePoint_eq_comm p.snd q.fst).mp h.symm))
        · exact hinf (Or.inl ((invOnePoint_eq_comm p.fst q.snd).mp h.symm))
      rw [omegaCrossRatio_of_generic h0 hinf, omegaCrossRatio_of_generic h0' hinf']
      have hne_pq := pairwise_ne_of_crossRatio_generic h0 hinf
      have hcr_ne_inf :
          OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst ≠
            (∞ : OnePoint ℂ) := by
        rw [ne_eq, OnePoint.crossRatio_eq_infty_iff, not_or]
        refine ⟨not_not.mpr hne_pq, fun h ↦ hinf (Or.inl h)⟩
      obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hcr_ne_inf
      have ht0 : t ≠ 0 := by
        intro ht0
        have hcr0 :
            OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst =
              ((0 : ℂ) : OnePoint ℂ) := by rw [← ht, ht0]
        exact h0 (Or.inl (OnePoint.crossRatio_eq_zero_iff.mp hcr0).2)
      have ht1 : t ≠ 1 := by
        intro ht1
        have hcr1 :
            OnePoint.crossRatio q.fst (invOnePoint p.snd) (invOnePoint q.snd) p.fst =
              ((1 : ℂ) : OnePoint ℂ) := by rw [← ht, ht1]
        exact p.fst_ne_invOnePoint_snd (OnePoint.crossRatio_eq_one_iff.mp hcr1).2
      have h1 := OnePoint.crossRatio_swap_first_fourth ht.symm ht1
      have hu1 : t / (t - 1) ≠ 1 := by
        intro h
        have hmul := congrArg (· * (t - 1)) h
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht1), one_mul] at hmul
        have : (0 : ℂ) = -1 := by linear_combination hmul
        norm_num at this
      have h2 := OnePoint.crossRatio_swap_second_third h1 hu1
      have heq : (t / (t - 1)) / (t / (t - 1) - 1) = t := by
        field_simp [sub_ne_zero.mpr ht1]; ring
      rw [heq, ht] at h2
      exact h2.symm

private lemma pfmFun_zero_coeProd_eq_sum (m : ℕ) {z w : ℂ} (hzw : z * w ≠ 1) :
    pfmFun m 0 (coeProdOmega z w hzw) =
      ∑ k ∈ range (m + 1), (m.choose k : ℂ) ^ 2 * ((z * w) ^ k / (1 - z * w) ^ m) := by
  rw [pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    pfmChart00_of_nonneg m 0 (Nat.zero_le m), pow_zero, one_mul, Nat.sub_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_zero, mul_pow, ← sq]

private lemma pfmFun_zero_coeProd_of_mul_eq_zero (m : ℕ) {z w : ℂ} (hzw : z * w ≠ 1)
    (hmul : z * w = 0) : pfmFun m 0 (coeProdOmega z w hzw) = 1 := by
  rw [pfmFun_zero_coeProd_eq_sum m hzw, hmul, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [zero_pow hk0]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0

/-- Whenever `omegaCoordProd p = ∞`, $P_0^{-m}(p) = (-1)^m$. -/
theorem pfmFun_zero_of_coordProd_eq_infty {m : ℕ} {p : OmegaDomain}
    (hp : omegaCoordProd p = (∞ : OnePoint ℂ)) :
    pfmFun m 0 p = (-1 : ℂ) ^ m := by
  have hflip := congrArg ((-1 : ℂ) ^ m * ·) (pfmFun_omegaFlip m 0 p)
  have hneg_sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  rw [← mul_assoc, hneg_sq, one_mul] at hflip
  have hcoord : omegaCoordProd (omegaFlip p) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [omegaCoordProd_omegaFlip, hp, invOnePoint_infty]
  have hnotinf : (omegaFlip p).fst ≠ (∞ : OnePoint ℂ) ∧ (omegaFlip p).snd ≠ (∞ : OnePoint ℂ) :=
    not_or.mp (mt (omegaCoordProd_eq_infty_iff (omegaFlip p)).mpr
      (by rw [hcoord]; exact OnePoint.coe_ne_infty 0))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hnotinf.1
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hnotinf.2
  have hzw := mul_ne_one_of_fst_snd_coe hz.symm hw.symm
  have hfp : omegaFlip p = coeProdOmega z w hzw :=
    omegaDomain_ext_fst_snd hz.symm hw.symm
  have hmul0 : z * w = 0 := by
    rw [hfp, omegaCoordProd_coeProd, OnePoint.coe_eq_coe] at hcoord
    exact hcoord
  rw [← hflip, hfp, pfmFun_zero_coeProd_of_mul_eq_zero m hzw hmul0, mul_one]

/-- The $0$-th Poisson Fourier mode $P_0^{-m}(p)$ depends on `p : OmegaDomain` only through
`omegaCoordProd p`. -/
theorem pfmFun_zero_eq_of_coordProd_eq {m : ℕ} {p q : OmegaDomain}
    (h : omegaCoordProd p = omegaCoordProd q) : pfmFun m 0 p = pfmFun m 0 q := by
  generalize hcp : omegaCoordProd p = v
  have hcq : omegaCoordProd q = v := h.symm.trans hcp
  induction v using OnePoint.rec with
  | infty =>
    rw [pfmFun_zero_of_coordProd_eq_infty hcp, pfmFun_zero_of_coordProd_eq_infty hcq]
  | coe c =>
    have hp_notinf : p.fst ≠ (∞ : OnePoint ℂ) ∧ p.snd ≠ (∞ : OnePoint ℂ) :=
      not_or.mp (mt (omegaCoordProd_eq_infty_iff p).mpr
        (by rw [hcp]; exact OnePoint.coe_ne_infty c))
    have hq_notinf : q.fst ≠ (∞ : OnePoint ℂ) ∧ q.snd ≠ (∞ : OnePoint ℂ) :=
      not_or.mp (mt (omegaCoordProd_eq_infty_iff q).mpr
        (by rw [hcq]; exact OnePoint.coe_ne_infty c))
    obtain ⟨z₁, hz₁⟩ := OnePoint.ne_infty_iff_exists.mp hp_notinf.1
    obtain ⟨w₁, hw₁⟩ := OnePoint.ne_infty_iff_exists.mp hp_notinf.2
    obtain ⟨z₂, hz₂⟩ := OnePoint.ne_infty_iff_exists.mp hq_notinf.1
    obtain ⟨w₂, hw₂⟩ := OnePoint.ne_infty_iff_exists.mp hq_notinf.2
    have h1 := mul_ne_one_of_fst_snd_coe hz₁.symm hw₁.symm
    have h2 := mul_ne_one_of_fst_snd_coe hz₂.symm hw₂.symm
    have hp : p = coeProdOmega z₁ w₁ h1 := omegaDomain_ext_fst_snd hz₁.symm hw₁.symm
    have hq : q = coeProdOmega z₂ w₂ h2 := omegaDomain_ext_fst_snd hz₂.symm hw₂.symm
    have hm1 : z₁ * w₁ = c := by
      rw [hp, omegaCoordProd_coeProd, OnePoint.coe_eq_coe] at hcp; exact hcp
    have hm2 : z₂ * w₂ = c := by
      rw [hq, omegaCoordProd_coeProd, OnePoint.coe_eq_coe] at hcq; exact hcq
    rw [hp, hq, pfmFun_zero_coeProd_eq_sum m h1, pfmFun_zero_coeProd_eq_sum m h2, hm1, hm2]

/-- Symmetry of $P_0^{-m}(T_{u,v}(z,w))$ under exchanging `(z, w)` and `(u, v)` in `ℂ × ℂ`. -/
theorem pfmFun_zero_omegaTzw_comm (m : ℕ) {z w u v : ℂ} (hzw : z * w ≠ 1) (huv : u * v ≠ 1) :
    pfmFun m 0 (omegaTzw u v huv (coeProdOmega z w hzw)) =
      pfmFun m 0 (omegaTzw z w hzw (coeProdOmega u v huv)) := by
  refine pfmFun_zero_eq_of_coordProd_eq ?_
  rw [← omegaCrossRatio_eq_coordProd_omegaTzw, ← omegaCrossRatio_eq_coordProd_omegaTzw,
    omegaCrossRatio_symm]

/-- Symmetry of $P_0^{-m}(\widetilde{T}_{u,v}(z,w))$ under exchanging `(z, w)` and `(u, v)` in
$\widehat{\mathbb{C}}^* \times \widehat{\mathbb{C}}^*$. -/
theorem pfmFun_zero_omegaTzwTilde_comm (m : ℕ) {z w u v : OnePoint ℂ}
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet)
    (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) (hv : v ≠ ((0 : ℂ) : OnePoint ℂ))
    (huv : (u, v) ∈ omegaSet) :
    pfmFun m 0 (omegaTzwTilde u v hu hv huv (OmegaDomain.mk (z, w) hzw)) =
      pfmFun m 0 (omegaTzwTilde z w hz hw hzw (OmegaDomain.mk (u, v) huv)) := by
  refine pfmFun_zero_eq_of_coordProd_eq ?_
  rw [← omegaCrossRatio_eq_coordProd_omegaTzwTilde,
    ← omegaCrossRatio_eq_coordProd_omegaTzwTilde, omegaCrossRatio_symm]

/-! ### 2. Orthonormal PFM conjugation on $\mathrm{L}_{\widehat{\mathbb{C}}}$ and $Z_m$ -/

private lemma ring_choose_neg_succ_nat (m d : ℕ) :
    Ring.choose (-(m : ℂ) - 1) d = (-1 : ℂ) ^ d * ((m + d).choose d : ℂ) := by
  have h := Ring.choose_neg ((m : ℂ) + 1) d
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show -((m : ℂ) + 1) = -(m : ℂ) - 1 by ring,
    show (m : ℂ) + 1 + (d : ℂ) - 1 = ((m + d : ℕ) : ℂ) by push_cast; ring,
    Ring.choose_natCast] at h
  exact h

private lemma conj_pow_half_neg_one_mul_pos (d : ℕ) {c : ℝ} (hc : 0 < c) :
    conj (((-1 : ℂ) ^ d * (c : ℂ)) ^ (1 / 2 : ℂ)) =
      (-1 : ℂ) ^ d * ((-1 : ℂ) ^ d * (c : ℂ)) ^ (1 / 2 : ℂ) := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hlog : Complex.log (c : ℂ) = (Real.log c : ℂ) := (Complex.ofReal_log hc.le).symm
    have hexp : ((c : ℂ) ^ (1 / 2 : ℂ)) =
        ((Real.exp (Real.log c * (1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'), hlog,
        show (Real.log c : ℂ) * (1 / 2 : ℂ) = ((Real.log c * (1 / 2 : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
        Complex.ofReal_exp]
    rw [hpow, one_mul, hexp, Complex.conj_ofReal, one_mul]
  · have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hnegc : ((-1 : ℂ) * (c : ℂ)) = ((-c : ℝ) : ℂ) := by push_cast; ring
    have hne : ((-c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hc.ne')
    have hnorm : ‖((-c : ℝ) : ℂ)‖ = c := by
      rw [Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr hc.le), neg_neg]
    have harg : Complex.arg ((-c : ℝ) : ℂ) = Real.pi :=
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hc)
    have hlog : Complex.log ((-c : ℝ) : ℂ) = (Real.log c : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [Complex.log, hnorm, harg]
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hcpow : ((-c : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        ((Real.exp (Real.log c * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.cpow_def_of_ne_zero hne, hlog,
        show ((Real.log c : ℂ) + (Real.pi : ℂ) * Complex.I) * (1 / 2 : ℂ) =
          ((Real.log c * (1 / 2 : ℝ) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_add, Complex.ofReal_exp, hpi2]
    rw [hpow, hnegc, hcpow, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- Conjugation formula for the orthonormal PFM scaling factor `orthonormalPFMScale`:
$\overline{c_{m, n}} = (-1)^{|n|} c_{m, n}$. -/
theorem conj_orthonormalPFMScale (m : ℕ) (n : ℤ) :
    conj (orthonormalPFMScale m n) = (-1 : ℂ) ^ n.natAbs * orthonormalPFMScale m n := by
  have hc_pos : 0 < ((m + n.natAbs).choose n.natAbs : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left n.natAbs m))
  rw [orthonormalPFMScale_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    ring_choose_neg_succ_nat, show ((m + n.natAbs).choose n.natAbs : ℂ) =
      (((m + n.natAbs).choose n.natAbs : ℝ) : ℂ) by push_cast; rfl,
    conj_pow_half_neg_one_mul_pos n.natAbs hc_pos]
  ring

/-- Conjugation symmetry of orthonormal Poisson Fourier modes along
$\mathrm{L}_{\widehat{\mathbb{C}}}$:
$\overline{Y_j^{-m}(x, -\bar{x})} = Y_{-j}^{-m}(x, -\bar{x})$. -/
theorem conj_orthonormalPFM_ellHatC (m : ℕ) (j : ℤ) (hj : j.natAbs ≤ m) (x : OnePoint ℂ) :
    conj (((orthonormalPFM (⟨(m, j), hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellHatC x)) =
      ((orthonormalPFM (⟨(m, -j), by simpa using hj⟩ : pfmIndex) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellHatC x) := by
  have h1 : (-1 : ℂ) ^ j = (-1 : ℂ) ^ j.natAbs := by
    rcases Int.eq_nat_or_neg j with ⟨d, rfl | rfl⟩
    · simp
    · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]; norm_num
  have hsq : (-1 : ℂ) ^ j.natAbs * (-1 : ℂ) ^ j.natAbs = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  have hconj_p : conj (pfmFun m j (ellHatC x)) =
      (-1 : ℂ) ^ j.natAbs * pfmFun m (-j) (ellHatC x) := by
    have hneg := pfmFun_ellHatC_neg m j x
    rw [h1] at hneg
    have h := congrArg ((-1 : ℂ) ^ j.natAbs * ·) hneg
    rw [← mul_assoc, hsq, one_mul] at h
    exact h.symm
  let u : pfmIndex := ⟨(m, j), hj⟩
  let v : pfmIndex := ⟨(m, -j), by simpa using hj⟩
  change conj (((orthonormalPFM u : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
      (ellHatC x)) =
    ((orthonormalPFM v : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC x)
  rw [coe_orthonormalPFM_apply u, coe_orthonormalPFM_apply v]
  dsimp only [u, v]
  rw [map_mul, conj_orthonormalPFMScale, orthonormalPFMScale_neg, hconj_p]
  calc ((-1 : ℂ) ^ j.natAbs * orthonormalPFMScale m j) *
        ((-1 : ℂ) ^ j.natAbs * pfmFun m (-j) (ellHatC x))
      = ((-1 : ℂ) ^ j.natAbs * (-1 : ℂ) ^ j.natAbs) *
          (orthonormalPFMScale m j * pfmFun m (-j) (ellHatC x)) := by ring
    _ = orthonormalPFMScale m j * pfmFun m (-j) (ellHatC x) := by rw [hsq, one_mul]

private lemma conj_orthonormalPFM_mkPfmIdx (m : ℕ) (j : ℤ) (hj : j.natAbs ≤ m)
    (hj' : (-j).natAbs ≤ m) (x : OnePoint ℂ) :
    conj (((orthonormalPFM (mkPfmIdx m j hj) : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellHatC x)) =
      ((orthonormalPFM (mkPfmIdx m (-j) hj') : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)) (ellHatC x) :=
  conj_orthonormalPFM_ellHatC m j hj x

/-- The complex zonal harmonic $Z_m : \Omega \times \Omega \to \mathbb{C}$ of degree `m : ℕ`
(`\label{def:complexzonal}`, `l.1384–1389`):
$$Z_m(p, q) = \sum_{j = -m}^m Y_j^{-m}(p)\, Y_{-j}^{-m}(q).$$ -/
def complexZonalHarmonic (m : ℕ) (p q : OmegaDomain) : ℂ :=
  ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    (orthonormalPFMScale m j * pfmFun m j p) *
      (orthonormalPFMScale m (-j) * pfmFun m (-j) q)

theorem complexZonalHarmonic_def (m : ℕ) (p q : OmegaDomain) :
    complexZonalHarmonic m p q =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (orthonormalPFMScale m j * pfmFun m j p) *
          (orthonormalPFMScale m (-j) * pfmFun m (-j) q) := by
  rw [complexZonalHarmonic]

private lemma complexZonalHarmonic_eq_sum_orthonormalPFM (m : ℕ) (p q : OmegaDomain) :
    complexZonalHarmonic m p q =
      ∑ j : {j : ℤ // j.natAbs ≤ m},
        ((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
          C(OmegaDomain, ℂ)) p *
        ((orthonormalPFM (mkPfmIdx m (-j.1) (by simpa using j.2)) :
          holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) q := by
  rw [complexZonalHarmonic_def]
  have hbij :
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (orthonormalPFMScale m j * pfmFun m j p) *
          (orthonormalPFMScale m (-j) * pfmFun m (-j) q)) =
      ∑ j : {j : ℤ // j.natAbs ≤ m},
        (orthonormalPFMScale m j.1 * pfmFun m j.1 p) *
          (orthonormalPFMScale m (-j.1) * pfmFun m (-j.1) q) := by
    refine Finset.sum_bij (fun j hj ↦ (⟨j, by
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega⟩ : {j : ℤ // j.natAbs ≤ m}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ congrArg Subtype.val hab)
      (fun j _ ↦ ⟨j.1, Finset.mem_Icc.mpr ⟨by have := j.2; omega, by have := j.2; omega⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coe_orthonormalPFM_apply (mkPfmIdx m j.1 j.2),
    coe_orthonormalPFM_apply (mkPfmIdx m (-j.1) _)]
  rfl

/-- **Symmetry of $Z_m$ (`\label{cor:zonalproperties}`(a), `l.1447`)**:
$Z_m(p, q) = Z_m(q, p)$ for all $p, q \in \Omega$. -/
theorem complexZonalHarmonic_symm (m : ℕ) (p q : OmegaDomain) :
    complexZonalHarmonic m p q = complexZonalHarmonic m q p := by
  rw [complexZonalHarmonic_def, complexZonalHarmonic_def]
  refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun j hj ↦ ⟨-j, ?_, neg_neg j⟩) (fun j _ ↦ by rw [neg_neg, mul_comm])
  · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The complex zonal harmonic $Z_m^q := Z_m(\cdot, q)$ with fixed second argument
`q : OmegaDomain`, bundled as an element of `holomorphicFunctionsOmega`. -/
def complexZonalRight (m : ℕ) (q : OmegaDomain) : holomorphicFunctionsOmega :=
  ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    (orthonormalPFMScale m j * (orthonormalPFMScale m (-j) * pfmFun m (-j) q)) • pfmOmega m j

theorem complexZonalRight_def (m : ℕ) (q : OmegaDomain) :
    complexZonalRight m q =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (orthonormalPFMScale m j * (orthonormalPFMScale m (-j) * pfmFun m (-j) q)) •
          pfmOmega m j := by
  rw [complexZonalRight]

@[simp] theorem coe_complexZonalRight_apply (m : ℕ) (q p : OmegaDomain) :
    ((complexZonalRight m q : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      complexZonalHarmonic m p q := by
  rw [complexZonalRight_def, complexZonalHarmonic_def]
  simp only [coe_finset_sum_holomorphic, Subalgebra.coe_smul, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, coe_pfmOmega_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- For every `m : ℕ` and `q : OmegaDomain`, $Z_m(\cdot, q)$ belongs to the $4m(m+1)$-eigenspace
of $\Delta_{zw}$. -/
theorem complexZonalRight_mem_eigenspaceOmega (m : ℕ) (q : OmegaDomain) :
    complexZonalRight m q ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  rw [complexZonalRight_def]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (pfmOmega_mem_eigenspaceOmega m j)

/-! ### 3. Analytic-continuation characterization and Möbius pullback of $P_0^{-m}$ -/

private lemma eigenspaceOmega_eq_sum_orthonormalPFM {m : ℕ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    F = ∑ j : {j : ℤ // j.natAbs ≤ m},
      omegaPairing F (orthonormalPFM (mkPfmIdx m j.1 j.2)) •
        orthonormalPFM (mkPfmIdx m j.1 j.2) := by
  have hsp : F ∈ Submodule.span ℂ
      (Set.range fun j : {j : ℤ // j.natAbs ≤ m} ↦ pfmOmega m j.1) := by
    rw [← eigenspaceOmega_eq_span_pfm]; exact hF
  rw [Submodule.mem_span_range_iff_exists_fun] at hsp
  rcases hsp with ⟨a, ha⟩
  let c : {j : ℤ // j.natAbs ≤ m} → ℂ := fun j ↦
    a j * (orthonormalPFMScale m j.1)⁻¹
  have hFc : F = ∑ j : {j : ℤ // j.natAbs ≤ m},
      c j • orthonormalPFM (mkPfmIdx m j.1 j.2) := by
    rw [← ha]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [orthonormalPFM_def (mkPfmIdx m j.1 j.2)]
    change a j • pfmOmega m j.1 =
      (a j * (orthonormalPFMScale m j.1)⁻¹) • (orthonormalPFMScale m j.1 • pfmOmega m j.1)
    have hne : orthonormalPFMScale m j.1 ≠ 0 := orthonormalPFMScale_ne_zero (mkPfmIdx m j.1 j.2)
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hcoeff : ∀ k : {j : ℤ // j.natAbs ≤ m},
      omegaPairing F (orthonormalPFM (mkPfmIdx m k.1 k.2)) = c k := by
    intro k
    conv_lhs => rw [hFc, omegaPairing_sum_left]
    simp_rw [omegaPairing_smul_left, omegaPairing_orthonormalPFM]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : mkPfmIdx m j.1 j.2 ≠ mkPfmIdx m k.1 k.2 :=
        fun h ↦ hjk (Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) h))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  conv_lhs => rw [hFc]
  exact sum_congr rfl fun j _ ↦ by rw [hcoeff j]

private lemma omegaPairing_pfmOmega_zero (m : ℕ) {G : holomorphicFunctionsOmega}
    (hG : G ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    omegaPairing G (pfmOmega m 0) =
      (2 * (m : ℂ) + 1)⁻¹ * (G : C(OmegaDomain, ℂ)) omegaOrigin := by
  have hsp : G ∈ Submodule.span ℂ
      (Set.range fun j : {j : ℤ // j.natAbs ≤ m} ↦ pfmOmega m j.1) := by
    rw [← eigenspaceOmega_eq_span_pfm]; exact hG
  rw [Submodule.mem_span_range_iff_exists_fun] at hsp
  rcases hsp with ⟨c, hc⟩
  let j₀ : {j : ℤ // j.natAbs ≤ m} := ⟨0, Nat.zero_le m⟩
  have hpair : omegaPairing G (pfmOmega m 0) = (2 * (m : ℂ) + 1)⁻¹ * c j₀ := by
    rw [← hc, omegaPairing_sum_left]
    simp_rw [omegaPairing_smul_left, omegaPairing_pfmOmega]
    rw [Finset.sum_eq_single j₀]
    · simp only [j₀, Int.natAbs_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul,
        one_div, and_self, ↓reduceIte, mul_comm]
    · intro j _ hjj0
      have hj0 : j.1 ≠ 0 := fun h ↦ hjj0 (Subtype.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have heval : (G : C(OmegaDomain, ℂ)) omegaOrigin = c j₀ := by
    rw [← hc]
    simp only [coe_finset_sum_holomorphic, Subalgebra.coe_smul, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, coe_pfmOmega_apply, omegaOrigin_def,
      pfmFun_zero_zero]
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hjj0
      have hj0 : j.1 ≠ 0 := fun h ↦ hjj0 (Subtype.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hpair, heval]

private lemma pfmFun_zero_omegaTzw_neg_conj (m : ℕ) (u : ℂ) (p : OmegaDomain) :
    pfmFun m 0 (omegaTzw u (-conj u) (mul_neg_conj_ne_one u) p) =
      (2 * (m : ℂ) + 1)⁻¹ * complexZonalHarmonic m p (ellHatC (u : OnePoint ℂ)) := by
  let T : OmegaAut := omegaTzw u (-conj u) (mul_neg_conj_ne_one u)
  let F : holomorphicFunctionsOmega := compOmegaAutCLM T (pfmOmega m 0)
  have hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
    compOmegaAutCLM_mem_eigenspaceOmega (omegaTzw_mem_omegaMoebiusSubgroup _ _ _)
      (pfmOmega_mem_eigenspaceOmega m 0)
  have hF_exp := eigenspaceOmega_eq_sum_orthonormalPFM hF
  have hcoeff : ∀ j : {j : ℤ // j.natAbs ≤ m},
      omegaPairing F (orthonormalPFM (mkPfmIdx m j.1 j.2)) =
        (2 * (m : ℂ) + 1)⁻¹ *
          ((orthonormalPFM (mkPfmIdx m (-j.1) (by simpa using j.2)) :
            holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) (ellHatC (u : OnePoint ℂ)) := by
    intro j
    let Yj := orthonormalPFM (mkPfmIdx m j.1 j.2)
    let G := compOmegaAutCLM T Yj
    have hYj_mem : Yj ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
      rw [show Yj = orthonormalPFMScale m j.1 • pfmOmega m j.1 from
        orthonormalPFM_def (mkPfmIdx m j.1 j.2)]
      exact Submodule.smul_mem _ _ (pfmOmega_mem_eigenspaceOmega m j.1)
    have hG_mem : G ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
      compOmegaAutCLM_mem_eigenspaceOmega (omegaTzw_mem_omegaMoebiusSubgroup _ _ _) hYj_mem
    have hinv : compOmegaAutCLM T G = Yj := by
      rw [← compOmegaAutCLM_mul, omegaTzw_mul_self, compOmegaAutCLM_one]
    have hpair_T : omegaPairing F Yj = omegaPairing (pfmOmega m 0) G := by
      rw [← hinv]
      exact omegaPairing_comp_omegaTzw_neg_conj u (pfmOmega m 0) G
    have hu_pt : coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) =
        ellHatC (u : OnePoint ℂ) := OmegaDomain.ext (by simp [negConjOnePoint_coe])
    have hG0 : (G : C(OmegaDomain, ℂ)) omegaOrigin =
        (Yj : C(OmegaDomain, ℂ)) (ellHatC (u : OnePoint ℂ)) := by
      rw [compOmegaAutCLM_apply, show T omegaOrigin = coeProdOmega u (-conj u)
        (mul_neg_conj_ne_one u) from omegaTzw_omegaOrigin u (-conj u) (mul_neg_conj_ne_one u),
        hu_pt]
    rw [hpair_T, omegaPairing_conj_symm, omegaPairing_pfmOmega_zero m hG_mem, hG0, map_mul,
      map_inv₀, map_add, map_mul, map_ofNat, map_one, Complex.conj_natCast]
    exact congrArg _ (conj_orthonormalPFM_mkPfmIdx m j.1 j.2 (by simpa using j.2)
      (u : OnePoint ℂ))
  have heval := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) p) hF_exp
  dsimp only [F] at heval
  rw [compOmegaAutCLM_apply, coe_pfmOmega_apply] at heval
  rw [heval]
  simp only [coe_finset_sum_holomorphic, Subalgebra.coe_smul, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [complexZonalHarmonic_eq_sum_orthonormalPFM, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j]
  ring

private lemma pfmFun_zero_omegaTzw_eqOn_rotDiagonal (m : ℕ) (z w : ℂ) (hzw : z * w ≠ 1)
    (q : OmegaDomain) :
    complexZonalHarmonic m (coeProdOmega z w hzw) q =
      (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzw z w hzw q) := by
  let H₁ : holomorphicFunctionsOmega :=
    (2 * (m : ℂ) + 1) • compOmegaAutCLM (omegaTzw z w hzw) (pfmOmega m 0)
  let H₂ : holomorphicFunctionsOmega := complexZonalRight m (coeProdOmega z w hzw)
  have hH_eq : H₁ = H₂ := by
    refine sub_eq_zero.mp (eq_zero_of_eqOn_rotDiagonal_nhds_coe (H₁ - H₂) (z₀ := 0)
      (Filter.Eventually.of_forall fun u ↦ ?_))
    have hu_pt : ellHatC (u : OnePoint ℂ) = coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) :=
      OmegaDomain.ext (by simp [negConjOnePoint_coe])
    simp only [H₁, H₂, Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, compOmegaAutCLM_apply, coe_pfmOmega_apply,
      coe_complexZonalRight_apply, complexZonalHarmonic_symm m _ (coeProdOmega z w hzw)]
    rw [hu_pt, pfmFun_zero_omegaTzw_comm m, ← hu_pt, pfmFun_zero_omegaTzw_neg_conj, ← mul_assoc,
      mul_inv_cancel₀ (two_mul_nat_add_one_ne_zero m), one_mul, sub_self]
  have hpt := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) q) hH_eq
  simpa only [H₁, H₂, Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
    compOmegaAutCLM_apply, coe_pfmOmega_apply, coe_complexZonalRight_apply,
    complexZonalHarmonic_symm m q (coeProdOmega z w hzw), Eq.comm] using hpt

private lemma pfmFun_zero_omegaTzwTilde_eqOn_rotDiagonal (m : ℕ) {z w : OnePoint ℂ}
    (hz : z ≠ ((0 : ℂ) : OnePoint ℂ)) (hw : w ≠ ((0 : ℂ) : OnePoint ℂ))
    (hzw : (z, w) ∈ omegaSet) (q : OmegaDomain) :
    complexZonalHarmonic m (OmegaDomain.mk (z, w) hzw) q =
      (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzwTilde z w hz hw hzw q) := by
  let H₁ : holomorphicFunctionsOmega :=
    (2 * (m : ℂ) + 1) • compOmegaAutCLM (omegaTzwTilde z w hz hw hzw) (pfmOmega m 0)
  let H₂ : holomorphicFunctionsOmega := complexZonalRight m (OmegaDomain.mk (z, w) hzw)
  have hH_eq : H₁ = H₂ := by
    refine sub_eq_zero.mp (eq_zero_of_eqOn_rotDiagonal_nhds_coe (H₁ - H₂) (z₀ := 0)
      (Filter.Eventually.of_forall fun u ↦ ?_))
    have hu_pt : ellHatC (u : OnePoint ℂ) = coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) :=
      OmegaDomain.ext (by simp [negConjOnePoint_coe])
    have hcp : omegaCoordProd (omegaTzwTilde z w hz hw hzw (ellHatC (u : OnePoint ℂ))) =
        omegaCoordProd (omegaTzw u (-conj u) (mul_neg_conj_ne_one u)
          (OmegaDomain.mk (z, w) hzw)) := by
      calc omegaCoordProd (omegaTzwTilde z w hz hw hzw (ellHatC (u : OnePoint ℂ)))
          = omegaCrossRatio (ellHatC (u : OnePoint ℂ)) (OmegaDomain.mk (z, w) hzw) :=
              (omegaCrossRatio_eq_coordProd_omegaTzwTilde _ hz hw hzw).symm
        _ = omegaCrossRatio (OmegaDomain.mk (z, w) hzw) (ellHatC (u : OnePoint ℂ)) :=
              omegaCrossRatio_symm _ _
        _ = omegaCrossRatio (OmegaDomain.mk (z, w) hzw)
              (coeProdOmega u (-conj u) (mul_neg_conj_ne_one u)) := by rw [hu_pt]
        _ = omegaCoordProd (omegaTzw u (-conj u) (mul_neg_conj_ne_one u)
              (OmegaDomain.mk (z, w) hzw)) :=
              omegaCrossRatio_eq_coordProd_omegaTzw _ (mul_neg_conj_ne_one u)
    simp only [H₁, H₂, Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, compOmegaAutCLM_apply, coe_pfmOmega_apply,
      coe_complexZonalRight_apply, complexZonalHarmonic_symm m _ (OmegaDomain.mk (z, w) hzw)]
    rw [pfmFun_zero_eq_of_coordProd_eq hcp, pfmFun_zero_omegaTzw_neg_conj, ← mul_assoc,
      mul_inv_cancel₀ (two_mul_nat_add_one_ne_zero m), one_mul, sub_self]
  have hpt := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) q) hH_eq
  simpa only [H₁, H₂, Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
    compOmegaAutCLM_apply, coe_pfmOmega_apply, coe_complexZonalRight_apply,
    complexZonalHarmonic_symm m q (OmegaDomain.mk (z, w) hzw), Eq.comm] using hpt

/-- **Proposition `\label{prop:zonaliszeroPoissonForier}` (`l.1399`)**: for $(u, v) \in \Omega \cap
(\mathbb{C} \times \mathbb{C})$ and $p \in \Omega$,
$Z_m(p, (u, v)) = (2m + 1) P_0^{-m}(T_{u, v}(p))$. -/
theorem complexZonalHarmonic_eq_pfmZero_omegaTzw (m : ℕ) (p : OmegaDomain) {u v : ℂ}
    (huv : u * v ≠ 1) :
    complexZonalHarmonic m p (coeProdOmega u v huv) =
      (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzw u v huv p) := by
  rw [complexZonalHarmonic_symm]
  exact pfmFun_zero_omegaTzw_eqOn_rotDiagonal m u v huv p

/-- **Proposition `\label{prop:zonaliszeroPoissonForier}` (`l.1400`)**: for $(u, v) \in \Omega \cap
(\widehat{\mathbb{C}}^* \times \widehat{\mathbb{C}}^*)$ and $p \in \Omega$,
$Z_m(p, (u, v)) = (2m + 1) P_0^{-m}(\widetilde{T}_{u, v}(p))$. -/
theorem complexZonalHarmonic_eq_pfmZero_omegaTzwTilde (m : ℕ) (p : OmegaDomain)
    {u v : OnePoint ℂ} (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) (hv : v ≠ ((0 : ℂ) : OnePoint ℂ))
    (huv : (u, v) ∈ omegaSet) :
    complexZonalHarmonic m p (OmegaDomain.mk (u, v) huv) =
      (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzwTilde u v hu hv huv p) := by
  rw [complexZonalHarmonic_symm]
  exact pfmFun_zero_omegaTzwTilde_eqOn_rotDiagonal m hu hv huv p

/-- Overlap compatibility (`l.1404`): for $u, v \in \mathbb{C}^*$ with $u v \ne 1$,
$P_0^{-m}(T_{u,v}(p)) = P_0^{-m}(\widetilde{T}_{u,v}(p))$ for all $p \in \Omega$. -/
theorem pfmFun_zero_omegaTzw_eq_omegaTzwTilde (m : ℕ) (p : OmegaDomain) {u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u * v ≠ 1) :
    pfmFun m 0 (omegaTzw u v huv p) =
      pfmFun m 0 (omegaTzwTilde (u : OnePoint ℂ) (v : OnePoint ℂ)
        (by simp [hu]) (by simp [hv]) (mem_omegaSet_coe_coe_iff.mpr huv) p) := by
  have h1 := complexZonalHarmonic_eq_pfmZero_omegaTzw m p huv
  have h2 := complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m p
    (u := (u : OnePoint ℂ)) (v := (v : OnePoint ℂ)) (by simp [hu]) (by simp [hv])
    (mem_omegaSet_coe_coe_iff.mpr huv)
  change complexZonalHarmonic m p (coeProdOmega u v huv) =
    (2 * (m : ℂ) + 1) * pfmFun m 0 (omegaTzwTilde (u : OnePoint ℂ) (v : OnePoint ℂ)
      (by simp [hu]) (by simp [hv]) (mem_omegaSet_coe_coe_iff.mpr huv) p) at h2
  rw [h1] at h2
  exact mul_left_cancel₀ (two_mul_nat_add_one_ne_zero m) h2

private lemma omegaCrossRatio_omegaOrigin_right (x : OmegaDomain) :
    omegaCrossRatio x omegaOrigin = omegaCoordProd x := by
  rw [omegaOrigin_def]
  exact (omegaCrossRatio_eq_coordProd_omegaTzw x (u := 0) (v := 0) (by simp)).trans
    (by rw [omegaTzw_zero_zero, omegaCoordProd_omegaRho])

private lemma omegaCoordProd_eq_crossRatio_inv_origin {T : OmegaAut}
    (hT : T ∈ omegaMoebiusSubgroup) (p : OmegaDomain) :
    omegaCoordProd (T p) = omegaCrossRatio p (T⁻¹ omegaOrigin) := by
  rw [← omegaCrossRatio_omegaOrigin_right, ← omegaCrossRatio_moebius hT p (T⁻¹ omegaOrigin)]
  congr 1
  exact (T.apply_symm_apply omegaOrigin).symm

/-- **Möbius pullback of $P_0^{-m}$ (`\label{lem:Pullbackproposition}`, zonal form)**: for any
$T \in \mathcal{M}$ and $p \in \Omega$,
$P_0^{-m}(T(p)) = (2m + 1)^{-1} Z_m(p, T^{-1}(0, 0))$. -/
theorem pfmFun_zero_comp_moebius {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (m : ℕ) (p : OmegaDomain) :
    pfmFun m 0 (T p) = (2 * (m : ℂ) + 1)⁻¹ * complexZonalHarmonic m p (T⁻¹ omegaOrigin) := by
  let q : OmegaDomain := T⁻¹ omegaOrigin
  rcases omegaDomain_dichotomy q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h1
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h2
    have huv := mul_ne_one_of_fst_snd_coe hu.symm hv.symm
    have hq : q = coeProdOmega u v huv := omegaDomain_ext_fst_snd hu.symm hv.symm
    have hcp : omegaCoordProd (T p) = omegaCoordProd (omegaTzw u v huv p) := by
      rw [omegaCoordProd_eq_crossRatio_inv_origin hT, ← omegaCrossRatio_eq_coordProd_omegaTzw]
      exact congrArg (omegaCrossRatio p) hq
    rw [show T⁻¹ omegaOrigin = q from rfl, hq, complexZonalHarmonic_eq_pfmZero_omegaTzw m p huv,
      ← mul_assoc, inv_mul_cancel₀ (two_mul_nat_add_one_ne_zero m), one_mul]
    exact pfmFun_zero_eq_of_coordProd_eq hcp
  · have hq_mem : (q.fst, q.snd) ∈ omegaSet := q.mem_omegaSet
    have hq : q = OmegaDomain.mk (q.fst, q.snd) hq_mem := OmegaDomain.ext rfl
    have hcp : omegaCoordProd (T p) =
        omegaCoordProd (omegaTzwTilde q.fst q.snd h1 h2 hq_mem p) := by
      rw [omegaCoordProd_eq_crossRatio_inv_origin hT,
        ← omegaCrossRatio_eq_coordProd_omegaTzwTilde p h1 h2 hq_mem]
      exact congrArg (omegaCrossRatio p) hq
    rw [show T⁻¹ omegaOrigin = q from rfl, hq,
      complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m p h1 h2 hq_mem, ← mul_assoc,
      inv_mul_cancel₀ (two_mul_nat_add_one_ne_zero m), one_mul]
    exact pfmFun_zero_eq_of_coordProd_eq hcp

/-- **Proposition `\label{lem:Pullbackproposition}` (`l.1361–1370`, explicit PFM expansion)**: for
any $T \in \mathcal{M}$, $m \in \mathbb{N}$, and $p \in \Omega$,
$$P_0^{-m}(T(p)) = \sum_{j=-m}^m (-1)^{|j|} \frac{\binom{m+|j|}{|j|}}{\binom{m}{|j|}}
  P_{-j}^{-m}(T^{-1}(0,0))\, P_j^{-m}(p).$$
For $0 \le j \le m$, the coefficient equals $(-m-j)_j / (m-j+1)_j$ (`l.1367`). -/
theorem pfmFun_zero_comp_moebius_sum {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (m : ℕ) (p : OmegaDomain) :
    pfmFun m 0 (T p) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
          ((m.choose j.natAbs : ℕ) : ℂ) * pfmFun m (-j) (T⁻¹ omegaOrigin) * pfmFun m j p := by
  rw [pfmFun_zero_comp_moebius hT m p, complexZonalHarmonic_def, Finset.mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j.natAbs ≤ m := by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
  have hsq := orthonormalPFMScale_sq (⟨(m, j), hj_le⟩ : pfmIndex)
  have h2m1 := two_mul_nat_add_one_ne_zero m
  rw [orthonormalPFMScale_neg]
  calc (2 * (m : ℂ) + 1)⁻¹ *
        ((orthonormalPFMScale m j * pfmFun m j p) *
          (orthonormalPFMScale m j * pfmFun m (-j) (T⁻¹ omegaOrigin)))
      = ((2 * (m : ℂ) + 1)⁻¹ * orthonormalPFMScale m j ^ 2) *
          pfmFun m (-j) (T⁻¹ omegaOrigin) * pfmFun m j p := by ring
    _ = (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
          ((m.choose j.natAbs : ℕ) : ℂ) * pfmFun m (-j) (T⁻¹ omegaOrigin) * pfmFun m j p := by
        rw [hsq]
        field_simp [h2m1]

/-- Membership of $(\psi^{-1}(0), 1 / \psi^{-1}(\infty))$ in `omegaSet` for any
`ψ : RiemannSphereAut`. -/
theorem mem_omegaSet_inv_inducedOmegaAut_origin (ψ : RiemannSphereAut) :
    (ψ⁻¹ ((0 : ℂ) : OnePoint ℂ), invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ))) ∈ omegaSet := by
  rw [mem_omegaSet_iff]
  intro h
  have h1 : ψ⁻¹ (∞ : OnePoint ℂ) = ψ⁻¹ ((0 : ℂ) : OnePoint ℂ) := invOnePoint_inj.mp h
  exact (OnePoint.infty_ne_coe 0) (ψ⁻¹.injective h1)

/-- **Proposition `\label{lem:Pullbackproposition}` (`l.1367`, $T = T_\psi$ case)**:
$$P_0^{-m}(T_\psi(p)) = \sum_{j=-m}^m (-1)^{|j|} \frac{\binom{m+|j|}{|j|}}{\binom{m}{|j|}}
  P_{-j}^{-m}(\psi^{-1}(0), 1/\psi^{-1}(\infty))\, P_j^{-m}(p).$$ -/
theorem pfmFun_zero_comp_inducedOmegaAut (ψ : RiemannSphereAut) (m : ℕ) (p : OmegaDomain) :
    pfmFun m 0 (inducedOmegaAut ψ p) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
          ((m.choose j.natAbs : ℕ) : ℂ) *
          pfmFun m (-j) (OmegaDomain.mk (ψ⁻¹ ((0 : ℂ) : OnePoint ℂ),
            invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ))) (mem_omegaSet_inv_inducedOmegaAut_origin ψ)) *
          pfmFun m j p := by
  have hinv : (inducedOmegaAut ψ)⁻¹ omegaOrigin =
      OmegaDomain.mk (ψ⁻¹ ((0 : ℂ) : OnePoint ℂ), invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ)))
        (mem_omegaSet_inv_inducedOmegaAut_origin ψ) := by
    rw [← inducedOmegaAut_inv]
    exact omegaDomain_ext_fst_snd
      (by simp only [fst_inducedOmegaAut, fst_omegaOrigin, OmegaDomain.fst_mk])
      (by simp only [snd_inducedOmegaAut, snd_omegaOrigin, invOnePoint_zero, OmegaDomain.snd_mk])
  simpa only [hinv] using
    pfmFun_zero_comp_moebius_sum (inducedOmegaAut_mem_omegaMoebiusSubgroup ψ) m p

/-- **Proposition `\label{lem:Pullbackproposition}` (corrected $T = T_\psi \circ \mathcal{S}$
case)**: because $(T_\psi \circ \mathcal{S})^{-1}(0,0) = (1/\psi^{-1}(\infty), \psi^{-1}(0))$, the
base point swaps coordinates relative to `l.1367`:
$$P_0^{-m}((T_\psi \circ \mathcal{S})(p)) = \sum_{j=-m}^m (-1)^{|j|}
  \frac{\binom{m+|j|}{|j|}}{\binom{m}{|j|}}
  P_{-j}^{-m}(1/\psi^{-1}(\infty), \psi^{-1}(0))\, P_j^{-m}(p).$$ -/
theorem pfmFun_zero_comp_inducedOmegaAut_mul_omegaSwap (ψ : RiemannSphereAut) (m : ℕ)
    (p : OmegaDomain) :
    pfmFun m 0 ((inducedOmegaAut ψ * omegaSwap) p) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
          ((m.choose j.natAbs : ℕ) : ℂ) *
          pfmFun m (-j) (OmegaDomain.mk (invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ)),
            ψ⁻¹ ((0 : ℂ) : OnePoint ℂ))
            (mem_omegaSet_comm.mp (mem_omegaSet_inv_inducedOmegaAut_origin ψ))) *
          pfmFun m j p := by
  have hmem : inducedOmegaAut ψ * omegaSwap ∈ omegaMoebiusSubgroup :=
    omegaMoebiusSubgroup.mul_mem (inducedOmegaAut_mem_omegaMoebiusSubgroup ψ)
      omegaSwap_mem_omegaMoebiusSubgroup
  have hinv : (inducedOmegaAut ψ * omegaSwap)⁻¹ omegaOrigin =
      OmegaDomain.mk (invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ)), ψ⁻¹ ((0 : ℂ) : OnePoint ℂ))
        (mem_omegaSet_comm.mp (mem_omegaSet_inv_inducedOmegaAut_origin ψ)) := by
    rw [_root_.mul_inv_rev, omegaSwap_inv, ← inducedOmegaAut_inv, Diffeomorph.mul_apply]
    exact omegaDomain_ext_fst_snd
      (by simp only [fst_omegaSwap, snd_inducedOmegaAut, snd_omegaOrigin, invOnePoint_zero,
        OmegaDomain.fst_mk])
      (by simp only [snd_omegaSwap, fst_inducedOmegaAut, fst_omegaOrigin, OmegaDomain.snd_mk])
  simpa only [hinv] using pfmFun_zero_comp_moebius_sum hmem m p

/-! ### 4. Möbius-orbit span of $P_0^{-m}$ in $X_{4m(m+1)}(\Omega)$ (`l.1371–1373`) -/

/-- **Span remark (`l.1371–1373`)**: the $\mathbb{C}$-linear span of the $\mathcal{M}$-orbit
$\{P_0^{-m} \circ T : T \in \mathcal{M}\}$ equals the full eigenspace $X_{4m(m+1)}(\Omega)$. -/
theorem span_compOmegaAutCLM_moebius_pfmOmega_zero (m : ℕ) :
    Submodule.span ℂ
        {F : holomorphicFunctionsOmega |
          ∃ T ∈ omegaMoebiusSubgroup, F = compOmegaAutCLM T (pfmOmega m 0)} =
      eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  let S : Submodule ℂ holomorphicFunctionsOmega := Submodule.span ℂ
    {F : holomorphicFunctionsOmega |
      ∃ T ∈ omegaMoebiusSubgroup, F = compOmegaAutCLM T (pfmOmega m 0)}
  have hle : S ≤ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T, hT, rfl⟩
    exact compOmegaAutCLM_mem_eigenspaceOmega hT (pfmOmega_mem_eigenspaceOmega m 0)
  refine le_antisymm hle fun F hF ↦ ?_
  by_contra hF_not
  let V := eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))
  let W : Submodule ℂ V := S.comap V.subtype
  have hnot_mem : (⟨F, hF⟩ : V) ∉ W := hF_not
  have hdual : ¬ ∀ ψ : Module.Dual ℂ V, ψ ∈ W.dualAnnihilator → ψ ⟨F, hF⟩ = 0 := by
    rw [Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    exact hnot_mem
  push Not at hdual
  rcases hdual with ⟨ψ, hψW, hψF⟩
  let Y : {j : ℤ // j.natAbs ≤ m} → V := fun j ↦
    ⟨orthonormalPFM (mkPfmIdx m j.1 j.2), by
      rw [orthonormalPFM_def (mkPfmIdx m j.1 j.2)]
      exact Submodule.smul_mem _ _ (pfmOmega_mem_eigenspaceOmega m j.1)⟩
  let G : holomorphicFunctionsOmega :=
    ∑ j : {j : ℤ // j.natAbs ≤ m}, conj (ψ (Y j)) • (Y j : holomorphicFunctionsOmega)
  have hG_eig : G ∈ V := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Y j).2
  have hG_pair : ∀ k : {j : ℤ // j.natAbs ≤ m},
      omegaPairing (Y k : holomorphicFunctionsOmega) G = ψ (Y k) := by
    intro k
    rw [omegaPairing_conj_symm]
    have h1 : omegaPairing G (Y k : holomorphicFunctionsOmega) = conj (ψ (Y k)) := by
      dsimp only [G]
      rw [omegaPairing_sum_left]
      simp_rw [omegaPairing_smul_left]
      change ∑ j : {j : ℤ // j.natAbs ≤ m},
          conj (ψ (Y j)) *
            omegaPairing (orthonormalPFM (mkPfmIdx m j.1 j.2))
              (orthonormalPFM (mkPfmIdx m k.1 k.2)) = conj (ψ (Y k))
      simp_rw [omegaPairing_orthonormalPFM]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        have hne : mkPfmIdx m j.1 j.2 ≠ mkPfmIdx m k.1 k.2 :=
          fun h ↦ hjk (Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) h))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [h1, Complex.conj_conj]
  have hZ_pair : ∀ (Z : holomorphicFunctionsOmega) (hZ : Z ∈ V),
      omegaPairing Z G = ψ ⟨Z, hZ⟩ := by
    intro Z hZ
    have hZ_exp := eigenspaceOmega_eq_sum_orthonormalPFM hZ
    have hZ_sub : (⟨Z, hZ⟩ : V) = ∑ j : {j : ℤ // j.natAbs ≤ m},
        omegaPairing Z (Y j : holomorphicFunctionsOmega) • Y j := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hZ_exp
    calc omegaPairing Z G
        = omegaPairing (∑ j : {j : ℤ // j.natAbs ≤ m},
            omegaPairing Z (Y j : holomorphicFunctionsOmega) •
              (Y j : holomorphicFunctionsOmega)) G := by conv_lhs => rw [hZ_exp]
      _ = ∑ j : {j : ℤ // j.natAbs ≤ m},
            omegaPairing Z (Y j : holomorphicFunctionsOmega) *
              omegaPairing (Y j : holomorphicFunctionsOmega) G := by
          rw [omegaPairing_sum_left]; simp_rw [omegaPairing_smul_left]
      _ = ∑ j : {j : ℤ // j.natAbs ≤ m},
            omegaPairing Z (Y j : holomorphicFunctionsOmega) * ψ (Y j) := by
          refine sum_congr rfl fun j _ ↦ by rw [hG_pair j]
      _ = ψ (∑ j : {j : ℤ // j.natAbs ≤ m},
            omegaPairing Z (Y j : holomorphicFunctionsOmega) • Y j) := by
          rw [map_sum]
          refine sum_congr rfl fun j _ ↦ by rw [ψ.map_smul, smul_eq_mul]
      _ = ψ ⟨Z, hZ⟩ := by rw [← hZ_sub]
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hψF
    rw [← hZ_pair F hF, h0, omegaPairing_zero_right]
  have hrot : ∀ u : ℂ, (G : C(OmegaDomain, ℂ)) (ellHatC (u : OnePoint ℂ)) = 0 := by
    intro u
    let Tu := omegaTzw u (-conj u) (mul_neg_conj_ne_one u)
    let FT := compOmegaAutCLM Tu (pfmOmega m 0)
    have hFT_eig : FT ∈ V :=
      compOmegaAutCLM_mem_eigenspaceOmega (omegaTzw_mem_omegaMoebiusSubgroup _ _ _)
        (pfmOmega_mem_eigenspaceOmega m 0)
    have hFT_W : (⟨FT, hFT_eig⟩ : V) ∈ W :=
      Submodule.subset_span ⟨Tu, omegaTzw_mem_omegaMoebiusSubgroup _ _ _, rfl⟩
    have hψFT : ψ ⟨FT, hFT_eig⟩ = 0 := (Submodule.mem_dualAnnihilator ψ).mp hψW _ hFT_W
    have hpair_FT_G : omegaPairing FT G = 0 := (hZ_pair FT hFT_eig).trans hψFT
    have hGx_eig : compOmegaAutCLM Tu G ∈ V :=
      compOmegaAutCLM_mem_eigenspaceOmega (omegaTzw_mem_omegaMoebiusSubgroup _ _ _) hG_eig
    have hpair0 : omegaPairing (compOmegaAutCLM Tu G) (pfmOmega m 0) = 0 := by
      have hcomp : compOmegaAutCLM Tu (compOmegaAutCLM Tu (pfmOmega m 0)) = pfmOmega m 0 := by
        rw [← compOmegaAutCLM_mul, omegaTzw_mul_self, compOmegaAutCLM_one]
      have heq : omegaPairing G FT = omegaPairing (compOmegaAutCLM Tu G) (pfmOmega m 0) := by
        conv_lhs => rw [show FT = compOmegaAutCLM Tu (pfmOmega m 0) from rfl]
        conv_rhs => rw [← hcomp]
        exact (omegaPairing_comp_omegaTzw_neg_conj u G FT).symm
      rw [← heq, omegaPairing_conj_symm, hpair_FT_G, map_zero]
    rw [omegaPairing_pfmOmega_zero m hGx_eig] at hpair0
    have heval0 : (compOmegaAutCLM Tu G : C(OmegaDomain, ℂ)) omegaOrigin = 0 :=
      (mul_eq_zero.mp hpair0).resolve_left (inv_ne_zero (two_mul_nat_add_one_ne_zero m))
    have hTu0 : Tu omegaOrigin = ellHatC (u : OnePoint ℂ) := by
      rw [show Tu omegaOrigin = coeProdOmega u (-conj u) (mul_neg_conj_ne_one u) from
        omegaTzw_omegaOrigin u (-conj u) (mul_neg_conj_ne_one u)]
      exact OmegaDomain.ext (by simp [negConjOnePoint_coe])
    rwa [compOmegaAutCLM_apply, hTu0] at heval0
  exact hG_ne (eq_zero_of_eqOn_rotDiagonal_nhds_coe G (z₀ := 0) (Filter.Eventually.of_forall hrot))

/-! ### 5. Zonal invariance, uniqueness, and Theorem `\label{thm:zonalIntro}` -/

/-- `complexZonalHarmonic m p q` depends on `(p, q)` solely through the cross-ratio invariant
`omegaCrossRatio p q`. -/
theorem complexZonalHarmonic_eq_of_crossRatio_eq {m : ℕ} {p q p' q' : OmegaDomain}
    (h : omegaCrossRatio p q = omegaCrossRatio p' q') :
    complexZonalHarmonic m p q = complexZonalHarmonic m p' q' := by
  have aux : ∀ a b : OmegaDomain, ∃ r : OmegaDomain,
      complexZonalHarmonic m a b = (2 * (m : ℂ) + 1) * pfmFun m 0 r ∧
        omegaCoordProd r = omegaCrossRatio a b := by
    intro a b
    rcases omegaDomain_dichotomy b with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h1
      obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h2
      have huv := mul_ne_one_of_fst_snd_coe hu.symm hv.symm
      have hb : b = coeProdOmega u v huv := omegaDomain_ext_fst_snd hu.symm hv.symm
      refine ⟨omegaTzw u v huv a, ?_, ?_⟩
      · rw [hb, complexZonalHarmonic_eq_pfmZero_omegaTzw]
      · rw [hb, omegaCrossRatio_eq_coordProd_omegaTzw]
    · have hb_mem : (b.fst, b.snd) ∈ omegaSet := b.mem_omegaSet
      have hb : b = OmegaDomain.mk (b.fst, b.snd) hb_mem := OmegaDomain.ext rfl
      refine ⟨omegaTzwTilde b.fst b.snd h1 h2 hb_mem a, ?_, ?_⟩
      · conv_lhs => rw [hb]
        exact complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m a h1 h2 hb_mem
      · conv_rhs => rw [hb]
        exact (omegaCrossRatio_eq_coordProd_omegaTzwTilde a h1 h2 hb_mem).symm
  obtain ⟨r, hr1, hr2⟩ := aux p q
  obtain ⟨r', hr'1, hr'2⟩ := aux p' q'
  rw [hr1, hr'1, pfmFun_zero_eq_of_coordProd_eq (hr2.trans (h.trans hr'2.symm))]

/-- **Theorem `\label{thm:zonalinvariance}`(a) (`l.1414`)**: the complex zonal harmonic $Z_m$ is
jointly invariant under the Möbius group $\mathcal{M}$:
$Z_m(T(p), T(q)) = Z_m(p, q)$ for all $T \in \mathcal{M}$ and $p, q \in \Omega$. -/
theorem complexZonalHarmonic_moebius {T : OmegaAut} (hT : T ∈ omegaMoebiusSubgroup)
    (m : ℕ) (p q : OmegaDomain) :
    complexZonalHarmonic m (T p) (T q) = complexZonalHarmonic m p q :=
  complexZonalHarmonic_eq_of_crossRatio_eq (omegaCrossRatio_moebius hT p q)

/-- Dependence of $Z_m$ solely on $T_{u,v}(p)$ (`\label{thm:zonalinvariance}`(a), `l.1414`). -/
theorem complexZonalHarmonic_eq_of_omegaTzw_eq {m : ℕ} {p p' : OmegaDomain}
    {u v u' v' : ℂ} (huv : u * v ≠ 1) (hu'v' : u' * v' ≠ 1)
    (h : omegaTzw u v huv p = omegaTzw u' v' hu'v' p') :
    complexZonalHarmonic m p (coeProdOmega u v huv) =
      complexZonalHarmonic m p' (coeProdOmega u' v' hu'v') := by
  rw [complexZonalHarmonic_eq_pfmZero_omegaTzw, complexZonalHarmonic_eq_pfmZero_omegaTzw, h]

/-- Dependence of $Z_m$ solely on $\widetilde{T}_{u,v}(p)$ (`\label{thm:zonalinvariance}`(a),
`l.1414`). -/
theorem complexZonalHarmonic_eq_of_omegaTzwTilde_eq {m : ℕ} {p p' : OmegaDomain}
    {u v u' v' : OnePoint ℂ}
    (hu : u ≠ ((0 : ℂ) : OnePoint ℂ)) (hv : v ≠ ((0 : ℂ) : OnePoint ℂ))
    (huv : (u, v) ∈ omegaSet)
    (hu' : u' ≠ ((0 : ℂ) : OnePoint ℂ)) (hv' : v' ≠ ((0 : ℂ) : OnePoint ℂ))
    (hu'v' : (u', v') ∈ omegaSet)
    (h : omegaTzwTilde u v hu hv huv p = omegaTzwTilde u' v' hu' hv' hu'v' p') :
    complexZonalHarmonic m p (OmegaDomain.mk (u, v) huv) =
      complexZonalHarmonic m p' (OmegaDomain.mk (u', v') hu'v') := by
  rw [complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m p hu hv huv,
    complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m p' hu' hv' hu'v', h]

/-- **Definiteness (`\label{cor:zonalproperties}`(b), `l.1448`)**:
$Z_m(p, p) = 2m + 1$ for all $p \in \Omega$. -/
theorem complexZonalHarmonic_self (m : ℕ) (p : OmegaDomain) :
    complexZonalHarmonic m p p = 2 * (m : ℂ) + 1 := by
  rcases omegaDomain_dichotomy p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h1
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h2
    have huv := mul_ne_one_of_fst_snd_coe hu.symm hv.symm
    have hp : p = coeProdOmega u v huv := omegaDomain_ext_fst_snd hu.symm hv.symm
    rw [hp, complexZonalHarmonic_eq_pfmZero_omegaTzw, omegaTzw_self, omegaOrigin_def,
      pfmFun_zero_zero]
    simp
  · have hp_mem : (p.fst, p.snd) ∈ omegaSet := p.mem_omegaSet
    have hp : p = OmegaDomain.mk (p.fst, p.snd) hp_mem := OmegaDomain.ext rfl
    conv_lhs => rw [hp]
    rw [complexZonalHarmonic_eq_pfmZero_omegaTzwTilde m _ h1 h2 hp_mem, omegaTzwTilde_self,
      omegaOrigin_def, pfmFun_zero_zero]
    simp

/-- Every zonal harmonic $Z_m(\cdot, q)$ is nonzero in `holomorphicFunctionsOmega`. -/
theorem complexZonalRight_ne_zero (m : ℕ) (q : OmegaDomain) :
    complexZonalRight m q ≠ 0 := by
  intro h0
  have hval := congrArg (fun F : holomorphicFunctionsOmega ↦ (F : C(OmegaDomain, ℂ)) q) h0
  rw [coe_complexZonalRight_apply, complexZonalHarmonic_self] at hval
  exact two_mul_nat_add_one_ne_zero m (by simpa using hval)

/-- Any $T \in \mathcal{M}$ fixing `q` leaves `complexZonalRight m q` invariant. -/
theorem compOmegaAutCLM_complexZonalRight_eq_self {T : OmegaAut}
    (hT : T ∈ omegaMoebiusSubgroup) {q : OmegaDomain} (hTq : T q = q) (m : ℕ) :
    compOmegaAutCLM T (complexZonalRight m q) = complexZonalRight m q := by
  ext1; ext1 p
  rw [compOmegaAutCLM_apply, coe_complexZonalRight_apply, coe_complexZonalRight_apply]
  conv_lhs => rw [← hTq]
  exact complexZonalHarmonic_moebius hT m p q

private lemma exists_moebius_map_to_origin (q : OmegaDomain) :
    ∃ U ∈ omegaMoebiusSubgroup, U q = omegaOrigin := by
  rcases omegaDomain_dichotomy q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.mp h1
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h2
    have huv := mul_ne_one_of_fst_snd_coe hu.symm hv.symm
    have hq : q = coeProdOmega u v huv := omegaDomain_ext_fst_snd hu.symm hv.symm
    exact ⟨omegaTzw u v huv, omegaTzw_mem_omegaMoebiusSubgroup u v huv, by rw [hq, omegaTzw_self]⟩
  · exact ⟨omegaTzwTilde q.fst q.snd h1 h2 q.mem_omegaSet,
      omegaTzwTilde_mem_omegaMoebiusSubgroup _ _ h1 h2 q.mem_omegaSet,
      omegaTzwTilde_self q.fst q.snd h1 h2 q.mem_omegaSet⟩

/-- **Theorem `\label{thm:zonalinvariance}`(b) (`l.1415–1416`)**: a function
$F \in X_{4m(m+1)}(\Omega)$ is invariant under every $T \in \mathcal{M}$ fixing $q$ if and only
if $F$ is a scalar multiple of $Z_m(\cdot, q)$. -/
theorem eq_smul_complexZonalRight_iff {m : ℕ} {q : OmegaDomain} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    (∀ T ∈ omegaMoebiusSubgroup, T q = q → compOmegaAutCLM T F = F) ↔
      ∃ c : ℂ, F = c • complexZonalRight m q := by
  refine ⟨fun hinv ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hUq⟩ := exists_moebius_map_to_origin q
    let G : holomorphicFunctionsOmega := compOmegaAutCLM U⁻¹ F
    have hG : G ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
      compOmegaAutCLM_mem_eigenspaceOmega (omegaMoebiusSubgroup.inv_mem hU) hF
    have hscale : ∀ (γ : ℂˣ) (p : OmegaDomain),
        (G : C(OmegaDomain, ℂ)) (omegaScale γ p) =
          (γ : ℂ) ^ (-(0 : ℤ)) * (G : C(OmegaDomain, ℂ)) p := by
      intro γ p
      let T : OmegaAut := U⁻¹ * omegaRho γ * U
      have hT_mem : T ∈ omegaMoebiusSubgroup :=
        omegaMoebiusSubgroup.mul_mem
          (omegaMoebiusSubgroup.mul_mem (omegaMoebiusSubgroup.inv_mem hU)
            (omegaRho_mem_omegaMoebiusSubgroup γ)) hU
      have hT_fix : T q = q := by
        rw [show T = U⁻¹ * omegaRho γ * U from rfl, Diffeomorph.mul_apply,
          Diffeomorph.mul_apply, hUq, omegaRho_omegaOrigin, ← hUq]
        exact U.symm_apply_apply q
      have hTF : compOmegaAutCLM T F = F := hinv T hT_mem hT_fix
      have hG_fix : compOmegaAutCLM (omegaRho γ) G = G := by
        calc compOmegaAutCLM (omegaRho γ) G
            = compOmegaAutCLM (U⁻¹ * omegaRho γ) F := by
                rw [show G = compOmegaAutCLM U⁻¹ F from rfl, ← compOmegaAutCLM_mul]
          _ = compOmegaAutCLM (U⁻¹ * omegaRho γ * (U * U⁻¹)) F := by
                rw [mul_inv_cancel, mul_one]
          _ = compOmegaAutCLM (T * U⁻¹) F := by rw [← mul_assoc]
          _ = compOmegaAutCLM U⁻¹ (compOmegaAutCLM T F) := by rw [compOmegaAutCLM_mul]
          _ = G := by rw [hTF]
      have hp := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) p) hG_fix
      rw [compOmegaAutCLM_apply, omegaRho_eq_omegaScale] at hp
      rw [hp, neg_zero, zpow_zero, one_mul]
    obtain ⟨a, ha⟩ := eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_omegaScale (n := 0) hG hscale
    have hF_eq : F = a • compOmegaAutCLM U (pfmOmega m 0) := by
      calc F = compOmegaAutCLM (U⁻¹ * U) F := by rw [inv_mul_cancel, compOmegaAutCLM_one]
        _ = compOmegaAutCLM U G := by rw [compOmegaAutCLM_mul]
        _ = compOmegaAutCLM U (a • pfmOmega m 0) := by rw [ha]
        _ = a • compOmegaAutCLM U (pfmOmega m 0) := (compOmegaAutCLM U).map_smul a _
    have hUpfm : compOmegaAutCLM U (pfmOmega m 0) =
        (2 * (m : ℂ) + 1)⁻¹ • complexZonalRight m q := by
      ext1; ext1 p
      rw [compOmegaAutCLM_apply, coe_pfmOmega_apply, Subalgebra.coe_smul,
        ContinuousMap.smul_apply, smul_eq_mul, coe_complexZonalRight_apply,
        pfmFun_zero_comp_moebius hU m p]
      congr 2
      rw [← hUq]
      exact U.symm_apply_apply q
    refine ⟨a * (2 * (m : ℂ) + 1)⁻¹, ?_⟩
    rw [hF_eq, hUpfm, smul_smul]
  · rintro ⟨c, rfl⟩ T hT hTq
    rw [(compOmegaAutCLM T).map_smul, compOmegaAutCLM_complexZonalRight_eq_self hT hTq m]

/-- Uniqueness of the scalar multiple in `\label{thm:zonalinvariance}`(b). -/
theorem existsUnique_smul_complexZonalRight {m : ℕ} {q : OmegaDomain}
    {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hinv : ∀ T ∈ omegaMoebiusSubgroup, T q = q → compOmegaAutCLM T F = F) :
    ∃! c : ℂ, F = c • complexZonalRight m q := by
  obtain ⟨c, hc⟩ := (eq_smul_complexZonalRight_iff hF).mp hinv
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  exact smul_left_injective ℂ (complexZonalRight_ne_zero m q) (hc'.symm.trans hc)

/-- **Theorem `\label{thm:zonalIntro}` (`l.1224–1226`)**: for fixed `q : OmegaDomain` and
`m : ℕ`, there exists a nonzero element $Z \in X_{4m(m+1)}(\Omega)$ invariant under every
$T \in \mathcal{M}$ fixing $q$, and every invariant $F \in X_{4m(m+1)}(\Omega)$ is a unique
scalar multiple of $Z$. -/
theorem exists_eigenspaceOmega_moebius_fixed_unique (q : OmegaDomain) (m : ℕ) :
    ∃ Z ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)),
      Z ≠ 0 ∧ (∀ T ∈ omegaMoebiusSubgroup, T q = q → compOmegaAutCLM T Z = Z) ∧
      ∀ F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)),
        (∀ T ∈ omegaMoebiusSubgroup, T q = q → compOmegaAutCLM T F = F) →
        ∃! c : ℂ, F = c • Z :=
  ⟨complexZonalRight m q, complexZonalRight_mem_eigenspaceOmega m q, complexZonalRight_ne_zero m q,
    fun _ hT hTq ↦ compOmegaAutCLM_complexZonalRight_eq_self hT hTq m,
    fun _ hF hinv ↦ existsUnique_smul_complexZonalRight hF hinv⟩

/-! ### 6. Reproducing property of $Z_m$ (`\label{cor:zonalproperties}`(c), `l.1449–1459`) -/

/-- **Reproducing property (`\label{cor:zonalproperties}`(c), `l.1449–1452`)**: for every
$F \in X_{4m(m+1)}(\Omega)$ and every $p \in \Omega$,
$$\frac{i}{\pi} \int_{\widehat{\mathbb{C}}} F(\eta, -\overline{\eta})\,
  Z_m\big(p, (\eta, -\overline{\eta})\big)\, \frac{d\eta\, d\overline{\eta}}{(1 + |\eta|^2)^2}
  = F(p).$$ -/
theorem reproducing_complexZonalHarmonic {m : ℕ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) (p : OmegaDomain) :
    ∫ η : ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
        complexZonalHarmonic m p (ellHatC (η : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity η : ℂ) =
      (F : C(OmegaDomain, ℂ)) p := by
  have hint_term : ∀ j : {j : ℤ // j.natAbs ≤ m},
      Integrable (fun η : ℂ ↦
        ((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
            C(OmegaDomain, ℂ)) p *
          ((F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
            conj (((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
              C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity η : ℂ))) := fun j ↦
    (integrable_omegaPairing F (orthonormalPFM (mkPfmIdx m j.1 j.2))).const_mul _
  have hcongr :
      (fun η : ℂ ↦ (F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
        complexZonalHarmonic m p (ellHatC (η : OnePoint ℂ)) *
        (OnePoint.fubiniStudyDensity η : ℂ)) =
      fun η : ℂ ↦ ∑ j : {j : ℤ // j.natAbs ≤ m},
        ((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
            C(OmegaDomain, ℂ)) p *
          ((F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
            conj (((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
              C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity η : ℂ)) := by
    ext η
    rw [complexZonalHarmonic_eq_sum_orthonormalPFM, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← conj_orthonormalPFM_mkPfmIdx m j.1 j.2 (by simpa using j.2) (η : OnePoint ℂ)]
    ring
  rw [hcongr, MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term j]
  have hsum :
      (∑ j : {j : ℤ // j.natAbs ≤ m},
        ∫ η : ℂ, ((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
            C(OmegaDomain, ℂ)) p *
          ((F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
            conj (((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
              C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity η : ℂ))) =
      ∑ j : {j : ℤ // j.natAbs ≤ m},
        omegaPairing F (orthonormalPFM (mkPfmIdx m j.1 j.2)) *
          ((orthonormalPFM (mkPfmIdx m j.1 j.2) : holomorphicFunctionsOmega) :
            C(OmegaDomain, ℂ)) p := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← omegaPairing_def, mul_comm]
  rw [hsum]
  have heval := congrArg (fun H : holomorphicFunctionsOmega ↦ (H : C(OmegaDomain, ℂ)) p)
    (eigenspaceOmega_eq_sum_orthonormalPFM hF)
  simpa only [coe_finset_sum_holomorphic, Subalgebra.coe_smul, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using heval.symm

/-- Companion reproducing identity with `complexZonalHarmonic m (ellHatC η) p` via symmetry
`complexZonalHarmonic_symm`. -/
theorem reproducing_complexZonalHarmonic_left {m : ℕ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) (p : OmegaDomain) :
    ∫ η : ℂ, (F : C(OmegaDomain, ℂ)) (ellHatC (η : OnePoint ℂ)) *
        complexZonalHarmonic m (ellHatC (η : OnePoint ℂ)) p *
        (OnePoint.fubiniStudyDensity η : ℂ) =
      (F : C(OmegaDomain, ℂ)) p := by
  simp_rw [complexZonalHarmonic_symm m _ p]
  exact reproducing_complexZonalHarmonic hF p

end

end Papers.arxiv_2312_12931

end
