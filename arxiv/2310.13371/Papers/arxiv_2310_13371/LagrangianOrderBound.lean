/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Control Systems by Quasi-Static Feedback of Classical States", arXiv:2310.13371,
   https://arxiv.org/abs/2310.13371, DOI: https://doi.org/10.1016/j.ifacol.2024.08.290. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13371.LagrangianFlatness

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Upper Order Bound `R ≤ 4` and Unconditional Theorem 3 for Flat Lagrangian Systems

This module proves from scratch that every minimally underactuated (`m = n - 1`, `2 ≤ n`)
configuration-flat Lagrangian control system with minimal flat parameterization order `R` and
full-column-rank input coupling satisfies `R j ≤ 4` for all `j : Fin (n - 1)` (Section 4,
Theorem 3(i) of `main.tex`, `arXiv:2310.13371v1`), and deduces the
full unconditional statement of Theorem 3.

## Main declarations

* `Papers.arxiv_2310_13371.lagrangianFlatOrder_le_four`: proves `∀ j : Fin (n - 1), R j ≤ 4`
  from minimality of `R` (`IsMinimalFlatOrder`) and injectivity of the input Jacobian
  `∂f / ∂u` by a `(3n) × (3n - 1)` state-input rank argument in adapted coordinates.
* `Papers.arxiv_2310_13371.lagrangianFlatOrder_bounds_and_explicit_derivs`: full unconditional
  Theorem 3 (`\label{thm_3}`, parts i–iii), proving `2 ≤ R j ∧ R j ≤ 4`, existence of `j₀` with
  `∂F_q / ∂y^{j₀}_{[2]} ≠ 0`, and explicit appearance of `y^{j₀}_{[3]}` in `F_v` and
  `y^{j₀}_{[4]}` in `F_u`.

## Source correspondence

Corresponds to Section 4, Theorem 3 (`\label{thm_3}`, parts i–iii) of
`main.tex` (`arXiv:2310.13371v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Matrix

section OrderUpperBound

/-- Continuous linear zero-padding right-inverse to `jetRestrict le_rfl hB`. -/
private noncomputable def jetExtendZero {m : ℕ} {A : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ} :
    JetSpace A B₁ →L[ℝ] JetSpace A B₂ where
  toFun Z q :=
    if h : (q.order : ℤ) ≤ B₁ q.comp then
      Z (⟨q.comp, q.order, q.lower_le, h⟩ : JetIdx A B₁)
    else 0
  map_add' Z₁ Z₂ := by
    ext q; dsimp only [Pi.add_apply]; split_ifs with h <;> simp
  map_smul' c Z := by
    ext q; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h <;> simp
  cont := continuous_pi fun q ↦ by
    split_ifs with h
    · exact continuous_apply (⟨q.comp, q.order, q.lower_le, h⟩ : JetIdx A B₁)
    · exact continuous_const

private lemma jetRestrict_jetExtendZero {m : ℕ} {A : Fin m → ℕ} {B₁ B₂ : Fin m → ℤ}
    (hB : B₁ ≤ B₂) (Z : JetSpace A B₁) :
    jetRestrict le_rfl hB (jetExtendZero Z) = Z := by
  ext p
  simp [jetExtendZero, p.order_le]

/-- Smoothness (`C^∞`) of `transformedAccel g gInv f` on `V₀ ×ˢ univ ×ˢ univ`. -/
private lemma contDiffOn_transformedAccel_domain {n m : ℕ}
    {g gInv : (Fin n → ℝ) → (Fin n → ℝ)} {U₀ V₀ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hg : ContDiffOn ℝ ∞ g U₀) (hgInv : ContDiffOn ℝ ∞ gInv V₀)
    (hmaps : MapsTo g U₀ V₀) (hmapsInv : MapsTo gInv V₀ U₀)
    (hleft : ∀ x ∈ U₀, gInv (g x) = x) (hright : ∀ y ∈ V₀, g (gInv y) = y)
    (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (transformedAccel g gInv f) (V₀ ×ˢ univ ×ˢ univ) := by
  have htan := (tangentStateMap_diffeoOn hU₀ hV₀ hg hgInv hmaps hmapsInv hleft hright).2.1
  let projQV : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun p ↦ (p.1, p.2.1)
  have hprojQV_cd : ContDiff ℝ ∞ projQV :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hqv_cd : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
      tangentStateMap gInv (p.1, p.2.1)) (V₀ ×ˢ univ ×ˢ univ) :=
    htan.comp hprojQV_cd.contDiffOn fun _ hp ↦ ⟨hp.1, trivial⟩
  have hq_maps : MapsTo (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
      (tangentStateMap gInv (p.1, p.2.1)).1) (V₀ ×ˢ univ ×ˢ univ) U₀ :=
    fun _ hp ↦ hmapsInv hp.1
  have hjac_cd : ∀ i k : Fin n,
      ContDiffOn ℝ ∞ (fun q ↦ AdjointSensitivity.coordJacobian g q i k) U₀ := fun i k ↦ by
    have hfi : ContDiffOn ℝ ∞ (fderiv ℝ (fun q ↦ g q i)) U₀ :=
      ((contDiffOn_pi.mp hg) i).fderiv_of_isOpen (m := ∞) hU₀ (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).contDiff.comp_contDiffOn hfi
  have hjac2_cd : ∀ i k j : Fin n,
      ContDiffOn ℝ ∞
        (fun q ↦ fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q (Pi.single j 1))
        U₀ := fun i k j ↦ by
    have hfi := (hjac_cd i k).fderiv_of_isOpen (m := ∞) hU₀ (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn hfi
  have hf_comp : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
      let qv := tangentStateMap gInv (p.1, p.2.1)
      f (qv.1, qv.2, p.2.2)) (V₀ ×ˢ univ ×ˢ univ) :=
    hf.comp_contDiffOn
      (ContDiffOn.prodMk (contDiffOn_fst.comp hqv_cd (mapsTo_univ _ _))
        (ContDiffOn.prodMk (contDiffOn_snd.comp hqv_cd (mapsTo_univ _ _))
          (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))))
  rw [contDiffOn_pi]; intro i
  have hsum_cd : ContDiffOn ℝ ∞
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) ↦
        let qv := tangentStateMap gInv (p.1, p.2.1)
        (∑ k : Fin n,
            AdjointSensitivity.coordJacobian g qv.1 i k * f (qv.1, qv.2, p.2.2) k) +
          ∑ j : Fin n,
            (∑ k : Fin n,
              fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) qv.1
                (Pi.single j 1) * qv.2 k) * qv.2 j)
      (V₀ ×ˢ univ ×ˢ univ) := by
    refine (ContDiffOn.sum fun k _ ↦ ?_).add (ContDiffOn.sum fun j _ ↦ ?_)
    · exact ((hjac_cd i k).comp (contDiffOn_fst.comp hqv_cd (mapsTo_univ _ _)) hq_maps).mul
        ((contDiffOn_pi.mp hf_comp) k)
    · refine (ContDiffOn.sum fun k _ ↦ ?_).mul
        ((contDiffOn_pi.mp (contDiffOn_snd.comp hqv_cd (mapsTo_univ _ _))) j)
      exact ((hjac2_cd i k j).comp (contDiffOn_fst.comp hqv_cd (mapsTo_univ _ _)) hq_maps).mul
        ((contDiffOn_pi.mp (contDiffOn_snd.comp hqv_cd (mapsTo_univ _ _))) k)
  refine hsum_cd.congr fun p hp ↦ ?_
  · simp only [transformedAccel_def, Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    let qv := tangentStateMap gInv (p.1, p.2.1)
    have hcd_q : ContDiffAt ℝ 2 g qv.1 :=
      (hg.contDiffAt (hU₀.mem_nhds (hmapsInv hp.1))).of_le (by simp)
    have hdiff_v : DifferentiableAt ℝ
        (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) qv.1 :=
      differentiableAt_pi.mpr fun r ↦ by
        rw [show (fun q' ↦ (AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) r) =
            fun q' ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g q' r k * qv.2 k from
          funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
        refine DifferentiableAt.fun_sum fun k _ ↦ ?_
        have hfk : DifferentiableAt ℝ (fderiv ℝ (fun q' ↦ g q' r)) qv.1 :=
          (((contDiffAt_pi.mp hcd_q) r).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp _
          hfk).mul_const _
    change fderiv ℝ (fun q' ↦ (AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) i) qv.1
      (Pi.single j 1) = _
    have hsum_fd : HasFDerivAt
        (fun q' ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g q' i k * qv.2 k)
        (∑ k : Fin n, qv.2 k •
          fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) qv.1) qv.1 :=
      HasFDerivAt.fun_sum fun k _ ↦ by
        have hd : DifferentiableAt ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) qv.1 :=
          ((hjac_cd i k).contDiffAt (hU₀.mem_nhds (hmapsInv hp.1))).differentiableAt (by simp)
        simpa [mul_comm] using hd.hasFDerivAt.mul_const (qv.2 k)
    have heq_fn : (fun q' ↦ (AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) i) =
        fun q' ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g q' i k * qv.2 k :=
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]
    rw [heq_fn, hsum_fd.fderiv]
    dsimp only [qv]
    rw [tangentStateMap_def]
    simp [smul_eq_mul, mul_comm]

/-- Unpack a `(3n - 1)`-vector into `(qBar, vBar, u) ∈ ℝ^n × ℝ^n × ℝ^{n-1}`. -/
private def unpack3n1 {n : ℕ} (hn : 2 ≤ n) (x : Fin (3 * n - 1) → ℝ) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) :=
  (fun i ↦ if hi : i.1 < n - 1 then x ⟨i.1, by omega⟩ else x ⟨3 * (n - 1), by omega⟩,
   fun i ↦ if hi : i.1 < n - 1 then x ⟨(n - 1) + i.1, by omega⟩
     else x ⟨3 * (n - 1) + 1, by omega⟩,
   fun j ↦ x ⟨2 * (n - 1) + j.1, by omega⟩)

/-- Pack `(qBar, vBar, u) ∈ ℝ^n × ℝ^n × ℝ^{n-1}` into a `(3n - 1)`-vector. -/
private def pack3n1 {n : ℕ} (hn : 2 ≤ n) (qB vB : Fin n → ℝ) (uV : Fin (n - 1) → ℝ) :
    Fin (3 * n - 1) → ℝ := fun k ↦
  if h1 : k.1 < n - 1 then qB ⟨k.1, by omega⟩
  else if h2 : k.1 < 2 * (n - 1) then vB ⟨k.1 - (n - 1), by omega⟩
  else if h3 : k.1 < 3 * (n - 1) then uV ⟨k.1 - 2 * (n - 1), by omega⟩
  else if k.1 = 3 * (n - 1) then qB ⟨n - 1, by omega⟩
  else vB ⟨n - 1, by omega⟩

private lemma unpack3n1_pack3n1 {n : ℕ} (hn : 2 ≤ n) (qB vB : Fin n → ℝ) (uV : Fin (n - 1) → ℝ) :
    unpack3n1 hn (pack3n1 hn qB vB uV) = (qB, vB, uV) := by
  have hn2 : 2 ≤ n := hn
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    by_cases hi : i.1 < n - 1
    · simp [unpack3n1, pack3n1, hi]
    · have hi_val : i.1 = n - 1 := by omega
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
      rw [hi_eq]
      simp [unpack3n1, pack3n1, show ¬ (3 * (n - 1) < n - 1) by omega,
        show ¬ (3 * (n - 1) < 2 * (n - 1)) by omega]
  · ext i
    by_cases hi : i.1 < n - 1
    · simp only [unpack3n1, pack3n1, hi, ↓reduceDIte,
        show ¬ ((n - 1) + i.1 < n - 1) by omega, show (n - 1) + i.1 < 2 * (n - 1) by omega]
      congr 1; ext; dsimp only; omega
    · have hi_val : i.1 = n - 1 := by omega
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
      rw [hi_eq]
      simp [unpack3n1, pack3n1, show ¬ (3 * (n - 1) + 1 < n - 1) by omega,
        show ¬ (3 * (n - 1) + 1 < 2 * (n - 1)) by omega,
        show ¬ (3 * (n - 1) + 1 < 3 * (n - 1)) by omega]
  · ext j
    simp only [unpack3n1, pack3n1, show ¬ (2 * (n - 1) + j.1 < n - 1) by omega,
      show ¬ (2 * (n - 1) + j.1 < 2 * (n - 1)) by omega,
      show 2 * (n - 1) + j.1 < 3 * (n - 1) by omega, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

private lemma differentiableAt_unpack3n1 {n : ℕ} (hn : 2 ≤ n) (x : Fin (3 * n - 1) → ℝ) :
    DifferentiableAt ℝ (unpack3n1 hn) x := by
  refine (differentiableAt_pi.mpr fun i ↦ ?_).prodMk
    ((differentiableAt_pi.mpr fun i ↦ ?_).prodMk (differentiableAt_pi.mpr fun j ↦ ?_))
  · change DifferentiableAt ℝ (fun y : Fin (3 * n - 1) → ℝ ↦
      if hi : i.1 < n - 1 then y ⟨i.1, by omega⟩ else y ⟨3 * (n - 1), by omega⟩) x
    split_ifs
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _).differentiableAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _).differentiableAt
  · change DifferentiableAt ℝ (fun y : Fin (3 * n - 1) → ℝ ↦
      if hi : i.1 < n - 1 then y ⟨(n - 1) + i.1, by omega⟩ else y ⟨3 * (n - 1) + 1, by omega⟩) x
    split_ifs
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _).differentiableAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _).differentiableAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _).differentiableAt

/-- Factor map `Ψ : ℝ^{3n - 1} → ℝ^{3n}` sending `(q̄, v̄, u)` to
`(q̄^{1..n-1}, v̄^{1..n-1}, f̄^{1..n-1}(q̄, v̄, u), q̄^n, v̄^n, f̄^n(q̄, v̄, u))`. -/
private noncomputable def stateInputFactorMap {n : ℕ} (hn : 2 ≤ n)
    (fBar : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) → (Fin n → ℝ))
    (x : Fin (3 * n - 1) → ℝ) (r : Fin (3 * n)) : ℝ :=
  let qvu := unpack3n1 hn x
  if h1 : r.1 < n - 1 then qvu.1 ⟨r.1, by omega⟩
  else if h2 : r.1 < 2 * (n - 1) then qvu.2.1 ⟨r.1 - (n - 1), by omega⟩
  else if h3 : r.1 < 3 * (n - 1) then fBar qvu ⟨r.1 - 2 * (n - 1), by omega⟩
  else if r.1 = 3 * (n - 1) then qvu.1 ⟨n - 1, by omega⟩
  else if r.1 = 3 * (n - 1) + 1 then qvu.2.1 ⟨n - 1, by omega⟩
  else fBar qvu ⟨n - 1, by omega⟩

private lemma differentiableAt_stateInputFactorMap {n : ℕ} (hn : 2 ≤ n)
    {fBar : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {x : Fin (3 * n - 1) → ℝ} (hfBar : DifferentiableAt ℝ fBar (unpack3n1 hn x)) :
    DifferentiableAt ℝ (stateInputFactorMap hn fBar) x := by
  have hunp := differentiableAt_unpack3n1 hn x
  have h1d : DifferentiableAt ℝ (fun y ↦ (unpack3n1 hn y).1) x := differentiableAt_fst.comp x hunp
  have h2d : DifferentiableAt ℝ (fun y ↦ (unpack3n1 hn y).2.1) x :=
    differentiableAt_fst.comp x (differentiableAt_snd.comp x hunp)
  have hfd : DifferentiableAt ℝ (fun y ↦ fBar (unpack3n1 hn y)) x := hfBar.comp x hunp
  rw [differentiableAt_pi]; intro r
  dsimp only [stateInputFactorMap]
  split_ifs
  · exact (differentiableAt_pi.mp h1d) _
  · exact (differentiableAt_pi.mp h2d) _
  · exact (differentiableAt_pi.mp hfd) _
  · exact (differentiableAt_pi.mp h1d) _
  · exact (differentiableAt_pi.mp h2d) _
  · exact (differentiableAt_pi.mp hfd) _

/-- If `5 ≤ R j₀`, minimality of `R` at `Y₀` and full column rank of `∂f / ∂u` force
`∂F_q / ∂y^{j₀}_{[R j₀ - 2]}(Z_q₀) ≠ 0`. -/
private lemma exists_coordJacobian_qParam_top_ne_zero_of_ge_five {n : ℕ} (_hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω)
    (hmin : IsMinimalFlatOrder R (packedLagrangianStateParam F_q) F_u Y₀)
    (hinj_u : Function.Injective (fun w : Fin (n - 1) → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀)) u)
        (F_u Y₀) *ᵥ w))
    {j₀ : Fin (n - 1)} (hR5 : 5 ≤ R j₀) :
    ∃ i : Fin n,
      AdjointSensitivity.coordJacobian F_q
        (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀) i
        ⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩ ≠ 0 := by
  let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
  let res_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_nat R)
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_add_one_le R)
  let Z₀ := res_v Y₀
  let Z_q₀ := res_vq Z₀
  have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
  have hZq₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
  have hq_eq : res_q Y₀ = Z_q₀ := by ext p; rfl
  rw [hq_eq]
  rcases hmin j₀ with ⟨_, r, hr_ne⟩ | ⟨k, hk_ne⟩
  · by_cases hr_lt : r.1 < n
    · exfalso
      have hev : (fun Z ↦ packedLagrangianStateParam F_q Z r) =ᶠ[𝓝 Z₀]
          fun Z ↦ F_q (res_vq Z) ⟨r.1, hr_lt⟩ :=
        Filter.Eventually.of_forall fun Z ↦ packStateEquiv_apply_of_lt _ hr_lt
      have hFq_d := (((contDiffOn_pi.mp hlag.contDiffOn_qParam) ⟨r.1, hr_lt⟩).contDiffAt
        (hlag.isOpen_qDomain.mem_nhds hZq₀)).differentiableAt (by simp)
      have hcomp := hFq_d.hasFDerivAt.comp Z₀ res_vq.hasFDerivAt
      rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq] at hr_ne
      change fderiv ℝ ((fun Zq ↦ F_q Zq ⟨r.1, hr_lt⟩) ∘ res_vq) Z₀
        (Pi.single ⟨j₀, R j₀ - 1, Nat.zero_le _, by simp; omega⟩ 1) ≠ 0 at hr_ne
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
        jetRestrict_single_of_gt (subTwoIntMultiIndex_le_subOne R) j₀ (R j₀ - 1)
          (by simp; omega) (by simp; omega), map_zero] at hr_ne
      exact hr_ne rfl
    · have hr_ge : n ≤ r.1 := Nat.not_lt.mp hr_lt
      let i : Fin n := ⟨r.1 - n, by omega⟩
      have hev : (fun Z' ↦ packedLagrangianStateParam F_q Z' r) =ᶠ[𝓝 Z₀] fun Z' ↦ F_v Z' i :=
        Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hZ₀) fun Z' hZ' ↦ by
          dsimp only
          rw [packedLagrangianStateParam_def (R := R), packStateEquiv_apply_of_ge _ hr_ge]
          exact congr_fun (hlag.velParam_eq_totalDeriv Z' hZ').symm i
      rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
        ← AdjointSensitivity.coordJacobian_apply,
        coordJacobian_lagrangianVel_top hlag hZ₀ i j₀ (by omega)] at hr_ne
      exact ⟨i, hr_ne⟩
  · let p_top : JetIdx 0 (natToIntMultiIndex R) := ⟨j₀, R j₀, Nat.zero_le _, by simp⟩
    let w_top : Fin (n - 1) → ℝ := fun l ↦ AdjointSensitivity.coordJacobian F_u Y₀ l p_top
    have hw_ne : w_top ≠ 0 := fun h0 ↦ hk_ne (congr_fun h0 k)
    have hmul_ne :
        AdjointSensitivity.coordJacobian
          (fun u ↦ f (F_q (res_q Y₀)) (F_v (res_v Y₀)) u) (F_u Y₀) *ᵥ w_top ≠ 0 :=
      fun h0 ↦ hw_ne (hinj_u (h0.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨i, hi_mul⟩ := Function.ne_iff.mp hmul_ne
    have hcomp_v : jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res₁_v Y₀) =
        Z₀ := by ext p; rfl
    have hFv_c2 : ContDiffAt ℝ 2 (fun Z' ↦ F_v Z' i)
        (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res₁_v Y₀)) := by
      rw [hcomp_v]; exact (((contDiffOn_pi.mp hlag.contDiffOn_vParam) i).contDiffAt
        (hlag.isOpen_vDomain.mem_nhds hZ₀)).of_le (by simp)
    have htop_v := coordJacobian_jetTotalDeriv_top (B := subOneIntMultiIndex R)
      hFv_c2 j₀ (R j₀ - 1) (by simp; omega)
    rw [hcomp_v] at htop_v
    have htd_v_d : DifferentiableAt ℝ (fun W' ↦ jetTotalDeriv F_v W' i) (res₁_v Y₀) := by
      have htd_cd := contDiffOn_jetTotalDeriv hlag.isOpen_vDomain hlag.contDiffOn_vParam
      exact ((contDiffOn_pi.mp htd_cd) i).contDiffAt
        ((hlag.isOpen_vDomain.preimage
          (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))).continuous).mem_nhds
          (by change jetRestrict _ _ (res₁_v Y₀) ∈ Ω_v; rw [hcomp_v]; exact hZ₀))
        |>.differentiableAt (by simp)
    have hev_dyn : ((fun W' ↦ jetTotalDeriv F_v W' i) ∘ res₁_v) =ᶠ[𝓝 Y₀]
        (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ f qvu.1 qvu.2.1 qvu.2.2 i) ∘
          (fun Y ↦ (F_q (res_q Y), F_v (res_v Y), F_u Y)) :=
      Filter.Eventually.mono (hlag.isOpen_jetDomain.mem_nhds hY₀) fun Y hY ↦
        congr_fun (hlag.dynamics_compat Y hY) i
    have hFu_d : DifferentiableAt ℝ F_u Y₀ :=
      (hlag.contDiffOn_uParam.contDiffAt (hlag.isOpen_jetDomain.mem_nhds hY₀)).differentiableAt
        (by simp)
    have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
      (hlag.isOpen_qDomain.mem_nhds hZq₀)).differentiableAt (by simp)
    have hFv_d := (hlag.contDiffOn_vParam.contDiffAt
      (hlag.isOpen_vDomain.mem_nhds hZ₀)).differentiableAt (by simp)
    have hf_d : DifferentiableAt ℝ
        (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ f qvu.1 qvu.2.1 qvu.2.2 i)
        (F_q (res_q Y₀), F_v (res_v Y₀), F_u Y₀) :=
      ((differentiableAt_pi.mp (hlag.contDiff_accel.differentiable (by simp) _)) i)
    have hlhs := htd_v_d.hasFDerivAt.comp Y₀ res₁_v.hasFDerivAt
    have hprod_fd := (hFq_d.hasFDerivAt.comp Y₀ res_q.hasFDerivAt).prodMk
      ((hFv_d.hasFDerivAt.comp Y₀ res_v.hasFDerivAt).prodMk hFu_d.hasFDerivAt)
    have hrhs := hf_d.hasFDerivAt.comp Y₀ hprod_fd
    have happ := DFunLike.congr_fun ((hlhs.congr_of_eventuallyEq hev_dyn.symm).unique hrhs)
      (Pi.single p_top 1)
    rw [ContinuousLinearMap.comp_apply,
      jetRestrict_single_of_le (subOneIntMultiIndex_add_one_le R) j₀ (R j₀) (by simp)
        (by simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega),
      ← AdjointSensitivity.coordJacobian_apply] at happ
    have hidx : (⟨j₀, R j₀, Nat.zero_le _, by
        simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega⟩ :
        JetIdx 0 (subOneIntMultiIndex R + 1)) =
        ⟨j₀, (R j₀ - 1) + 1, Nat.zero_le _,
          succ_jet_bound ⟨j₀, R j₀ - 1, Nat.zero_le _, by simp; omega⟩⟩ :=
      JetIdx.ext rfl (by change R j₀ = R j₀ - 1 + 1; omega)
    rw [hidx, htop_v] at happ
    have hres_q_single : res_q (Pi.single p_top 1) = 0 :=
      jetRestrict_single_of_gt (subTwoIntMultiIndex_le_nat R) j₀ (R j₀) (by simp) (by simp)
    have hres_v_single : res_v (Pi.single p_top 1) = 0 :=
      jetRestrict_single_of_gt (subOneIntMultiIndex_le_nat R) j₀ (R j₀) (by simp) (by simp)
    have hfu_chain : fderiv ℝ F_u Y₀ (Pi.single p_top 1) = w_top := by
      ext l
      rw [fderiv_pi (differentiableAt_pi.mp hFu_d), ContinuousLinearMap.pi_apply,
        ← AdjointSensitivity.coordJacobian_apply]
    have hg_emb : HasFDerivAt (fun u ↦ (F_q (res_q Y₀), F_v (res_v Y₀), u))
        ((0 : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ)).prod
          ((0 : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin (n - 1) → ℝ)))) (F_u Y₀) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have hcomp_u := (hf_d.hasFDerivAt.comp (F_u Y₀) hg_emb).fderiv
    have hrhs_eq : (fderiv ℝ (fun qvu : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦
          f qvu.1 qvu.2.1 qvu.2.2 i) (F_q (res_q Y₀), F_v (res_v Y₀), F_u Y₀) ∘SL
          ((fderiv ℝ F_q Z_q₀ ∘SL res_q).prod
            ((fderiv ℝ F_v Z₀ ∘SL res_v).prod (fderiv ℝ F_u Y₀)))) (Pi.single p_top 1) =
        (AdjointSensitivity.coordJacobian
          (fun u ↦ f (F_q (res_q Y₀)) (F_v (res_v Y₀)) u) (F_u Y₀) *ᵥ w_top) i := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hres_q_single, hres_v_single,
        map_zero, map_zero, hfu_chain]
      have harg : ((0 : Fin n → ℝ), (0 : Fin n → ℝ), w_top) =
          ((0 : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ)).prod
            ((0 : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ)).prod
              (ContinuousLinearMap.id ℝ (Fin (n - 1) → ℝ)))) w_top := rfl
      rw [harg, ← ContinuousLinearMap.comp_apply, ← hcomp_u]
      change fderiv ℝ (fun u ↦ f (F_q (res_q Y₀)) (F_v (res_v Y₀)) u i) (F_u Y₀) w_top = _
      have hw_sum : w_top = ∑ k : Fin (n - 1), Pi.single k (w_top k) :=
        funext fun l ↦ by simp [Pi.single_apply]
      have hsm : ∀ k : Fin (n - 1), Pi.single k (w_top k) = w_top k • Pi.single k (1 : ℝ) :=
        fun k ↦ by ext l; simp [Pi.single_apply]
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      simp only [hsm, Matrix.mulVec, dotProduct, mul_comm (w_top _), map_smul, smul_eq_mul,
        AdjointSensitivity.coordJacobian_apply]
    rw [hrhs_eq] at happ
    have hv_ne : AdjointSensitivity.coordJacobian F_v Z₀ i
        ⟨j₀, R j₀ - 1, Nat.zero_le _, by simp; omega⟩ ≠ 0 := by rwa [happ]
    rw [coordJacobian_lagrangianVel_top hlag hZ₀ i j₀ (by omega)] at hv_ne
    exact ⟨i, hv_ne⟩

/-- **Theorem 3(i) Upper Order Bound (`R ≤ 4`)**: for a minimally underactuated (`m = n - 1`,
`2 ≤ n`) configuration-flat Lagrangian control system with minimal flat parameterization order `R`
and full-column-rank input coupling `∂f / ∂u`, every entry satisfies `R j ≤ 4`. -/
theorem lagrangianFlatOrder_le_four {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω)
    (hmin : IsMinimalFlatOrder R (packedLagrangianStateParam F_q) F_u Y₀)
    (hinj_u : Function.Injective (fun w : Fin (n - 1) → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀)) u)
        (F_u Y₀) *ᵥ w)) :
    ∀ j : Fin (n - 1), R j ≤ 4 := by
  classical
  have hR2 := lagrangianFlatOrder_ge_two hlag hY₀
  let res_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_le_nat R)
  let res_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_nat R)
  let res_vq := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_le_subOne R)
  let res₁_q := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subTwoIntMultiIndex_add_one_le R)
  let res₁_v := jetRestrict (A₁ := 0) (A₂ := 0) le_rfl (subOneIntMultiIndex_add_one_le R)
  let Z₀ := res_v Y₀
  let Z_q₀ := res_vq Z₀
  have hZ₀ : Z₀ ∈ Ω_v := hlag.mapsTo_vDomain hY₀
  have hZq₀ : Z_q₀ ∈ Ω_q := hlag.mapsTo_qDomain hZ₀
  have hq_eq : res_q Y₀ = Z_q₀ := by ext p; rfl
  intro j₀; by_contra hgt4; push Not at hgt4
  obtain ⟨i₀, hi₀⟩ :=
    exists_coordJacobian_qParam_top_ne_zero_of_ge_five hn hlag hY₀ hmin hinj_u hgt4
  rw [hq_eq] at hi₀
  obtain ⟨U₀, V₀, gLast, gInv, hU₀_open, hV₀_open, hq₀U₀, hU₀_sub, hg_cd, hgInv_cd,
    hmaps_g, hmaps_gInv, hleft_g, hright_g, hg_reg⟩ :=
    exists_adaptedConfigDiffeo (show 1 ≤ n by omega) hlag.isOpen_configDomain
      (hlag.mapsTo_configDomain Z_q₀ hZq₀) hlag.contDiffOn_configFlatOut
      (surjective_fderiv_configFlatOut_at_flatPoint hlag hY₀)
  let g := adaptedConfigMap φ gLast
  let F_qBar := g ∘ F_q
  let F_vBar : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ) :=
    fun Z ↦ jetTotalDeriv F_qBar (res₁_q Z)
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hqBar_top0 : AdjointSensitivity.coordJacobian F_qBar Z_q₀ iLast
      ⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩ ≠ 0 := by
    intro h0
    let p_top : JetIdx 0 (subTwoIntMultiIndex R) :=
      ⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩
    have hcol0 : ∀ r : Fin n, AdjointSensitivity.coordJacobian F_qBar Z_q₀ r p_top = 0 := by
      intro r; by_cases hr : r = iLast
      · rwa [hr]
      · have hr_lt : r.1 < n - 1 := by
          have hne_val : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h)
          omega
        have hev : (fun Zq ↦ F_qBar Zq r) =ᶠ[𝓝 Z_q₀]
            fun Zq ↦ Zq ⟨⟨r.1, hr_lt⟩, 0, Nat.zero_le _, by
              have := hR2 ⟨r.1, hr_lt⟩; simp only [subTwoIntMultiIndex_apply]; omega⟩ :=
          Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds hZq₀) fun Zq hZq ↦ by
            change (adaptedConfigMap φ gLast ∘ F_q) Zq ⟨r.1, by omega⟩ = _
            simp only [Function.comp_apply,
              adaptedConfigMap_apply_of_lt φ gLast (F_q Zq) (i := ⟨r.1, by omega⟩) hr_lt]
            exact hlag.leftInverse_configFlatOut_q Zq hZq ⟨r.1, hr_lt⟩ _
        rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq,
          ← AdjointSensitivity.coordGrad_apply, coordGrad_proj_jetIdx]
        refine Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ ?_) (1 : ℝ)
        have hord := congr_arg JetIdx.order h
        simp [p_top] at hord; omega
    have hFq_d := (hlag.contDiffOn_qParam.contDiffAt
      (hlag.isOpen_qDomain.mem_nhds hZq₀)).differentiableAt (by simp)
    have hg_d := (hg_cd.contDiffAt (hU₀_open.mem_nhds hq₀U₀)).differentiableAt (by simp)
    have hprod : AdjointSensitivity.coordJacobian g (F_q Z_q₀) *ᵥ
        (fun k : Fin n ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p_top) = 0 := by
      ext r; rw [Matrix.mulVec, dotProduct]
      have hcomp := congr_fun (congr_fun (AdjointSensitivity.coordJacobian_comp hFq_d hg_d) r) p_top
      rw [Matrix.mul_apply] at hcomp; rw [← hcomp]; exact hcol0 r
    have hdet_g : IsUnit (AdjointSensitivity.coordJacobian g (F_q Z_q₀)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hg_reg (F_q Z_q₀) hq₀U₀)
    have hvec0 : (fun k : Fin n ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p_top) = 0 := by
      calc (fun k ↦ AdjointSensitivity.coordJacobian F_q Z_q₀ k p_top)
          = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ _ := (Matrix.one_mulVec _).symm
        _ = ((AdjointSensitivity.coordJacobian g (F_q Z_q₀))⁻¹ *
              AdjointSensitivity.coordJacobian g (F_q Z_q₀)) *ᵥ _ := by
            rw [Matrix.nonsing_inv_mul _ hdet_g]
        _ = (AdjointSensitivity.coordJacobian g (F_q Z_q₀))⁻¹ *ᵥ
              (AdjointSensitivity.coordJacobian g (F_q Z_q₀) *ᵥ _) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hprod, Matrix.mulVec_zero]
    exact hi₀ (congr_fun hvec0 i₀)
  let W_q := Ω_q ∩ F_q ⁻¹' U₀
  have hWq_open : IsOpen W_q :=
    hlag.contDiffOn_qParam.continuousOn.isOpen_inter_preimage hlag.isOpen_qDomain hU₀_open
  let Ω' := Ω ∩ res_v ⁻¹' Ω_v ∩ res_q ⁻¹' W_q
  have hΩ'_open : IsOpen Ω' :=
    (hlag.isOpen_jetDomain.inter (hlag.isOpen_vDomain.preimage res_v.continuous)).inter
      (hWq_open.preimage res_q.continuous)
  have hY₀' : Y₀ ∈ Ω' := ⟨⟨hY₀, hZ₀⟩, by change res_q Y₀ ∈ W_q; rw [hq_eq]; exact ⟨hZq₀, hq₀U₀⟩⟩
  let S : Finset (JetIdx 0 (subTwoIntMultiIndex R)) :=
    Finset.univ.filter fun p ↦ ∃ Y ∈ Ω',
      AdjointSensitivity.coordJacobian F_qBar (res_q Y) iLast p ≠ 0
  have hS_ne : S.Nonempty := by
    refine ⟨⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Y₀, hY₀', ?_⟩⟩
    rwa [hq_eq]
  let d : ℕ := (S.image JetIdx.order).max' (hS_ne.image _)
  have hd_ge3 : 3 ≤ d := by
    have hmem : R j₀ - 2 ∈ S.image JetIdx.order :=
      Finset.mem_image.mpr ⟨⟨j₀, R j₀ - 2, Nat.zero_le _, by simp; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y₀, hY₀', by rwa [hq_eq]⟩, rfl⟩
    have hle := Finset.le_max' (S.image JetIdx.order) (R j₀ - 2) hmem
    dsimp only [d]; omega
  obtain ⟨p_star, hp_star_mem, hp_star_ord⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (S.image JetIdx.order) (hS_ne.image _))
  obtain ⟨_, Y₁, hY₁', hδ_ne⟩ := Finset.mem_filter.mp hp_star_mem
  let j_star : Fin (n - 1) := p_star.comp
  have hd_le_sub2 : (d : ℤ) ≤ subTwoIntMultiIndex R j_star := by
    dsimp only [d]; rw [← hp_star_ord]; exact p_star.order_le
  have hd_le_sub1 : (d : ℤ) ≤ subOneIntMultiIndex R j_star := by
    simp only [subTwoIntMultiIndex_apply, subOneIntMultiIndex_apply] at hd_le_sub2 ⊢; omega
  have hd1_le_sub1 : ((d + 1 : ℕ) : ℤ) ≤ subOneIntMultiIndex R j_star := by
    simp only [subTwoIntMultiIndex_apply, subOneIntMultiIndex_apply] at hd_le_sub2 ⊢; omega
  have hd_add2_le : d + 2 ≤ R j_star := by
    simp only [subTwoIntMultiIndex_apply] at hd_le_sub2; omega
  let p_q_star : JetIdx 0 (subTwoIntMultiIndex R) := ⟨j_star, d, Nat.zero_le _, hd_le_sub2⟩
  have hp_star_eq : p_star = p_q_star := JetIdx.ext rfl hp_star_ord
  rw [hp_star_eq] at hδ_ne
  let δ := AdjointSensitivity.coordJacobian F_qBar (res_q Y₁) iLast p_q_star
  have hmax_vanish : ∀ (p : JetIdx 0 (subTwoIntMultiIndex R)), d < p.order →
      ∀ Y ∈ Ω', AdjointSensitivity.coordJacobian F_qBar (res_q Y) iLast p = 0 := by
    intro p hgt Y hY; by_contra hne
    have hmem : p.order ∈ S.image JetIdx.order :=
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, hY, hne⟩, rfl⟩
    have hle := Finset.le_max' (S.image JetIdx.order) p.order hmem
    dsimp only [d] at hgt; omega
  have hFqBar_cd : ContDiffOn ℝ ∞ F_qBar W_q :=
    hg_cd.comp (hlag.contDiffOn_qParam.mono Set.inter_subset_left) fun _ h ↦ h.2
  let extQ : JetSpace 0 (subTwoIntMultiIndex R) →L[ℝ] JetSpace 0 (natToIntMultiIndex R) :=
    jetExtendZero
  let liftQ : JetSpace 0 (subTwoIntMultiIndex R) → JetSpace 0 (natToIntMultiIndex R) :=
    fun Zq ↦ Y₁ + extQ (Zq - res_q Y₁)
  have hliftQ_cont : Continuous liftQ :=
    continuous_const.add (extQ.continuous.comp (continuous_id.sub continuous_const))
  have hliftQ_at : liftQ (res_q Y₁) = Y₁ := by simp [liftQ]
  have hres_liftQ : ∀ Zq, res_q (liftQ Zq) = Zq := fun Zq ↦ by
    change res_q (Y₁ + extQ (Zq - res_q Y₁)) = Zq
    rw [map_add, jetRestrict_jetExtendZero]; abel
  let extV : JetSpace 0 (subOneIntMultiIndex R) →L[ℝ] JetSpace 0 (natToIntMultiIndex R) :=
    jetExtendZero
  let liftV : JetSpace 0 (subOneIntMultiIndex R) → JetSpace 0 (natToIntMultiIndex R) :=
    fun Z ↦ Y₁ + extV (Z - res_v Y₁)
  have hliftV_cont : Continuous liftV :=
    continuous_const.add (extV.continuous.comp (continuous_id.sub continuous_const))
  have hliftV_at : liftV (res_v Y₁) = Y₁ := by simp [liftV]
  have hres_liftV : ∀ Z, res_v (liftV Z) = Z := fun Z ↦ by
    change res_v (Y₁ + extV (Z - res_v Y₁)) = Z
    rw [map_add, jetRestrict_jetExtendZero]; abel
  have hresq_liftV : ∀ Z, res_q (liftV Z) = res_vq Z := fun Z ↦ by
    have h1 : res_q (liftV Z) = res_vq (res_v (liftV Z)) := by ext p; rfl
    rw [h1, hres_liftV]
  have hcomp_q1 : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
      (res₁_q (res_v Y₁)) = res_q Y₁ := by ext p; rfl
  have hFqBar_c2 : ContDiffAt ℝ 2 (fun Zq ↦ F_qBar Zq iLast)
      (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q (res_v Y₁))) := by
    rw [hcomp_q1]; exact (((contDiffOn_pi.mp hFqBar_cd) iLast).contDiffAt
      (hWq_open.mem_nhds hY₁'.2)).of_le (by simp)
  have hvan_q_nbhd : ∀ (β : ℕ) (hβ : (β : ℤ) ≤ subTwoIntMultiIndex R j_star), d < β →
      ∀ᶠ Zq in 𝓝 (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
        (res₁_q (res_v Y₁))),
        AdjointSensitivity.coordJacobian F_qBar Zq iLast ⟨j_star, β, Nat.zero_le _, hβ⟩ = 0 := by
    intro β hβ hgt
    rw [hcomp_q1]
    refine Filter.Eventually.mono
      ((hΩ'_open.preimage hliftQ_cont).mem_nhds (by change liftQ (res_q Y₁) ∈ Ω'; rwa [hliftQ_at]))
      fun Zq hZq ↦ ?_
    have h1 := hmax_vanish ⟨j_star, β, Nat.zero_le _, hβ⟩ hgt (liftQ Zq) hZq
    rwa [hres_liftQ] at h1
  have hFvBar_d1 : AdjointSensitivity.coordJacobian F_vBar (res_v Y₁) iLast
      ⟨j_star, d + 1, Nat.zero_le _, hd1_le_sub1⟩ = δ := by
    have hs := coordJacobian_jetTotalDeriv_succ_of_vanish_above (B := subTwoIntMultiIndex R)
      hFqBar_c2 j_star d hd_le_sub2 hvan_q_nbhd
    have hdiff_dt : DifferentiableAt ℝ (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast)
        (res₁_q (res_v Y₁)) := by
      have hcd1 : ContDiffAt ℝ 1 (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast)
          (res₁_q (res_v Y₁)) := by
        rw [show (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast) =
            fun Zq1 ↦ fderiv ℝ (fun Zq ↦ F_qBar Zq iLast)
              (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) Zq1)
              (jetShiftCLM (subTwoIntMultiIndex R) Zq1) from
          funext fun W ↦ jetTotalDeriv_apply F_qBar W iLast]
        exact ((hFqBar_c2.fderiv_right (m := 1) le_rfl).comp _
          ((jetRestrict le_rfl
            (le_add_one_jetBound (subTwoIntMultiIndex R))).contDiff.contDiffAt)).clm_apply
          ((jetShiftCLM (subTwoIntMultiIndex R)).contDiff.contDiffAt)
      exact hcd1.differentiableAt one_ne_zero
    have hcomp_fv : AdjointSensitivity.coordJacobian F_vBar (res_v Y₁) iLast
        ⟨j_star, d + 1, Nat.zero_le _, hd1_le_sub1⟩ =
        AdjointSensitivity.coordJacobian (jetTotalDeriv F_qBar) (res₁_q (res_v Y₁)) iLast
          ⟨j_star, d + 1, Nat.zero_le _, succ_jet_bound p_q_star⟩ := by
      rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply]
      change fderiv ℝ ((fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast) ∘ res₁_q) (res_v Y₁)
        (Pi.single ⟨j_star, d + 1, Nat.zero_le _, hd1_le_sub1⟩ 1) = _
      rw [fderiv_comp (res_v Y₁) hdiff_dt res₁_q.differentiableAt, ContinuousLinearMap.comp_apply,
        res₁_q.fderiv, jetRestrict_single_of_le]
    rw [hcomp_fv, hs, hcomp_q1]
  have hvan_v_nbhd : ∀ (β : ℕ) (hβ : (β : ℤ) ≤ subOneIntMultiIndex R j_star), d + 1 < β →
      ∀ᶠ Z in 𝓝 (res_v Y₁),
        AdjointSensitivity.coordJacobian F_vBar Z iLast ⟨j_star, β, Nat.zero_le _, hβ⟩ = 0 := by
    intro β hβ hgt
    have hliftQV_cont : Continuous (fun Z ↦ liftQ (res_vq Z)) := hliftQ_cont.comp res_vq.continuous
    have hliftQV_at : liftQ (res_vq (res_v Y₁)) = Y₁ := by
      have hc : res_vq (res_v Y₁) = res_q Y₁ := by ext p; rfl
      rw [hc, hliftQ_at]
    have hev1 : ∀ᶠ Z in 𝓝 (res_v Y₁), liftV Z ∈ Ω' :=
      (hΩ'_open.preimage hliftV_cont).mem_nhds (by change liftV (res_v Y₁) ∈ Ω'; rwa [hliftV_at])
    have hev2 : ∀ᶠ Z in 𝓝 (res_v Y₁), liftQ (res_vq Z) ∈ Ω' :=
      (hΩ'_open.preimage hliftQV_cont).mem_nhds
        (by change liftQ (res_vq (res_v Y₁)) ∈ Ω'; rwa [hliftQV_at])
    refine Filter.Eventually.mono (hev1.and hev2) fun Z ⟨hZ, hZQ⟩ ↦ ?_
    have hcomp_qZ : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z) =
        res_vq Z := by ext p; rfl
    have hFqBar_c2Z : ContDiffAt ℝ 2 (fun Zq ↦ F_qBar Zq iLast)
        (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z)) := by
      rw [hcomp_qZ]; exact (((contDiffOn_pi.mp hFqBar_cd) iLast).contDiffAt
        (hWq_open.mem_nhds (by rw [← hresq_liftV]; exact hZ.2))).of_le (by simp)
    have hvan_qZ : ∀ (γ : ℕ) (hγ : (γ : ℤ) ≤ subTwoIntMultiIndex R j_star), β - 1 < γ →
        ∀ᶠ Zq in 𝓝 (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z)),
          AdjointSensitivity.coordJacobian F_qBar Zq iLast ⟨j_star, γ, Nat.zero_le _, hγ⟩ = 0 := by
      intro γ hγ hγgt
      rw [hcomp_qZ]
      refine Filter.Eventually.mono
        ((hΩ'_open.preimage hliftQ_cont).mem_nhds hZQ)
        fun Zq hZq ↦ ?_
      have h1 := hmax_vanish ⟨j_star, γ, Nat.zero_le _, hγ⟩ (by change d < γ; omega) (liftQ Zq) hZq
      rwa [hres_liftQ] at h1
    have hbm1_le2 : ((β - 1 : ℕ) : ℤ) ≤ subTwoIntMultiIndex R j_star := by
      simp only [subTwoIntMultiIndex_apply, subOneIntMultiIndex_apply] at hβ ⊢; omega
    have hs := coordJacobian_jetTotalDeriv_succ_of_vanish_above (B := subTwoIntMultiIndex R)
      hFqBar_c2Z j_star (β - 1) hbm1_le2 hvan_qZ
    have hbm1_add_le1 : (((β - 1) + 1 : ℕ) : ℤ) ≤ subOneIntMultiIndex R j_star := by
      simp only [subOneIntMultiIndex_apply] at hβ ⊢; omega
    have hidx_β : (⟨j_star, β, Nat.zero_le _, hβ⟩ : JetIdx 0 (subOneIntMultiIndex R)) =
        ⟨j_star, (β - 1) + 1, Nat.zero_le _, hbm1_add_le1⟩ :=
      JetIdx.ext rfl (by change β = β - 1 + 1; omega)
    have hdiff_dtZ : DifferentiableAt ℝ (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast)
        (res₁_q Z) := by
      have hcd1 : ContDiffAt ℝ 1 (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast) (res₁_q Z) := by
        rw [show (fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast) =
            fun Zq1 ↦ fderiv ℝ (fun Zq ↦ F_qBar Zq iLast)
              (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) Zq1)
              (jetShiftCLM (subTwoIntMultiIndex R) Zq1) from
          funext fun W ↦ jetTotalDeriv_apply F_qBar W iLast]
        exact ((hFqBar_c2Z.fderiv_right (m := 1) le_rfl).comp _
          ((jetRestrict le_rfl
            (le_add_one_jetBound (subTwoIntMultiIndex R))).contDiff.contDiffAt)).clm_apply
          ((jetShiftCLM (subTwoIntMultiIndex R)).contDiff.contDiffAt)
      exact hcd1.differentiableAt one_ne_zero
    have hcomp_fvZ : AdjointSensitivity.coordJacobian F_vBar Z iLast
        ⟨j_star, β, Nat.zero_le _, hβ⟩ =
        AdjointSensitivity.coordJacobian (jetTotalDeriv F_qBar) (res₁_q Z) iLast
          ⟨j_star, (β - 1) + 1, Nat.zero_le _,
            succ_jet_bound (B := subTwoIntMultiIndex R)
              ⟨j_star, β - 1, Nat.zero_le _, hbm1_le2⟩⟩ := by
      rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply, hidx_β]
      change fderiv ℝ ((fun Zq1 ↦ jetTotalDeriv F_qBar Zq1 iLast) ∘ res₁_q) Z
        (Pi.single ⟨j_star, (β - 1) + 1, Nat.zero_le _, hbm1_add_le1⟩ 1) = _
      rw [fderiv_comp Z hdiff_dtZ res₁_q.differentiableAt, ContinuousLinearMap.comp_apply,
        res₁_q.fderiv, jetRestrict_single_of_le]
    rw [hcomp_fvZ, hs, hcomp_qZ]
    have h1 := hmax_vanish ⟨j_star, β - 1, Nat.zero_le _, hbm1_le2⟩
      (by change d < β - 1; omega) (liftV Z) hZ
    rwa [hresq_liftV] at h1
  have hcomp_v1 : jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))
      (res₁_v Y₁) = res_v Y₁ := by ext p; rfl
  have hmaps_1q : MapsTo res₁_q (res_vq ⁻¹' W_q)
      (jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) ⁻¹' W_q) := fun Z hZ ↦ by
    have hc : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z) =
        res_vq Z := by ext p; rfl
    change jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R)) (res₁_q Z) ∈ W_q
    rw [hc]; exact hZ
  have hFvBar_cd : ContDiffOn ℝ ∞ F_vBar (res_vq ⁻¹' W_q) :=
    (contDiffOn_jetTotalDeriv hWq_open hFqBar_cd).comp res₁_q.contDiff.contDiffOn hmaps_1q
  have hres_v_mem : res_v Y₁ ∈ res_vq ⁻¹' W_q := by
    change res_vq (res_v Y₁) ∈ W_q
    have hc : res_vq (res_v Y₁) = res_q Y₁ := by ext p; rfl
    rw [hc]; exact hY₁'.2
  have hFvBar_c2 : ContDiffAt ℝ 2 (fun Z ↦ F_vBar Z iLast)
      (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R)) (res₁_v Y₁)) := by
    rw [hcomp_v1]; exact (((contDiffOn_pi.mp hFvBar_cd) iLast).contDiffAt
      ((hWq_open.preimage res_vq.continuous).mem_nhds hres_v_mem)).of_le (by simp)
  have hD2_top : AdjointSensitivity.coordJacobian (jetTotalDeriv F_vBar) (res₁_v Y₁) iLast
      ⟨j_star, d + 2, Nat.zero_le _, by
        simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega⟩ = δ := by
    have hs := coordJacobian_jetTotalDeriv_succ_of_vanish_above (B := subOneIntMultiIndex R)
      hFvBar_c2 j_star (d + 1) hd1_le_sub1 (by rwa [hcomp_v1])
    have hidx : (⟨j_star, d + 2, Nat.zero_le _, by
        simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega⟩ :
        JetIdx 0 (subOneIntMultiIndex R + 1)) =
        ⟨j_star, (d + 1) + 1, Nat.zero_le _,
          succ_jet_bound ⟨j_star, d + 1, Nat.zero_le _, hd1_le_sub1⟩⟩ :=
      JetIdx.ext rfl (by change d + 2 = (d + 1) + 1; omega)
    rw [hidx, hs, hcomp_v1]; exact hFvBar_d1
  let fBar := transformedAccel g gInv (fun qvu ↦ f qvu.1 qvu.2.1 qvu.2.2)
  let Ψ := stateInputFactorMap hn fBar
  let Φ3n (Y : JetSpace 0 (natToIntMultiIndex R)) (r : Fin (3 * n)) : ℝ :=
    if h1 : r.1 < n - 1 then Y ⟨⟨r.1, h1⟩, 0, Nat.zero_le _, by simp⟩
    else if h2 : r.1 < 2 * (n - 1) then
      Y ⟨⟨r.1 - (n - 1), by omega⟩, 1, Nat.zero_le _, by
        have := hR2 ⟨r.1 - (n - 1), by omega⟩; simp; omega⟩
    else if h3 : r.1 < 3 * (n - 1) then
      Y ⟨⟨r.1 - 2 * (n - 1), by omega⟩, 2, Nat.zero_le _, by
        have := hR2 ⟨r.1 - 2 * (n - 1), by omega⟩; simp; omega⟩
    else if r.1 = 3 * (n - 1) then F_qBar (res_q Y) iLast
    else if r.1 = 3 * (n - 1) + 1 then F_vBar (res_v Y) iLast
    else jetTotalDeriv F_vBar (res₁_v Y) iLast
  have hΨ_eq : ∀ Y ∈ Ω',
      Ψ (pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y)) = Φ3n Y := by
    intro Y hY
    have hacc := transformedAccel_eq_jetTotalDeriv_of_curve hlag hU₀_open hV₀_open hg_cd hgInv_cd
      hmaps_g hmaps_gInv hleft_g hright_g hY.1.1 hY.2.2
    have hacc_i : ∀ i : Fin n,
        fBar (F_qBar (res_q Y), F_vBar (res_v Y), F_u Y) i =
          jetTotalDeriv F_vBar (res₁_v Y) i := fun i ↦ by
      have h1 := congr_fun hacc i
      have hres_vq_eq :
          jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R)
            (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y) =
            jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y := by ext p; rfl
      rw [hres_vq_eq] at h1
      exact h1.symm
    have hq_lt : ∀ j : Fin (n - 1), F_qBar (res_q Y) ⟨j.1, by omega⟩ =
        Y ⟨j, 0, Nat.zero_le _, by simp⟩ := fun j ↦ by
      dsimp only [F_qBar, g, Function.comp_apply]
      rw [adaptedConfigMap_apply_of_lt _ _ _ j.2]
      exact congr_fun (hlag.leftInverse_configFlatOut Y hY.1.1) j
    have hv_lt : ∀ j : Fin (n - 1), F_vBar (res_v Y) ⟨j.1, by omega⟩ =
        Y ⟨j, 1, Nat.zero_le _, by have := hR2 j; simp; omega⟩ := fun j ↦ by
      have hev_q : (fun Zq ↦ F_qBar Zq ⟨j.1, by omega⟩) =ᶠ[𝓝 (res_q Y)]
          fun Zq ↦ Zq ⟨j, 0, Nat.zero_le _, by have := hR2 j; simp; omega⟩ :=
        Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds hY.2.1) fun Zq hZq ↦ by
          dsimp only [F_qBar, g, Function.comp_apply]
          rw [adaptedConfigMap_apply_of_lt _ _ _ j.2]
          exact hlag.leftInverse_configFlatOut_q Zq hZq j _
      have hcomp_qY : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
          (res₁_q (res_v Y)) = res_q Y := by ext p; rfl
      dsimp only [F_vBar]; rw [jetTotalDeriv_apply, hcomp_qY, hev_q.fderiv_eq]
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _) (res_q Y)
        (jetShiftCLM (subTwoIntMultiIndex R) (res₁_q (res_v Y))) = _
      rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, jetShiftCLM_apply]; rfl
    have hf_lt : ∀ j : Fin (n - 1),
        fBar (F_qBar (res_q Y), F_vBar (res_v Y), F_u Y) ⟨j.1, by omega⟩ =
          Y ⟨j, 2, Nat.zero_le _, by have := hR2 j; simp; omega⟩ := fun j ↦ by
      rw [hacc_i ⟨j.1, by omega⟩]
      have hev_v : (fun Z ↦ F_vBar Z ⟨j.1, by omega⟩) =ᶠ[𝓝 (res_v Y)]
          fun Z ↦ Z ⟨j, 1, Nat.zero_le _, by have := hR2 j; simp; omega⟩ :=
        Filter.Eventually.mono (hlag.isOpen_vDomain.mem_nhds hY.1.2) fun Z hZ ↦ by
          have hZq_mem : res_vq Z ∈ Ω_q := hlag.mapsTo_qDomain hZ
          have hev_q' : (fun Zq ↦ F_qBar Zq ⟨j.1, by omega⟩) =ᶠ[𝓝 (res_vq Z)]
              fun Zq ↦ Zq ⟨j, 0, Nat.zero_le _,
                by rw [subTwoIntMultiIndex_apply]; have := hR2 j; omega⟩ :=
            Filter.Eventually.mono (hlag.isOpen_qDomain.mem_nhds hZq_mem)
              fun Zq hZq ↦ by
                dsimp only [F_qBar, g, Function.comp_apply]
                rw [adaptedConfigMap_apply_of_lt _ _ _ j.2]
                exact hlag.leftInverse_configFlatOut_q Zq hZq j _
          have hcomp_qZ : jetRestrict le_rfl (le_add_one_jetBound (subTwoIntMultiIndex R))
              (res₁_q Z) = res_vq Z := by ext p; rfl
          dsimp only [F_vBar]; rw [jetTotalDeriv_apply, hcomp_qZ, hev_q'.fderiv_eq]
          change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _) (res_vq Z)
            (jetShiftCLM (subTwoIntMultiIndex R) (res₁_q Z)) = _
          rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]; rfl
      have hcomp_vY : jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))
          (res₁_v Y) = res_v Y := by ext p; rfl
      rw [jetTotalDeriv_apply, hcomp_vY, hev_v.fderiv_eq]
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) _) (res_v Y)
        (jetShiftCLM (subOneIntMultiIndex R) (res₁_v Y)) = _
      rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, jetShiftCLM_apply]; rfl
    ext r
    dsimp only [Ψ, stateInputFactorMap, Φ3n]
    rw [unpack3n1_pack3n1]
    split_ifs with h1 h2 h3 h4 h5
    · exact hq_lt ⟨r.1, h1⟩
    · exact hv_lt ⟨r.1 - (n - 1), by omega⟩
    · exact hf_lt ⟨r.1 - 2 * (n - 1), by omega⟩
    · rfl
    · rfl
    · exact hacc_i iLast
  let x₁ := pack3n1 hn (F_qBar (res_q Y₁)) (F_vBar (res_v Y₁)) (F_u Y₁)
  have hnot_li :
      ¬ LinearIndependent ℝ (fun r : Fin (3 * n) ↦ AdjointSensitivity.coordJacobian Ψ x₁ r) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp [Fintype.card_fin] at hcard; omega
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨c, hc_sum, r₀, hr₀_ne⟩ := hnot_li
  have hchain_all : ∀ p : JetIdx 0 (natToIntMultiIndex R),
      ∑ r : Fin (3 * n), c r * AdjointSensitivity.coordJacobian Φ3n Y₁ r p = 0 := by
    have hpack_d : DifferentiableAt ℝ
        (fun Y ↦ pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y)) Y₁ := by
      have hFqB_d := ((hg_cd.comp (hlag.contDiffOn_qParam.mono Set.inter_subset_left)
        fun _ h ↦ h.2).contDiffAt (hWq_open.mem_nhds hY₁'.2)).differentiableAt (by simp)
      have hFvB_d := (hFvBar_cd.contDiffAt ((hWq_open.preimage res_vq.continuous).mem_nhds
        hres_v_mem)).differentiableAt (by simp)
      have hFu_d := (hlag.contDiffOn_uParam.contDiffAt
        (hlag.isOpen_jetDomain.mem_nhds hY₁'.1.1)).differentiableAt (by simp)
      rw [differentiableAt_pi]; intro k; dsimp only [pack3n1]
      split_ifs
      · exact ((differentiableAt_pi.mp (hFqB_d.comp Y₁ res_q.differentiableAt)) _)
      · exact ((differentiableAt_pi.mp (hFvB_d.comp Y₁ res_v.differentiableAt)) _)
      · exact ((differentiableAt_pi.mp hFu_d) _)
      · exact ((differentiableAt_pi.mp (hFqB_d.comp Y₁ res_q.differentiableAt)) _)
      · exact ((differentiableAt_pi.mp (hFvB_d.comp Y₁ res_v.differentiableAt)) _)
    have hΨ_d : DifferentiableAt ℝ Ψ x₁ := by
      have hfBar_cd := contDiffOn_transformedAccel_domain hU₀_open hV₀_open hg_cd hgInv_cd
        hmaps_g hmaps_gInv hleft_g hright_g hlag.contDiff_accel
      have hfBar_d : DifferentiableAt ℝ fBar (unpack3n1 hn x₁) := by
        rw [unpack3n1_pack3n1]
        exact (hfBar_cd.contDiffAt
          ((hV₀_open.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
            ⟨hmaps_g hY₁'.2.2, trivial, trivial⟩)).differentiableAt (by simp)
      exact differentiableAt_stateInputFactorMap hn hfBar_d
    have hcomp := AdjointSensitivity.coordJacobian_comp hpack_d hΨ_d
    change AdjointSensitivity.coordJacobian
        (fun Y ↦ Ψ (pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y))) Y₁ = _ at hcomp
    rw [AdjointSensitivity.coordJacobian_congr
      (Filter.Eventually.mono (hΩ'_open.mem_nhds hY₁') hΨ_eq)] at hcomp
    intro p
    have hsum_eq : ∑ r : Fin (3 * n), c r * AdjointSensitivity.coordJacobian Φ3n Y₁ r p =
        ∑ r : Fin (3 * n),
          (∑ k : Fin (3 * n - 1), c r * AdjointSensitivity.coordJacobian Ψ x₁ r k *
            AdjointSensitivity.coordJacobian
              (fun Y ↦ pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y)) Y₁ k p) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [congr_fun (congr_fun hcomp r) p, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : (∑ r : Fin (3 * n), (c r • AdjointSensitivity.coordJacobian Ψ x₁ r) k) = 0 := by
      have hk' := congr_fun hc_sum k
      rwa [Finset.sum_apply] at hk'
    have hfac : (∑ r : Fin (3 * n), c r * AdjointSensitivity.coordJacobian Ψ x₁ r k *
        AdjointSensitivity.coordJacobian
          (fun Y ↦ pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y)) Y₁ k p) =
        (∑ r : Fin (3 * n), (c r • AdjointSensitivity.coordJacobian Ψ x₁ r) k) *
          AdjointSensitivity.coordJacobian
            (fun Y ↦ pack3n1 hn (F_qBar (res_q Y)) (F_vBar (res_v Y)) (F_u Y)) Y₁ k p := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by simp [smul_eq_mul]
    rw [hfac, hk, zero_mul]
  let r_qn : Fin (3 * n) := ⟨3 * (n - 1), by omega⟩
  let r_vn : Fin (3 * n) := ⟨3 * (n - 1) + 1, by omega⟩
  let r_fn : Fin (3 * n) := ⟨3 * (n - 1) + 2, by omega⟩
  have hrow_proj_lt : ∀ (r : Fin (3 * n)) (hr : r.1 < 3 * (n - 1))
      (p : JetIdx 0 (natToIntMultiIndex R)),
      3 ≤ p.order → AdjointSensitivity.coordJacobian Φ3n Y₁ r p = 0 := by
    intro r hr p hp3
    by_cases h1 : r.1 < n - 1
    · let q₀ : JetIdx 0 (natToIntMultiIndex R) := ⟨⟨r.1, h1⟩, 0, Nat.zero_le _, by simp⟩
      have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
        Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, q₀]
      rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq, ContinuousLinearMap.fderiv]
      have hne : q₀ ≠ p := fun h ↦ by have ho := congrArg JetIdx.order h; simp [q₀] at ho; omega
      simp [Pi.single_eq_of_ne hne]
    · by_cases h2 : r.1 < 2 * (n - 1)
      · let q₀ : JetIdx 0 (natToIntMultiIndex R) :=
          ⟨⟨r.1 - (n - 1), by omega⟩, 1, Nat.zero_le _, by
            have := hR2 ⟨r.1 - (n - 1), by omega⟩; simp; omega⟩
        have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
          Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, h2, q₀]
        rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq, ContinuousLinearMap.fderiv]
        have hne : q₀ ≠ p := fun h ↦ by have ho := congrArg JetIdx.order h; simp [q₀] at ho; omega
        simp [Pi.single_eq_of_ne hne]
      · let q₀ : JetIdx 0 (natToIntMultiIndex R) :=
          ⟨⟨r.1 - 2 * (n - 1), by omega⟩, 2, Nat.zero_le _, by
            have := hR2 ⟨r.1 - 2 * (n - 1), by omega⟩; simp; omega⟩
        have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
          Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, h2, hr, q₀]
        rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq, ContinuousLinearMap.fderiv]
        have hne : q₀ ≠ p := fun h ↦ by have ho := congrArg JetIdx.order h; simp [q₀] at ho; omega
        simp [Pi.single_eq_of_ne hne]
  have hFqB_d := ((hg_cd.comp (hlag.contDiffOn_qParam.mono Set.inter_subset_left)
    fun _ h ↦ h.2).contDiffAt (hWq_open.mem_nhds hY₁'.2)).differentiableAt (by simp)
  have hFvB_d := (hFvBar_cd.contDiffAt ((hWq_open.preimage res_vq.continuous).mem_nhds
    hres_v_mem)).differentiableAt (by simp)
  have htd2_d : DifferentiableAt ℝ (fun W ↦ jetTotalDeriv F_vBar W iLast) (res₁_v Y₁) := by
    have htd_cd := contDiffOn_jetTotalDeriv (hWq_open.preimage res_vq.continuous) hFvBar_cd
    exact ((contDiffOn_pi.mp htd_cd) iLast).contDiffAt
      (((hWq_open.preimage res_vq.continuous).preimage
        (jetRestrict le_rfl (le_add_one_jetBound (subOneIntMultiIndex R))).continuous).mem_nhds
        (by change jetRestrict _ _ (res₁_v Y₁) ∈ res_vq ⁻¹' W_q; rw [hcomp_v1]; exact hres_v_mem))
      |>.differentiableAt (by simp)
  have hrow_qn : ∀ p : JetIdx 0 (natToIntMultiIndex R),
      AdjointSensitivity.coordJacobian Φ3n Y₁ r_qn p =
        fderiv ℝ (fun Zq ↦ F_qBar Zq iLast) (res_q Y₁) (res_q (Pi.single p 1)) := by
    intro p
    have hev : (fun Y ↦ Φ3n Y r_qn) =ᶠ[𝓝 Y₁]
        (fun Zq ↦ F_qBar Zq iLast) ∘ res_q :=
      Filter.Eventually.of_forall fun Y ↦ by
        simp [Φ3n, r_qn, show ¬ (3 * (n - 1) < n - 1) by omega,
          show ¬ (3 * (n - 1) < 2 * (n - 1)) by omega]
    have hc := (((differentiableAt_pi.mp hFqB_d) iLast).hasFDerivAt.comp Y₁
      res_q.hasFDerivAt).fderiv
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hc, ContinuousLinearMap.comp_apply]
  have hrow_vn : ∀ p : JetIdx 0 (natToIntMultiIndex R),
      AdjointSensitivity.coordJacobian Φ3n Y₁ r_vn p =
        fderiv ℝ (fun Z ↦ F_vBar Z iLast) (res_v Y₁) (res_v (Pi.single p 1)) := by
    intro p
    have hev : (fun Y ↦ Φ3n Y r_vn) =ᶠ[𝓝 Y₁]
        (fun Z ↦ F_vBar Z iLast) ∘ res_v :=
      Filter.Eventually.of_forall fun Y ↦ by
        simp [Φ3n, r_vn, show ¬ (3 * (n - 1) + 1 < n - 1) by omega,
          show ¬ (3 * (n - 1) + 1 < 2 * (n - 1)) by omega,
          show ¬ (3 * (n - 1) + 1 < 3 * (n - 1)) by omega]
    have hc := (((differentiableAt_pi.mp hFvB_d) iLast).hasFDerivAt.comp Y₁
      res_v.hasFDerivAt).fderiv
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hc, ContinuousLinearMap.comp_apply]
  have hrow_fn : ∀ p : JetIdx 0 (natToIntMultiIndex R),
      AdjointSensitivity.coordJacobian Φ3n Y₁ r_fn p =
        fderiv ℝ (fun W ↦ jetTotalDeriv F_vBar W iLast) (res₁_v Y₁) (res₁_v (Pi.single p 1)) := by
    intro p
    have hev : (fun Y ↦ Φ3n Y r_fn) =ᶠ[𝓝 Y₁]
        (fun W ↦ jetTotalDeriv F_vBar W iLast) ∘ res₁_v :=
      Filter.Eventually.of_forall fun Y ↦ by
        simp [Φ3n, r_fn, show ¬ (3 * (n - 1) + 2 < n - 1) by omega,
          show ¬ (3 * (n - 1) + 2 < 2 * (n - 1)) by omega,
          show ¬ (3 * (n - 1) + 2 < 3 * (n - 1)) by omega]
    have hc := (htd2_d.hasFDerivAt.comp Y₁ res₁_v.hasFDerivAt).fderiv
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hc, ContinuousLinearMap.comp_apply]
  have hrqn_val : r_qn.1 = 3 * (n - 1) := rfl
  have hrvn_val : r_vn.1 = 3 * (n - 1) + 1 := rfl
  have hrfn_val : r_fn.1 = 3 * (n - 1) + 2 := rfl
  have hrow_qn_d2 : AdjointSensitivity.coordJacobian Φ3n Y₁ r_qn
      ⟨j_star, d + 2, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩ = 0 := by
    rw [hrow_qn]
    by_cases hle : ↑(d + 2) ≤ subTwoIntMultiIndex R j_star
    · rw [jetRestrict_single_of_le (subTwoIntMultiIndex_le_nat R) j_star (d + 2)
        (by simp only [natToIntMultiIndex_apply]; omega) hle,
        ← AdjointSensitivity.coordJacobian_apply]
      exact hmax_vanish ⟨j_star, d + 2, Nat.zero_le _, hle⟩ (by simp) Y₁ hY₁'
    · push Not at hle
      rw [jetRestrict_single_of_gt (subTwoIntMultiIndex_le_nat R) j_star (d + 2)
        (by simp only [natToIntMultiIndex_apply]; omega) hle, map_zero]
  have hrow_vn_d2 : AdjointSensitivity.coordJacobian Φ3n Y₁ r_vn
      ⟨j_star, d + 2, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩ = 0 := by
    rw [hrow_vn]
    by_cases hle : ↑(d + 2) ≤ subOneIntMultiIndex R j_star
    · rw [jetRestrict_single_of_le (subOneIntMultiIndex_le_nat R) j_star (d + 2)
        (by simp only [natToIntMultiIndex_apply]; omega) hle,
        ← AdjointSensitivity.coordJacobian_apply]
      exact (hvan_v_nbhd (d + 2) hle (by omega)).self_of_nhds
    · push Not at hle
      rw [jetRestrict_single_of_gt (subOneIntMultiIndex_le_nat R) j_star (d + 2)
        (by simp only [natToIntMultiIndex_apply]; omega) hle, map_zero]
  have hrow_qn_d1 : AdjointSensitivity.coordJacobian Φ3n Y₁ r_qn
      ⟨j_star, d + 1, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩ = 0 := by
    rw [hrow_qn]
    by_cases hle : ↑(d + 1) ≤ subTwoIntMultiIndex R j_star
    · rw [jetRestrict_single_of_le (subTwoIntMultiIndex_le_nat R) j_star (d + 1)
        (by simp only [natToIntMultiIndex_apply]; omega) hle,
        ← AdjointSensitivity.coordJacobian_apply]
      exact hmax_vanish ⟨j_star, d + 1, Nat.zero_le _, hle⟩ (by simp) Y₁ hY₁'
    · push Not at hle
      rw [jetRestrict_single_of_gt (subTwoIntMultiIndex_le_nat R) j_star (d + 1)
        (by simp only [natToIntMultiIndex_apply]; omega) hle, map_zero]
  have hcr_fn : c r_fn = 0 := by
    let p2 : JetIdx 0 (natToIntMultiIndex R) :=
      ⟨j_star, d + 2, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩
    have hsum := hchain_all p2
    have hsplit : ∀ r : Fin (3 * n), r ≠ r_fn →
        c r * AdjointSensitivity.coordJacobian Φ3n Y₁ r p2 = 0 := by
      intro r hr
      have hne2 : r.1 ≠ 3 * (n - 1) + 2 := fun h ↦ hr (Fin.ext (h.trans hrfn_val.symm))
      have hr_lt : r.1 < 3 * (n - 1) + 2 := by have := r.2; omega
      by_cases hlt3 : r.1 < 3 * (n - 1)
      · rw [hrow_proj_lt r hlt3 p2 (by simp [p2]; omega), mul_zero]
      · by_cases hqn : r = r_qn
        · rw [hqn, hrow_qn_d2, mul_zero]
        · have hne0 : r.1 ≠ 3 * (n - 1) := fun h ↦ hqn (Fin.ext (h.trans hrqn_val.symm))
          have hvn : r = r_vn := Fin.ext (by omega)
          rw [hvn, hrow_vn_d2, mul_zero]
    rw [Finset.sum_eq_single r_fn (fun r _ hr ↦ hsplit r hr)
      (fun h ↦ absurd (Finset.mem_univ _) h), hrow_fn,
      jetRestrict_single_of_le (subOneIntMultiIndex_add_one_le R) j_star (d + 2)
        (by simp only [natToIntMultiIndex_apply]; omega)
        (by simp only [Pi.add_apply, Pi.one_apply, subOneIntMultiIndex_apply]; omega),
      ← AdjointSensitivity.coordJacobian_apply, hD2_top] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (show δ ≠ 0 from hδ_ne)
  have hcr_vn : c r_vn = 0 := by
    let p1 : JetIdx 0 (natToIntMultiIndex R) :=
      ⟨j_star, d + 1, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩
    have hsum := hchain_all p1
    have hsplit : ∀ r : Fin (3 * n), r ≠ r_vn →
        c r * AdjointSensitivity.coordJacobian Φ3n Y₁ r p1 = 0 := by
      intro r hr
      by_cases hfn : r = r_fn
      · rw [hfn, hcr_fn, zero_mul]
      · by_cases hlt3 : r.1 < 3 * (n - 1)
        · rw [hrow_proj_lt r hlt3 p1 (by simp [p1]; omega), mul_zero]
        · have hne1 : r.1 ≠ 3 * (n - 1) + 1 := fun h ↦ hr (Fin.ext (h.trans hrvn_val.symm))
          have hne2 : r.1 ≠ 3 * (n - 1) + 2 := fun h ↦ hfn (Fin.ext (h.trans hrfn_val.symm))
          have hqn : r = r_qn := Fin.ext (by have := r.2; omega)
          rw [hqn, hrow_qn_d1, mul_zero]
    rw [Finset.sum_eq_single r_vn (fun r _ hr ↦ hsplit r hr)
      (fun h ↦ absurd (Finset.mem_univ _) h), hrow_vn,
      jetRestrict_single_of_le (subOneIntMultiIndex_le_nat R) j_star (d + 1)
        (by simp only [natToIntMultiIndex_apply]; omega) hd1_le_sub1,
      ← AdjointSensitivity.coordJacobian_apply, hFvBar_d1] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (show δ ≠ 0 from hδ_ne)
  have hcr_qn : c r_qn = 0 := by
    let p0 : JetIdx 0 (natToIntMultiIndex R) :=
      ⟨j_star, d, Nat.zero_le _, by simp only [natToIntMultiIndex_apply]; omega⟩
    have hsum := hchain_all p0
    have hsplit : ∀ r : Fin (3 * n), r ≠ r_qn →
        c r * AdjointSensitivity.coordJacobian Φ3n Y₁ r p0 = 0 := by
      intro r hr
      by_cases hfn : r = r_fn
      · rw [hfn, hcr_fn, zero_mul]
      · by_cases hvn : r = r_vn
        · rw [hvn, hcr_vn, zero_mul]
        · have hne0 : r.1 ≠ 3 * (n - 1) := fun h ↦ hr (Fin.ext (h.trans hrqn_val.symm))
          have hne1 : r.1 ≠ 3 * (n - 1) + 1 := fun h ↦ hvn (Fin.ext (h.trans hrvn_val.symm))
          have hne2 : r.1 ≠ 3 * (n - 1) + 2 := fun h ↦ hfn (Fin.ext (h.trans hrfn_val.symm))
          have hlt3 : r.1 < 3 * (n - 1) := by have := r.2; omega
          rw [hrow_proj_lt r hlt3 p0 (by simp [p0]; omega), mul_zero]
    rw [Finset.sum_eq_single r_qn (fun r _ hr ↦ hsplit r hr)
      (fun h ↦ absurd (Finset.mem_univ _) h), hrow_qn,
      jetRestrict_single_of_le (subTwoIntMultiIndex_le_nat R) j_star d
        (by simp only [natToIntMultiIndex_apply]; omega) hd_le_sub2,
      ← AdjointSensitivity.coordJacobian_apply] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (show δ ≠ 0 from hδ_ne)
  have hc_ge : ∀ s : Fin (3 * n), ¬ s.1 < 3 * (n - 1) → c s = 0 := by
    intro s hs_lt
    have hs_ub := s.2
    by_cases hqn : s = r_qn
    · rwa [hqn]
    · by_cases hvn : s = r_vn
      · rwa [hvn]
      · have h0 : s.1 ≠ 3 * (n - 1) := fun h ↦ hqn (Fin.ext (h.trans hrqn_val.symm))
        have h1' : s.1 ≠ 3 * (n - 1) + 1 := fun h ↦ hvn (Fin.ext (h.trans hrvn_val.symm))
        have hfn : s = r_fn := Fin.ext (by omega)
        rwa [hfn]
  have hc_lt : ∀ r : Fin (3 * n), r.1 < 3 * (n - 1) → c r = 0 := by
    intro r hr
    by_cases h1 : r.1 < n - 1
    · let j : Fin (n - 1) := ⟨r.1, h1⟩
      let q₀ : JetIdx 0 (natToIntMultiIndex R) := ⟨j, 0, Nat.zero_le _, by simp⟩
      have hsum := hchain_all q₀
      rw [Finset.sum_eq_single r] at hsum
      · have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
          Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, q₀, j]
        rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq,
          ContinuousLinearMap.fderiv] at hsum
        simpa using hsum
      · intro s _ hs
        by_cases hs_lt : s.1 < 3 * (n - 1)
        · by_cases hs1 : s.1 < n - 1
          · let q_s : JetIdx 0 (natToIntMultiIndex R) := ⟨⟨s.1, hs1⟩, 0, Nat.zero_le _, by simp⟩
            have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
              Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, q_s]
            rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
            have hne_q : q_s ≠ q₀ := fun h ↦ hs (Fin.ext (by
              have hc := congrArg JetIdx.comp h; simpa [q_s, q₀, j] using hc))
            simp [Pi.single_eq_of_ne hne_q]
          · by_cases hs2 : s.1 < 2 * (n - 1)
            · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                ⟨⟨s.1 - (n - 1), by omega⟩, 1, Nat.zero_le _, by
                  have := hR2 ⟨s.1 - (n - 1), by omega⟩; simp; omega⟩
              have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, q_s]
              rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
              have hne_q : q_s ≠ q₀ := fun h ↦ by
                have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
              simp [Pi.single_eq_of_ne hne_q]
            · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                ⟨⟨s.1 - 2 * (n - 1), by omega⟩, 2, Nat.zero_le _, by
                  have := hR2 ⟨s.1 - 2 * (n - 1), by omega⟩; simp; omega⟩
              have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, hs_lt, q_s]
              rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
              have hne_q : q_s ≠ q₀ := fun h ↦ by
                have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
              simp [Pi.single_eq_of_ne hne_q]
        · rw [hc_ge s hs_lt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2 : r.1 < 2 * (n - 1)
      · let j : Fin (n - 1) := ⟨r.1 - (n - 1), by omega⟩
        let q₀ : JetIdx 0 (natToIntMultiIndex R) :=
          ⟨j, 1, Nat.zero_le _, by have := hR2 j; simp; omega⟩
        have hsum := hchain_all q₀
        rw [Finset.sum_eq_single r] at hsum
        · have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
            Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, h2, q₀, j]
          rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq,
            ContinuousLinearMap.fderiv] at hsum
          simpa using hsum
        · intro s _ hs
          by_cases hs_lt : s.1 < 3 * (n - 1)
          · by_cases hs1 : s.1 < n - 1
            · let q_s : JetIdx 0 (natToIntMultiIndex R) := ⟨⟨s.1, hs1⟩, 0, Nat.zero_le _, by simp⟩
              have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, q_s]
              rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
              have hne_q : q_s ≠ q₀ := fun h ↦ by
                have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
              simp [Pi.single_eq_of_ne hne_q]
            · by_cases hs2 : s.1 < 2 * (n - 1)
              · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                  ⟨⟨s.1 - (n - 1), by omega⟩, 1, Nat.zero_le _, by
                    have := hR2 ⟨s.1 - (n - 1), by omega⟩; simp; omega⟩
                have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                  Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, q_s]
                rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
                have hne_q : q_s ≠ q₀ := fun h ↦ hs (Fin.ext (by
                  have hc := congrArg JetIdx.comp h; simp [q_s, q₀, j] at hc; omega))
                simp [Pi.single_eq_of_ne hne_q]
              · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                  ⟨⟨s.1 - 2 * (n - 1), by omega⟩, 2, Nat.zero_le _, by
                    have := hR2 ⟨s.1 - 2 * (n - 1), by omega⟩; simp; omega⟩
                have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                  Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, hs_lt, q_s]
                rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
                have hne_q : q_s ≠ q₀ := fun h ↦ by
                  have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
                simp [Pi.single_eq_of_ne hne_q]
          · rw [hc_ge s hs_lt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let j : Fin (n - 1) := ⟨r.1 - 2 * (n - 1), by omega⟩
        let q₀ : JetIdx 0 (natToIntMultiIndex R) :=
          ⟨j, 2, Nat.zero_le _, by have := hR2 j; simp; omega⟩
        have hsum := hchain_all q₀
        rw [Finset.sum_eq_single r] at hsum
        · have hev_r : (fun Y ↦ Φ3n Y r) =ᶠ[𝓝 Y₁]
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q₀ :=
            Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, h1, h2, hr, q₀, j]
          rw [AdjointSensitivity.coordJacobian_apply, hev_r.fderiv_eq,
            ContinuousLinearMap.fderiv] at hsum
          simpa using hsum
        · intro s _ hs
          by_cases hs_lt : s.1 < 3 * (n - 1)
          · by_cases hs1 : s.1 < n - 1
            · let q_s : JetIdx 0 (natToIntMultiIndex R) := ⟨⟨s.1, hs1⟩, 0, Nat.zero_le _, by simp⟩
              have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, q_s]
              rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
              have hne_q : q_s ≠ q₀ := fun h ↦ by
                have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
              simp [Pi.single_eq_of_ne hne_q]
            · by_cases hs2 : s.1 < 2 * (n - 1)
              · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                  ⟨⟨s.1 - (n - 1), by omega⟩, 1, Nat.zero_le _, by
                    have := hR2 ⟨s.1 - (n - 1), by omega⟩; simp; omega⟩
                have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                  Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, q_s]
                rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
                have hne_q : q_s ≠ q₀ := fun h ↦ by
                  have ho := congrArg JetIdx.order h; simp [q_s, q₀] at ho
                simp [Pi.single_eq_of_ne hne_q]
              · let q_s : JetIdx 0 (natToIntMultiIndex R) :=
                  ⟨⟨s.1 - 2 * (n - 1), by omega⟩, 2, Nat.zero_le _, by
                    have := hR2 ⟨s.1 - 2 * (n - 1), by omega⟩; simp; omega⟩
                have hev_s : (fun Y ↦ Φ3n Y s) =ᶠ[𝓝 Y₁]
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q_s :=
                  Filter.Eventually.of_forall fun Y ↦ by simp [Φ3n, hs1, hs2, hs_lt, q_s]
                rw [AdjointSensitivity.coordJacobian_apply, hev_s.fderiv_eq,
  ContinuousLinearMap.fderiv]
                have hne_q : q_s ≠ q₀ := fun h ↦ hs (Fin.ext (by
                  have hc := congrArg JetIdx.comp h; simp [q_s, q₀, j] at hc; omega))
                simp [Pi.single_eq_of_ne hne_q]
          · rw [hc_ge s hs_lt, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hr₀_lt : r₀.1 < 3 * (n - 1)
  · exact hr₀_ne (hc_lt r₀ hr₀_lt)
  · exact hr₀_ne (hc_ge r₀ hr₀_lt)

/-- **Theorem 3 (`\label{thm_3}`, Unconditional Order Bounds and Explicit Higher Derivatives)**:
for a minimally underactuated (`m = n - 1`, `2 ≤ n`) configuration-flat Lagrangian control system
with minimal flat parameterization order `R` and full-column-rank input coupling `∂f / ∂u`:
(i) `2 ≤ R j ∧ R j ≤ 4` for every `j : Fin (n - 1)`;
(ii) `F_q` depends explicitly on `y^{j₀}_{[2]}` for at least one `j₀ : Fin (n - 1)`;
(iii) for every such `j₀`, `R j₀ = 4`, `y^{j₀}_{[3]}` appears explicitly in `F_v`, and
`y^{j₀}_{[4]}` appears explicitly in `F_u`. -/
theorem lagrangianFlatOrder_bounds_and_explicit_derivs {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin (n - 1) → ℝ) → (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {R : Fin (n - 1) → ℕ}
    {F_q : JetSpace 0 (subTwoIntMultiIndex R) → (Fin n → ℝ)}
    {F_v : JetSpace 0 (subOneIntMultiIndex R) → (Fin n → ℝ)}
    {F_u : JetSpace 0 (natToIntMultiIndex R) → (Fin (n - 1) → ℝ)}
    {Ω_q : Set (JetSpace 0 (subTwoIntMultiIndex R))}
    {Ω_v : Set (JetSpace 0 (subOneIntMultiIndex R))}
    {Ω : Set (JetSpace 0 (natToIntMultiIndex R))} {U_q : Set (Fin n → ℝ)}
    (hlag : IsLagrangianFlatParamOn f φ R F_q F_v F_u Ω_q Ω_v Ω U_q)
    {Y₀ : JetSpace 0 (natToIntMultiIndex R)} (hY₀ : Y₀ ∈ Ω)
    (hmin : IsMinimalFlatOrder R (packedLagrangianStateParam F_q) F_u Y₀)
    (hinj_u : Function.Injective (fun w : Fin (n - 1) → ℝ ↦
      AdjointSensitivity.coordJacobian
        (fun u ↦ f (F_q (jetRestrict le_rfl (subTwoIntMultiIndex_le_nat R) Y₀))
          (F_v (jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀)) u)
        (F_u Y₀) *ᵥ w)) :
    let Z₀ := jetRestrict le_rfl (subOneIntMultiIndex_le_nat R) Y₀
    let Z_q₀ := jetRestrict le_rfl (subTwoIntMultiIndex_le_subOne R) Z₀
    (∀ j : Fin (n - 1), 2 ≤ R j ∧ R j ≤ 4) ∧
    (∃ (j₀ : Fin (n - 1)) (h4 : 4 ≤ R j₀) (i : Fin n),
      AdjointSensitivity.coordJacobian F_q Z_q₀ i
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
    (∀ (j₀ : Fin (n - 1)) (h4 : 4 ≤ R j₀),
      (∃ i : Fin n, AdjointSensitivity.coordJacobian F_q Z_q₀ i
        ⟨j₀, 2, Nat.zero_le _, by simp; omega⟩ ≠ 0) →
      R j₀ = 4 ∧
        (∃ i : Fin n, AdjointSensitivity.coordJacobian F_v Z₀ i
          ⟨j₀, 3, Nat.zero_le _, by simp; omega⟩ ≠ 0) ∧
        (∃ k : Fin (n - 1), AdjointSensitivity.coordJacobian F_u Y₀ k
          ⟨j₀, 4, Nat.zero_le _, by simp; omega⟩ ≠ 0)) :=
  lagrangianFlatOrder_bounds_and_explicit_derivs_of_le_four hn hlag
    (lagrangianFlatOrder_le_four hn hlag hY₀ hmin hinj_u) hY₀

end OrderUpperBound

end Papers.arxiv_2310_13371
