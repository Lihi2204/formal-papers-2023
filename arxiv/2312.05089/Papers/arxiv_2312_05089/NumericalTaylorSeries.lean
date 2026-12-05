module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2312_05089.ShiftedLegendreBasis

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Numerical Taylor Series and Smooth Forward-Difference Representations

Formalizes Remark 3.2 and Proposition 3.3 of F. Colombo, I. Sabadini, D. C. Struppa,
and A. Yger, *Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`).

## Main declarations

* `orderedSimplex`, `volume_orderedSimplex`, `numTaylorCoeff_smooth_eq_integral_simplex`,
  `numTaylorCoeff_smooth_eq_re_im_intermediate`, `norm_numTaylorCoeff_le`: smooth forward-difference
  simplex representations and $\kappa!$-growth estimates.
* `numTaylorSeries`, `numTaylorCoeff_rpow_inv_tendsto_zero`, `limsup_numTaylorCoeff_rpow_inv`:
  the $(\boldsymbol{\epsilon}, 1/M)$-numerical Taylor series and super-exponential coefficient
  decay.
* `continuousOn_numTaylorSeries`, `differentiable_numTaylorSeries`,
  `numTaylorSeries_uniform_bounded_and_holomorphic`: joint continuity, holomorphy in $z$, and
  uniform compact-set boundedness.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 3, Remark 3.2 —
  `numTaylorCoeff_smooth_eq_integral_simplex`, `numTaylorCoeff_smooth_eq_re_im_intermediate`,
  `norm_numTaylorCoeff_le`.
* Section 3, Proposition 3.3 —
  `numTaylorSeries`, `numTaylorCoeff_rpow_inv_tendsto_zero`, `limsup_numTaylorCoeff_rpow_inv`,
  `continuousOn_numTaylorSeries`, `differentiable_numTaylorSeries`,
  `numTaylorSeries_uniform_bounded_and_holomorphic`.

## Formalization notes

* In `main.tex:888`, the displayed formula omits the modulus inside
  $(a_{M\kappa, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b'))^{1/\kappa}$;
  `numTaylorCoeff_rpow_inv_tendsto_zero` and `limsup_numTaylorCoeff_rpow_inv` use the modulus
  $\|a_{M\kappa, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b')\|^{1/\kappa}$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat Pointwise

namespace Papers.arxiv_2312_05089

/-! ### 1. Smooth Remainder Representations and Coefficient Bounds (Remark 3.2) -/

private abbrev unitCube (κ : ℕ) : Set (Fin κ → ℝ) := Set.pi univ fun _ : Fin κ ↦ Icc (0 : ℝ) 1

private lemma volume_unitCube (κ : ℕ) : volume (unitCube κ) = 1 := by
  dsimp [unitCube]; rw [MeasureTheory.volume_pi_pi]; simp

private lemma volumeReal_unitCube (κ : ℕ) : volume.real (unitCube κ) = 1 := by
  rw [MeasureTheory.Measure.real, volume_unitCube]; simp

private lemma contDiffOn_iteratedDeriv_of_isOpen {B : Set ℝ} (hB : IsOpen B) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B) (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv k g) B := by
  induction k with
  | zero => simpa using hg
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv_of_isOpen hB (by simp)

private lemma sum_Icc_mem_Icc {κ : ℕ} {c h : ℝ} (hh : 0 ≤ h) {t : Fin κ → ℝ}
    (ht : t ∈ unitCube κ) : c + h * ∑ j : Fin κ, t j ∈ Icc c (c + (κ : ℝ) * h) := by
  have h0 : 0 ≤ ∑ j : Fin κ, t j := Finset.sum_nonneg fun j _ ↦ (ht j (mem_univ j)).1
  have h1 : ∑ j : Fin κ, t j ≤ κ :=
    (Finset.sum_le_sum fun j _ ↦ (ht j (mem_univ j)).2).trans (by simp)
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sub_eq_mul_integral_Icc {B : Set ℝ} (hB : IsOpen B) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g B) {y h : ℝ} (hh : 0 < h) (hsub : Icc y (y + h) ⊆ B) :
    g (y + h) - g y = (h : ℂ) * ∫ s in Icc (0 : ℝ) 1, deriv g (y + h * s) := by
  have hcont : ContinuousOn (deriv g) (uIcc y (y + h)) := by
    rw [uIcc_of_le (by linarith)]; exact (hg.continuousOn_deriv_of_isOpen hB (by simp)).mono hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦
    ((hg.differentiableOn (by simp) x (hsub (by
      simpa [uIcc_of_le (by linarith : y ≤ y + h)] using hx))).differentiableAt
      (hB.mem_nhds (hsub (by simpa [uIcc_of_le (by linarith : y ≤ y + h)] using hx)))).hasDerivAt)
    hcont.intervalIntegrable
  have hsc := intervalIntegral.integral_comp_mul_add (fun x ↦ deriv g x) (ne_of_gt hh)
    (a := 0) (b := 1) (d := y)
  simp only [mul_zero, zero_add, mul_one, add_comm h y] at hsc
  rw [← hftc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    show (∫ x in (0 : ℝ)..1, deriv g (y + h * x)) = ∫ x in (0 : ℝ)..1, deriv g (h * x + y) from
      intervalIntegral.integral_congr fun x _ ↦ by ring_nf,
    hsc, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hh)), one_mul]

/-- Iterated integral representation over $[0, 1]^\kappa$ for forward differences of smooth
functions (Remark 3.2). -/
theorem fwdDiff_eq_integral_cube {B : Set ℝ} (hB : IsOpen B) {Ψ : ℝ → ℂ}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B) {b' h : ℝ} (hh : 0 < h) (κ : ℕ)
    (hsub : Icc b' (b' + (κ : ℝ) * h) ⊆ B) :
    (fwdDiff h)^[κ] Ψ b' = (h : ℂ) ^ κ * ∫ t in Set.pi univ (fun _ : Fin κ ↦ Icc (0 : ℝ) 1),
        iteratedDeriv κ Ψ (b' + h * ∑ j : Fin κ, t j) := by
  induction κ generalizing b' with
  | zero =>
    rw [show (Set.pi univ (fun _ : Fin 0 ↦ Icc (0 : ℝ) 1)) = univ by ext t; simp,
      MeasureTheory.setIntegral_univ, MeasureTheory.integral_unique]
    simp [MeasureTheory.Measure.real, show (volume : Measure (Fin 0 → ℝ)) univ = 1 by
      simpa using MeasureTheory.volume_pi_pi (fun _ : Fin 0 ↦ (univ : Set ℝ))]
  | succ κ ih =>
    have hcont_k := contDiffOn_iteratedDeriv_of_isOpen hB hΨ κ
    have hint_box : ∀ {c : ℝ}, Icc c (c + (κ : ℝ) * h) ⊆ B →
        IntegrableOn (fun t : Fin κ → ℝ ↦ iteratedDeriv κ Ψ (c + h * ∑ j : Fin κ, t j))
          (unitCube κ) := fun hc ↦
      ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        (hcont_k.continuousOn.comp (by fun_prop) fun t ht ↦ hc (sum_Icc_mem_Icc hh.le ht))
    have hsub1 : Icc (b' + h) ((b' + h) + (κ : ℝ) * h) ⊆ B := fun _ hx ↦
      hsub ⟨by linarith [hx.1], by push_cast at hx ⊢; linarith [hx.2]⟩
    have hsub0 : Icc b' (b' + (κ : ℝ) * h) ⊆ B :=
      fun _ hx ↦ hsub ⟨hx.1, by push_cast; linarith [hx.2, hh]⟩
    rw [Function.iterate_succ_apply', fwdDiff, ih hsub1, ih hsub0, ← mul_sub,
      ← integral_sub (hint_box hsub1) (hint_box hsub0)]
    have hpoint : ∀ t ∈ unitCube κ, iteratedDeriv κ Ψ ((b' + h) + h * ∑ j : Fin κ, t j) -
        iteratedDeriv κ Ψ (b' + h * ∑ j : Fin κ, t j) = (h : ℂ) * ∫ s in Icc (0 : ℝ) 1,
          iteratedDeriv (κ + 1) Ψ (b' + h * (∑ j : Fin κ, t j) + h * s) := fun t ht ↦ by
      have hy := sum_Icc_mem_Icc (c := b') hh.le ht
      rw [show (b' + h) + h * ∑ j : Fin κ, t j = (b' + h * ∑ j : Fin κ, t j) + h by ring,
        sub_eq_mul_integral_Icc hB hcont_k hh
          (fun _ hx ↦ hsub ⟨by linarith [hx.1, hy.1], by push_cast; linarith [hx.2, hy.2]⟩)]
      exact congrArg ((h : ℂ) * ·) (MeasureTheory.setIntegral_congr_fun measurableSet_Icc
        fun _ _ ↦ by rw [iteratedDeriv_succ])
    rw [MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      hpoint, MeasureTheory.integral_const_mul, ← mul_assoc, pow_succ]; congr 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (κ + 1) ↦ ℝ) (Fin.last κ)
    have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ unitCube κ) = unitCube (κ + 1) := by
      ext t; simp only [e, unitCube, mem_preimage, mem_prod, mem_univ_pi,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth,
        Fin.succAbove_last]
      exact ⟨fun ⟨hl, hk⟩ ↦ Fin.lastCases hl hk, fun h ↦ ⟨h (Fin.last κ), fun i ↦ h i.castSucc⟩⟩
    have hcont_swap : IntegrableOn (fun p : (Fin κ → ℝ) × ℝ ↦
        iteratedDeriv (κ + 1) Ψ (b' + h * (∑ j : Fin κ, p.1 j) + h * p.2))
        (unitCube κ ×ˢ Icc (0 : ℝ) 1) :=
      ContinuousOn.integrableOn_compact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        isCompact_Icc) ((contDiffOn_iteratedDeriv_of_isOpen hB hΨ (κ + 1)).continuousOn.comp
          (by fun_prop) fun p hp ↦ by
            have hp1 := sum_Icc_mem_Icc (c := b') hh.le hp.1
            refine hsub ⟨by nlinarith [hp1.1, hp.2.1, hh.le], ?_⟩
            push_cast; nlinarith [hp1.2, hp.2.2, hh.le])
    have hswap : (∫ z in unitCube κ ×ˢ Icc (0 : ℝ) 1, iteratedDeriv (κ + 1) Ψ
          (b' + h * (∑ j : Fin κ, z.1 j) + h * z.2) ∂volume.prod volume) =
        ∫ z in Icc (0 : ℝ) 1 ×ˢ unitCube κ, iteratedDeriv (κ + 1) Ψ
          (b' + h * (∑ j : Fin κ, z.2 j) + h * z.1) ∂volume.prod volume :=
      MeasureTheory.setIntegral_prod_swap (Icc (0 : ℝ) 1) (unitCube κ)
        (fun z ↦ iteratedDeriv (κ + 1) Ψ (b' + h * (∑ j : Fin κ, z.2 j) + h * z.1))
    rw [← MeasureTheory.setIntegral_prod _ hcont_swap, hswap, ← Measure.volume_eq_prod,
      show (Set.pi univ (fun _ : Fin (κ + 1) ↦ Icc (0 : ℝ) 1)) = unitCube (κ + 1) from rfl,
      ← hpre, ← (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (κ + 1) ↦ ℝ)
        (Fin.last κ)).setIntegral_preimage_emb e.measurableEmbedding]
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [hpre]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t _ ↦ ?_
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
      Fin.removeNth, Fin.succAbove_last]; congr 1; rw [Fin.sum_univ_castSucc]; ring

/-- Ordered simplex $\boldsymbol{\Delta}_\kappa = \{(\tau_0, \dots, \tau_{\kappa-1}) \in
[0, 1]^\kappa : \tau_0 \le \cdots \le \tau_{\kappa-1}\}$. -/
def orderedSimplex (κ : ℕ) : Set (Fin κ → ℝ) :=
  {τ : Fin κ → ℝ | (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ Monotone τ}

/-- Definitional membership characterization for `orderedSimplex`. -/
@[grind =] theorem mem_orderedSimplex_iff {κ : ℕ} {τ : Fin κ → ℝ} :
    τ ∈ orderedSimplex κ ↔ (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ Monotone τ := by rfl

private def strictOrderedSimplex (κ : ℕ) : Set (Fin κ → ℝ) :=
  {τ : Fin κ → ℝ | (∀ i, 0 ≤ τ i ∧ τ i ≤ 1) ∧ StrictMono τ}

private lemma measurableSet_strictOrderedSimplex (κ : ℕ) :
    MeasurableSet (strictOrderedSimplex κ) := by
  rw [show strictOrderedSimplex κ = unitCube κ ∩ ⋂ i : Fin κ, ⋂ j : Fin κ,
      ⋂ (_ : i < j), {τ : Fin κ → ℝ | τ i < τ j} by
    ext τ; simp only [strictOrderedSimplex, unitCube, mem_ofPred_eq, mem_inter_iff, mem_univ_pi,
      mem_Icc, mem_iInter, StrictMono]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter (MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet)

private lemma volume_tieSet_eq_zero (κ : ℕ) :
    volume {τ : Fin κ → ℝ | ¬ Function.Injective τ} = 0 := by
  rw [show {τ : Fin κ → ℝ | ¬ Function.Injective τ} =
      ⋃ i : Fin κ, ⋃ j : Fin κ, ⋃ (_ : i ≠ j), {τ : Fin κ → ℝ | τ i = τ j} by
    ext τ; simp only [Function.Injective, mem_ofPred_eq, mem_iUnion, not_forall, exists_prop]
    tauto]
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
  let L : (Fin κ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun τ ↦ τ i - τ j
      map_add' := fun _ _ ↦ by dsimp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  rw [show {τ : Fin κ → ℝ | τ i = τ j} = (LinearMap.ker L : Set (Fin κ → ℝ)) by
    ext τ; simp [L, sub_eq_zero]]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ by
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L, hij.symm] at hmem

private lemma strictOrderedSimplex_ae_eq (κ : ℕ) :
    (strictOrderedSimplex κ : Set (Fin κ → ℝ)) =ᵐ[volume] orderedSimplex κ := ae_eq_set.mpr
  ⟨by rw [show strictOrderedSimplex κ \ orderedSimplex κ = ∅ from
        Set.sdiff_eq_empty.mpr fun _ h ↦ ⟨h.1, h.2.monotone⟩, measure_empty],
    measure_mono_null (t := {τ : Fin κ → ℝ | ¬ Function.Injective τ})
      (fun _ h hinj ↦ h.2 ⟨h.1.1, h.1.2.strictMono_of_injective hinj⟩) (volume_tieSet_eq_zero κ)⟩

private def permSimplexPiece (κ : ℕ) (σ : Equiv.Perm (Fin κ)) : Set (Fin κ → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin κ ↦ ℝ) σ).symm ⁻¹' strictOrderedSimplex κ

private lemma permSimplexPiece_pairwiseDisjoint (κ : ℕ) :
    Pairwise fun σ₁ σ₂ ↦ Disjoint (permSimplexPiece κ σ₁) (permSimplexPiece κ σ₂) := by
  intro σ₁ σ₂ hne; rw [Set.disjoint_left]; intro τ h₁ h₂
  simp only [permSimplexPiece, mem_preimage, strictOrderedSimplex, mem_ofPred_eq] at h₁ h₂
  have heq : τ ∘ ⇑σ₁ = τ ∘ ⇑σ₂ := Tuple.unique_monotone h₁.2.monotone h₂.2.monotone
  have hinj : Function.Injective τ := fun a b hab ↦ by
    simpa using congr_arg σ₁ (h₁.2.injective
      (show (τ ∘ ⇑σ₁) (σ₁.symm a) = (τ ∘ ⇑σ₁) (σ₁.symm b) by simp [hab]))
  exact hne (Equiv.ext fun i ↦ hinj (congr_fun heq i))

private lemma iUnion_permSimplexPiece (κ : ℕ) :
    (⋃ σ : Equiv.Perm (Fin κ), permSimplexPiece κ σ) =
      unitCube κ \ {τ : Fin κ → ℝ | ¬ Function.Injective τ} := by
  ext τ; simp only [mem_iUnion, permSimplexPiece, mem_preimage, strictOrderedSimplex, unitCube,
    mem_ofPred_eq, Set.mem_sdiff, mem_univ_pi]
  have hcomp : ∀ (σ : Equiv.Perm (Fin κ)) (i : Fin κ),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin κ ↦ ℝ) σ).symm τ i = τ (σ i) := fun _ _ ↦ rfl
  constructor
  · rintro ⟨σ, hbox, hstrict⟩
    refine ⟨fun i ↦ by simpa [hcomp σ] using hbox (σ.symm i), fun hnot ↦ hnot fun a b hab ↦ ?_⟩
    simpa using congr_arg σ
      (hstrict.injective (show (τ ∘ ⇑σ) (σ.symm a) = (τ ∘ ⇑σ) (σ.symm b) by simp [hab]))
  · rintro ⟨hbox, hnot⟩; exact ⟨Tuple.sort τ, fun i ↦ by simpa [hcomp] using hbox (Tuple.sort τ i),
      (Tuple.monotone_sort τ).strictMono_of_injective
        ((not_not.mp hnot).comp (Tuple.sort τ).injective)⟩

private lemma setIntegral_cube_eq_factorial_mul_orderedSimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (κ : ℕ) (F : (Fin κ → ℝ) → E) (hF_int : IntegrableOn F (unitCube κ))
    (hF_symm : ∀ (σ : Equiv.Perm (Fin κ)) (τ : Fin κ → ℝ), F (τ ∘ ⇑σ) = F τ) :
    ∫ τ in unitCube κ, F τ = (κ ! : ℝ) • ∫ τ in orderedSimplex κ, F τ := by
  let ties : Set (Fin κ → ℝ) := {τ : Fin κ → ℝ | ¬ Function.Injective τ}
  have hbox_ae : (unitCube κ : Set (Fin κ → ℝ)) =ᵐ[volume] unitCube κ \ ties := ae_eq_set.mpr
    ⟨measure_mono_null (fun _ h ↦ by_contra fun hnt ↦ h.2 ⟨h.1, hnt⟩) (volume_tieSet_eq_zero κ),
      by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]⟩
  have hpiece_meas : ∀ σ, MeasurableSet (permSimplexPiece κ σ) := fun σ ↦
    (measurableSet_strictOrderedSimplex κ).preimage
      (MeasurableEquiv.piCongrLeft (fun _ : Fin κ ↦ ℝ) σ).symm.measurable
  have hpiece_int : ∀ σ : Equiv.Perm (Fin κ),
      ∫ τ in permSimplexPiece κ σ, F τ = ∫ τ in orderedSimplex κ, F τ := fun σ ↦ by
    let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin κ ↦ ℝ) σ).symm
    rw [MeasureTheory.setIntegral_congr_fun (hpiece_meas σ) (g := fun τ ↦ F (e τ))
        fun τ _ ↦ (hF_symm σ τ).symm,
      show ∫ τ in permSimplexPiece κ σ, F (e τ) = ∫ τ in strictOrderedSimplex κ, F τ from
        (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin κ ↦ ℝ)
          σ).symm.setIntegral_preimage_emb e.measurableEmbedding F _,
      MeasureTheory.setIntegral_congr_set (strictOrderedSimplex_ae_eq κ)]
  rw [MeasureTheory.setIntegral_congr_set hbox_ae,
    show unitCube κ \ ties = ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin κ))),
      permSimplexPiece κ σ by rw [← iUnion_permSimplexPiece]; ext τ; simp,
    MeasureTheory.integral_biUnion_finset Finset.univ (fun σ _ ↦ hpiece_meas σ)
      (fun _ _ _ _ hne ↦ permSimplexPiece_pairwiseDisjoint κ hne) fun σ _ ↦
        hF_int.mono_set fun τ hτ ↦
          ((iUnion_permSimplexPiece κ ▸ mem_iUnion.mpr ⟨σ, hτ⟩) : τ ∈ unitCube κ \ ties).1]
  simp_rw [hpiece_int, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Euclidean volume of `orderedSimplex κ`:
$\int_{\boldsymbol{\Delta}_\kappa} d\tau = \frac{1}{\kappa!}$. -/
theorem volume_orderedSimplex (κ : ℕ) : volume (orderedSimplex κ) = (κ ! : ENNReal)⁻¹ := by
  have hsim_lt_top : volume (orderedSimplex κ) ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_unitCube]; simp) (measure_mono (t := unitCube κ) fun τ hτ i _ ↦
      (mem_orderedSimplex_iff.mp hτ).1 i)
  have hint := setIntegral_cube_eq_factorial_mul_orderedSimplex κ (fun _ ↦ (1 : ℝ))
    (ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      continuousOn_const) (fun _ _ ↦ rfl)
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, volumeReal_unitCube] at hint
  have hreal : volume.real (orderedSimplex κ) = (κ ! : ℝ)⁻¹ := by
    rw [← one_mul ((κ ! : ℝ)⁻¹), hint, mul_comm (κ ! : ℝ), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)), mul_one]
  rw [← MeasureTheory.ofReal_measureReal hsim_lt_top, hreal,
    ENNReal.ofReal_inv_of_pos (by positivity)]; simp

/-- Ordered-simplex integral of scaled forward differences: $\frac{((1/h) \Delta^+_h)^\kappa
[\Psi](b')}{\kappa!} = \int_{\boldsymbol{\Delta}_\kappa} \Psi^{(\kappa)}(b' + h \sum_i \tau_i)\,
d\tau$. -/
theorem numTaylorCoeff_smooth_eq_integral_simplex {B : Set ℝ} (hB : IsOpen B) {Ψ : ℝ → ℂ}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B) {b' h : ℝ} (hh : 0 < h) (κ : ℕ)
    (hsub : Icc b' (b' + (κ : ℝ) * h) ⊆ B) :
    ((h : ℂ) ^ κ * (κ ! : ℂ))⁻¹ * (fwdDiff h)^[κ] Ψ b' =
      ∫ τ in orderedSimplex κ, iteratedDeriv κ Ψ (b' + h * ∑ i : Fin κ, τ i) := by
  let F : (Fin κ → ℝ) → ℂ := fun τ ↦ iteratedDeriv κ Ψ (b' + h * ∑ i : Fin κ, τ i)
  have hF_int : IntegrableOn F (unitCube κ) := ContinuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) ((contDiffOn_iteratedDeriv_of_isOpen hB hΨ
      κ).continuousOn.comp (by fun_prop) fun τ hτ ↦ hsub (sum_Icc_mem_Icc hh.le hτ))
  have hbox_eq := setIntegral_cube_eq_factorial_mul_orderedSimplex κ F hF_int fun σ τ ↦ by
    dsimp [F]; congr 2; exact congrArg (h * ·) (Equiv.sum_comp σ τ)
  rw [Complex.real_smul] at hbox_eq; rw [fwdDiff_eq_integral_cube hB hΨ hh κ hsub, hbox_eq]
  dsimp [F]; field_simp [Complex.ofReal_ne_zero.mpr hh.ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ) : (κ ! : ℂ) ≠ 0)]

/-- Sampling-rate specialization of `numTaylorCoeff_smooth_eq_integral_simplex` for
$h = (1 - \epsilon_{n+1}) / (n + 1)$. -/
theorem numTaylorCoeff_smooth_eq_integral_simplex_step {B : Set ℝ} (hB : IsOpen B) {Ψ : ℝ → ℂ}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B) {b' : ℝ} {ε : ℕ → ℝ} {n κ : ℕ}
    (hε : ε n ∈ Ico (0 : ℝ) 1) (hκ : κ ≤ n + 1) (hsub : Icc b' (b' + 1) ⊆ B) :
    let h : ℝ := (1 - ε n) / ((n + 1 : ℕ) : ℝ)
    (((n + 1 : ℕ) : ℂ) / (1 - (ε n : ℂ))) ^ κ * (κ ! : ℂ)⁻¹ * (fwdDiff h)^[κ] Ψ b' =
      ∫ τ in orderedSimplex κ, iteratedDeriv κ Ψ (b' + h * ∑ i : Fin κ, τ i) := by
  intro h; have hh_pos : 0 < h := div_pos (sub_pos.mpr hε.2) (by positivity)
  have hsub_h : Icc b' (b' + (κ : ℝ) * h) ⊆ B := fun _ hx ↦ hsub ⟨hx.1, by
    have hprod : (κ : ℝ) * h ≤ 1 := (mul_le_mul (by exact_mod_cast hκ)
      (div_le_div_of_nonneg_right (by linarith [hε.1]) (by positivity)) hh_pos.le
      (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
    linarith [hx.2]⟩
  have h1e_ne : (1 - (ε n : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr fun h1 ↦ hε.2.ne (by exact_mod_cast congrArg Complex.re h1.symm)
  rw [← numTaylorCoeff_smooth_eq_integral_simplex hB hΨ hh_pos κ hsub_h,
    show (h : ℂ) = (1 - (ε n : ℂ)) / ((n + 1 : ℕ) : ℂ) by dsimp [h]; push_cast; rfl]
  simp only [div_pow]; field_simp [h1e_ne,
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : (((n + 1 : ℕ) : ℂ)) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ) : (κ ! : ℂ) ≠ 0)]

/-- Real/imaginary intermediate-value representation for forward differences of smooth functions
(Remark 3.2). -/
theorem numTaylorCoeff_smooth_eq_re_im_intermediate {B : Set ℝ} (hB : IsOpen B) {Ψ : ℝ → ℂ}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B) {b' h : ℝ} (hh : 0 < h) (κ : ℕ)
    (hsub : Icc b' (b' + (κ : ℝ) * h) ⊆ B) :
    ∃ ξ ∈ Icc (0 : ℝ) 1, ∃ η ∈ Icc (0 : ℝ) 1,
      ((h : ℂ) ^ κ * (κ ! : ℂ))⁻¹ * (fwdDiff h)^[κ] Ψ b' =
        (κ ! : ℂ)⁻¹ *
          ((Complex.re (iteratedDeriv κ Ψ (b' + (κ : ℝ) * h * ξ)) : ℂ) +
            Complex.I * (Complex.im (iteratedDeriv κ Ψ (b' + (κ : ℝ) * h * η)) : ℂ)) := by
  rcases eq_or_ne κ 0 with rfl | hκ0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp [mul_comm Complex.I]⟩
  · let F : (Fin κ → ℝ) → ℂ := fun t ↦ iteratedDeriv κ Ψ (b' + h * ∑ j : Fin κ, t j)
    have hF_cont : ContinuousOn F (unitCube κ) :=
      (contDiffOn_iteratedDeriv_of_isOpen hB hΨ κ).continuousOn.comp (by fun_prop)
        fun t ht ↦ hsub (sum_Icc_mem_Icc hh.le ht)
    have hF_int : IntegrableOn F (unitCube κ) :=
      hF_cont.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hbox_conn : IsConnected (unitCube κ) :=
      isConnected_univ_pi.mpr fun _ ↦ isConnected_Icc zero_le_one
    obtain ⟨t₁, ht₁, ht₁_eq⟩ := exists_eq_setAverage hbox_conn
      (Complex.continuous_re.comp_continuousOn hF_cont) (Complex.reCLM.integrable_comp hF_int)
      (by rw [volume_unitCube]; simp) (by rw [volume_unitCube]; simp)
    obtain ⟨t₂, ht₂, ht₂_eq⟩ := exists_eq_setAverage hbox_conn
      (Complex.continuous_im.comp_continuousOn hF_cont) (Complex.imCLM.integrable_comp hF_int)
      (by rw [volume_unitCube]; simp) (by rw [volume_unitCube]; simp)
    dsimp only [Function.comp_apply] at ht₁_eq ht₂_eq
    have hκ_pos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hκ0)
    have hsum_mem : ∀ t ∈ unitCube κ, (∑ j : Fin κ, t j) / (κ : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (ht j (mem_univ j)).1) hκ_pos.le, (div_le_one
        hκ_pos).mpr ((Finset.sum_le_sum fun j _ ↦ (ht j (mem_univ j)).2).trans (by simp))⟩
    refine ⟨(∑ j : Fin κ, t₁ j) / (κ : ℝ), hsum_mem t₁ ht₁,
      (∑ j : Fin κ, t₂ j) / (κ : ℝ), hsum_mem t₂ ht₂, ?_⟩
    have hsplit : ∫ t in unitCube κ, F t = ((F t₁).re : ℂ) + Complex.I * ((F t₂).im : ℂ) := by
      apply Complex.ext
      · rw [show (∫ t in unitCube κ, F t).re = Complex.reCLM (∫ t in unitCube κ, F t) from rfl,
          ← Complex.reCLM.integral_comp_comm hF_int]; simp only [Complex.reCLM_apply]
        rw [show ∫ t in unitCube κ, (F t).re = ⨍ t in unitCube κ, (F t).re by
          rw [setAverage_eq, volumeReal_unitCube]; simp, ← ht₁_eq]; simp
      · rw [show (∫ t in unitCube κ, F t).im = Complex.imCLM (∫ t in unitCube κ, F t) from rfl,
          ← Complex.imCLM.integral_comp_comm hF_int]; simp only [Complex.imCLM_apply]
        rw [show ∫ t in unitCube κ, (F t).im = ⨍ t in unitCube κ, (F t).im by
          rw [setAverage_eq, volumeReal_unitCube]; simp, ← ht₂_eq]; simp
    have harg : ∀ t : Fin κ → ℝ,
        b' + (κ : ℝ) * h * ((∑ j : Fin κ, t j) / (κ : ℝ)) = b' + h * ∑ j : Fin κ, t j :=
      fun _ ↦ by field_simp [hκ_pos.ne']
    rw [fwdDiff_eq_integral_cube hB hΨ hh κ hsub, hsplit, harg t₁, harg t₂]
    dsimp [F]; field_simp [Complex.ofReal_ne_zero.mpr hh.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ) : (κ ! : ℂ) ≠ 0)]

/-- Derivative bound on the numerical Taylor coefficients for smooth $\Psi$ (Remark 3.2):
$\|a_{n+1, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b')\| \le \frac{1}{\kappa!}
\sup_{t \in [b', b' + 1]} \|\Psi^{(\kappa)}(t)\|$. -/
theorem norm_numTaylorCoeff_le {B : Set ℝ} (hB : IsOpen B) {Ψ : ℝ → ℂ}
    (hΨ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ B) {b' : ℝ} (hsub : Icc b' (b' + 1) ⊆ B)
    {ε : ℕ → ℝ} {n κ : ℕ} (hε : ε n ∈ Ico (0 : ℝ) 1) (hκ : κ ≤ n + 1) :
    ‖numTaylorCoeff ε n κ Ψ b'‖ ≤
      (1 / (κ ! : ℝ)) * sSup ((fun t ↦ ‖iteratedDeriv κ Ψ t‖) '' Icc b' (b' + 1)) := by
  set h : ℝ := (1 - ε n) / ((n + 1 : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hε.2) hN_pos
  have hh_le : h ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [hε.1]) hN_pos.le
  have hκh_le : (κ : ℝ) * h ≤ 1 := (mul_le_mul (by exact_mod_cast hκ) hh_le hh_pos.le
    (by positivity)).trans_eq (mul_one_div_cancel (ne_of_gt hN_pos))
  have hbdd : BddAbove ((fun t ↦ ‖iteratedDeriv κ Ψ t‖) '' Icc b' (b' + 1)) :=
    isCompact_Icc.bddAbove_image
      ((contDiffOn_iteratedDeriv_of_isOpen hB hΨ κ).continuousOn.mono hsub).norm
  set M_sup : ℝ := sSup ((fun t ↦ ‖iteratedDeriv κ Ψ t‖) '' Icc b' (b' + 1))
  have hnorm_int :
      ‖∫ t in unitCube κ, iteratedDeriv κ Ψ (b' + h * ∑ j : Fin κ, t j)‖ ≤ M_sup := by
    refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitCube]; simp)
      (C := M_sup) fun t ht ↦ ?_).trans_eq (by rw [volumeReal_unitCube, mul_one])
    have hmem := sum_Icc_mem_Icc (c := b') hh_pos.le ht
    exact le_csSup hbdd ⟨b' + h * ∑ j : Fin κ, t j, ⟨hmem.1, by linarith [hmem.2]⟩, rfl⟩
  have hdescN : Nat.choose (n + 1) κ * κ ! ≤ (n + 1) ^ κ := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hdescR : (Nat.choose (n + 1) κ : ℝ) * (κ ! : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ κ := by
    exact_mod_cast hdescN
  have hcho_bound : (Nat.choose (n + 1) κ : ℝ) * h ^ κ ≤ 1 / (κ ! : ℝ) :=
    (mul_le_mul ((le_div_iff₀ (by positivity : (0 : ℝ) < (κ ! : ℝ))).mpr hdescR)
      (pow_le_pow_left₀ hh_pos.le hh_le κ) (pow_nonneg hh_pos.le κ) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, ← mul_pow, mul_one_div_cancel (ne_of_gt hN_pos), one_pow])
  rw [numTaylorCoeff_def, fwdDiff_eq_integral_cube hB hΨ hh_pos κ
    (fun x hx ↦ hsub ⟨hx.1, by linarith [hx.2]⟩)]
  simp only [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hh_pos.le]
  rw [← mul_assoc]; exact mul_le_mul hcho_bound hnorm_int (norm_nonneg _) (by positivity)

/-! ### 2. $(\boldsymbol{\epsilon}, 1/M)$-Numerical Taylor Series and Proposition 3.3 -/

/-- The $(\boldsymbol{\epsilon}, 1/M)$-numerical Taylor series
$\mathbb{S}_{1/M}^{\boldsymbol{\epsilon}}(\Psi)(z, b') =
\sum_{\kappa = 0}^\infty a_{M\kappa, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b') z^\kappa$. -/
noncomputable def numTaylorSeries (M : ℕ) (ε : ℕ → ℝ) (Ψ : ℝ → ℂ) (z : ℂ) (b' : ℝ) : ℂ :=
  ∑' κ : ℕ, numTaylorCoeff ε (M * κ - 1) κ Ψ b' * z ^ κ

/-- Definitional unfolding of `numTaylorSeries`. -/
theorem numTaylorSeries_def (M : ℕ) (ε : ℕ → ℝ) (Ψ : ℝ → ℂ) (z : ℂ) (b' : ℝ) :
    numTaylorSeries M ε Ψ z b' = ∑' κ : ℕ, numTaylorCoeff ε (M * κ - 1) κ Ψ b' * z ^ κ := by
  rfl

/-- Evaluation at $z = 0$ recovers $\Psi(b')$. -/
@[simp] theorem numTaylorSeries_zero (M : ℕ) (ε : ℕ → ℝ) (Ψ : ℝ → ℂ) (b' : ℝ) :
    numTaylorSeries M ε Ψ 0 b' = Ψ b' := by
  rw [numTaylorSeries_def, tsum_eq_single 0] <;> simp_all

private lemma mem_posSupershiftDomain_of_canonical {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {b b' : ℝ} (hb : 0 ≤ b) (hb' : b' ∈ upsilon ⁻¹' A) :
    (b, b') ∈ posSupershiftDomain (upsilon ⁻¹' A) := by
  rcases hA with rfl | rfl; · simp
  simp only [upsilon_preimage_Ioi_neg_one, mem_posSupershiftDomain_iff, mem_Ioi] at hb' ⊢
  exact ⟨hb', fun _ hh ↦ by linarith [hh.1], by linarith⟩

private lemma isNullOffsetSeq_of_uniform {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ) (i : ι) :
    IsNullOffsetSeq (ε i) := by
  refine ⟨hε_mem i, Metric.tendsto_atTop.mpr fun r hr ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hε_unif) r hr)
  exact ⟨N, fun n hn ↦ by rw [dist_comm]; exact hN n hn i (mem_univ _)⟩

private lemma tendstoUniformlyOn_const_unit.{u} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    TendstoUniformlyOn (fun (n : ℕ) (_ : PUnit.{u + 1}) ↦ ε n) (fun _ ↦ 0) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]; intro r hr
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hε r hr)] with n hn _ _
  rw [dist_comm]; exact hn

private lemma norm_mul_pow_le_half_pow {c z : ℂ} {R : ℝ} {κ : ℕ}
    (hc : ‖c‖ * R ^ κ ≤ 1) (hz : ‖z‖ ≤ R / 2) : ‖c * z ^ κ‖ ≤ (1 / 2 : ℝ) ^ κ := by
  have h1 : ‖c‖ * ‖z‖ ^ κ ≤ (‖c‖ * R ^ κ) * (1 / 2 : ℝ) ^ κ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz κ)
      (norm_nonneg _)).trans_eq (by rw [div_eq_mul_inv, mul_pow]; ring)
  rw [norm_mul, norm_pow]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) κ]

private lemma summable_piecewise_half_pow (f : ℕ → ℝ) (κ₀ : ℕ) :
    Summable (fun κ ↦ if κ < κ₀ then f κ else (1 / 2 : ℝ) ^ κ) := by
  rw [← summable_nat_add_iff κ₀, show (fun m : ℕ ↦ if m + κ₀ < κ₀ then f (m + κ₀) else
      (1 / 2 : ℝ) ^ (m + κ₀)) = fun m ↦ (1 / 2 : ℝ) ^ (m + κ₀) by ext m; simp,
    summable_nat_add_iff κ₀]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_sqrt_mul_half_pow (M₀ : ℝ) (hM₀ : 0 ≤ M₀) {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun κ : ℕ ↦ M₀ * Real.sqrt ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) * ((1 / 2 : ℝ) ^ κ))
      atTop (nhds 0) := by
  have hpoly : ∀ κ : ℕ, M₀ * Real.sqrt ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) *
      ((1 / 2 : ℝ) ^ κ) ≤ (M₀ * (2 * (M : ℝ) + 1)) * ((κ : ℝ) * (1 / 2 : ℝ) ^ κ) := fun κ ↦ by
    have hsq : Real.sqrt ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) ≤ (2 * (M : ℝ) + 1) * κ := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rcases eq_or_ne κ 0 with rfl | hκ0; · simp
      have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hκ0
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have : (M : ℝ) * κ ≤ (M : ℝ) ^ 2 * (κ : ℝ) ^ 2 :=
        mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
      ring_nf; nlinarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM₀)
      (by positivity)).trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ))
      (by norm_num)).tendsto_atTop_zero.const_mul (M₀ * (2 * (M : ℝ) + 1)))
    (fun _ ↦ by positivity) hpoly

private lemma uniform_tail_decay_numTaylorCoeff.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {ι : Type u} {ε : ι → ℕ → ℝ} (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {K : Set ℝ} (hK_sub : K ⊆ upsilon ⁻¹' A) (hK : IsCompact K) (hK_ne : K.Nonempty)
    {R : ℝ} (hR : 0 < R) :
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ i, ∀ b' ∈ K,
      ‖numTaylorCoeff (ε i) (M * κ - 1) κ (ψ ∘ upsilon) b'‖ * R ^ κ ≤ 1 := by
  let R₁ : ℝ := 8 * (2 : ℝ) ^ (M + 1) * R; have hR₁_pos : 0 < R₁ := by positivity
  let K₂ : Set (ℝ × ℝ) := Icc (0 : ℝ) R₁ ×ˢ K
  have hK₂_sub : K₂ ⊆ posSupershiftDomain (upsilon ⁻¹' A) := fun ⟨_, b'⟩ ⟨hb, hb'⟩ ↦
    mem_posSupershiftDomain_of_canonical hA hb.1 (hK_sub hb')
  have hiff := (isRegularSupershift_iff_bernsteinTaylorPoly.{u} hA).mp hψ
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(0, hK_ne.some), ⟨⟨le_rfl, hR₁_pos.le⟩, hK_ne.some_mem⟩⟩ (hiff.1.comp (continuous_fst.add
      continuous_snd).continuousOn fun _ hp ↦
        (mem_posSupershiftDomain_iff.mp (hK₂_sub hp)).2.2).norm
  let M₀ : ℝ := ‖(ψ ∘ upsilon) (p_max.1 + p_max.2)‖ + 1; have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
    (hiff.2.2 hε_mem hε_unif K₂ hK₂_sub (isCompact_Icc.prod hK))) 1 zero_lt_one)
  obtain ⟨κ₁, hκ₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_sqrt_mul_half_pow M₀ hM₀_pos.le hM)).2 1 zero_lt_one)
  refine ⟨max (max (N₀ + 1) κ₁) 1, fun κ hκ i b' hb' ↦ ?_⟩
  have hκ_κ₁ : κ₁ ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hκ
  set n : ℕ := M * κ - 1
  have hn1 : n + 1 = M * κ := Nat.sub_add_cancel (Nat.mul_pos hM (le_trans (le_max_right _ _) hκ))
  have hκ_le_n1 : κ ≤ n + 1 := hn1 ▸ Nat.le_mul_of_pos_left κ hM
  have hn_ge_N₀ : N₀ ≤ n := by
    have := (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hκ).trans
      (Nat.le_mul_of_pos_left κ hM); omega
  have hbern_bound : ∀ ξ ∈ Icc (0 : ℝ) 1,
      ‖(bernsteinTaylorPoly (ε i) n (ψ ∘ upsilon) b').eval ((R₁ * ξ : ℝ) : ℂ)‖ ≤ M₀ := fun ξ hξ ↦ by
    have hmem : (R₁ * ξ, b') ∈ K₂ :=
      ⟨⟨mul_nonneg hR₁_pos.le hξ.1, mul_le_of_le_one_right hR₁_pos.le hξ.2⟩, hb'⟩
    have hdist := hN₀ n hn_ge_N₀ (i, (R₁ * ξ, b')) ⟨mem_univ _, hmem⟩
    rw [dist_comm, dist_eq_norm] at hdist
    exact ((norm_le_insert' _ _).trans_eq (add_comm _ _)).trans
      ((add_le_add hdist.le (hp_max hmem)).trans_eq (by dsimp [M₀]; ring))
  have hparseval :
      ∑ ν ∈ Finset.Ico κ (n + 2), ‖legendreCoeff (ε i) n ν (ψ ∘ upsilon) R₁ b'‖ ^ 2 ≤ M₀ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ Finset.mem_range.mpr
      (Finset.mem_Ico.mp hx).2) (fun _ _ _ ↦ sq_nonneg _)).trans
      ((sum_norm_sq_legendreCoeff (ε i) n (ψ ∘ upsilon) R₁ b').symm ▸
        (intervalIntegral.integral_mono_on zero_le_one (((bernsteinTaylorPoly (ε i) n
          (ψ ∘ upsilon) b').continuous.comp (by fun_prop)).norm.pow 2 |>.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)
          (fun ξ hξ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbern_bound ξ hξ) 2)).trans_eq (by simp))
  have hnorm_inv : ‖numTaylorCoeff (ε i) n κ (ψ ∘ upsilon) b'‖ * R₁ ^ κ ≤
      (Nat.choose (2 * κ) κ : ℝ) * ∑ ν ∈ Finset.Ico κ (n + 2), Real.sqrt (2 * ν + 1) *
        (Nat.choose (ν + κ) (ν - κ) : ℝ) * ‖legendreCoeff (ε i) n ν (ψ ∘ upsilon) R₁ b'‖ := by
    have h1 := congr_arg norm
      (numTaylorCoeff_mul_pow_eq_sum_legendreCoeff (ε i) n κ hκ_le_n1 (ψ ∘ upsilon) R₁ b')
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast] at h1
    rw [h1]; exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun ν _ ↦ by simp [Real.norm_of_nonneg (Real.sqrt_nonneg _)])) (by positivity)
  have hcs : (∑ ν ∈ Finset.Ico κ (n + 2), Real.sqrt (2 * ν + 1) *
        (Nat.choose (ν + κ) (ν - κ) : ℝ) * ‖legendreCoeff (ε i) n ν (ψ ∘ upsilon) R₁ b'‖) ≤
      Real.sqrt (∑ ν ∈ Finset.Ico κ (n + 2),
        (2 * (ν : ℝ) + 1) * (Nat.choose (ν + κ) (ν - κ) : ℝ) ^ 2) * M₀ := by
    have hsum_cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico κ (n + 2))
      (fun ν ↦ Real.sqrt (2 * (ν : ℝ) + 1) * (Nat.choose (ν + κ) (ν - κ) : ℝ))
      (fun ν ↦ ‖legendreCoeff (ε i) n ν (ψ ∘ upsilon) R₁ b'‖)
    have hsq : (∑ ν ∈ Finset.Ico κ (n + 2), (Real.sqrt (2 * (ν : ℝ) + 1) *
        (Nat.choose (ν + κ) (ν - κ) : ℝ)) ^ 2) = ∑ ν ∈ Finset.Ico κ (n + 2),
          (2 * (ν : ℝ) + 1) * (Nat.choose (ν + κ) (ν - κ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq] at hsum_cs; exact hsum_cs.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨hM₀_pos.le, hparseval⟩) (Real.sqrt_nonneg _))
  have hweight_bound : Real.sqrt (∑ ν ∈ Finset.Ico κ (n + 2),
        (2 * (ν : ℝ) + 1) * (Nat.choose (ν + κ) (ν - κ) : ℝ) ^ 2) ≤
      Real.sqrt ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) * ((2 : ℝ) ^ (M + 1)) ^ κ := by
    have hsum_le : (∑ ν ∈ Finset.Ico κ (n + 2), (2 * (ν : ℝ) + 1) *
        (Nat.choose (ν + κ) (ν - κ) : ℝ) ^ 2) ≤
        ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) * (((2 : ℝ) ^ (M + 1)) ^ κ) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦
          (2 * (M * κ : ℝ) + 1) * (((2 : ℝ) ^ (M + 1)) ^ κ) ^ 2) fun ν hν ↦ ?_).trans ?_
      · have hν_le : ν ≤ M * κ := by have := (Finset.mem_Ico.mp hν).2; omega
        have hchoR : (Nat.choose (ν + κ) (ν - κ) : ℝ) ≤ ((2 : ℝ) ^ (M + 1)) ^ κ := by
          rw [← pow_mul]; exact_mod_cast (Nat.choose_le_two_pow (ν + κ) (ν - κ)).trans
            (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
        exact mul_le_mul (by exact_mod_cast (by omega : 2 * ν + 1 ≤ 2 * (M * κ) + 1))
          (pow_le_pow_left₀ (by positivity) hchoR 2) (sq_nonneg _) (by positivity)
      · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : n + 2 - κ ≤ M * κ)) (by positivity)) (by positivity)
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
  have hcomb : (‖numTaylorCoeff (ε i) n κ (ψ ∘ upsilon) b'‖ * R ^ κ) *
        ((8 : ℝ) ^ κ * ((2 : ℝ) ^ (M + 1)) ^ κ) ≤ (4 : ℝ) ^ κ * (Real.sqrt
      ((M * κ : ℝ) * (2 * (M * κ : ℝ) + 1)) * ((2 : ℝ) ^ (M + 1)) ^ κ * M₀) := by
    have h2k_le : (Nat.choose (2 * κ) κ : ℝ) ≤ (4 : ℝ) ^ κ := by
      simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        (by exact_mod_cast Nat.choose_le_two_pow (2 * κ) κ :
          (Nat.choose (2 * κ) κ : ℝ) ≤ (2 : ℝ) ^ (2 * κ))
    rw [mul_assoc, ← show R₁ ^ κ = R ^ κ * ((8 : ℝ) ^ κ * ((2 : ℝ) ^ (M + 1)) ^ κ) by
      dsimp [R₁]; rw [mul_pow, mul_pow]; ring]
    exact hnorm_inv.trans (mul_le_mul h2k_le (hcs.trans (mul_le_mul_of_nonneg_right
      hweight_bound hM₀_pos.le)) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
  refine ((le_div_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ κ * ((2 : ℝ) ^ (M + 1)) ^ κ)).mpr
    hcomb).trans (le_trans (le_of_eq ?_) (hκ₁ κ hκ_κ₁).le)
  have h48 : (4 : ℝ) ^ κ / (8 : ℝ) ^ κ = (1 / 2 : ℝ) ^ κ := by rw [← div_pow]; norm_num
  rw [← h48]; field_simp [(by positivity : ((2 : ℝ) ^ (M + 1)) ^ κ ≠ 0)]

private lemma tail_decay_at_point.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {b' : ℝ} (hb' : b' ∈ upsilon ⁻¹' A) {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) {R : ℝ} (hR : 0 < R) :
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ‖numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b'‖ * R ^ κ ≤ 1 := by
  obtain ⟨κ₀, hκ₀⟩ := uniform_tail_decay_numTaylorCoeff.{u} hA hψ hM (fun _ n ↦ hε.1 n)
    (tendstoUniformlyOn_const_unit.{u} hε.2) (singleton_subset_iff.mpr hb')
    isCompact_singleton (singleton_nonempty b') hR
  exact ⟨κ₀, fun κ hκ ↦ hκ₀ κ hκ PUnit.unit b' (mem_singleton b')⟩

/-- **Proposition 3.3, part 1**: for regular
$\mathbb{C}$-supershift $\psi$ on $A \in \{\mathbb{R}, (-1, \infty)\}$, $M \ge 1$, $b' \in
\Upsilon^{-1}(A)$, and null $\boldsymbol{\epsilon}$,
$\|a_{M\kappa, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b')\|^{1/\kappa} \to 0$. -/
theorem numTaylorCoeff_rpow_inv_tendsto_zero.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {b' : ℝ} (hb' : b' ∈ upsilon ⁻¹' A) {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    Tendsto (fun κ : ℕ ↦
      ‖numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b'‖ ^ ((1 : ℝ) / κ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨κ₀, hκ₀⟩ := tail_decay_at_point.{u} hA hψ hM hb' hε (R := 2 / δ) (by positivity)
  refine ⟨max κ₀ 1, fun κ hκ ↦ ?_⟩
  have hκ_pos : 1 ≤ κ := le_trans (le_max_right _ _) hκ
  have hbound := hκ₀ κ (le_trans (le_max_left _ _) hκ)
  rw [show (2 / δ) ^ κ = ((δ / 2) ^ κ)⁻¹ by rw [← inv_pow, inv_div],
    mul_inv_le_iff₀ (pow_pos (half_pos hδ) κ), one_mul] at hbound
  have hrpow : ‖numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b'‖ ^ ((1 : ℝ) / κ) ≤ δ / 2 :=
    (Real.rpow_le_rpow (norm_nonneg _) hbound (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hδ).le,
        mul_one_div_cancel (by positivity : ((κ : ℝ)) ≠ 0), Real.rpow_one])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; linarith

/-- Explicit `Filter.limsup` in `EReal` of `\label{sect3-eq9bis}`:
$\limsup_{\kappa \to \infty} \|a_{M\kappa, \kappa}^{\boldsymbol{\epsilon}}(\Psi; b')\|^{1/\kappa}
= 0$. -/
theorem limsup_numTaylorCoeff_rpow_inv.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {b' : ℝ} (hb' : b' ∈ upsilon ⁻¹' A) {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    Filter.limsup (fun κ : ℕ ↦
      ((‖numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b'‖ ^ ((1 : ℝ) / κ) : ℝ) : EReal))
      atTop = 0 :=
  (EReal.tendsto_coe.mpr
    (numTaylorCoeff_rpow_inv_tendsto_zero.{u} hA hψ hM hb' hε)).limsup_eq

/-- Pointwise entire summability of the $(\boldsymbol{\epsilon}, 1/M)$-numerical Taylor series. -/
theorem summable_numTaylorSeries.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {b' : ℝ} (hb' : b' ∈ upsilon ⁻¹' A) {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) (z : ℂ) :
    Summable (fun κ : ℕ ↦ numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b' * z ^ κ) := by
  obtain ⟨κ₀, hκ₀⟩ := tail_decay_at_point.{u} hA hψ hM hb' hε (R := 2 * (‖z‖ + 1)) (by positivity)
  refine Summable.of_norm_bounded_eventually_nat (g := fun κ : ℕ ↦ (1 / 2 : ℝ) ^ κ)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop κ₀] with κ hκ
  exact norm_mul_pow_le_half_pow (hκ₀ κ hκ) (by linarith)

/-- Holomorphy in $z \in \mathbb{C}$ of `numTaylorSeries`. -/
theorem differentiable_numTaylorSeries.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {b' : ℝ} (hb' : b' ∈ upsilon ⁻¹' A) {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    Differentiable ℂ (fun z : ℂ ↦ numTaylorSeries M ε (ψ ∘ upsilon) z b') := by
  rw [← differentiableOn_univ, show (fun z : ℂ ↦ numTaylorSeries M ε (ψ ∘ upsilon) z b') =
    fun z ↦ ∑' κ : ℕ, numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b' * z ^ κ from
      funext fun z ↦ numTaylorSeries_def M ε (ψ ∘ upsilon) z b']
  refine SummableLocallyUniformlyOn.differentiableOn isOpen_univ
    ⟨fun z ↦ numTaylorSeries M ε (ψ ∘ upsilon) z b',
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun K _ hK ↦ ?_⟩
    (fun κ _ _ ↦ (differentiableAt_id.pow κ).const_mul _)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0; set R : ℝ := 2 * (max R₀ 0 + 1)
  obtain ⟨κ₀, hκ₀⟩ := tail_decay_at_point.{u} hA hψ hM hb' hε (by positivity : 0 < R)
  refine tendstoUniformlyOn_tsum (summable_piecewise_half_pow (fun κ ↦
    ‖numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) b'‖ * (R / 2) ^ κ) κ₀) fun κ z hz ↦ ?_
  have hz_le : ‖z‖ ≤ R / 2 := by
    have := hR₀ hz; rw [mem_closedBall, dist_zero_right] at this
    dsimp [R]; linarith [le_max_left R₀ 0]
  by_cases hlt : κ < κ₀
  · simp only [hlt, ↓reduceIte, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le κ) (norm_nonneg _)
  · simp only [hlt, ↓reduceIte]; exact norm_mul_pow_le_half_pow (hκ₀ κ (not_lt.mp hlt)) hz_le

private lemma exists_uniform_numTaylorSeries_majorant.{u} {A : Set ℝ}
    (hA : A = univ ∨ A = Ioi (-1)) {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ)
    {M : ℕ} (hM : 1 ≤ M) {ι : Type u} {ε : ι → ℕ → ℝ} (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {KC : Set ℂ} (hKC : IsCompact KC) {KB : Set ℝ} (hKB_sub : KB ⊆ upsilon ⁻¹' A)
    (hKB : IsCompact KB) (hKB_ne : KB.Nonempty) :
    ∃ maj : ℕ → ℝ, ∃ C > 0, Summable maj ∧ (∑' κ : ℕ, maj κ ≤ C) ∧
      ∀ i, ∀ z ∈ KC, ∀ b' ∈ KB, ∀ κ : ℕ,
        ‖numTaylorCoeff (ε i) (M * κ - 1) κ (ψ ∘ upsilon) b' * z ^ κ‖ ≤ maj κ := by
  obtain ⟨R₀, hR₀⟩ := hKC.isBounded.subset_closedBall 0; set R : ℝ := 2 * (max R₀ 0 + 1)
  obtain ⟨κ₀, hκ₀⟩ := uniform_tail_decay_numTaylorCoeff.{u} hA hψ hM hε_mem hε_unif hKB_sub hKB
    hKB_ne (by positivity : 0 < R)
  have hcont_Ψ : ContinuousOn (ψ ∘ upsilon) (KB + Icc (0 : ℝ) 1) :=
    (((isRegularSupershift_iff_bernsteinTaylorPoly.{u} hA).mp hψ).1).mono
      (by rintro _ ⟨b', hb', h, hh, rfl⟩; exact (mem_posSupershiftDomain_iff.mp
        (mem_posSupershiftDomain_of_canonical hA zero_le_one (hKB_sub hb'))).2.1 h hh)
  obtain ⟨y_max, _, hy_max⟩ := (hKB.add isCompact_Icc).exists_isMaxOn
    ⟨hKB_ne.some + 0, ⟨hKB_ne.some, hKB_ne.some_mem, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    hcont_Ψ.norm
  let M_Ψ : ℝ := ‖(ψ ∘ upsilon) y_max‖ + 1
  let initTerm : ℕ → ℝ :=
    fun κ ↦ (Nat.choose (M * κ - 1 + 1) κ : ℝ) * (2 : ℝ) ^ κ * M_Ψ * (R / 2) ^ κ
  let B_init : ℝ := ∑ κ ∈ Finset.range κ₀, initTerm κ
  have hB_init_nn : 0 ≤ B_init := Finset.sum_nonneg fun _ _ ↦ by dsimp [initTerm, M_Ψ]; positivity
  let maj : ℕ → ℝ := fun κ ↦ if κ < κ₀ then initTerm κ else (1 / 2 : ℝ) ^ κ
  have hmaj_sum : Summable maj := summable_piecewise_half_pow initTerm κ₀
  refine ⟨maj, B_init + 2, by linarith, hmaj_sum, ?_, fun i z hz b' hb' κ ↦ ?_⟩
  · rw [← Summable.sum_add_tsum_nat_add κ₀ hmaj_sum, Finset.sum_congr rfl fun κ hκ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hκ) h,
      tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    linarith [((Summable.tsum_le_tsum (fun m ↦ pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (Nat.le_add_right m κ₀)) ((summable_nat_add_iff κ₀).mpr hg) hg).trans_eq
      (tsum_geometric_of_lt_one (by norm_num) (by norm_num)))]
  · have hz_le : ‖z‖ ≤ R / 2 := by
      have := hR₀ hz; rw [mem_closedBall, dist_zero_right] at this
      dsimp [R]; linarith [le_max_left R₀ 0]
    by_cases hlt : κ < κ₀
    · simp only [maj, hlt, ↓reduceIte, initTerm, norm_mul, norm_pow]; set n : ℕ := M * κ - 1
      have hcoeff_bound : ‖numTaylorCoeff (ε i) n κ (ψ ∘ upsilon) b'‖ ≤
            (Nat.choose (n + 1) κ : ℝ) * (2 : ℝ) ^ κ * M_Ψ := by
        rw [numTaylorCoeff_def, fwdDiff_iter_eq_sum]
        simp only [norm_mul, Complex.norm_natCast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g :=
          fun j ↦ (Nat.choose κ j : ℝ) * M_Ψ) fun j hj ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose κ)))
          (Nat.cast_nonneg _)
        have hj_le : j ≤ κ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hstep_nn : 0 ≤ (1 - ε i n) / ((n + 1 : ℕ) : ℝ) :=
          div_nonneg (sub_nonneg.mpr (hε_mem i n).2.le) (by positivity)
        have hj_prod : (j : ℝ) * ((1 - ε i n) / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
          rcases eq_or_ne κ 0 with rfl | hκ0
          · simp [Nat.le_zero.mp hj_le]
          · have hn1 : n + 1 = M * κ := Nat.sub_add_cancel (Nat.mul_pos hM (Nat.pos_of_ne_zero hκ0))
            exact (mul_le_mul (hn1 ▸ by exact_mod_cast hj_le.trans (Nat.le_mul_of_pos_left κ hM))
              (div_le_div_of_nonneg_right (by linarith [(hε_mem i n).1]) (by positivity)) hstep_nn
              (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((hy_max ⟨b', hb', _, ⟨mul_nonneg (Nat.cast_nonneg j)
          hstep_nn, hj_prod⟩, rfl⟩).trans (by dsimp [M_Ψ]; linarith)) (Nat.cast_nonneg _)
      exact (mul_le_mul hcoeff_bound (pow_le_pow_left₀ (norm_nonneg _) hz_le κ)
        (pow_nonneg (norm_nonneg _) κ) (by positivity)).trans_eq (by ring)
    · simp only [maj, hlt, ↓reduceIte]
      exact norm_mul_pow_le_half_pow (hκ₀ κ (not_lt.mp hlt) i b' hb') hz_le

private lemma continuousOn_numTaylorSeries_term {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ_cont : ContinuousOn (ψ ∘ upsilon) (upsilon ⁻¹' A))
    {M : ℕ} {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (κ : ℕ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) p.2 * p.1 ^ κ)
      (univ ×ˢ (upsilon ⁻¹' A)) := by
  let n : ℕ := M * κ - 1; let h : ℝ := (1 - ε n) / ((n + 1 : ℕ) : ℝ)
  rw [show (fun p : ℂ × ℝ ↦ numTaylorCoeff ε n κ (ψ ∘ upsilon) p.2 * p.1 ^ κ) =
      fun p : ℂ × ℝ ↦ (Nat.choose (n + 1) κ : ℂ) * (∑ j ∈ Finset.range (κ + 1),
        (-1 : ℂ) ^ (κ - j) * (Nat.choose κ j : ℂ) * (ψ ∘ upsilon) (p.2 + (j : ℝ) * h)) *
        p.1 ^ κ from funext fun p ↦ by rw [numTaylorCoeff_def, fwdDiff_iter_eq_sum]]
  refine (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
    (hψ_cont.comp (continuous_snd.add continuous_const).continuousOn fun p hp ↦ ?_))).mul
      (continuous_fst.pow κ).continuousOn
  rcases hA with rfl | rfl; · simp
  simp only [upsilon_preimage_Ioi_neg_one, mem_prod, mem_univ, true_and, mem_Ioi] at hp ⊢
  have hh : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j)
    (div_nonneg (sub_nonneg.mpr (hε n).2.le) (by positivity))
  dsimp only [Pi.add_apply]; linarith

/-- Joint continuity of $(z, b') \mapsto \mathbb{S}_{1/M}^{\boldsymbol{\epsilon}}(\Psi)(z, b')$
on $\mathbb{C} \times \Upsilon^{-1}(A)$. -/
theorem continuousOn_numTaylorSeries.{u} {A : Set ℝ} (hA : A = univ ∨ A = Ioi (-1))
    {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ) {M : ℕ} (hM : 1 ≤ M)
    {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    ContinuousOn (fun p : ℂ × ℝ ↦ numTaylorSeries M ε (ψ ∘ upsilon) p.1 p.2)
      (univ ×ˢ (upsilon ⁻¹' A)) := by
  have hB_open : IsOpen (upsilon ⁻¹' A) := by
    rcases hA with rfl | rfl <;> simp [isOpen_univ, isOpen_Ioi]
  rw [show (fun p : ℂ × ℝ ↦ numTaylorSeries M ε (ψ ∘ upsilon) p.1 p.2) = fun p ↦
    ∑' κ : ℕ, numTaylorCoeff ε (M * κ - 1) κ (ψ ∘ upsilon) p.2 * p.1 ^ κ from
      funext fun p ↦ numTaylorSeries_def M ε (ψ ∘ upsilon) p.1 p.2]
  intro p hp; obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hB_open p.2 hp.2
  have hKB_sub : closedBall p.2 (r₀ / 2) ⊆ upsilon ⁻¹' A :=
    fun _ hx ↦ hr₀_sub (lt_of_le_of_lt hx (half_lt_self hr₀_pos))
  obtain ⟨maj, _, _, hmaj_sum, _, hmaj_bd⟩ := exists_uniform_numTaylorSeries_majorant.{u} hA hψ
    hM (fun _ ↦ hε.1) (tendstoUniformlyOn_const_unit.{u} hε.2) (isCompact_closedBall p.1 1)
    hKB_sub (isCompact_closedBall p.2 (r₀ / 2)) ⟨p.2, mem_closedBall_self (half_pos hr₀_pos).le⟩
  exact ((continuousOn_tsum (fun κ ↦ (continuousOn_numTaylorSeries_term hA
    ((isRegularSupershift_iff_bernsteinTaylorPoly.{u} hA).mp hψ).1 hε.1 κ).mono
    (prod_mono (subset_univ _) hKB_sub)) hmaj_sum fun κ _ hq ↦ hmaj_bd PUnit.unit _ hq.1 _
      hq.2 κ).continuousAt (prod_mem_nhds (closedBall_mem_nhds p.1 zero_lt_one)
        (closedBall_mem_nhds p.2 (half_pos hr₀_pos)))).continuousWithinAt

/-- **Proposition 3.3**: for regular $\mathbb{C}$-supershift $\psi$
on $A \in \{\mathbb{R}, (-1, \infty)\}$, $M \ge 1$, and uniformly null family
$\{\boldsymbol{\epsilon}_{\iota'}\}$, each
$(z, b') \mapsto \mathbb{S}_{1/M}^{\boldsymbol{\epsilon}_{\iota'}}(\Psi)(z, b')$ is continuous on
$\mathbb{C} \times \Upsilon^{-1}(A)$, holomorphic in $z$, and uniformly bounded on compact
$K_{\mathbb{C}} \times K_B \subseteq \mathbb{C} \times \Upsilon^{-1}(A)$. -/
theorem numTaylorSeries_uniform_bounded_and_holomorphic.{u} {A : Set ℝ}
    (hA : A = univ ∨ A = Ioi (-1)) {ψ : ℝ → ℂ} (hψ : IsRegularSupershift.{u} A ψ)
    {M : ℕ} (hM : 1 ≤ M) {ι : Type u} {ε : ι → ℕ → ℝ} (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {KC : Set ℂ} (hKC : IsCompact KC) {KB : Set ℝ} (hKB_sub : KB ⊆ upsilon ⁻¹' A)
    (hKB : IsCompact KB) :
    (∀ i, ContinuousOn (fun p : ℂ × ℝ ↦ numTaylorSeries M (ε i) (ψ ∘ upsilon) p.1 p.2)
      (univ ×ˢ (upsilon ⁻¹' A))) ∧
    (∀ i (b' : ℝ), b' ∈ upsilon ⁻¹' A →
      Differentiable ℂ (fun z : ℂ ↦ numTaylorSeries M (ε i) (ψ ∘ upsilon) z b')) ∧
    ∃ C > 0, ∀ i, ∀ z ∈ KC, ∀ b' ∈ KB,
      ‖numTaylorSeries M (ε i) (ψ ∘ upsilon) z b'‖ ≤ C := by
  have hnull := isNullOffsetSeq_of_uniform hε_mem hε_unif
  refine ⟨fun i ↦ continuousOn_numTaylorSeries.{u} hA hψ hM (hnull i),
    fun i _ hb' ↦ differentiable_numTaylorSeries.{u} hA hψ hM hb' (hnull i), ?_⟩
  rcases KB.eq_empty_or_nonempty with rfl | hKB_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ _ hb' ↦ absurd hb' (notMem_empty _)⟩
  obtain ⟨maj, C, hC_pos, hmaj_sum, hmaj_tsum, hmaj_bd⟩ :=
    exists_uniform_numTaylorSeries_majorant.{u} hA hψ hM hε_mem hε_unif hKC hKB_sub hKB hKB_ne
  refine ⟨C, hC_pos, fun i z hz b' hb' ↦ ?_⟩
  have hsum_i := summable_numTaylorSeries.{u} hA hψ hM (hKB_sub hb') (hnull i) z
  rw [numTaylorSeries_def]; exact ((norm_tsum_le_tsum_norm hsum_i.norm).trans
    (Summable.tsum_le_tsum (hmaj_bd i z hz b' hb') hsum_i.norm hmaj_sum)).trans hmaj_tsum

end Papers.arxiv_2312_05089
