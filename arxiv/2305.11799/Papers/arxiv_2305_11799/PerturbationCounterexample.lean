module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v1), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Papers.arxiv_2305_11799.PerturbationBounds

import PaperLib.Analysis.Variational.Hemivariational.ConvexBoxDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.PathConnected

/-!
# Explicit Non-Convex Perturbation Exceeding `16π²` (`arXiv:2305.11799`)

Formalizes the full Section 5 perturbation theorem
(`eventually_nonconvex_perturbedSquareOpen_exceeds_square_bound`) for arbitrary smooth boundary
perturbations `f, η`, constructs explicit smooth bump functions `f` and `η` satisfying all
Section 5 hypotheses of Corentin Léna and Jonathan Rohleder, *"Estimates for the lowest Neumann
eigenvalues of parallelograms and domains of constant width"* (`arXiv:2305.11799v1`), and proves
unconditionally (`nonconvex_perturbation_exceeds_square_bound`) that for all sufficiently small
`t < 0`, the `C^∞`-diffeomorphic, connected, bounded non-convex Lipschitz domain `Ω_t = Φ_t(Q)`
satisfies `L(Ω_t)² μ₂(Ω_t) > 16 π²`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.eventually_nonconvex_perturbedSquareOpen_exceeds_square_bound`:
  general Section 5 theorem showing that for any smooth `f, η` satisfying the Section 5 hypotheses,
  the compactly supported perturbation field `χ = boundaryPerturbField f η` vanishes near the
  corners of `Q = (0, 1)²`, and for all `t ∈ (-δ, 0)` the perturbed set `Ω_t = Φ_t(Q)` is a
  nonempty bounded connected Lipschitz (and `C^∞`-diffeomorphic to `Q`) non-convex open domain
  satisfying `16 π² < L(Ω_t)² μ₂(Ω_t)`.
* `Papers.arxiv_2305_11799.nonconvex_perturbation_exceeds_square_bound`: explicit witness of a
  smooth compactly supported vector field `χ` vanishing near the corners of `Q` such that for all
  `t ∈ (-δ, 0)`, `Ω_t = Φ_t(Q)` is a nonempty bounded connected Lipschitz non-convex domain
  `C^∞`-diffeomorphic to `Q` satisfying `16 π² < L(Ω_t)² μ₂(Ω_t)`.

## Source correspondence

Corresponds to Section 1 (`main.tex:267,314,322`) and Section 5 (`main.tex:944-1003`) of
`main.tex` (`arXiv:2305.11799v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real Topology

section PerturbationFieldAndGeometry

private theorem eq_zero_of_notMem_tsupport_pc {g : ℝ → ℝ} {x : ℝ} (hx : x ∉ tsupport g) :
    g x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (subset_tsupport g h)

private theorem exists_rf_of_tsupport_subset_Ioo {f : ℝ → ℝ} (hfsupp : tsupport f ⊆ Ioo 0 1) :
    ∃ r_f : ℝ, 0 < r_f ∧ r_f < 1 / 4 ∧ ∀ x : ℝ, x ≤ r_f ∨ 1 - r_f ≤ x → f x = 0 := by
  have h0_not : (0 : ℝ) ∉ tsupport f := fun h ↦ lt_irrefl _ (hfsupp h).1
  have h1_not : (1 : ℝ) ∉ tsupport f := fun h ↦ lt_irrefl _ (hfsupp h).2
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport (f := f)).isOpen_compl
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_not
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen 1 h1_not
  refine ⟨min (r₁ / 2) (min (r₂ / 2) (1 / 8)), by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num), fun x hx ↦ ?_⟩
  rcases hx with hx_le | hx_ge
  · by_cases hx0 : x ≤ 0
    · exact eq_zero_of_notMem_tsupport_pc fun h ↦ by linarith [(hfsupp h).1]
    · have hmem : x ∈ Metric.ball (0 : ℝ) r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (not_le.mp hx0)]
        exact lt_of_le_of_lt hx_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
      exact eq_zero_of_notMem_tsupport_pc (hr₁_sub hmem)
  · by_cases hx1 : 1 ≤ x
    · exact eq_zero_of_notMem_tsupport_pc fun h ↦ by linarith [(hfsupp h).2]
    · have hmem : x ∈ Metric.ball (1 : ℝ) r₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (not_le.mp hx1))]
        have hrf : min (r₁ / 2) (min (r₂ / 2) (1 / 8)) ≤ r₂ / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith [half_lt_self hr₂_pos]
      exact eq_zero_of_notMem_tsupport_pc (hr₂_sub hmem)

private theorem contDiff_boundaryPerturbField {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (boundaryPerturbField f η) := by
  have hp0 : ContDiff ℝ ∞ (fun p : E2 ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : E2 ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hvec : boundaryPerturbField f η =
      fun p : E2 ↦ (-f (p 0) * η (p 1)) • (EuclideanSpace.single 1 1 : E2) := by
    ext p i; fin_cases i <;> simp [boundaryPerturbField_apply]
  rw [hvec]
  exact (((hf.comp hp0).neg.mul (hη.comp hp1)).smul contDiff_const)

private theorem hasCompactSupport_boundaryPerturbField {f η : ℝ → ℝ}
    (hfsupp : tsupport f ⊆ Ioo 0 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    HasCompactSupport (boundaryPerturbField f η) := by
  let K : Set E2 :=
    (fun p : E2 ↦ p 0) ⁻¹' Icc 0 1 ∩ (fun p : E2 ↦ p 1) ⁻¹' Icc (-1 / 2) (1 / 2)
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hK_bdd : IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun p hp ↦ ?_⟩
    have hp0 : |p 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
    have hp1 : |p 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
    have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [sq_abs (p 0), sq_abs (p 1), abs_nonneg (p 0), abs_nonneg (p 1)]
    exact (sq_le_sq₀ (norm_nonneg p) (by norm_num)).mp hsq
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hsupp_K : Function.support (boundaryPerturbField f η) ⊆ K := fun p hp ↦ by
    by_contra hpK
    simp only [K, mem_inter_iff, mem_preimage, not_and] at hpK
    by_cases hp0 : p 0 ∈ Icc (0 : ℝ) 1
    · have hp1 : p 1 ∉ Icc (-1 / 2 : ℝ) (1 / 2) := hpK hp0
      have hηp : η (p 1) = 0 :=
        eq_zero_of_notMem_tsupport_pc fun h ↦ hp1 (Ioo_subset_Icc_self (hηsupp h))
      apply hp
      ext i; fin_cases i <;> simp [boundaryPerturbField_apply, hηp]
    · have hfp : f (p 0) = 0 :=
        eq_zero_of_notMem_tsupport_pc fun h ↦ hp0 (Ioo_subset_Icc_self (hfsupp h))
      apply hp
      ext i; fin_cases i <;> simp [boundaryPerturbField_apply, hfp]
  exact HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_K

private theorem boundaryPerturbField_zero_near_corners {f η : ℝ → ℝ} {r_f : ℝ}
    (hf_end : ∀ x : ℝ, x ≤ r_f ∨ 1 - r_f ≤ x → f x = 0) :
    ∀ c ∈ ({!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]} : Set E2),
      ∀ p ∈ Metric.ball c r_f, boundaryPerturbField f η p = 0 := by
  intro c hc p hp
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have hp0 : |p 0 - c 0| < r_f :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) (0 : Fin 2)) hp
  have hfp : f (p 0) = 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · apply hf_end; left
      simp only [Matrix.cons_val_zero, sub_zero] at hp0
      exact (abs_lt.mp hp0).2.le
    · apply hf_end; left
      simp only [Matrix.cons_val_zero, sub_zero] at hp0
      exact (abs_lt.mp hp0).2.le
    · apply hf_end; right
      simp only [Matrix.cons_val_zero] at hp0
      linarith [(abs_lt.mp hp0).1]
    · apply hf_end; right
      simp only [Matrix.cons_val_zero] at hp0
      linarith [(abs_lt.mp hp0).1]
  ext i; fin_cases i <;> simp [boundaryPerturbField_apply, hfp]

private theorem norm_boundaryPerturbField_le {f η : ℝ → ℝ} {Mf Mη : ℝ} (hMf_nn : 0 ≤ Mf)
    (hMf : ∀ x : ℝ, |f x| ≤ Mf) (hMη : ∀ y : ℝ, |η y| ≤ Mη) (p : E2) :
    ‖boundaryPerturbField f η p‖ ≤ Mf * Mη := by
  have hsq : ‖boundaryPerturbField f η p‖ ^ 2 = (f (p 0) * η (p 1)) ^ 2 := by
    rw [boundaryPerturbField_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm : ‖boundaryPerturbField f η p‖ = |f (p 0) * η (p 1)| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), hsq, sq_abs]
  rw [hnorm, abs_mul]
  exact mul_le_mul (hMf (p 0)) (hMη (p 1)) (abs_nonneg _) hMf_nn

private theorem frontier_inter_eq_of_inter_eq {X : Type*} [TopologicalSpace X]
    {A B U : Set X} (hU : IsOpen U) (hAB : A ∩ U = B ∩ U) :
    frontier A ∩ U = frontier B ∩ U := by
  have hcl (S : Set X) : closure S ∩ U = closure (S ∩ U) ∩ U := by
    ext x
    refine ⟨fun ⟨hxS, hxU⟩ ↦ ⟨?_, hxU⟩,
      fun ⟨hxSU, hxU⟩ ↦ ⟨closure_mono inter_subset_left hxSU, hxU⟩⟩
    rw [_root_.mem_closure_iff]
    intro V hV hxV
    obtain ⟨y, hyVU, hyS⟩ := _root_.mem_closure_iff.mp hxS (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
    exact ⟨y, hyVU.1, hyS, hyVU.2⟩
  have hint (S : Set X) : interior S ∩ U = interior (S ∩ U) ∩ U := by
    rw [interior_inter, hU.interior_eq, inter_assoc, inter_self]
  ext x
  refine ⟨fun ⟨⟨hxcl, hxint⟩, hxU⟩ ↦ ?_, fun ⟨⟨hxcl, hxint⟩, hxU⟩ ↦ ?_⟩
  · have hxcl' : x ∈ closure B ∩ U := by
      rw [hcl B, ← hAB, ← hcl A]; exact ⟨hxcl, hxU⟩
    have hxint' : x ∉ interior B := fun h ↦ by
      have hm : x ∈ interior A ∩ U := by
        rw [hint A, hAB, ← hint B]; exact ⟨h, hxU⟩
      exact hxint hm.1
    exact ⟨⟨hxcl'.1, hxint'⟩, hxU⟩
  · have hxcl' : x ∈ closure A ∩ U := by
      rw [hcl A, hAB, ← hcl B]; exact ⟨hxcl, hxU⟩
    have hxint' : x ∉ interior A := fun h ↦ by
      have hm : x ∈ interior B ∩ U := by
        rw [hint B, ← hAB, ← hint A]; exact ⟨h, hxU⟩
      exact hxint hm.1
    exact ⟨⟨hxcl'.1, hxint'⟩, hxU⟩

private theorem matchesCylinder_mono {n : ℕ} {C : MeasureTheory.BoundaryGraphChart n}
    {r₀ M' r₁ M₁ : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.MatchesCylinder r₁ M₁ S)
    (hsub : MeasureTheory.boundaryCylinder n r₀ M' ⊆ MeasureTheory.boundaryCylinder n r₁ M₁) :
    C.MatchesCylinder r₀ M' S := by
  rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff] at hC ⊢
  refine ⟨?_, ?_⟩
  · calc C.toCoord '' S ∩ MeasureTheory.boundaryCylinder n r₀ M'
        = (C.toCoord '' S ∩ MeasureTheory.boundaryCylinder n r₁ M₁) ∩
            MeasureTheory.boundaryCylinder n r₀ M' := by
          rw [inter_assoc, inter_eq_right.mpr hsub]
      _ = {y | y ∈ MeasureTheory.boundaryCylinder n r₁ M₁ ∧
            C.profile (MeasureTheory.tangentialCoord y) < MeasureTheory.verticalCoord y} ∩
            MeasureTheory.boundaryCylinder n r₀ M' := by rw [hC.1]
      _ = _ := by
          ext y; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨⟨_, h⟩, hy⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨⟨hsub hy, h⟩, hy⟩⟩
  · calc C.toCoord '' frontier S ∩ MeasureTheory.boundaryCylinder n r₀ M'
        = (C.toCoord '' frontier S ∩ MeasureTheory.boundaryCylinder n r₁ M₁) ∩
            MeasureTheory.boundaryCylinder n r₀ M' := by
          rw [inter_assoc, inter_eq_right.mpr hsub]
      _ = {y | y ∈ MeasureTheory.boundaryCylinder n r₁ M₁ ∧
            MeasureTheory.verticalCoord y = C.profile (MeasureTheory.tangentialCoord y)} ∩
            MeasureTheory.boundaryCylinder n r₀ M' := by rw [hC.2]
      _ = _ := by
          ext y; simp only [mem_inter_iff, mem_ofPred_eq]
          exact ⟨fun ⟨⟨_, h⟩, hy⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨⟨hsub hy, h⟩, hy⟩⟩

private theorem closure_perturbedSlab_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (ht_f : ∀ x : ℝ, -t * f x < 1 / 4) {Ω : Opens E2}
    (hΩ_eq : (Ω : Set E2) = { p : E2 | 0 < p 0 ∧ p 0 < 1 ∧ -t * f (p 0) < p 1 ∧ p 1 < 1 }) :
    closure (Ω : Set E2) = { p : E2 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ -t * f (p 0) ≤ p 1 ∧ p 1 ≤ 1 } := by
  let clΩ : Set E2 := { p : E2 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ -t * f (p 0) ≤ p 1 ∧ p 1 ≤ 1 }
  have hp0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcl_closed : IsClosed clΩ := by
    have hset : clΩ =
        ((fun p : E2 ↦ p 0) ⁻¹' Ici 0) ∩ ((fun p : E2 ↦ p 0) ⁻¹' Iic 1) ∩
          ((fun p : E2 ↦ p 1 - (-t * f (p 0))) ⁻¹' Ici 0) ∩
          ((fun p : E2 ↦ p 1) ⁻¹' Iic 1) := by
      ext p
      simp only [clΩ, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, sub_nonneg, mem_ofPred_eq]
      tauto
    rw [hset]
    exact (((isClosed_Ici.preimage hp0).inter (isClosed_Iic.preimage hp0)).inter
      (isClosed_Ici.preimage (hp1.sub (continuous_const.mul (hf.continuous.comp hp0))))).inter
      (isClosed_Iic.preimage hp1)
  refine subset_antisymm ?_ ?_
  · refine closure_minimal (fun p hp ↦ ?_) hcl_closed
    rw [hΩ_eq] at hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  · intro p hp
    have hw : 0 < 1 - (-t * f (p 0)) := by linarith [ht_f (p 0)]
    let θ : ℝ := (p 1 - (-t * f (p 0))) / (1 - (-t * f (p 0)))
    have hθ : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hp.2.2.1) hw.le, (div_le_one hw).mpr (by linarith [hp.2.2.2])⟩
    let γ : ℝ → E2 := fun s ↦
      let xs := (1 - s) * p 0 + s * (1 / 2)
      let θs := (1 - s) * θ + s * (1 / 2)
      ((1 - s) * p 0 + s * (1 / 2)) • (EuclideanSpace.single 0 1 : E2) +
        ((1 - θs) * (-t * f xs) + θs) • (EuclideanSpace.single 1 1 : E2)
    have hγ_cont : Continuous γ := by
      have hf_cont : Continuous f := hf.continuous
      fun_prop
    have hsub : γ '' Ioo (0 : ℝ) 1 ⊆ (Ω : Set E2) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [hΩ_eq]
      have h0 : (γ s) 0 = (1 - s) * p 0 + s * (1 / 2) := by
        simp [γ]
      have h1 : (γ s) 1 = (1 - ((1 - s) * θ + s * (1 / 2))) *
          (-t * f ((1 - s) * p 0 + s * (1 / 2))) + ((1 - s) * θ + s * (1 / 2)) := by
        simp [γ]
      have hxs : (γ s) 0 ∈ Ioo (0 : ℝ) 1 := by
        rw [h0]; exact ⟨by nlinarith [hp.1, hs.1, hs.2], by nlinarith [hp.2.1, hs.1, hs.2]⟩
      have hθs : (1 - s) * θ + s * (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hθ.1, hs.1, hs.2], by nlinarith [hθ.2, hs.1, hs.2]⟩
      have htf : -t * f ((γ s) 0) < 1 := by linarith [ht_f ((γ s) 0)]
      refine ⟨hxs.1, hxs.2, ?_, ?_⟩
      · rw [h1, ← h0]; nlinarith [hθs.1]
      · rw [h1, ← h0]; nlinarith [hθs.2]
    have hγ0 : γ 0 = p := by
      ext i; fin_cases i
      · simp [γ]
      · simp only [γ, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have he0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 1 = 0 := by simp
        have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) 1 = 1 := by simp
        have hx0 : (1 - (0 : ℝ)) * p 0 + 0 * (1 / 2) = p 0 := by ring
        have hθ0 : (1 - (0 : ℝ)) * θ + 0 * (1 / 2) = θ := by ring
        rw [he0, he1, hx0, hθ0]
        have hθ_mul : θ * (1 - (-t * f (p 0))) = p 1 - (-t * f (p 0)) := by
          dsimp only [θ]; exact div_mul_cancel₀ _ hw.ne'
        linarith
    have h0_mem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    exact hγ0 ▸ closure_mono hsub
      (image_closure_subset_closure_image hγ_cont ⟨0, h0_mem, rfl⟩)

private theorem isBoundedLipschitzDomain_perturbedSlab {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    {Mf' t r_f : ℝ} (hMf' : ∀ x : ℝ, |deriv f x| ≤ Mf')
    (hr_f_pos : 0 < r_f) (hr_f_lt : r_f < 1 / 4)
    (hf_end : ∀ x : ℝ, x ≤ r_f ∨ 1 - r_f ≤ x → f x = 0)
    (ht_neg : t < 0) (ht_f : ∀ x : ℝ, -t * f x < 1 / 4) (ht_lip : |t| * Mf' ≤ 1)
    {Ω : Opens E2}
    (hΩ_eq : (Ω : Set E2) = { p : E2 | 0 < p 0 ∧ p 0 < 1 ∧ -t * f (p 0) < p 1 ∧ p 1 < 1 })
    (hΩ_bdd : IsBounded (Ω : Set E2)) :
    MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E2) := by
  have hf_nonneg_all : ∀ x : ℝ, 0 ≤ -t * f x := fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact mul_nonneg (by linarith) (hnn x (Ioo_subset_Icc_self hx))
    · have hfx : f x = 0 := eq_zero_of_notMem_tsupport_pc fun h ↦ hx (hfsupp h)
      simp [hfx]
  have hsq_lip := PaperLib.Variational.Hemivariational.isBoundedLipschitzDomain_of_convex
    (by omega : 0 < 2) convex_unitSquareOpen unitSquareOpen.isOpen isBounded_unitSquareOpen
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hsq_lip with ⟨_, r_sq, M_sq, hLip_sq⟩
  rcases MeasureTheory.hasLipschitzBoundary_iff.mp hLip_sq with
    ⟨_, hr_sq, hM_sq, _, hcharts_sq⟩
  let M' : ℝ := max M_sq 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_sq_le : M_sq ≤ M' := le_max_left _ _
  have h1_le_M' : 1 ≤ M' := le_max_right _ _
  let r₀ : ℝ :=
    min r_sq (min ((2 * M_sq + 2) * r_sq / (2 * M' + 2)) ((r_f / 4) / (2 * M' + 3)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min hr_sq (lt_min (div_pos (by positivity) (by positivity))
      (div_pos (by positivity) (by positivity)))
  have hcyl_sub : MeasureTheory.boundaryCylinder 2 r₀ M' ⊆
      MeasureTheory.boundaryCylinder 2 r_sq M_sq := fun y hy ↦ by
    rw [MeasureTheory.mem_boundaryCylinder] at hy ⊢
    refine ⟨hy.1.trans_le (min_le_left _ _), ?_⟩
    have hr₀_le : r₀ ≤ (2 * M_sq + 2) * r_sq / (2 * M' + 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : (2 * M' + 2) * r₀ ≤ (2 * M_sq + 2) * r_sq := by
      rw [le_div_iff₀ (by positivity)] at hr₀_le; linarith
    exact hy.2.trans_le hmul
  have hcyl_norm : ∀ y ∈ MeasureTheory.boundaryCylinder 2 r₀ M', ‖y‖ < r_f / 4 := fun y hy ↦ by
    rw [MeasureTheory.mem_boundaryCylinder] at hy
    have hsq := MeasureTheory.norm_sq_euclideanSplitJoin (by omega : 0 < 2)
      (MeasureTheory.tangentialCoord y) (MeasureTheory.verticalCoord y)
    rw [MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hle : ‖y‖ ≤ ‖MeasureTheory.tangentialCoord y‖ + |MeasureTheory.verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq]
      nlinarith [norm_nonneg (MeasureTheory.tangentialCoord y),
        abs_nonneg (MeasureTheory.verticalCoord y), sq_abs (MeasureTheory.verticalCoord y)]
    have hr₀_le : r₀ ≤ (r_f / 4) / (2 * M' + 3) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : (2 * M' + 3) * r₀ ≤ r_f / 4 := by
      rw [le_div_iff₀ (by positivity)] at hr₀_le; linarith
    linarith [hy.1, hy.2]
  have hcl := closure_perturbedSlab_eq hf ht_f hΩ_eq
  refine MeasureTheory.isBoundedLipschitzDomain_iff.mpr
    ⟨hΩ_bdd, r₀, M', MeasureTheory.hasLipschitzBoundary_iff.mpr
      ⟨by omega, hr₀_pos, hM'_pos, Ω.isOpen, fun z hz ↦ ?_⟩⟩
  by_cases hcase : z 0 ≤ r_f / 2 ∨ 1 - r_f / 2 ≤ z 0 ∨ 1 / 2 ≤ z 1
  · let U : Set E2 := Metric.ball z (r_f / 4)
    have hinter : (Ω : Set E2) ∩ U = (unitSquareOpen : Set E2) ∩ U := by
      ext p
      refine ⟨fun ⟨hpΩ, hpU⟩ ↦ ⟨?_, hpU⟩, fun ⟨hpQ, hpU⟩ ↦ ⟨?_, hpU⟩⟩
      · rw [hΩ_eq] at hpΩ
        rw [squareOpen_def]
        exact ⟨hpΩ.1, hpΩ.2.1, lt_of_le_of_lt (hf_nonneg_all (p 0)) hpΩ.2.2.1, hpΩ.2.2.2⟩
      · rw [squareOpen_def] at hpQ
        rw [hΩ_eq]
        rw [Metric.mem_ball, dist_eq_norm] at hpU
        have hp0 : |p 0 - z 0| < r_f / 4 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - z) (0 : Fin 2)) hpU
        have hp1 : |p 1 - z 1| < r_f / 4 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - z) (1 : Fin 2)) hpU
        refine ⟨hpQ.1, hpQ.2.1, ?_, hpQ.2.2.2⟩
        rcases hcase with hz0 | hz0 | hz1
        · have hfp0 : f (p 0) = 0 := hf_end (p 0) (Or.inl (by linarith [(abs_lt.mp hp0).2]))
          simp [hfp0, hpQ.2.2.1]
        · have hfp0 : f (p 0) = 0 := hf_end (p 0) (Or.inr (by linarith [(abs_lt.mp hp0).1]))
          simp [hfp0, hpQ.2.2.1]
        · have hp1_gt : 1 / 4 < p 1 := by linarith [(abs_lt.mp hp1).1]
          exact (ht_f (p 0)).trans hp1_gt
    have hfr_inter : frontier (Ω : Set E2) ∩ U = frontier (unitSquareOpen : Set E2) ∩ U :=
      frontier_inter_eq_of_inter_eq isOpen_ball hinter
    have hz_sq : z ∈ frontier (unitSquareOpen : Set E2) := by
      have hm : z ∈ frontier (Ω : Set E2) ∩ U := ⟨hz, Metric.mem_ball_self (by positivity)⟩
      rw [hfr_inter] at hm; exact hm.1
    obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts_sq z hz_sq
    have hmatch0 := matchesCylinder_mono hmatch hcyl_sub
    rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff] at hmatch0
    refine ⟨C, hcent, h0, fun a b ↦
      (hlip a b).trans (mul_le_mul_of_nonneg_right hM_sq_le (norm_nonneg _)), ?_⟩
    rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]
    have hfrom_U : ∀ y ∈ MeasureTheory.boundaryCylinder 2 r₀ M', C.fromCoord y ∈ U := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, C.fromCoord_apply, hcent, add_sub_cancel_left,
        C.rotation.symm.norm_map]
      exact hcyl_norm y hy
    refine ⟨?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hyΩ, hy_cyl⟩
        have hyQ : C.fromCoord y ∈ (unitSquareOpen : Set E2) := by
          have hm : C.fromCoord y ∈ (Ω : Set E2) ∩ U := ⟨hyΩ, hfrom_U y hy_cyl⟩
          rw [hinter] at hm; exact hm.1
        have hm' : y ∈ C.toCoord '' (unitSquareOpen : Set E2) ∩
            MeasureTheory.boundaryCylinder 2 r₀ M' :=
          ⟨C.mem_image_toCoord.mpr hyQ, hy_cyl⟩
        rw [hmatch0.1, mem_ofPred_eq] at hm'
        exact ⟨hy_cyl, hm'.2⟩
      · rintro ⟨hy_cyl, hlt⟩
        have hm' : y ∈ C.toCoord '' (unitSquareOpen : Set E2) ∩
            MeasureTheory.boundaryCylinder 2 r₀ M' := by
          rw [hmatch0.1, mem_ofPred_eq]; exact ⟨hy_cyl, hlt⟩
        have hyQ : C.fromCoord y ∈ (unitSquareOpen : Set E2) :=
          C.mem_image_toCoord.mp hm'.1
        have hm : C.fromCoord y ∈ (unitSquareOpen : Set E2) ∩ U := ⟨hyQ, hfrom_U y hy_cyl⟩
        rw [← hinter] at hm
        exact ⟨hm.1, hy_cyl⟩
    · ext y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      constructor
      · rintro ⟨hyfr, hy_cyl⟩
        have hyfrQ : C.fromCoord y ∈ frontier (unitSquareOpen : Set E2) := by
          have hm : C.fromCoord y ∈ frontier (Ω : Set E2) ∩ U := ⟨hyfr, hfrom_U y hy_cyl⟩
          rw [hfr_inter] at hm; exact hm.1
        have hm' : y ∈ C.toCoord '' frontier (unitSquareOpen : Set E2) ∩
            MeasureTheory.boundaryCylinder 2 r₀ M' :=
          ⟨C.mem_image_toCoord.mpr hyfrQ, hy_cyl⟩
        rw [hmatch0.2, mem_ofPred_eq] at hm'
        exact ⟨hy_cyl, hm'.2⟩
      · rintro ⟨hy_cyl, heq⟩
        have hm' : y ∈ C.toCoord '' frontier (unitSquareOpen : Set E2) ∩
            MeasureTheory.boundaryCylinder 2 r₀ M' := by
          rw [hmatch0.2, mem_ofPred_eq]; exact ⟨hy_cyl, heq⟩
        have hyfrQ : C.fromCoord y ∈ frontier (unitSquareOpen : Set E2) :=
          C.mem_image_toCoord.mp hm'.1
        have hm : C.fromCoord y ∈ frontier (unitSquareOpen : Set E2) ∩ U :=
          ⟨hyfrQ, hfrom_U y hy_cyl⟩
        rw [← hfr_inter] at hm
        exact ⟨hm.1, hy_cyl⟩
  · push Not at hcase
    rcases hcase with ⟨hz0_lo, hz0_hi, hz1_hi⟩
    have hz_mem : z ∈ closure (Ω : Set E2) ∧ z ∉ (Ω : Set E2) := by
      simpa only [Ω.isOpen.frontier_eq, Set.mem_sdiff] using hz
    rw [hcl] at hz_mem
    have hz1_eq : z 1 = -t * f (z 0) := by
      have hz_le : -t * f (z 0) ≤ z 1 := hz_mem.1.2.2.1
      by_contra hne
      have hz_lt : -t * f (z 0) < z 1 := lt_of_le_of_ne hz_le (Ne.symm hne)
      apply hz_mem.2
      rw [hΩ_eq]
      exact ⟨by linarith, by linarith, hz_lt, by linarith⟩
    let C : MeasureTheory.BoundaryGraphChart 2 :=
      ⟨z, LinearIsometryEquiv.refl ℝ E2, fun y' ↦ -t * f (z 0 + y' 0) - z 1⟩
    refine ⟨C, rfl, by simp [C, hz1_eq], fun a b ↦ ?_, ?_⟩
    · have hf_diff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ f x := fun x _ ↦
        (hf.differentiable (by simp)).differentiableAt
      have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le hf_diff
        (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hMf' x) (mem_univ (z 0 + b 0))
        (mem_univ (z 0 + a 0))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hcoord : |a 0 - b 0| ≤ ‖a - b‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) (0 : Fin 1)
      have hprof_sub : C.profile a - C.profile b = -t * (f (z 0 + a 0) - f (z 0 + b 0)) := by
        dsimp only [C]; ring
      rw [hprof_sub, abs_mul, abs_neg]
      calc |t| * |f (z 0 + a 0) - f (z 0 + b 0)|
          ≤ |t| * (Mf' * |(z 0 + a 0) - (z 0 + b 0)|) :=
            mul_le_mul_of_nonneg_left hmv (abs_nonneg t)
        _ = (|t| * Mf') * |a 0 - b 0| := by ring_nf
        _ ≤ 1 * ‖a - b‖ := mul_le_mul ht_lip hcoord (abs_nonneg _) zero_le_one
        _ ≤ M' * ‖a - b‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_M' (norm_nonneg _)
    · rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]
      have hfrom_y : ∀ y : E2, C.fromCoord y = z + y := fun y ↦ by
        rw [C.fromCoord_apply]; dsimp only [C]; rfl
      have htang : ∀ y : E2, (MeasureTheory.tangentialCoord y) 0 = y 0 := fun y ↦
        (MeasureTheory.tangentialCoord_apply y 0).trans rfl
      have hvert : ∀ y : E2, MeasureTheory.verticalCoord y = y 1 := fun y ↦
        (MeasureTheory.verticalCoord_apply_of_pos (by omega : 0 < 2) y).trans rfl
      have hprof_eq : ∀ y : E2,
          C.profile (MeasureTheory.tangentialCoord y) = -t * f (z 0 + y 0) - z 1 := fun y ↦ by
        dsimp only [C]; rw [htang]
      have hz0 : ∀ y : E2, (z + y) 0 = z 0 + y 0 := fun _ ↦ rfl
      have hz1 : ∀ y : E2, (z + y) 1 = z 1 + y 1 := fun _ ↦ rfl
      have hcoords : ∀ y ∈ MeasureTheory.boundaryCylinder 2 r₀ M',
          0 < z 0 + y 0 ∧ z 0 + y 0 < 1 ∧ z 1 + y 1 < 1 := by
        intro y hy
        have hyn := hcyl_norm y hy
        have hy0 : |y 0| < r_f / 4 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 2)) hyn
        have hy1 : |y 1| < r_f / 4 := lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (1 : Fin 2)) hyn
        obtain ⟨_, _⟩ := abs_lt.mp hy0
        obtain ⟨_, _⟩ := abs_lt.mp hy1
        exact ⟨by linarith, by linarith, by linarith⟩
      refine ⟨?_, ?_⟩
      · ext y
        simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyΩ, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, hlt⟩ ↦ ⟨?_, hy_cyl⟩⟩
        · rw [hfrom_y, hΩ_eq] at hyΩ
          simp only [mem_ofPred_eq, hz0, hz1] at hyΩ
          rw [hprof_eq, hvert]
          linarith [hyΩ.2.2.1]
        · obtain ⟨hc0, hc0', hc1⟩ := hcoords y hy_cyl
          rw [hprof_eq, hvert] at hlt
          rw [hfrom_y, hΩ_eq]
          simp only [mem_ofPred_eq, hz0, hz1]
          exact ⟨hc0, hc0', by linarith, hc1⟩
      · ext y
        simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
        refine ⟨fun ⟨hyfr, hy_cyl⟩ ↦ ⟨hy_cyl, ?_⟩, fun ⟨hy_cyl, heq⟩ ↦ ⟨?_, hy_cyl⟩⟩
        · obtain ⟨hc0, hc0', hc1⟩ := hcoords y hy_cyl
          rw [Ω.isOpen.frontier_eq, Set.mem_sdiff, hcl, hfrom_y, hΩ_eq] at hyfr
          simp only [mem_ofPred_eq, hz0, hz1] at hyfr
          have hnot : ¬ (-t * f (z 0 + y 0) < z 1 + y 1) := fun hlt ↦
            hyfr.2 ⟨hc0, hc0', hlt, hc1⟩
          rw [hprof_eq, hvert]
          linarith [hyfr.1.2.2.1]
        · obtain ⟨hc0, hc0', hc1⟩ := hcoords y hy_cyl
          rw [hprof_eq, hvert] at heq
          rw [Ω.isOpen.frontier_eq, Set.mem_sdiff, hcl, hfrom_y, hΩ_eq]
          simp only [mem_ofPred_eq, hz0, hz1]
          exact ⟨⟨hc0.le, hc0'.le, by linarith, hc1.le⟩, fun hmem ↦ by linarith [hmem.2.2.1]⟩

private theorem not_convex_perturbedSlab {f : ℝ → ℝ}
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0)
    {r_f t : ℝ} (hr_f_pos : 0 < r_f)
    (hf_end : ∀ x : ℝ, x ≤ r_f ∨ 1 - r_f ≤ x → f x = 0)
    (ht_neg : t < 0) (ht_f : ∀ x : ℝ, -t * f x < 1 / 4)
    {Ω : Opens E2}
    (hΩ_eq : (Ω : Set E2) = { p : E2 | 0 < p 0 ∧ p 0 < 1 ∧ -t * f (p 0) < p 1 ∧ p 1 < 1 }) :
    ¬ Convex ℝ (Ω : Set E2) := by
  intro hconv
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hnn x₀ (Ioo_subset_Icc_self hx₀)) hx₀_ne.symm
  have hx₀_sub : x₀ ∈ Ioo (0 : ℝ) (1 / 4) ∪ Ioo (3 / 4) 1 := hsupp_sub (subset_tsupport f hx₀_ne)
  have hx₀_rf_lo : r_f < x₀ := by
    by_contra hle; exact hx₀_ne (hf_end x₀ (Or.inl (not_lt.mp hle)))
  have hx₀_rf_hi : x₀ < 1 - r_f := by
    by_contra hle; exact hx₀_ne (hf_end x₀ (Or.inr (not_lt.mp hle)))
  have hf_half : f (1 / 2) = 0 := by
    refine eq_zero_of_notMem_tsupport_pc fun h ↦ ?_
    rcases hsupp_sub h with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
  have hab : ∃ a b : ℝ, 0 < a ∧ a < x₀ ∧ x₀ < b ∧ b < 1 ∧ f a = 0 ∧ f b = 0 := by
    rcases hx₀_sub with ⟨_, hx1⟩ | ⟨hx0, _⟩
    · refine ⟨r_f / 2, 1 / 2, by linarith, by linarith, by linarith, by norm_num,
        hf_end (r_f / 2) (Or.inl (by linarith)), hf_half⟩
    · refine ⟨1 / 2, 1 - r_f / 2, by norm_num, by linarith, by linarith, by linarith,
        hf_half, hf_end (1 - r_f / 2) (Or.inr (by linarith))⟩
  obtain ⟨a, b, ha0, hax, hxb, hb1, hfa, hfb⟩ := hab
  let ε : ℝ := (-t * f x₀) / 2
  have htf_pos : 0 < -t * f x₀ := mul_pos (by linarith) hx₀_pos
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by dsimp only [ε]; linarith [ht_f x₀]
  let θ : ℝ := (x₀ - a) / (b - a)
  have hba_pos : 0 < b - a := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hba_pos
  have hθ_lt : θ < 1 := (div_lt_one hba_pos).mpr (by linarith)
  have hp1 : !₂[a, ε] ∈ (Ω : Set E2) := by
    rw [hΩ_eq]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hfa, mul_zero]
    exact ⟨ha0, by linarith, hε0, hε1⟩
  have hp2 : !₂[b, ε] ∈ (Ω : Set E2) := by
    rw [hΩ_eq]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hfb, mul_zero]
    exact ⟨by linarith, hb1, hε0, hε1⟩
  have hmid : (1 - θ) • !₂[a, ε] + θ • !₂[b, ε] ∈ (Ω : Set E2) :=
    hconv hp1 hp2 (by linarith) hθ_pos.le (by ring)
  have hmid_eq : (1 - θ) • !₂[a, ε] + θ • !₂[b, ε] = !₂[x₀, ε] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      dsimp only [θ]; field_simp [hba_pos.ne']; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, smul_eq_mul]
      ring
  rw [hmid_eq, hΩ_eq] at hmid
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hmid
  dsimp only [ε] at hmid; linarith [hmid.2.2.1]

end PerturbationFieldAndGeometry

section CounterexampleSection

/-- **Section 5 Perturbation Theorem** (`main.tex:267,314,322,944-1003`): for any smooth
perturbation functions `f, η` satisfying the Section 5 hypotheses, `χ(x, y) = (0, -f(x) η(y))`
is `C^∞` and compactly supported, vanishes near the corners of `Q = (0, 1)²`, and for all
sufficiently small `t < 0`, `Φ_t(x, y) = (x, y) + t χ(x, y)` is a global `C^∞`-diffeomorphism
mapping `Q` onto a nonempty bounded connected Lipschitz non-convex open domain `Ω_t` satisfying
`16 π² < L(Ω_t)² μ₂(Ω_t)`. -/
theorem eventually_nonconvex_perturbedSquareOpen_exceeds_square_bound {f η : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : tsupport f ⊆ Ioo 0 1)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1)
    (hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0)
    (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 1) (hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2)) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ContDiff ℝ ∞ (boundaryPerturbField f η) ∧
      HasCompactSupport (boundaryPerturbField f η) ∧
      (∃ r > 0, ∀ c ∈ ({!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]} : Set E2),
        ∀ p ∈ Metric.ball c r, boundaryPerturbField f η p = 0) ∧
      (∀ p : E2, ‖boundaryPerturbField f η p‖ ≤ M) ∧
      ∀ t ∈ Ioo (-δ) 0,
        let Φ : E2 → E2 := deformMap (boundaryPerturbField f η) t
        let Ω : Opens E2 := perturbedSquareOpen f η t
        (∃ Ψ : E2 → E2,
          ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
          Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ) ∧
        (Ω : Set E2) = Φ '' (unitSquareOpen : Set E2) ∧
        (Ω : Set E2).Nonempty ∧ IsBounded (Ω : Set E2) ∧ IsConnected (Ω : Set E2) ∧
        MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E2) ∧
        ¬ Convex ℝ (Ω : Set E2) ∧
        16 * Real.pi ^ 2 < planarPerimeter Ω ^ 2 * mu2 Ω := by
  obtain ⟨r_f, hr_f_pos, hr_f_lt, hf_end⟩ := exists_rf_of_tsupport_subset_Ioo hfsupp
  obtain ⟨Mf, Mf', Mη, Mη', hMf_pos, hMf'_pos, hMη_pos, hMη'_pos,
    hMf, hMf', hMη, hMη', _⟩ :=
    eventually_perturb_pullback_properties hf hfsupp hη hη0 hηsupp
  obtain ⟨δ_eq, hδ_eq_pos, hδ_eq_sub⟩ := Metric.mem_nhds_iff.mp
    (eventually_coe_perturbedSquareOpen_eq hf hfsupp hη hη0 hηsupp)
  let F : ℝ → ℝ := fun t ↦
    mu2 (perturbedSquareOpen f η t) * planarPerimeter (perturbedSquareOpen f η t) ^ 2
  obtain ⟨hF_deriv, hα_neg⟩ :=
    left_deriv_F_at_zero hf hfsupp hsym hnn hsupp_sub hne hη hη0 hηsupp
  have htend_sl : Tendsto (slope F 0) (𝓝[Iic (0 : ℝ) \ {0}] 0)
      (𝓝 (-16 * (2 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * f x))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hF_deriv
  obtain ⟨δ_sl, hδ_sl_pos, hδ_sl_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htend_sl.eventually (Iio_mem_nhds hα_neg))
  let δ : ℝ := min δ_eq (min δ_sl (min ((2 * Mf * Mη' + 1)⁻¹) (min ((4 * Mf + 1)⁻¹) (Mf'⁻¹))))
  have hδ_pos : 0 < δ :=
    lt_min hδ_eq_pos (lt_min hδ_sl_pos (lt_min (inv_pos.mpr (by positivity))
      (lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr hMf'_pos))))
  refine ⟨δ, Mf * Mη, hδ_pos, mul_pos hMf_pos hMη_pos,
    contDiff_boundaryPerturbField hf hη,
    hasCompactSupport_boundaryPerturbField hfsupp hηsupp,
    ⟨r_f, hr_f_pos, boundaryPerturbField_zero_near_corners hf_end⟩,
    norm_boundaryPerturbField_le hMf_pos.le hMf hMη, fun t ht ↦ ?_⟩
  have ht_lt0 : t < 0 := ht.2
  have ht_abs : |t| = -t := abs_of_neg ht_lt0
  have ht_lt_δ : |t| < δ := by rw [ht_abs]; linarith [ht.1]
  have ht_eq_mem : t ∈ Metric.ball (0 : ℝ) δ_eq := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht_lt_δ.trans_le (min_le_left _ _)
  obtain ⟨hcoe, hset⟩ := hδ_eq_sub ht_eq_mem
  have ht_sl_mem : t ∈ Metric.ball (0 : ℝ) δ_sl ∩ (Iic 0 \ {0}) := by
    refine ⟨?_, ht_lt0.le, ht_lt0.ne⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hslope : slope F 0 t < 0 := hδ_sl_sub ht_sl_mem
  have ht_pb : |t| * Mf * Mη' ≤ 1 / 2 := by
    have h1 : |t| < (2 * Mf * Mη' + 1)⁻¹ :=
      ht_lt_δ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : |t| * (2 * Mf * Mη' + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (by simpa [one_div] using h1)
    nlinarith [abs_nonneg t]
  have ht_Mf : |t| * Mf < 1 / 4 := by
    have h1 : |t| < (4 * Mf + 1)⁻¹ :=
      ht_lt_δ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : |t| * (4 * Mf + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (by simpa [one_div] using h1)
    nlinarith [abs_nonneg t]
  have ht_f : ∀ x : ℝ, -t * f x < 1 / 4 := fun x ↦ by
    have h1 : -t * f x ≤ |-t * f x| := le_abs_self _
    have h2 : |-t * f x| = |t| * |f x| := by rw [abs_mul, abs_neg]
    have h3 : |t| * |f x| ≤ |t| * Mf := mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg t)
    linarith
  have ht_lip : |t| * Mf' ≤ 1 := by
    have h1 : |t| < Mf'⁻¹ :=
      ht_lt_δ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    exact ((lt_div_iff₀ hMf'_pos).mp (by simpa [one_div] using h1)).le
  obtain ⟨hleft, hright, hΨ_cd, hΦ_cd, _, _, _, _, _, _⟩ :=
    perturb_bijective_properties hf hη hηsupp hMf hMf' hMη hMη' ht_pb
  have hQ_ne : (unitSquareOpen : Set E2).Nonempty :=
    ⟨!₂[1 / 2, 1 / 2], by rw [squareOpen_def]; norm_num⟩
  have hΩ_ne : (perturbedSquareOpen f η t : Set E2).Nonempty := by
    rw [hcoe]; exact hQ_ne.image _
  have hΩ_bdd : IsBounded (perturbedSquareOpen f η t : Set E2) := by
    refine isBounded_unitSquareOpen.subset fun p hp ↦ ?_
    rw [hset] at hp; rw [squareOpen_def]
    have hnn_p : 0 ≤ -t * f (p 0) :=
      mul_nonneg (by linarith) (hnn (p 0) ⟨hp.1.le, hp.2.1.le⟩)
    exact ⟨hp.1, hp.2.1, lt_of_le_of_lt hnn_p hp.2.2.1, hp.2.2.2⟩
  have hΩ_conn : IsConnected (perturbedSquareOpen f η t : Set E2) := by
    rw [hcoe]
    exact (convex_unitSquareOpen.isConnected hQ_ne).image _ hΦ_cd.continuous.continuousOn
  have hΩ_lip : MeasureTheory.IsBoundedLipschitzDomain (perturbedSquareOpen f η t : Set E2) :=
    isBoundedLipschitzDomain_perturbedSlab hf hfsupp hnn hMf' hr_f_pos hr_f_lt hf_end
      ht_lt0 ht_f ht_lip hset hΩ_bdd
  have hΩ_nconv : ¬ Convex ℝ (perturbedSquareOpen f η t : Set E2) :=
    not_convex_perturbedSlab hnn hsupp_sub hne hr_f_pos hf_end ht_lt0 ht_f hset
  have hF_gt : 16 * Real.pi ^ 2 <
      planarPerimeter (perturbedSquareOpen f η t) ^ 2 * mu2 (perturbedSquareOpen f η t) := by
    have hF0 : F 0 = 16 * Real.pi ^ 2 := by
      dsimp only [F]
      rw [perturbedSquareOpen_zero, mu2_unitSquareOpen, ← perturbedSquareOpen_zero f η,
        planarPerimeter_perturbedSquareOpen_zero]
      ring
    rw [slope_def_field, sub_zero, hF0] at hslope
    have hpos : 0 < F t - 16 * Real.pi ^ 2 := by
      have hmul := mul_pos_of_neg_of_neg hslope ht_lt0
      rwa [div_mul_cancel₀ _ ht_lt0.ne] at hmul
    dsimp only [F] at hpos
    linarith
  exact ⟨⟨perturbInv f η t, hΦ_cd, hΨ_cd, hleft, hright⟩,
    hcoe, hΩ_ne, hΩ_bdd, hΩ_conn, hΩ_lip, hΩ_nconv, hF_gt⟩

private def perturbBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

private def perturbBumpF (x : ℝ) : ℝ := perturbBump0 (x - 1 / 8) + perturbBump0 (x - 7 / 8)

private def perturbBumpEta : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private theorem contDiff_perturbBumpF : ContDiff ℝ ∞ perturbBumpF :=
  (perturbBump0.contDiff.comp (contDiff_id.sub contDiff_const)).add
    (perturbBump0.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem perturbBumpF_symm (x : ℝ) : perturbBumpF (1 - x) = perturbBumpF x := by
  dsimp only [perturbBumpF]
  have h1 : (1 - x) - 1 / 8 = -(x - 7 / 8) := by ring
  have h2 : (1 - x) - 7 / 8 = -(x - 1 / 8) := by ring
  rw [h1, h2, perturbBump0.neg, perturbBump0.neg, add_comm]

private theorem perturbBumpF_nonneg (x : ℝ) : 0 ≤ perturbBumpF x :=
  add_nonneg perturbBump0.nonneg perturbBump0.nonneg

private theorem perturbBumpF_zero_of_not_mem {x : ℝ}
    (hx1 : x ∉ Icc (1 / 16 : ℝ) (3 / 16)) (hx2 : x ∉ Icc (13 / 16 : ℝ) (15 / 16)) :
    perturbBumpF x = 0 := by
  have hd1 : perturbBump0.rOut ≤ dist (x - 1 / 8) 0 := by
    rw [Real.dist_eq, sub_zero]
    change (1 / 16 : ℝ) ≤ |x - 1 / 8|
    simp only [mem_Icc, not_and, not_le] at hx1
    rcases le_or_gt (1 / 16 : ℝ) x with hle | hlt
    · have := hx1 hle; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hd2 : perturbBump0.rOut ≤ dist (x - 7 / 8) 0 := by
    rw [Real.dist_eq, sub_zero]
    change (1 / 16 : ℝ) ≤ |x - 7 / 8|
    simp only [mem_Icc, not_and, not_le] at hx2
    rcases le_or_gt (13 / 16 : ℝ) x with hle | hlt
    · have := hx2 hle; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  dsimp only [perturbBumpF]
  rw [perturbBump0.zero_of_le_dist hd1, perturbBump0.zero_of_le_dist hd2, add_zero]

private theorem tsupport_perturbBumpF_sub :
    tsupport perturbBumpF ⊆ Ioo (0 : ℝ) (1 / 4) ∪ Ioo (3 / 4) 1 := by
  let K : Set ℝ := Icc (1 / 16 : ℝ) (3 / 16) ∪ Icc (13 / 16 : ℝ) (15 / 16)
  have hK_closed : IsClosed K := isClosed_Icc.union isClosed_Icc
  have hsupp_K : Function.support perturbBumpF ⊆ K := fun x hx ↦ by
    by_contra hxK
    simp only [K, mem_union] at hxK
    push Not at hxK
    exact hx (perturbBumpF_zero_of_not_mem hxK.1 hxK.2)
  have hK_sub : K ⊆ Ioo (0 : ℝ) (1 / 4) ∪ Ioo (3 / 4) 1 := fun x hx ↦ by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  exact (closure_minimal hsupp_K hK_closed).trans hK_sub

private theorem tsupport_perturbBumpF_Ioo : tsupport perturbBumpF ⊆ Ioo (0 : ℝ) 1 :=
  tsupport_perturbBumpF_sub.trans fun _ hx ↦ by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem perturbBumpF_at_one_eighth : perturbBumpF (1 / 8) = 1 := by
  dsimp only [perturbBumpF]
  have h1 : perturbBump0 (1 / 8 - 1 / 8) = 1 := by
    rw [sub_self]; exact perturbBump0.one_of_mem_closedBall (Metric.mem_closedBall_self
      perturbBump0.rIn_pos.le)
  have h2 : perturbBump0 (1 / 8 - 7 / 8) = 0 := perturbBump0.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; change (1 / 16 : ℝ) ≤ |1 / 8 - 7 / 8|; norm_num)
  rw [h1, h2, add_zero]

private theorem tsupport_perturbBumpEta_sub :
    tsupport (perturbBumpEta : ℝ → ℝ) ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  rw [perturbBumpEta.tsupport_eq]
  intro y hy
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
  have hy_bd : |y| ≤ (1 / 4 : ℝ) := hy
  obtain ⟨h1, h2⟩ := abs_le.mp hy_bd
  exact ⟨by linarith, by linarith⟩

/-- **Existence of a non-convex perturbation exceeding `16 π²`** (`main.tex:267,314,322,1001-1003`):
deforming `Q = (0, 1)²` along a compactly supported `C^∞` field `χ(x, y) = (0, -f(x) η(y))`
vanishing near the corners of `Q` for all sufficiently small `t < 0` yields a nonempty bounded
connected Lipschitz non-convex open domain `Ω = Φ_t(Q)` (`C^∞`-diffeomorphic to `Q`) satisfying
`L(Ω)² μ₂(Ω) > 16 π²`. -/
theorem nonconvex_perturbation_exceeds_square_bound :
    ∃ (χ : E2 → E2) (δ M : ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 < δ ∧ 0 < M ∧
      (∃ r > 0, ∀ c ∈ ({!₂[0, 0], !₂[0, 1], !₂[1, 0], !₂[1, 1]} : Set E2),
        ∀ p ∈ Metric.ball c r, χ p = 0) ∧
      (∀ p : E2, ‖χ p‖ ≤ M) ∧
      ∀ t ∈ Ioo (-δ) 0,
        let Φ : E2 → E2 := deformMap χ t
        let Ω : Opens E2 := ⟨interior (Φ '' (unitSquareOpen : Set E2)), isOpen_interior⟩
        (∃ Ψ : E2 → E2,
          ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
          Function.LeftInverse Ψ Φ ∧ Function.RightInverse Ψ Φ) ∧
        (Ω : Set E2) = Φ '' (unitSquareOpen : Set E2) ∧
        (Ω : Set E2).Nonempty ∧ IsBounded (Ω : Set E2) ∧ IsConnected (Ω : Set E2) ∧
        MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E2) ∧
        ¬ Convex ℝ (Ω : Set E2) ∧
        16 * Real.pi ^ 2 < planarPerimeter Ω ^ 2 * mu2 Ω := by
  let f : ℝ → ℝ := perturbBumpF
  let η : ℝ → ℝ := perturbBumpEta
  have hf : ContDiff ℝ ∞ f := contDiff_perturbBumpF
  have hfsupp : tsupport f ⊆ Ioo 0 1 := tsupport_perturbBumpF_Ioo
  have hsym : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x := fun x _ ↦ perturbBumpF_symm x
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x _ ↦ perturbBumpF_nonneg x
  have hsupp_sub : tsupport f ⊆ Ioo 0 (1 / 4) ∪ Ioo (3 / 4) 1 := tsupport_perturbBumpF_sub
  have hne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, f x₀ ≠ 0 :=
    ⟨1 / 8, by norm_num, by rw [show f (1 / 8) = 1 from perturbBumpF_at_one_eighth]; norm_num⟩
  have hη : ContDiff ℝ ∞ η := perturbBumpEta.contDiff
  have hη0 : η 0 = 1 :=
    perturbBumpEta.one_of_mem_closedBall (Metric.mem_closedBall_self perturbBumpEta.rIn_pos.le)
  have hηsupp : tsupport η ⊆ Ioo (-1 / 2) (1 / 2) := tsupport_perturbBumpEta_sub
  obtain ⟨δ, M, hδ, hM, hcd, hcs, hcor, hbd, hfor⟩ :=
    eventually_nonconvex_perturbedSquareOpen_exceeds_square_bound
      hf hfsupp hsym hnn hsupp_sub hne hη hη0 hηsupp
  exact ⟨boundaryPerturbField f η, δ, M, hcd, hcs, hδ, hM, hcor, hbd, hfor⟩

end CounterexampleSection

end Papers.arxiv_2305_11799
