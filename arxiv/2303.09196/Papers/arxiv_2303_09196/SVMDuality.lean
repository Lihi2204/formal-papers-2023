module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.SVMObjectives

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Fenchel–Rockafellar Strong Duality for Ordered-Risk SVM

Fenchel–Rockafellar strong duality (`svm_fenchel_strong_duality`) for the ordered-risk support
vector machine (`app:svm`, `content-old/appendix/svm.tex`), building on the primal and dual
objectives and continuity/convexity lemmas in `Papers/arxiv_2303_09196/SVMObjectives.lean`.

## Source correspondence

- `content-old/appendix/svm.tex`, Appendix B (`\label{app:svm}`, lines 43–106):
  - Strong duality (Proposition 3, `\label{prop:svm-reformulation}`, lines 43–106):
    `svm_fenchel_strong_duality`.

## Formalization note

See `Papers/arxiv_2303_09196/SVMCounterexample.lean` (`svm_nonconvex_strict_duality_gap`) for the
strict duality gap when convexity of the ambiguity set `A` is omitted.
-/

public section

noncomputable section

open Filter Finset Function Real Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Fenchel–Rockafellar strong duality -/

section SVMDuality

variable {H XDom : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H XDom ℝ]

private lemma dotProduct_eq_strongDual {n : ℕ} (Φ : StrongDual ℝ (Fin n → ℝ)) (z : Fin n → ℝ) :
    z ⬝ᵥ (fun i ↦ Φ (Pi.single i (1 : ℝ))) = Φ z := by
  classical
  have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma strongDual_prod_apply {n : ℕ} (yStar : StrongDual ℝ ((Fin n → ℝ) × (Fin n → ℝ)))
    (y₁ y₂ : Fin n → ℝ) :
    yStar (y₁, y₂) =
      -(dotProduct (fun i ↦ -yStar (Pi.single i (1 : ℝ), 0)) y₁ +
        dotProduct (fun i ↦ -yStar (0, Pi.single i (1 : ℝ))) y₂) := by
  have hpair : (y₁, y₂) = (y₁, 0) + (0, y₂) := by ext <;> simp
  rw [hpair, map_add]
  have h1 : yStar (y₁, 0) = dotProduct y₁ (fun i ↦ yStar (Pi.single i (1 : ℝ), 0)) := by
    let Φ₁ : StrongDual ℝ (Fin n → ℝ) := yStar.comp (ContinuousLinearMap.inl ℝ _ _)
    have heq := dotProduct_eq_strongDual Φ₁ y₁
    simpa [Φ₁] using heq.symm
  have h2 : yStar (0, y₂) = dotProduct y₂ (fun i ↦ yStar (0, Pi.single i (1 : ℝ))) := by
    let Φ₂ : StrongDual ℝ (Fin n → ℝ) := yStar.comp (ContinuousLinearMap.inr ℝ _ _)
    have heq := dotProduct_eq_strongDual Φ₂ y₂
    simpa [Φ₂] using heq.symm
  rw [h1, h2]
  simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_add, neg_neg]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma ereal_ge_top_of_forall_gt {a : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ a) : a = ⊤ :=
  eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ h r)

variable [CompleteSpace H]

private lemma svm_fenchel_term {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAconv : Convex ℝ A) (hAsub : A ⊆ simplex n)
    (X : Fin n → XDom) (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (L : H × ℝ × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ))
    (hL_apply : ∀ (f : H) (b : ℝ) (s : Fin n → ℝ),
      L (f, b, s) = (fun i ↦ Y i * (f (X i) - b) + s i, s))
    (f₀ : H × ℝ × (Fin n → ℝ) → EReal)
    (hf₀ : ∀ x,
      f₀ x = (((1 / 2 : ℝ) * ‖x.1‖ ^ 2 + lam * orderedRiskReal A x.2.2 : ℝ) : EReal))
    (g₀ : (Fin n → ℝ) × (Fin n → ℝ) → EReal)
    (hg₀_pos : ∀ y, ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) → g₀ y = 0)
    (hg₀_neg : ∀ y, ¬ ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) → g₀ y = ⊤)
    (yStar : StrongDual ℝ ((Fin n → ℝ) × (Fin n → ℝ))) :
    let α : Fin n → ℝ := fun i ↦ -yStar (Pi.single i (1 : ℝ), 0);
    let β : Fin n → ℝ := fun i ↦ -yStar (0, Pi.single i (1 : ℝ));
    (IsSVMDualFeasible A Y lam α β →
      -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yStar.comp L) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yStar) =
        (svmDualObj H X Y α : EReal)) ∧
    (¬ IsSVMDualFeasible A Y lam α β →
      -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yStar.comp L) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yStar) = ⊥) := by
  classical
  intro α β
  have hyStar_g_pos : ∀ y : (Fin n → ℝ) × (Fin n → ℝ),
      ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) →
      (TauCeti.strongDualPairing y yStar : EReal) - g₀ y =
        ((-(α ⬝ᵥ y.1 + β ⬝ᵥ y.2) : ℝ) : EReal) := fun y hy ↦ by
    rw [TauCeti.strongDualPairing_apply, hg₀_pos y hy, sub_zero, strongDual_prod_apply]
  have hyStar_g_neg : ∀ y : (Fin n → ℝ) × (Fin n → ℝ),
      ¬ ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) →
      (TauCeti.strongDualPairing y yStar : EReal) - g₀ y = ⊥ := fun y hy ↦ by
    rw [hg₀_neg y hy, EReal.sub_top]
  have hyStar_f : ∀ (f : H) (b : ℝ) (s : Fin n → ℝ),
      TauCeti.strongDualPairing (f, b, s) (-yStar.comp L) =
        ⟪f, svmDualWeight H X Y α⟫_ℝ - (∑ i, α i * Y i) * b + (α + β) ⬝ᵥ s :=
    fun f b s ↦ by
      rw [TauCeti.strongDualPairing_apply, neg_apply,
        ContinuousLinearMap.comp_apply, hL_apply, strongDual_prod_apply, neg_neg]
      change (α ⬝ᵥ fun i ↦ Y i * (f (X i) - b) + s i) + β ⬝ᵥ s =
        ⟪f, svmDualWeight H X Y α⟫_ℝ - (∑ i, α i * Y i) * b + (α + β) ⬝ᵥ s
      rw [inner_svmDualWeight]
      simp only [dotProduct, Pi.add_apply]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hg_nbot : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yStar ≠ ⊥ := by
    have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₀
      (fun _ ↦ 1, fun _ ↦ 0) yStar
    have hcond : (∀ _ : Fin n, (1 : ℝ) ≤ 1) ∧ (∀ _ : Fin n, (0 : ℝ) ≤ 0) :=
      ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    rw [hyStar_g_pos _ hcond] at h1
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
  have hf_nbot : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yStar.comp L) ≠ ⊥ := by
    have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₀ (0, 0, 0)
      (-yStar.comp L)
    rw [hf₀] at h1
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
  constructor
  · intro hfeas
    obtain ⟨hα_nn, hβ_nn, hsumY, hμA⟩ := hfeas
    have hg_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yStar =
        ((-∑ i : Fin n, α i : ℝ) : EReal) := by
      apply le_antisymm
      · refine TauCeti.fenchelConjugate_le _ fun y ↦ ?_
        by_cases hy : (∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)
        · rw [hyStar_g_pos y hy, EReal.coe_le_coe_iff]
          have h1 : ∑ i : Fin n, α i ≤ α ⬝ᵥ y.1 :=
            Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hα_nn i) (hy.1 i)
          have h2 : 0 ≤ β ⬝ᵥ y.2 :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ_nn i) (hy.2 i)
          linarith
        · rw [hyStar_g_neg y hy]; exact bot_le
      · have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₀
          (fun _ ↦ 1, fun _ ↦ 0) yStar
        have hcond : (∀ _ : Fin n, (1 : ℝ) ≤ 1) ∧ (∀ _ : Fin n, (0 : ℝ) ≤ 0) :=
          ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
        rw [hyStar_g_pos _ hcond] at h1
        simpa [dotProduct] using h1
    have hf_eq : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yStar.comp L) =
        (((1 / 2 : ℝ) * ‖svmDualWeight H X Y α‖ ^ 2 : ℝ) : EReal) := by
      apply le_antisymm
      · refine TauCeti.fenchelConjugate_le _ fun ⟨f, b, s⟩ ↦ ?_
        rw [hyStar_f, hsumY, zero_mul, sub_zero]
        have hsub : ((⟪f, svmDualWeight H X Y α⟫_ℝ + (α + β) ⬝ᵥ s : ℝ) : EReal) -
            f₀ (f, b, s) =
            ((⟪f, svmDualWeight H X Y α⟫_ℝ + (α + β) ⬝ᵥ s -
              ((1 / 2 : ℝ) * ‖f‖ ^ 2 + lam * orderedRiskReal A s) : ℝ) : EReal) := by
          rw [hf₀, EReal.coe_sub]
        change ((⟪f, svmDualWeight H X Y α⟫_ℝ + (α + β) ⬝ᵥ s : ℝ) : EReal) - f₀ (f, b, s) ≤ _
        rw [hsub, EReal.coe_le_coe_iff]
        have hquad : ⟪f, svmDualWeight H X Y α⟫_ℝ - (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖svmDualWeight H X Y α‖ ^ 2 := by
          have hid : 0 ≤ (1 / 2 : ℝ) * ‖f - svmDualWeight H X Y α‖ ^ 2 := by positivity
          rw [norm_sub_sq_real] at hid
          have hcomm : ⟪f, svmDualWeight H X Y α⟫_ℝ = ⟪svmDualWeight H X Y α, f⟫_ℝ :=
            real_inner_comm _ _
          linarith
        have hrisk : (α + β) ⬝ᵥ s ≤ lam * orderedRiskReal A s := by
          have hμ : (fun i ↦ (α i + β i) / lam) ⬝ᵥ s ≤ orderedRiskReal A s :=
            le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub s) ⟨_, hμA, rfl⟩
          have hmul := mul_le_mul_of_nonneg_left hμ hlam.le
          have heq : lam * ((fun i ↦ (α i + β i) / lam) ⬝ᵥ s) = (α + β) ⬝ᵥ s := by
            simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hlam.ne']
          linarith
        linarith
      · have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₀
          (svmDualWeight H X Y α, 0, 0) (-yStar.comp L)
        rw [hyStar_f, hsumY, zero_mul, sub_zero, dotProduct_zero, add_zero] at h1
        have h0 : orderedRiskReal A 0 = 0 := by simp [orderedRiskReal_def, hAne.image_const]
        refine le_trans (le_of_eq ?_) h1
        rw [hf₀, h0, ← EReal.coe_sub, EReal.coe_eq_coe_iff, real_inner_self_eq_norm_sq]
        ring
    rw [hf_eq, hg_eq, ← EReal.coe_add, ← EReal.coe_neg, svmDualObj_eq_norm_sq,
      EReal.coe_eq_coe_iff]
    ring
  · intro hfeas
    suffices htop : TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yStar.comp L) = ⊤ ∨
        TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yStar = ⊤ by
      rcases htop with hf_top | hg_top
      · rw [hf_top, EReal.top_add_of_ne_bot hg_nbot]; simp
      · rw [hg_top, EReal.add_top_of_ne_bot hf_nbot]; simp
    rw [isSVMDualFeasible_iff] at hfeas
    by_cases hα_nn : ∀ i, 0 ≤ α i
    · by_cases hβ_nn : ∀ i, 0 ≤ β i
      · by_cases hsumY : ∑ i : Fin n, α i * Y i = 0
        · left
          have hμ_not : (fun i ↦ (α i + β i) / lam) ∉ A := fun h ↦
            hfeas ⟨hα_nn, hβ_nn, hsumY, h⟩
          obtain ⟨Φ, u, hΦμ, hΦA⟩ := geometric_hahn_banach_point_closed hAconv hAclosed hμ_not
          let s : Fin n → ℝ := fun i ↦ -Φ (Pi.single i (1 : ℝ))
          have hs_dot : ∀ z : Fin n → ℝ, z ⬝ᵥ s = -Φ z := fun z ↦ by
            have := dotProduct_eq_strongDual Φ z
            simpa [s, dotProduct, mul_neg] using congrArg Neg.neg this
          have hgap : 0 < u - Φ (fun i ↦ (α i + β i) / lam) := sub_pos.mpr hΦμ
          have hsup_le : orderedRiskReal A s ≤ -u := by
            refine csSup_le (hAne.image _) ?_
            rintro _ ⟨ν, hν, rfl⟩
            dsimp only
            rw [hs_dot]
            exact neg_le_neg (hΦA ν hν).le
          refine ereal_ge_top_of_forall_gt fun R ↦ ?_
          let c : ℝ := max 1 (R / (lam * (u - Φ (fun i ↦ (α i + β i) / lam))))
          have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₀
            (0, 0, c • s) (-yStar.comp L)
          refine le_trans ?_ h1
          rw [hyStar_f, hsumY, zero_mul, sub_zero, inner_zero_left, zero_add]
          rw [hf₀, ← EReal.coe_sub, EReal.coe_le_coe_iff, norm_zero, sq, mul_zero, mul_zero,
            zero_add]
          dsimp only
          rw [orderedRiskReal_smul_nonneg hAne hAsub hc_pos.le s]
          have hdot_c : (α + β) ⬝ᵥ (c • s) =
              lam * c * ((fun i ↦ (α i + β i) / lam) ⬝ᵥ s) := by
            simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hlam.ne']
          rw [hdot_c, hs_dot]
          have hprod : R ≤ lam * c * (u - Φ (fun i ↦ (α i + β i) / lam)) := by
            have hcle := le_max_right 1 (R / (lam * (u - Φ (fun i ↦ (α i + β i) / lam))))
            have hpos : 0 < lam * (u - Φ (fun i ↦ (α i + β i) / lam)) := mul_pos hlam hgap
            have hmul := (div_le_iff₀ hpos).mp hcle
            linarith
          nlinarith [mul_le_mul_of_nonneg_left hsup_le (mul_pos hlam hc_pos).le]
        · left
          refine ereal_ge_top_of_forall_gt fun R ↦ ?_
          let s_dir : ℝ := ∑ i : Fin n, α i * Y i
          let b : ℝ := -(R + lam * orderedRiskReal A 0) / s_dir
          have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f₀ (0, b, 0)
            (-yStar.comp L)
          refine le_trans ?_ h1
          rw [hyStar_f, hf₀]
          change (R : EReal) ≤ ((⟪(0 : H), svmDualWeight H X Y α⟫_ℝ - s_dir * b +
            (α + β) ⬝ᵥ 0 : ℝ) : EReal) -
            (((1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2 + lam * orderedRiskReal A 0 : ℝ) : EReal)
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff, inner_zero_left, dotProduct_zero, add_zero,
            zero_sub, norm_zero, sq, mul_zero, mul_zero, zero_add]
          have hcancel : -(s_dir * b) = R + lam * orderedRiskReal A 0 := by
            dsimp [b]
            rw [mul_div_cancel₀ _ hsumY, neg_neg]
          linarith
      · right
        push Not at hβ_nn
        obtain ⟨i₀, hi₀⟩ := hβ_nn
        refine ereal_ge_top_of_forall_gt fun R ↦ ?_
        let t : ℝ := max 0 ((R + ∑ i, α i) / (-β i₀))
        let y₂ : Fin n → ℝ := Function.update 0 i₀ t
        have hcond : (∀ _ : Fin n, (1 : ℝ) ≤ 1) ∧ (∀ i : Fin n, 0 ≤ y₂ i) :=
          ⟨fun _ ↦ le_rfl, fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp [y₂, t]
            · simp [y₂, hi]⟩
        have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₀
          (fun _ ↦ 1, y₂) yStar
        refine le_trans ?_ h1
        rw [hyStar_g_pos _ hcond, EReal.coe_le_coe_iff]
        have hdot1 : α ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = ∑ i, α i := by simp [dotProduct]
        have hdot2 : β ⬝ᵥ y₂ = β i₀ * t := by
          simp [dotProduct, y₂, Function.update_apply]
        have ht : R + ∑ i, α i ≤ -β i₀ * t := by
          have hpos : 0 < -β i₀ := neg_pos.mpr hi₀
          exact (div_le_iff₀' hpos).mp (le_max_right 0 _)
        change R ≤ -(α ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ)) + β ⬝ᵥ y₂)
        rw [hdot1, hdot2]
        linarith
    · right
      push Not at hα_nn
      obtain ⟨i₀, hi₀⟩ := hα_nn
      refine ereal_ge_top_of_forall_gt fun R ↦ ?_
      let t : ℝ := max 0 ((R + ∑ i, α i) / (-α i₀))
      let y₁ : Fin n → ℝ := fun i ↦ if i = i₀ then 1 + t else 1
      have hcond : (∀ i : Fin n, 1 ≤ y₁ i) ∧ (∀ _ : Fin n, (0 : ℝ) ≤ 0) :=
        ⟨fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [y₁, t]
          · simp [y₁, hi], fun _ ↦ le_rfl⟩
      have h1 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing g₀ (y₁, 0) yStar
      refine le_trans ?_ h1
      rw [hyStar_g_pos _ hcond, EReal.coe_le_coe_iff]
      have hdot1 : α ⬝ᵥ y₁ = (∑ i, α i) + α i₀ * t := by
        have hstep : ∑ i : Fin n, α i * (if i = i₀ then 1 + t else 1) =
            ∑ i : Fin n, (α i + if i = i₀ then α i₀ * t else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; ring
          · ring
        simp only [dotProduct, y₁]
        rw [hstep]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdot2 : β ⬝ᵥ (0 : Fin n → ℝ) = 0 := dotProduct_zero β
      have ht : R + ∑ i, α i ≤ -α i₀ * t := by
        have hpos : 0 < -α i₀ := neg_pos.mpr hi₀
        exact (div_le_iff₀' hpos).mp (le_max_right 0 _)
      change R ≤ -(α ⬝ᵥ y₁ + β ⬝ᵥ 0)
      rw [hdot1, hdot2]
      linarith

/-- **Fenchel–Rockafellar strong duality for ordered-risk SVM (`app:svm`)**: when `A ⊆ simplex n`
is nonempty, closed, and convex and `0 < lam`, the extended-real primal infimum equals the dual
supremum over `IsSVMDualFeasible A Y lam`. -/
theorem svm_fenchel_strong_duality {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAconv : Convex ℝ A) (hAsub : A ⊆ simplex n)
    (X : Fin n → XDom) (Y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) =
      ⨆ p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
        (svmDualObj H X Y p.1.1 : EReal) := by
  classical
  let E := H × ℝ × (Fin n → ℝ)
  let F := (Fin n → ℝ) × (Fin n → ℝ)
  let Llin : E →ₗ[ℝ] F :=
    { toFun := fun p ↦ (fun i ↦ Y i * (p.1 (X i) - p.2.1) + p.2.2 i, p.2.2)
      map_add' := fun p q ↦ by
        ext i
        · have hev : (p.1 + q.1) (X i) = p.1 (X i) + q.1 (X i) := by
            rw [← RKHS.eval_apply, map_add, RKHS.eval_apply, RKHS.eval_apply]
          change Y i * ((p.1 + q.1) (X i) - (p.2.1 + q.2.1)) + (p.2.2 i + q.2.2 i) =
            (Y i * (p.1 (X i) - p.2.1) + p.2.2 i) + (Y i * (q.1 (X i) - q.2.1) + q.2.2 i)
          rw [hev]
          ring
        · rfl
      map_smul' := fun c p ↦ by
        ext i
        · have hev : (c • p.1) (X i) = c * p.1 (X i) := by
            rw [← RKHS.eval_apply, map_smul, RKHS.eval_apply, smul_eq_mul]
          change Y i * ((c • p.1) (X i) - c * p.2.1) + c * p.2.2 i =
            c * (Y i * (p.1 (X i) - p.2.1) + p.2.2 i)
          rw [hev]
          ring
        · rfl }
  let L : E →L[ℝ] F :=
    { toLinearMap := Llin
      cont := by
        refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_snd.comp continuous_snd)
        have heval : Continuous (fun p : E ↦ p.1 (X i)) :=
          (RKHS.continuous_eval_const (X i)).comp continuous_fst
        exact (continuous_const.mul (heval.sub (continuous_fst.comp continuous_snd))).add
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)) }
  have hL_apply : ∀ (f : H) (b : ℝ) (s : Fin n → ℝ),
      L (f, b, s) = (fun i ↦ Y i * (f (X i) - b) + s i, s) := fun _ _ _ ↦ rfl
  let f₀ : E → EReal := fun x ↦
    (((1 / 2 : ℝ) * ‖x.1‖ ^ 2 + lam * orderedRiskReal A x.2.2 : ℝ) : EReal)
  let g₀ : F → EReal := fun y ↦
    if (∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i) then (0 : EReal) else ⊤
  have hf₀_epig : Convex ℝ {p : E × ℝ | f₀ p.1 ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    have hr₁' : (1 / 2 : ℝ) * ‖x₁.1‖ ^ 2 + lam * orderedRiskReal A x₁.2.2 ≤ r₁ :=
      EReal.coe_le_coe_iff.mp hr₁
    have hr₂' : (1 / 2 : ℝ) * ‖x₂.1‖ ^ 2 + lam * orderedRiskReal A x₂.2.2 ≤ r₂ :=
      EReal.coe_le_coe_iff.mp hr₂
    have hm₁ : (x₁.1, (1 / 2 : ℝ) * ‖x₁.1‖ ^ 2) ∈
        {p : H × ℝ | (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} :=
      show (1 / 2 : ℝ) * ‖x₁.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x₁.1‖ ^ 2 from le_rfl
    have hm₂ : (x₂.1, (1 / 2 : ℝ) * ‖x₂.1‖ ^ 2) ∈
        {p : H × ℝ | (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} :=
      show (1 / 2 : ℝ) * ‖x₂.1‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x₂.1‖ ^ 2 from le_rfl
    have hnorm := convex_epigraph_half_norm_sq hm₁ hm₂ ha hb hab
    change (1 / 2 : ℝ) * ‖a • x₁.1 + b • x₂.1‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖x₁.1‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖x₂.1‖ ^ 2) at hnorm
    have hrisk := (convexOn_orderedRiskReal hAne hAsub).2 (Set.mem_univ x₁.2.2)
      (Set.mem_univ x₂.2.2) ha hb hab
    simp only [smul_eq_mul] at hrisk
    have hle : (1 / 2 : ℝ) * ‖a • x₁.1 + b • x₂.1‖ ^ 2 +
        lam * orderedRiskReal A (a • x₁.2.2 + b • x₂.2.2) ≤ a * r₁ + b * r₂ := by
      nlinarith [mul_le_mul_of_nonneg_left hrisk hlam.le]
    exact EReal.coe_le_coe_iff.mpr hle
  have hg₀_epig : Convex ℝ {p : F × ℝ | g₀ p.1 ≤ p.2} := by
    rintro ⟨y₁, r₁⟩ hr₁ ⟨y₂, r₂⟩ hr₂ a b ha hb hab
    have hok : ∀ (y : F) (r : ℝ), g₀ y ≤ (r : EReal) →
        ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) ∧ 0 ≤ r := fun y r hr ↦ by
      by_cases hy : (∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)
      · dsimp only [g₀] at hr
        rw [ite_eq_left hy, EReal.coe_nonneg] at hr
        exact ⟨hy, hr⟩
      · dsimp only [g₀] at hr
        rw [ite_eq_right hy, top_le_iff] at hr
        exact absurd hr (EReal.coe_ne_top r)
    obtain ⟨⟨h1a, h2a⟩, hra⟩ := hok y₁ r₁ hr₁
    obtain ⟨⟨h1b, h2b⟩, hrb⟩ := hok y₂ r₂ hr₂
    have hcomb1 : ∀ i, 1 ≤ (a • y₁ + b • y₂).1 i := fun i ↦ by
      change 1 ≤ a * y₁.1 i + b * y₂.1 i
      calc (1 : ℝ) = a * 1 + b * 1 := by rw [← add_mul, hab, one_mul]
        _ ≤ a * y₁.1 i + b * y₂.1 i :=
          add_le_add (mul_le_mul_of_nonneg_left (h1a i) ha)
            (mul_le_mul_of_nonneg_left (h1b i) hb)
    have hcomb2 : ∀ i, 0 ≤ (a • y₁ + b • y₂).2 i := fun i ↦
      add_nonneg (mul_nonneg ha (h2a i)) (mul_nonneg hb (h2b i))
    have hcond : (∀ i, 1 ≤ (a • y₁ + b • y₂).1 i) ∧ (∀ i, 0 ≤ (a • y₁ + b • y₂).2 i) :=
      ⟨hcomb1, hcomb2⟩
    change g₀ (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    dsimp only [g₀]
    rw [ite_eq_left hcond, EReal.coe_nonneg]
    exact add_nonneg (mul_nonneg ha hra) (mul_nonneg hb hrb)
  let U : Set F := {y | (∀ i, 1 < y.1 i) ∧ (∀ i, 0 < y.2 i)}
  have hU_open : IsOpen U := by
    have heq : U = (⋂ i : Fin n, {y : F | 1 < y.1 i}) ∩
        (⋂ i : Fin n, {y : F | 0 < y.2 i}) := by
      ext y; simp [U]
    rw [heq]
    have hfst : Continuous (Prod.fst : F → Fin n → ℝ) := continuous_fst
    have hsnd : Continuous (Prod.snd : F → Fin n → ℝ) := continuous_snd
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
        ((continuous_apply i).comp hfst)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
        ((continuous_apply i).comp hsnd))
  let x₀ : E := (0, 0, fun _ ↦ (2 : ℝ))
  have hx₀_mem : L x₀ ∈ U := by
    rw [hL_apply]
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hqual : TauCeti.HasFenchelQualification f₀ g₀ L := by
    rw [TauCeti.hasFenchelQualification_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, fun y ↦ ?_, x₀, U, 0, hU_open.mem_nhds hx₀_mem,
      EReal.coe_ne_top _, fun y hy ↦ ?_⟩
    · by_cases h : (∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i) <;> simp [g₀, h]
    · have hcond : (∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i) :=
        ⟨fun i ↦ (hy.1 i).le, fun i ↦ (hy.2 i).le⟩
      dsimp only [g₀]
      rw [ite_eq_left hcond]
      rfl
  have hprimal_eq : TauCeti.fenchelPrimalVal f₀ g₀ L =
      ⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal) := by
    rw [TauCeti.fenchelPrimalVal_def]
    apply le_antisymm
    · refine le_iInf fun ⟨f, b⟩ ↦ ?_
      let s : Fin n → ℝ := svmHingeVec X Y f b
      have hfeas : (∀ i, 1 ≤ (L (f, b, s)).1 i) ∧ (∀ i, 0 ≤ (L (f, b, s)).2 i) := by
        rw [hL_apply]
        refine ⟨fun i ↦ ?_, fun i ↦ le_max_right _ _⟩
        have hle : 1 - Y i * (f (X i) - b) ≤ s i := le_max_left _ _
        linarith
      have hval : f₀ (f, b, s) + g₀ (L (f, b, s)) = (svmPrimalObjReal A X Y lam f b : EReal) := by
        dsimp only [f₀, g₀, s]
        rw [svmPrimalObjReal_def, ite_eq_left hfeas, add_zero]
      exact (iInf_le _ (f, b, s)).trans_eq hval
    · refine le_iInf fun ⟨f, b, s⟩ ↦ ?_
      by_cases hfeas : (∀ i, 1 ≤ (L (f, b, s)).1 i) ∧ (∀ i, 0 ≤ (L (f, b, s)).2 i)
      · have hs_ge : ∀ i, svmHingeVec X Y f b i ≤ s i := fun i ↦ by
          rw [hL_apply] at hfeas
          exact max_le (by linarith [hfeas.1 i]) (hfeas.2 i)
        have hrisk : orderedRiskReal A (svmHingeVec X Y f b) ≤ orderedRiskReal A s :=
          orderedRiskReal_mono hAne hAsub hs_ge
        have hobj : svmPrimalObjReal A X Y lam f b ≤
            (1 / 2 : ℝ) * ‖f‖ ^ 2 + lam * orderedRiskReal A s := by
          rw [svmPrimalObjReal_def]
          nlinarith
        have hle : (svmPrimalObjReal A X Y lam f b : EReal) ≤ f₀ (f, b, s) + g₀ (L (f, b, s)) := by
          dsimp only [g₀, f₀]
          rw [ite_eq_left hfeas, add_zero, EReal.coe_le_coe_iff]
          exact hobj
        exact (iInf_le _ (f, b)).trans hle
      · dsimp only [g₀]
        rw [ite_eq_right hfeas, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hstrong := TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf₀_epig hg₀_epig hqual
  rw [← hprimal_eq, hstrong, TauCeti.fenchelDualVal_def]
  have hf₀_spec : ∀ x, f₀ x =
      (((1 / 2 : ℝ) * ‖x.1‖ ^ 2 + lam * orderedRiskReal A x.2.2 : ℝ) : EReal) :=
    fun _ ↦ rfl
  have hg₀_pos : ∀ y : F, ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) → g₀ y = 0 :=
    fun y hy ↦ by dsimp only [g₀]; rw [ite_eq_left hy]
  have hg₀_neg : ∀ y : F, ¬ ((∀ i, 1 ≤ y.1 i) ∧ (∀ i, 0 ≤ y.2 i)) → g₀ y = ⊤ :=
    fun y hy ↦ by dsimp only [g₀]; rw [ite_eq_right hy]
  apply le_antisymm
  · refine iSup_le fun yStar ↦ ?_
    have hterm := svm_fenchel_term hAne hAclosed hAconv hAsub X Y hlam L hL_apply f₀ hf₀_spec
      g₀ hg₀_pos hg₀_neg yStar
    by_cases hfeas : IsSVMDualFeasible A Y lam (fun i ↦ -yStar (Pi.single i (1 : ℝ), 0))
        (fun i ↦ -yStar (0, Pi.single i (1 : ℝ)))
    · rw [hterm.1 hfeas]
      exact le_iSup_of_le ⟨(_, _), hfeas⟩ le_rfl
    · rw [hterm.2 hfeas]
      exact bot_le
  · refine iSup_le ?_
    rintro ⟨⟨α, β⟩, hfeas⟩
    let yStarLin : F →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ -(α ⬝ᵥ y.1 + β ⬝ᵥ y.2)
        map_add' := fun y₁ y₂ ↦ by
          change -(α ⬝ᵥ (y₁.1 + y₂.1) + β ⬝ᵥ (y₁.2 + y₂.2)) =
            -(α ⬝ᵥ y₁.1 + β ⬝ᵥ y₁.2) + -(α ⬝ᵥ y₂.1 + β ⬝ᵥ y₂.2)
          rw [dotProduct_add, dotProduct_add]
          ring
        map_smul' := fun c y ↦ by
          change -(α ⬝ᵥ (c • y.1) + β ⬝ᵥ (c • y.2)) = c * -(α ⬝ᵥ y.1 + β ⬝ᵥ y.2)
          rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring }
    let yStar : StrongDual ℝ F :=
      { toLinearMap := yStarLin
        cont := by
          change Continuous fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
            -((∑ i : Fin n, α i * y.1 i) + (∑ i : Fin n, β i * y.2 i))
          fun_prop }
    have hyα : (fun i ↦ -yStar (Pi.single i (1 : ℝ), 0)) = α := by
      ext j
      simp [yStar, yStarLin, dotProduct, Pi.single_apply]
    have hyβ : (fun i ↦ -yStar (0, Pi.single i (1 : ℝ))) = β := by
      ext j
      simp [yStar, yStarLin, dotProduct, Pi.single_apply]
    have hfeas' : IsSVMDualFeasible A Y lam (fun i ↦ -yStar (Pi.single i (1 : ℝ), 0))
        (fun i ↦ -yStar (0, Pi.single i (1 : ℝ))) := by
      simpa [hyα, hyβ] using hfeas
    have hval := (svm_fenchel_term hAne hAclosed hAconv hAsub X Y hlam L hL_apply f₀ hf₀_spec
      g₀ hg₀_pos hg₀_neg yStar).1 hfeas'
    rw [hyα] at hval
    exact hval.symm.trans_le (le_iSup (fun yS : StrongDual ℝ F ↦
      -(TauCeti.fenchelConjugate TauCeti.strongDualPairing f₀ (-yS.comp L) +
          TauCeti.fenchelConjugate TauCeti.strongDualPairing g₀ yS)) yStar)

end SVMDuality

end Papers.arxiv_2303_09196
