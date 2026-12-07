module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2308_08852.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Duality, Slater Constraint Qualification, and KKT Optimality

This module establishes the convex-analytic foundations, Fenchel conjugates, compact dual effective
domains, Slater constraint qualification, weak and strong Lagrangian duality, and Karush–Kuhn–Tucker
optimality equivalence and existence for the discriminated hub graphical lasso model. All
declarations and proofs rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

/-! ### Properness, Semicontinuity, Conjugates, and Compact Dual Effective Domains -/

private lemma frobenius_norm_sq_real {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private lemma abs_entry_le_norm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, frobenius_norm_sq_real]
  exact (Finset.single_le_sum (f := fun b ↦ A i b ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)).trans <| Finset.single_le_sum (f := fun a ↦ ∑ b, A a b ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma fenchelConjugate_of_posHomog {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf0 : f 0 = 0)
    (hpos : ∀ (t : ℝ), 0 ≤ t → ∀ x : H, f (t • x) = t * f x) (y : H)
    [Decidable (∀ x : H, ⟪x, y⟫_ℝ ≤ f x)] :
    TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y =
      if ∀ x : H, ⟪x, y⟫_ℝ ≤ f x then 0 else ⊤ := by
  split_ifs with h
  · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_)
      (by rw [TauCeti.fenchelConjugate_apply]; exact le_iSup_of_le 0 (by simp [hf0]))
    rw [← EReal.coe_sub]
    exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (by simpa [innerₗ_apply_apply] using h x))
  · push Not at h; obtain ⟨x₀, hx₀⟩ := h; have hδ : 0 < ⟪x₀, y⟫_ℝ - f x₀ := sub_pos.mpr hx₀
    rw [EReal.eq_top_iff_forall_lt]; intro r
    let t : ℝ := max 0 ((|r| + 1) / (⟪x₀, y⟫_ℝ - f x₀))
    have hlt : r < ⟪t • x₀, y⟫_ℝ - f (t • x₀) := calc
      r < |r| + 1 := lt_of_le_of_lt (le_abs_self r) (lt_add_one _)
      _ ≤ t * (⟪x₀, y⟫_ℝ - f x₀) := (div_le_iff₀ hδ).mp (le_max_right _ _)
      _ = ⟪t • x₀, y⟫_ℝ - f (t • x₀) := by rw [real_inner_smul_left, hpos t (le_max_left _ _)]; ring
    rw [TauCeti.fenchelConjugate_apply]
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
      (le_iSup_of_le (t • x₀) (by rw [← EReal.coe_sub, innerₗ_apply_apply]))

private lemma convex_epigraph_coe_of_sublinear {H : Type*} [AddCommGroup H] [Module ℝ H]
    {f : H → ℝ} (hadd : ∀ x y, f (x + y) ≤ f x + f y)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, f (t • x) = t * f x) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  exact (hadd (a • x₁) (b • x₂)).trans <| by
    rw [hsmul a ha, hsmul b hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)

private lemma glPenalty_smul_of_nonneg {p : ℕ} (lam₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) (Z : SymMatrix p) :
    glPenalty lam₁ (t • Z) = t * glPenalty lam₁ Z := by
  have hoff : offDiagMatrix ((t • Z : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      t • offDiagMatrix (Z : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [glPenalty_def, glPenalty_def, hoff, Matrix.entryL1Norm_smul, abs_of_nonneg ht]; ring

private lemma glPenalty_add_le {p : ℕ} {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) (Z₁ Z₂ : SymMatrix p) :
    glPenalty lam₁ (Z₁ + Z₂) ≤ glPenalty lam₁ Z₁ + glPenalty lam₁ Z₂ := by
  have hoff : offDiagMatrix ((Z₁ + Z₂ : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      offDiagMatrix (Z₁ : Matrix (Fin p) (Fin p) ℝ) +
        offDiagMatrix (Z₂ : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [glPenalty_def, glPenalty_def, glPenalty_def, hoff, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Matrix.entryL1Norm_add_le _ _) h₁

private lemma hubWeight1_nonneg {p : ℕ} {D : Finset (Fin p)} {lam₂ lam₄ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₄ : 0 ≤ lam₄) (j : Fin p) : 0 ≤ hubWeight1 D lam₂ lam₄ j := by
  simp only [hubWeight1_apply]; split_ifs <;> assumption

private lemma hubWeight2_nonneg {p : ℕ} {D : Finset (Fin p)} {lam₃ lam₅ : ℝ}
    (h₃ : 0 ≤ lam₃) (h₅ : 0 ≤ lam₅) (j : Fin p) : 0 ≤ hubWeight2 D lam₃ lam₅ j := by
  simp only [hubWeight2_apply]; split_ifs <;> assumption

private lemma hubGroupPenalty_smul_of_nonneg {p : ℕ} (D : Finset (Fin p))
    (lam₂ lam₃ lam₄ lam₅ : ℝ) {t : ℝ} (ht : 0 ≤ t) (V : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (t • V) =
      t * hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
  rw [hubGroupPenalty_def, hubGroupPenalty_def, psiPenalty_def, psiPenalty_def, phiPenalty_def,
    phiPenalty_def, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp only [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, ← Finset.mul_sum]
    ring
  · rw [map_smul, norm_smul, Real.norm_of_nonneg ht]; ring

private lemma hubGroupPenalty_add_le {p : ℕ} {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (V₁ V₂ : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (V₁ + V₂) ≤
      hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V₁ + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V₂ := by
  rw [hubGroupPenalty_def, hubGroupPenalty_def, hubGroupPenalty_def, add_add_add_comm]
  refine add_le_add ?_ ?_
  · rw [psiPenalty_def, psiPenalty_def, psiPenalty_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ by simpa [map_add] using abs_add_le _ _)
      (hubWeight1_nonneg h₂ h₄ j)
  · rw [phiPenalty_def, phiPenalty_def, phiPenalty_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_add, map_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hubWeight2_nonneg h₃ h₅ j)

private lemma norm_euclidean_le_l1 {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    ‖x‖ ≤ ∑ i : Fin p, |x i| := by
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, sq, Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq]).trans_le <|
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
      (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

private lemma l1_le_sqrt_card_mul_norm {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (∑ i : Fin p, |x i|) ≤ Real.sqrt p * ‖x‖ := by
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp ?_
  calc (∑ i : Fin p, |x i|) ^ 2 = (∑ i : Fin p, (1 : ℝ) * |x i|) ^ 2 := by simp
    _ ≤ (∑ _i : Fin p, (1 : ℝ) ^ 2) * ∑ i : Fin p, |x i| ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq ..
    _ = (Real.sqrt p * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs]

section
variable {p : ℕ}

theorem isProper_symNegLogDet : TauCeti.IsProper (symNegLogDet : SymMatrix p → EReal) :=
  TauCeti.isProper_iff.mpr ⟨symNegLogDet_ne_bot, symOne p, by simp⟩

theorem lowerSemicontinuous_symNegLogDet :
    LowerSemicontinuous (symNegLogDet : SymMatrix p → EReal) := by
  rw [funext symNegLogDet_def]
  exact Matrix.lowerSemicontinuous_negLogDetEReal.comp continuous_subtype_val

theorem convex_epigraph_symNegLogDet :
    Convex ℝ {q : SymMatrix p × ℝ | symNegLogDet q.1 ≤ q.2} := by
  rintro ⟨A, r₁⟩ hA ⟨B, r₂⟩ hB a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hA hB ⊢
  have hApd := (symNegLogDet_lt_top_iff A).mp (lt_of_le_of_lt hA (EReal.coe_lt_top r₁))
  have hBpd := (symNegLogDet_lt_top_iff B).mp (lt_of_le_of_lt hB (EReal.coe_lt_top r₂))
  rw [symNegLogDet_of_posDef hApd, EReal.coe_le_coe_iff] at hA
  rw [symNegLogDet_of_posDef hBpd, EReal.coe_le_coe_iff] at hB
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add, zero_mul] at hab ⊢
    subst hab; rw [one_smul, one_mul, symNegLogDet_of_posDef hBpd, EReal.coe_le_coe_iff]; exact hB
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_smul, add_zero, zero_mul] at hab ⊢
      subst hab; rw [one_smul, one_mul, symNegLogDet_of_posDef hApd, EReal.coe_le_coe_iff]; exact hA
    · rw [symNegLogDet_of_posDef ((hApd.smul ha_pos).add (hBpd.smul hb_pos)), EReal.coe_le_coe_iff]
      exact (Matrix.neg_log_det_convex_combination_le hApd hBpd ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb))

theorem isProper_glPenalty (lam₁ : ℝ) :
    TauCeti.IsProper (fun Z : SymMatrix p ↦ (glPenalty lam₁ Z : EReal)) := TauCeti.isProper_coe _

theorem continuous_glPenalty (lam₁ : ℝ) : Continuous (glPenalty lam₁ : SymMatrix p → ℝ) := by
  rw [show (glPenalty lam₁ : SymMatrix p → ℝ) = fun Z : SymMatrix p ↦
      ∑ j : Fin p, lam₁ * ∑ i : Fin p, |offDiagColCLM j (Z : Matrix (Fin p) (Fin p) ℝ) i| from
    funext (glPenalty_eq_sum_offDiagCol lam₁)]; fun_prop

theorem lowerSemicontinuous_glPenalty (lam₁ : ℝ) :
    LowerSemicontinuous (fun Z : SymMatrix p ↦ (glPenalty lam₁ Z : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_glPenalty lam₁)).lowerSemicontinuous

theorem convex_epigraph_glPenalty {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) :
    Convex ℝ {q : SymMatrix p × ℝ | (glPenalty lam₁ q.1 : EReal) ≤ q.2} :=
  convex_epigraph_coe_of_sublinear (glPenalty_add_le h₁)
    (fun _ ht Z ↦ glPenalty_smul_of_nonneg lam₁ ht Z)

theorem isProper_glConjugate {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) :
    TauCeti.IsProper (glConjugate lam₁ : SymMatrix p → EReal) := by
  rw [funext (glConjugate_def lam₁)]
  exact TauCeti.isProper_fenchelConjugate_innerₗ (isProper_glPenalty lam₁)
    (convex_epigraph_glPenalty h₁) (lowerSemicontinuous_glPenalty lam₁)

theorem lowerSemicontinuous_glConjugate (lam₁ : ℝ) :
    LowerSemicontinuous (glConjugate lam₁ : SymMatrix p → EReal) := by
  rw [funext (glConjugate_def lam₁)]; exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

theorem convex_epigraph_glConjugate (lam₁ : ℝ) :
    Convex ℝ {q : SymMatrix p × ℝ | glConjugate lam₁ q.1 ≤ q.2} := by
  simp_rw [glConjugate_def]; exact TauCeti.convex_epigraph_fenchelConjugate _ _

theorem isProper_hubGroupPenalty (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    TauCeti.IsProper (fun V : Matrix (Fin p) (Fin p) ℝ ↦
      (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) := TauCeti.isProper_coe _

theorem continuous_hubGroupPenalty (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    Continuous (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅) := by
  rw [show hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ = fun V ↦
      (∑ j : Fin p, hubWeight1 D lam₂ lam₄ j * ∑ i : Fin p, |offDiagColCLM j V i|) +
        ∑ j : Fin p, hubWeight2 D lam₃ lam₅ j * ‖offDiagColCLM j V‖ by
    ext V; rw [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def]]; fun_prop

theorem lowerSemicontinuous_hubGroupPenalty (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    LowerSemicontinuous (fun V : Matrix (Fin p) (Fin p) ℝ ↦
      (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) :=
  (EReal.continuous_coe_iff.mpr
    (continuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)).lowerSemicontinuous

theorem convex_epigraph_hubGroupPenalty {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    Convex ℝ {q : Matrix (Fin p) (Fin p) ℝ × ℝ |
      (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ q.1 : EReal) ≤ q.2} :=
  convex_epigraph_coe_of_sublinear (hubGroupPenalty_add_le h₂ h₃ h₄ h₅)
    (fun _ ht V ↦ hubGroupPenalty_smul_of_nonneg D lam₂ lam₃ lam₄ lam₅ ht V)

theorem isProper_hubGroupConjugate {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    TauCeti.IsProper (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) := by
  rw [funext (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅)]
  exact TauCeti.isProper_fenchelConjugate_innerₗ (isProper_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
    (convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅)
    (lowerSemicontinuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)

theorem lowerSemicontinuous_hubGroupConjugate (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    LowerSemicontinuous (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) := by
  rw [funext (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅)]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

theorem convex_epigraph_hubGroupConjugate (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    Convex ℝ {q : Matrix (Fin p) (Fin p) ℝ × ℝ |
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ q.1 ≤ q.2} := by
  simp_rw [hubGroupConjugate_def]; exact TauCeti.convex_epigraph_fenchelConjugate _ _

theorem glConjugate_eq_ite (lam₁ : ℝ) (Y : SymMatrix p)
    [Decidable ((∀ i : Fin p, (Y : Matrix (Fin p) (Fin p) ℝ) i i = 0) ∧
      (∀ i j : Fin p, i ≠ j → |(Y : Matrix (Fin p) (Fin p) ℝ) i j| ≤ lam₁))] :
    glConjugate lam₁ Y =
      if (∀ i : Fin p, (Y : Matrix (Fin p) (Fin p) ℝ) i i = 0) ∧
          (∀ i j : Fin p, i ≠ j → |(Y : Matrix (Fin p) (Fin p) ℝ) i j| ≤ lam₁)
      then 0 else ⊤ := by
  classical
  rw [glConjugate_def, fenchelConjugate_of_posHomog (glPenalty_zero_right lam₁)
    (fun _ ht Z ↦ glPenalty_smul_of_nonneg lam₁ ht Z)]
  refine if_ctx_congr ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hdiag, hoff⟩ Z ↦ ?_⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hz := h (((Y : Matrix (Fin p) (Fin p) ℝ) i i) • TauCeti.symmetricEntry i i)
    have hoff0 : offDiagMatrix (((((Y : Matrix (Fin p) (Fin p) ℝ) i i) •
        TauCeti.symmetricEntry i i : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) = 0 := by
      ext a b; rcases eq_or_ne a b with rfl | hab; · simp
      simp only [offDiagMatrix_apply, hab, ↓reduceIte, Submodule.coe_smul_of_tower,
        TauCeti.coe_symmetricEntry, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
        smul_eq_mul, Matrix.zero_apply]
      split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hab; ring]
    rw [real_inner_smul_left, selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm,
      TauCeti.trace_symmetricEntry_mul_coe, glPenalty_def, hoff0, Matrix.entryL1Norm_zero,
      mul_zero] at hz
    nlinarith
  · have hsingle (a b : Fin p) : (Matrix.single a b (1 : ℝ)).entryL1Norm = 1 := by
      rw [Matrix.entryL1Norm_def, Finset.sum_eq_single a
        (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hr])
        (fun hh ↦ absurd (Finset.mem_univ a) hh), Finset.sum_eq_single b
          (fun c _ hc ↦ by simp [Ne.symm hc]) (fun hh ↦ absurd (Finset.mem_univ b) hh)]; simp
    have htest (t : ℝ) (ht : |t| = 1) :
        2 * (t * (Y : Matrix (Fin p) (Fin p) ℝ) i j) ≤ 2 * lam₁ := by
      let M : Matrix (Fin p) (Fin p) ℝ := Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)
      let E : SymMatrix p := (2 * t) • TauCeti.symmetricEntry i j
      have hz := h E
      have hE_coe : (E : Matrix (Fin p) (Fin p) ℝ) = t • M := by
        ext a b; simp only [E, M, Submodule.coe_smul_of_tower, TauCeti.coe_symmetricEntry,
          Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
        split_ifs <;> ring
      have hoffE :
          offDiagMatrix (E : Matrix (Fin p) (Fin p) ℝ) = (E : Matrix (Fin p) (Fin p) ℝ) := by
        ext a b; rcases eq_or_ne a b with rfl | hab
        · simp [hE_coe, M, show ¬ (i = a ∧ j = a) from fun h' ↦ hij (h'.1.trans h'.2.symm),
            show ¬ (j = a ∧ i = a) from fun h' ↦ hij (h'.2.trans h'.1.symm)]
        · simp [hab]
      have hl1 : (offDiagMatrix (E : Matrix (Fin p) (Fin p) ℝ)).entryL1Norm = 2 := by
        rw [hoffE, hE_coe, Matrix.entryL1Norm_smul, ht, one_mul]
        have hdisj : M.entryL1Norm = (Matrix.single i j (1 : ℝ)).entryL1Norm +
            (Matrix.single j i (1 : ℝ)).entryL1Norm := by
          rw [Matrix.entryL1Norm_def, Matrix.entryL1Norm_def, Matrix.entryL1Norm_def,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [M, Matrix.add_apply, Matrix.single_apply]
          by_cases h1 : i = a ∧ j = b
          · rcases h1 with ⟨rfl, rfl⟩; simp [hij.symm]
          · simp [h1]
        rw [hdisj, hsingle, hsingle]; norm_num
      have hinn : ⟪E, Y⟫_ℝ = 2 * (t * (Y : Matrix (Fin p) (Fin p) ℝ) i j) := by
        dsimp [E]; rw [real_inner_smul_left, selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm,
          TauCeti.trace_symmetricEntry_mul_coe]; ring
      rw [hinn, glPenalty_def, hl1] at hz; linarith
    exact abs_le.mpr ⟨by linarith [htest (-1) (by simp)], by linarith [htest 1 (by simp)]⟩
  · rw [← coe_inner_symMatrix, inner_matrix_apply, glPenalty_def, Matrix.entryL1Norm_def,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [hdiag i]
    · simp only [offDiagMatrix_apply, hij, ↓reduceIte]
      exact (le_abs_self _).trans <| (abs_mul _ _).trans_le <| by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hoff i j hij) (abs_nonneg _)

theorem hubGroupConjugate_eq_ite (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    [Decidable (∀ V : Matrix (Fin p) (Fin p) ℝ,
      ⟪V, Λ⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V)] :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ =
      if ∀ V : Matrix (Fin p) (Fin p) ℝ, ⟪V, Λ⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V
      then 0 else ⊤ := by
  rw [hubGroupConjugate_def]
  exact fenchelConjugate_of_posHomog (hubGroupPenalty_zero D lam₂ lam₃ lam₄ lam₅)
    (fun _ ht V ↦ hubGroupPenalty_smul_of_nonneg D lam₂ lam₃ lam₄ lam₅ ht V) Λ

theorem diag_eq_zero_and_norm_offDiagColCLM_le_of_hubGroupConjugate_lt_top
    {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ < ⊤) (j : Fin p) :
    Λ j j = 0 ∧ ‖offDiagColCLM j Λ‖ ≤
      hubWeight1 D lam₂ lam₄ j * Real.sqrt p + hubWeight2 D lam₃ lam₅ j := by
  classical
  rw [hubGroupConjugate_eq_ite] at hΛ; split_ifs at hΛ with hpol
  · refine ⟨?_, ?_⟩
    · have hdiag := hpol (Matrix.single j j (Λ j j))
      have hcol (k : Fin p) : offDiagColCLM k (Matrix.single j j (Λ j j)) = 0 := by
        ext i; change offDiagColCLM k (Matrix.single j j (Λ j j)) i = 0
        rcases eq_or_ne i k with rfl | hik; · simp
        simp only [offDiagColCLM_apply, hik, ↓reduceIte, Matrix.single_apply]
        split_ifs with h1 <;> [exact absurd (h1.1.symm.trans h1.2) hik; rfl]
      have hpen : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (Matrix.single j j (Λ j j)) = 0 := by
        simp [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def, hcol]
      have hinn : ⟪Matrix.single j j (Λ j j), Λ⟫_ℝ = Λ j j * Λ j j := by
        rw [inner_matrix_apply, Finset.sum_eq_single j
          (fun i _ hij ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hij])
          (fun hh ↦ absurd (Finset.mem_univ j) hh), Finset.sum_eq_single j
            (fun _ _ hkj ↦ by simp [Ne.symm hkj]) (fun hh ↦ absurd (Finset.mem_univ j) hh)]; simp
      nlinarith [hdiag, hpen, hinn]
    · set x : EuclideanSpace ℝ (Fin p) := offDiagColCLM j Λ
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
      · rw [← hx0]; have := hubWeight1_nonneg (D := D) h₂ h₄ j
        have := hubWeight2_nonneg (D := D) h₃ h₅ j; positivity
      · have htest := hpol (offDiagColAdjCLM j x)
        have hinn : ⟪offDiagColAdjCLM j x, Λ⟫_ℝ = ‖x‖ ^ 2 := by
          rw [real_inner_comm, ← inner_offDiagColCLM_eq, real_inner_self_eq_norm_sq]
        have hcol_eq : offDiagColCLM j (offDiagColAdjCLM j x) = x := by
          ext i; rcases eq_or_ne i j with rfl | hij <;> simp [x, *]
        have hcol_ne {k : Fin p} (hkj : k ≠ j) : offDiagColCLM k (offDiagColAdjCLM j x) = 0 := by
          ext i; change offDiagColCLM k (offDiagColAdjCLM j x) i = 0
          by_cases hik : i = k <;> simp [hik, hkj]
        have hpsi : psiPenalty (hubWeight1 D lam₂ lam₄) (offDiagColAdjCLM j x) =
            hubWeight1 D lam₂ lam₄ j * (∑ i : Fin p, |x i|) := by
          rw [psiPenalty_def, Finset.sum_eq_single j (fun _ _ hk ↦ by rw [hcol_ne hk]; simp)
            (fun hh ↦ absurd (Finset.mem_univ j) hh), hcol_eq]
        have hphi : phiPenalty (hubWeight2 D lam₃ lam₅) (offDiagColAdjCLM j x) =
            hubWeight2 D lam₃ lam₅ j * ‖x‖ := by
          rw [phiPenalty_def, Finset.sum_eq_single j (fun _ _ hk ↦ by rw [hcol_ne hk]; simp)
            (fun hh ↦ absurd (Finset.mem_univ j) hh), hcol_eq]
        rw [hubGroupPenalty_def, hpsi, hphi, hinn] at htest
        exact le_of_mul_le_mul_right (a := ‖x‖) (by
          calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
            _ ≤ hubWeight1 D lam₂ lam₄ j * (Real.sqrt p * ‖x‖) +
                  hubWeight2 D lam₃ lam₅ j * ‖x‖ := htest.trans (add_le_add
                (mul_le_mul_of_nonneg_left (l1_le_sqrt_card_mul_norm x)
                  (hubWeight1_nonneg h₂ h₄ j)) le_rfl)
            _ = _ := by ring) hx_pos
  · exact absurd hΛ (lt_irrefl ⊤)

private lemma norm_offDiagMatrix_le_sum_col (V : Matrix (Fin p) (Fin p) ℝ) :
    ‖offDiagMatrix V‖ ≤ ∑ j : Fin p, ‖offDiagColCLM j V‖ := by
  rw [← norm_offDiagStackCLM]
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change ‖offDiagStackCLM p V j‖ ^ 2 ≤ _; rw [offDiagStackCLM_apply, sq]
  exact Finset.single_le_sum (f := fun k ↦ ‖offDiagColCLM j V‖ * ‖offDiagColCLM k V‖)
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)

theorem isCompact_dom_glConjugate {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) :
    IsCompact {Y : SymMatrix p | glConjugate lam₁ Y < ⊤} := by
  classical
  have heq : {Y : SymMatrix p | glConjugate lam₁ Y < ⊤} =
      ⋂ Z : SymMatrix p, {Y : SymMatrix p | ⟪Z, Y⟫_ℝ ≤ glPenalty lam₁ Z} := by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, glConjugate_def,
      fenchelConjugate_of_posHomog (glPenalty_zero_right lam₁)
        (fun _ ht Z ↦ glPenalty_smul_of_nonneg lam₁ ht Z)]
    split_ifs <;> simp_all
  refine Metric.isCompact_of_isClosed_isBounded
    (heq ▸ isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const) <| isBounded_iff_forall_norm_le.mpr ⟨p * lam₁, fun Y hY ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, glConjugate_eq_ite lam₁] at hY; split_ifs at hY with hcond
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg p) h₁)).mp ?_
    have hsum : (∑ _i : Fin p, ∑ _j : Fin p, lam₁ ^ 2) = (p * lam₁) ^ 2 := by simp; ring
    rw [← norm_coe_symMatrix, frobenius_norm_sq_real, ← hsum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [hcond.1 i, zero_pow two_ne_zero]; exact sq_nonneg lam₁
    · exact sq_le_sq.mpr (by simpa [abs_of_nonneg h₁] using hcond.2 i j hij)
  · exact absurd hY (lt_irrefl ⊤)

theorem isCompact_dom_hubGroupConjugate {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    IsCompact {Λ : Matrix (Fin p) (Fin p) ℝ | hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ < ⊤} := by
  classical
  have heq : {Λ : Matrix (Fin p) (Fin p) ℝ | hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ < ⊤} =
      ⋂ V : Matrix (Fin p) (Fin p) ℝ,
        {Λ : Matrix (Fin p) (Fin p) ℝ | ⟪V, Λ⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V} := by
    ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hubGroupConjugate_eq_ite]
    split_ifs <;> simp_all
  refine Metric.isCompact_of_isClosed_isBounded
    (heq ▸ isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const) <| isBounded_iff_forall_norm_le.mpr
        ⟨∑ j : Fin p, (hubWeight1 D lam₂ lam₄ j * Real.sqrt p + hubWeight2 D lam₃ lam₅ j),
          fun Λ hΛ ↦ ?_⟩
  have hcols := fun j ↦
    diag_eq_zero_and_norm_offDiagColCLM_le_of_hubGroupConjugate_lt_top h₂ h₃ h₄ h₅ hΛ j
  have hoff_eq : offDiagMatrix Λ = Λ := by
    ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [(hcols i).1, *]
  rw [← hoff_eq]
  exact (norm_offDiagMatrix_le_sum_col Λ).trans (Finset.sum_le_sum fun j _ ↦ (hcols j).2)

/-! ### Slater Constraint Qualification, Weak Duality, Strong Duality, and KKT Equivalence -/

theorem hasDualSlaterCQ_of_posSemidef_pos_diag {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (hS : (S : Matrix (Fin p) (Fin p) ℝ).PosSemidef)
    (hdiag : ∀ i : Fin p, 0 < (S : Matrix (Fin p) (Fin p) ℝ) i i) (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂)
    (h₄ : 0 ≤ lam₄) (h₂₃ : 0 < lam₂ + lam₃) (h₄₅ : 0 < lam₄ + lam₅) :
    HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅ := by
  classical
  let Y₀ : SymMatrix p := symDiag (Matrix.diag (S : Matrix (Fin p) (Fin p) ℝ)) - S
  let c : ℝ := min (lam₂ + lam₃) (lam₄ + lam₅); have hc : 0 < c := lt_min h₂₃ h₄₅
  let den : ℝ := ‖Y₀‖ + 1; have hden : 0 < den := by positivity
  let ε : ℝ := min (1 / 2) (min (lam₁ / den) (c / (2 * den)))
  have hε_pos : 0 < ε :=
    lt_min (by norm_num) (lt_min (div_pos h₁ hden) (div_pos hc (by positivity)))
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let Y : SymMatrix p := ε • Y₀
  have hΩ_pd : ((S + Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    have hΩ_eq : ((S + Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
        (1 - ε) • (S : Matrix (Fin p) (Fin p) ℝ) +
          Matrix.diagonal (fun i ↦ ε * (S : Matrix (Fin p) (Fin p) ℝ) i i) := by
      ext i j; simp [Y, Y₀, Matrix.diagonal_apply]; split_ifs <;> ring
    rw [hΩ_eq]; exact Matrix.PosDef.posSemidef_add (hS.smul (by linarith))
      (Matrix.PosDef.diagonal fun i ↦ mul_pos hε_pos (hdiag i))
  have hY_diag (i : Fin p) : (Y : Matrix (Fin p) (Fin p) ℝ) i i = 0 := by simp [Y, Y₀]
  have hY_lam : ‖Y‖ ≤ lam₁ := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖Y₀‖ ≤ den) hε_pos.le).trans <|
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hden.le).trans_eq
        (div_mul_cancel₀ lam₁ hden.ne')
  have hY_c : 2 * ‖Y‖ ≤ c := by
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
    exact (by nlinarith [hε_pos] : 2 * (ε * ‖Y₀‖) ≤ ε * (2 * den)).trans <|
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (div_mul_cancel₀ c (by positivity))
  rw [hasDualSlaterCQ_iff]
  refine ⟨mkDual Y (S + Y) Y (symSumAdjCLM p Y), by simpa using hΩ_pd,
    (mem_dualFeasibleSet_iff _ _).mpr ⟨by simp, by simp, by simp,
      by simpa using hΩ_pd.posSemidef⟩, ?_, ?_⟩
  · rw [dualGamma_mkDual, glConjugate_eq_ite lam₁, ite_eq_left_iff.mpr fun hnot ↦
      absurd ⟨hY_diag, fun i j _ ↦ (abs_entry_le_norm _ i j).trans hY_lam⟩ hnot]
    exact EReal.zero_lt_top
  · rw [dualLambda_mkDual, hubGroupConjugate_eq_ite, ite_eq_left_iff.mpr]
    · exact EReal.zero_lt_top
    · refine fun hnot ↦ absurd (fun V ↦ ?_) hnot
      have hoffΛ : offDiagStackAdjCLM p (offDiagStackCLM p (symSumAdjCLM p Y)) =
          symSumAdjCLM p Y := by
        rw [offDiagStackAdjCLM_offDiagStackCLM]
        ext i j; rcases eq_or_ne i j with rfl | hij
        · simp [symSumAdjCLM_apply, hY_diag i]
        · simp [hij]
      have hcol_le (j : Fin p) : ‖offDiagColCLM j (symSumAdjCLM p Y)‖ ≤ c := by
        refine (le_trans ?_ (norm_symSumAdjCLM Y).le).trans hY_c
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq_real, Finset.sum_comm]
        exact (Finset.sum_le_sum fun i _ ↦ by
          by_cases hij : i = j <;> simp [hij, Real.norm_eq_abs, mul_pow, sq_abs, sq_nonneg]).trans
          (Finset.single_le_sum (f := fun k ↦ ∑ i, symSumAdjCLM p Y i k ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      rw [← hoffΛ, ← inner_offDiagStackCLM_eq, PiLp.inner_apply, hubGroupPenalty_def,
        psiPenalty_def, phiPenalty_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc_le : c ≤ hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j := by
        simp only [c, hubWeight1_apply, hubWeight2_apply]
        split_ifs <;> [exact min_le_right _ _; exact min_le_left _ _]
      calc ⟪(offDiagStackCLM p V).ofLp j, (offDiagStackCLM p (symSumAdjCLM p Y)).ofLp j⟫_ℝ
          ≤ ‖offDiagColCLM j V‖ * ‖offDiagColCLM j (symSumAdjCLM p Y)‖ := by
            simpa only [← offDiagStackCLM_apply] using
              real_inner_le_norm (offDiagStackCLM p V j) (offDiagStackCLM p (symSumAdjCLM p Y) j)
        _ ≤ (hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j) * ‖offDiagColCLM j V‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((hcol_le j).trans hc_le)
              (norm_nonneg _)
        _ ≤ hubWeight1 D lam₂ lam₄ j * (∑ i : Fin p, |offDiagColCLM j V i|) +
              hubWeight2 D lam₃ lam₅ j * ‖offDiagColCLM j V‖ := by
            rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (norm_euclidean_le_l1 _)
              (hubWeight1_nonneg h₂ h₄ j)) le_rfl

private lemma log_det_omega_add_card_le {Ω Θ : SymMatrix p}
    (hΩ : (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef) (hΘ : (Θ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    Real.log (Ω : Matrix (Fin p) (Fin p) ℝ).det + (p : ℝ) ≤
      ⟪Ω, Θ⟫_ℝ - Real.log (Θ : Matrix (Fin p) (Fin p) ℝ).det := by
  have htan := Matrix.log_det_le_add_trace_mul_sub hΩ.inv hΘ
  have hdet_inv : Real.log (Ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.det =
      -Real.log (Ω : Matrix (Fin p) (Fin p) ℝ).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have htr : (((Ω : Matrix (Fin p) (Fin p) ℝ)⁻¹)⁻¹ *
      ((Θ : Matrix (Fin p) (Fin p) ℝ) - (Ω : Matrix (Fin p) (Fin p) ℝ)⁻¹)).trace =
      ⟪Ω, Θ⟫_ℝ - (p : ℝ) := by
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), mul_sub,
      Matrix.trace_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin, selfAdjoint.inner_eq_trace_mul, Matrix.trace_mul_comm]
  linarith

private lemma inner_omega_theta_decomp {S Y Ω Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : Ω = S + Y) (hΘ : Θ = Z + symSumCLM p V) :
    ⟪Ω, Θ⟫_ℝ = ⟪S, Θ⟫_ℝ + ⟪Z, Y⟫_ℝ + ⟪V, symSumAdjCLM p Y⟫_ℝ := by
  have hYΘ : ⟪Y, Θ⟫_ℝ = ⟪Z, Y⟫_ℝ + ⟪V, symSumAdjCLM p Y⟫_ℝ := by
    rw [hΘ, inner_add_right, real_inner_comm Z Y, real_inner_comm (symSumCLM p V) Y,
      inner_symSumCLM_eq]
  rw [hΩ, inner_add_left, hYΘ, add_assoc]

private lemma mem_subdifferential_of_polar_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ y : H}
    (hpol : ∀ x : H, ⟪x, y⟫_ℝ ≤ f x) (heq : f x₀ = ⟪x₀, y⟫_ℝ) :
    y ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro x
  simp only [innerₗ_apply_apply, inner_sub_left]; linarith [hpol x]

theorem dhgl_weak_duality {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    {X_P : PrimalSpace p} {X_D : DualSpace p}
    (hP : X_P ∈ primalFeasibleSet p) (hD : X_D ∈ dualFeasibleSet S) :
    dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X_D) (dualOmega X_D) (dualLambda X_D) ≤
      primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X_P) (primalZ X_P) (primalV X_P) := by
  set Θ := primalTheta X_P; set Z := primalZ X_P; set V := primalV X_P
  set Y := dualY X_D; set Ω := dualOmega X_D; set Λ := dualLambda X_D
  by_cases hΘ : (Θ : Matrix (Fin p) (Fin p) ℝ).PosDef
  · by_cases hΩ : (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef
    · by_cases hQ : glConjugate lam₁ Y = ⊤
      · rw [dualMaxObj_eq_neg_dualMinObj, dualMinObj_def, hQ,
          EReal.add_top_of_ne_bot (symNegLogDet_ne_bot Ω),
          EReal.top_add_of_ne_bot (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ)]; simp
      · by_cases hR : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = ⊤
        · rw [dualMaxObj_eq_neg_dualMinObj, dualMinObj_def, hR,
            EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
              ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Y⟩)]; simp
        · have hfyQ := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ (SymMatrix p))
            (f := fun Z' ↦ (glPenalty lam₁ Z' : EReal)) (x := Z) (y := Y)
            (EReal.coe_ne_top _) (glConjugate_def lam₁ Y ▸ hQ)
          rw [innerₗ_apply_apply, EReal.toReal_coe, ← glConjugate_def] at hfyQ
          have hfyR := TauCeti.le_toReal_add_toReal_fenchelConjugate
            (B := innerₗ (Matrix (Fin p) (Fin p) ℝ))
            (f := fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) (x := V) (y := Λ)
            (EReal.coe_ne_top _) (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅ Λ ▸ hR)
          rw [innerₗ_apply_apply, EReal.toReal_coe, ← hubGroupConjugate_def] at hfyR
          have hinner_id := inner_omega_theta_decomp (dualOmega_eq_of_mem_dualFeasibleSet hD)
            (mem_primalFeasibleSet_iff _ |>.mp hP).1
          rw [← sub_eq_zero.mp (mem_dualFeasibleSet_iff S X_D |>.mp hD).2.2.1] at hinner_id
          have hlog := log_det_omega_add_card_le hΩ hΘ
          rw [dualMaxObj_def, primalObj_def, symNegLogDet_of_posDef hΩ, symNegLogDet_of_posDef hΘ,
            ← EReal.coe_toReal hQ (glConjugate_ne_bot lam₁ Y),
            ← EReal.coe_toReal hR (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
            ← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub,
            ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
    · rw [dualMaxObj_eq_neg_dualMinObj, dualMinObj_def, symNegLogDet_of_not_posDef hΩ,
        EReal.top_add_of_ne_bot (glConjugate_ne_bot lam₁ Y),
        EReal.top_add_of_ne_bot (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ)]; simp
  · rw [primalObj_def, symNegLogDet_of_not_posDef hΘ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

theorem isPrimalOptimal_and_isDualOptimal_of_isDhglKKT {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    {Y Ω : SymMatrix p} (h : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω) :
    IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ Z V) ∧
      IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkDual Y Ω Y (symSumAdjCLM p Y)) ∧
      primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V =
        dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω (symSumAdjCLM p Y) := by
  have hΘ_pd := h.posDef_theta; have hΩ_pd := h.posDef_omega
  obtain ⟨hdecomp, hSΩY, hmul, hsubQ, hsubR, hΘ_psd, hΩ_psd⟩ := (isDhglKKT_iff ..).mp h
  have hP_feas : mkPrimal Θ Z V ∈ primalFeasibleSet p :=
    (mem_primalFeasibleSet_iff _).mpr ⟨by simp [hdecomp.symm], by simpa using hΘ_psd⟩
  have hD_feas : mkDual Y Ω Y (symSumAdjCLM p Y) ∈ dualFeasibleSet S :=
    (mem_dualFeasibleSet_iff _ _).mpr ⟨by simpa using hSΩY, by simp, by simp,
      by simpa using hΩ_psd⟩
  have hQ_top : glConjugate lam₁ Y ≠ ⊤ :=
    glConjugate_def lam₁ Y ▸ TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hsubQ
  have hR_top : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (symSumAdjCLM p Y) ≠ ⊤ :=
    hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅ _ ▸
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hsubR
  have hfyQ := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential _ hsubQ
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← glConjugate_def] at hfyQ
  have hfyR := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential _ hsubR
  rw [innerₗ_apply_apply, EReal.toReal_coe, ← hubGroupConjugate_def] at hfyR
  have htr : ⟪Ω, Θ⟫_ℝ = (p : ℝ) := by
    rw [selfAdjoint.inner_eq_trace_mul, hmul, Matrix.trace_one, Fintype.card_fin]
  have hlog_sum : Real.log (Θ : Matrix (Fin p) (Fin p) ℝ).det +
      Real.log (Ω : Matrix (Fin p) (Fin p) ℝ).det = 0 := by
    rw [← Real.log_mul hΘ_pd.det_pos.ne' hΩ_pd.det_pos.ne', ← Matrix.det_mul, hmul,
      Matrix.det_one, Real.log_one]
  have hinner_id := inner_omega_theta_decomp
    (by simpa using dualOmega_eq_of_mem_dualFeasibleSet hD_feas) hdecomp.symm
  have heq : primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V =
      dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω (symSumAdjCLM p Y) := by
    rw [primalObj_def, dualMaxObj_def, symNegLogDet_of_posDef hΘ_pd, symNegLogDet_of_posDef hΩ_pd,
      ← EReal.coe_toReal hQ_top (glConjugate_ne_bot lam₁ Y),
      ← EReal.coe_toReal hR_top (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ _),
      ← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  refine ⟨(isPrimalOptimal_iff_isMinOn_primalFeasibleSet ..).mpr ⟨hP_feas, fun X' hX' ↦ ?_⟩,
    (isDualOptimal_iff_isMaxOn_dualMaxObj ..).mpr ⟨hD_feas, fun X' hX' ↦ ?_⟩, heq⟩
  · simpa only [Set.mem_ofPred_eq, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
      dualY_mkDual, dualOmega_mkDual, dualLambda_mkDual, ← heq] using
      dhgl_weak_duality (D := D) (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃)
        (lam₄ := lam₄) (lam₅ := lam₅) hX' hD_feas
  · have hw := dhgl_weak_duality (D := D) (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃)
      (lam₄ := lam₄) (lam₅ := lam₅) hP_feas hX'
    rw [primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal, heq] at hw
    simpa only [Set.mem_ofPred_eq, dualY_mkDual, dualOmega_mkDual, dualLambda_mkDual] using hw

private def dualPolarSet (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) : Set (SymMatrix p) :=
  {Y | (∀ Z : SymMatrix p, ⟪Z, Y⟫_ℝ ≤ glPenalty lam₁ Z) ∧
    (∀ V : Matrix (Fin p) (Fin p) ℝ,
      ⟪V, symSumAdjCLM p Y⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V)}

private lemma mem_dualPolarSet_iff_lt_top {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (Y : SymMatrix p) : Y ∈ dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅ ↔
      glConjugate lam₁ Y < ⊤ ∧
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (symSumAdjCLM p Y) < ⊤ := by
  classical
  simp only [dualPolarSet, Set.mem_ofPred_eq, glConjugate_def,
    fenchelConjugate_of_posHomog (glPenalty_zero_right lam₁)
      (fun _ ht Z ↦ glPenalty_smul_of_nonneg lam₁ ht Z), hubGroupConjugate_eq_ite]
  constructor
  · rintro ⟨h1, h2⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; exact ⟨EReal.zero_lt_top, EReal.zero_lt_top⟩
  · rintro ⟨h1, h2⟩; split_ifs at h1 h2 with hc1 hc2 <;> simp_all

private lemma convex_dualPolarSet (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) :
    Convex ℝ (dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅) := fun Y₁ h₁ Y₂ h₂ a b ha hb hab ↦
  ⟨fun Z ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h₁.1 Z) ha)
      (mul_le_mul_of_nonneg_left (h₂.1 Z) hb)).trans_eq (by rw [← add_mul, hab, one_mul]),
   fun V ↦ by
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h₁.2 V) ha)
      (mul_le_mul_of_nonneg_left (h₂.2 V) hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

private lemma isCompact_dualPolarSet {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) : IsCompact (dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅) := by
  have heq : dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅ =
      (⋂ Z : SymMatrix p, {Y : SymMatrix p | ⟪Z, Y⟫_ℝ ≤ glPenalty lam₁ Z}) ∩
        ⋂ V : Matrix (Fin p) (Fin p) ℝ,
          {Y : SymMatrix p |
            ⟪V, symSumAdjCLM p Y⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V} := by
    ext Y; simp [dualPolarSet]
  refine (isCompact_dom_glConjugate h₁).of_isClosed_subset (heq ▸
    (isClosed_iInter fun _ ↦ isClosed_le (continuous_const.inner continuous_id)
      continuous_const).inter (isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.inner (symSumAdjCLM p).continuous) continuous_const))
    fun Y hY ↦ ((mem_dualPolarSet_iff_lt_top Y).mp hY).1

private lemma dhglPenalty_nonneg_and_le {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (Θ : SymMatrix p) : 0 ≤ dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ ∧
      (∀ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V →
        dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ ≤
          glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V) := by
  set s := {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V ∧
    r = glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V}
  have hbdd : BddBelow s := ⟨0, fun _ ⟨Z, V, _, hr⟩ ↦
    hr ▸ add_nonneg (glPenalty_nonneg h₁ Z) (hubGroupPenalty_nonneg h₂ h₃ h₄ h₅ V)⟩
  rw [dhglPenalty_def]
  exact ⟨le_csInf ⟨_, Θ, 0, by simp, rfl⟩ fun _ ⟨Z, V, _, hr⟩ ↦
    hr ▸ add_nonneg (glPenalty_nonneg h₁ Z) (hubGroupPenalty_nonneg h₂ h₃ h₄ h₅ V),
    fun Z V hΘ ↦ csInf_le hbdd ⟨Z, V, hΘ, rfl⟩⟩

private lemma dhglPenalty_sublinear_and_continuous {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (0 : SymMatrix p) = 0 ∧
      (∀ A B : SymMatrix p, dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (A + B) ≤
        dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A + dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ B) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ A : SymMatrix p, dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (t • A) =
        t * dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A) ∧
      Continuous (dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ : SymMatrix p → ℝ) := by
  let f := dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅
  change f 0 = 0 ∧ (∀ A B, f (A + B) ≤ f A + f B) ∧
    (∀ t, 0 ≤ t → ∀ A, f (t • A) = t * f A) ∧ Continuous f
  have hle := dhglPenalty_nonneg_and_le (p := p) (D := D) (lam₁ := lam₁) h₁ h₂ h₃ h₄ h₅
  have h0 : f 0 = 0 := le_antisymm (((hle 0).2 0 0 (by simp)).trans_eq (by simp)) (hle 0).1
  have hle_All {A : SymMatrix p} {c : ℝ}
      (hc : ∀ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), A = Z + symSumCLM p V →
        c ≤ glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V) : c ≤ f A := by
    dsimp [f]; rw [dhglPenalty_def]
    exact le_csInf ⟨_, A, 0, by simp, rfl⟩ fun _ ⟨Z, V, hA, hr⟩ ↦ hr ▸ hc Z V hA
  have hadd (A B : SymMatrix p) : f (A + B) ≤ f A + f B := by
    suffices f (A + B) - f B ≤ f A by linarith
    refine hle_All fun Z₁ V₁ hA ↦ ?_
    suffices f (A + B) - (glPenalty lam₁ Z₁ + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V₁) ≤ f B by
      linarith
    refine hle_All fun Z₂ V₂ hB ↦ ?_
    have hub := ((hle (A + B)).2 (Z₁ + Z₂) (V₁ + V₂) (by rw [hA, hB, map_add]; abel)).trans
      (add_le_add (glPenalty_add_le h₁ Z₁ Z₂) (hubGroupPenalty_add_le (D := D) h₂ h₃ h₄ h₅ V₁ V₂))
    change f (A + B) ≤ _ at hub; linarith
  have hsmul_le {t : ℝ} (ht : 0 < t) (A : SymMatrix p) : f (t • A) ≤ t * f A := by
    rw [← div_le_iff₀' ht]; refine hle_All fun Z V hA ↦ (div_le_iff₀' ht).mpr ?_
    exact ((hle (t • A)).2 (t • Z) (t • V) (by rw [hA, smul_add, map_smul])).trans_eq <| by
      rw [glPenalty_smul_of_nonneg lam₁ ht.le,
        hubGroupPenalty_smul_of_nonneg D lam₂ lam₃ lam₄ lam₅ ht.le]; ring
  have hsmul (t : ℝ) (ht : 0 ≤ t) (A : SymMatrix p) : f (t • A) = t * f A := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [h0]
    refine le_antisymm (hsmul_le ht_pos A) ?_
    have hinv := hsmul_le (inv_pos.mpr ht_pos) (t • A); rw [inv_smul_smul₀ ht_pos.ne'] at hinv
    exact (le_div_iff₀' ht_pos).mp (by simpa [div_eq_inv_mul] using hinv)
  refine ⟨h0, hadd, hsmul, continuous_iff_continuousAt.mpr fun A ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hgA : Filter.Tendsto (fun B : SymMatrix p ↦ glPenalty lam₁ (B - A)) (𝓝 A) (𝓝 0) := by
    have hcont : Continuous (fun B : SymMatrix p ↦ glPenalty lam₁ (B - A)) :=
      (continuous_glPenalty lam₁).comp (continuous_id.sub continuous_const)
    simpa [sub_self] using hcont.continuousAt (x := A) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgA
    (fun _ ↦ norm_nonneg _) fun B ↦ ?_
  have hf_le (X Y : SymMatrix p) : f X - f Y ≤ glPenalty lam₁ (X - Y) := by
    have h1' := hadd Y (X - Y); rw [add_sub_cancel] at h1'
    have h2' := (hle (X - Y)).2 (X - Y) 0 (by simp)
    simp only [hubGroupPenalty_zero, add_zero] at h2'; change f (X - Y) ≤ _ at h2'; linarith
  have hsym : glPenalty lam₁ (A - B) = glPenalty lam₁ (B - A) := by
    have hoff : offDiagMatrix (((A - B : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) =
        -offDiagMatrix (((B - A : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [glPenalty_def, glPenalty_def, hoff, Matrix.entryL1Norm_neg]
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hf_le A B], by linarith [hf_le B A]⟩

private lemma exists_dualBar_and_dhglPenalty_eq {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅) :
    ∃ (YBar ΩBar ΘBar : SymMatrix p),
      YBar ∈ dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅ ∧
      ΩBar = S + YBar ∧ (ΩBar : Matrix (Fin p) (Fin p) ℝ).PosDef ∧
      (ΘBar : Matrix (Fin p) (Fin p) ℝ) = (ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹ ∧
      dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ ΘBar = ⟪ΘBar, YBar⟫_ℝ := by
  classical
  set C := dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅
  let φ : SymMatrix p → Matrix (Fin p) (Fin p) ℝ := fun Y ↦ ((S + Y : SymMatrix p) : _)
  have hK_comp : IsCompact (φ '' C) :=
    (isCompact_dualPolarSet h₁).image (continuous_subtype_val.comp
      (continuous_const.add continuous_id))
  have hK_conv : Convex ℝ (φ '' C) := by
    rintro _ ⟨Y₁, hY₁, rfl⟩ _ ⟨Y₂, hY₂, rfl⟩ a b ha hb hab
    refine ⟨a • Y₁ + b • Y₂, convex_dualPolarSet D lam₁ lam₂ lam₃ lam₄ lam₅ hY₁ hY₂ ha hb hab, ?_⟩
    ext i j; simp only [φ, Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    linear_combination -((S : Matrix (Fin p) (Fin p) ℝ) i j) * hab
  obtain ⟨X₀, hΩ₀_pd, hX₀_feas, hQ₀, hR₀⟩ := (hasDualSlaterCQ_iff ..).mp hslater
  have hY₀_mem : dualY X₀ ∈ C := (mem_dualPolarSet_iff_lt_top (dualY X₀)).mpr
    ⟨by rwa [← dualGamma_eq_of_mem_dualFeasibleSet hX₀_feas],
     by rwa [← sub_eq_zero.mp (mem_dualFeasibleSet_iff S X₀ |>.mp hX₀_feas).2.2.1]⟩
  have hΩ₀_eq := dualOmega_eq_of_mem_dualFeasibleSet hX₀_feas
  obtain ⟨M, ⟨⟨YBar, hYBar_C, hM_eq⟩, hM_pd, hM_min⟩, _⟩ :=
    Matrix.existsUnique_isMinOn_neg_log_det_posDef hK_comp hK_conv ⟨φ (dualY X₀),
      ⟨dualY X₀, hY₀_mem, rfl⟩, by
        change ((S + dualY X₀ : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef
        rwa [← hΩ₀_eq]⟩
  let ΩBar : SymMatrix p := S + YBar
  have hΩBar_coe : (ΩBar : Matrix (Fin p) (Fin p) ℝ) = M := hM_eq
  have hΩBar_pd : (ΩBar : Matrix (Fin p) (Fin p) ℝ).PosDef := hΩBar_coe ▸ hM_pd
  let ΘBar : SymMatrix p := symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp hΩBar_pd.inv.isHermitian)
  have hΘBar_coe : (ΘBar : Matrix (Fin p) (Fin p) ℝ) = (ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
    coe_symOfIsSymm _
  have hlog_max := (Matrix.isMinOn_negLogDetEReal_iff_log_det_le hM_pd).mp hM_min
  have hpol_max : ∀ Y ∈ C, ⟪ΘBar, Y⟫_ℝ ≤ ⟪ΘBar, YBar⟫_ℝ := fun Y hY ↦ by
    have htr := Matrix.trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det hK_conv
      ⟨YBar, hYBar_C, hM_eq⟩ hM_pd hlog_max ⟨Y, hY, rfl⟩ (selfAdjoint.isHermitian_coe (S + Y))
    have hdiff : φ Y - M = ((Y - YBar : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) := by
      dsimp [φ]; rw [← hM_eq]; dsimp [φ]; simp
    rw [hdiff, ← hΩBar_coe, ← hΘBar_coe, ← selfAdjoint.inner_eq_trace_mul, inner_sub_left] at htr
    linarith [real_inner_comm Y ΘBar, real_inner_comm YBar ΘBar]
  obtain ⟨hd0, hd_add, hd_smul, hd_cont⟩ :=
    dhglPenalty_sublinear_and_continuous (p := p) (D := D) h₁ h₂ h₃ h₄ h₅
  let P_dhgl : SymMatrix p → EReal := fun Θ ↦ (dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ : EReal)
  have hconj (Y : SymMatrix p) :
      TauCeti.fenchelConjugate (innerₗ (SymMatrix p)) P_dhgl Y = if Y ∈ C then 0 else ⊤ := by
    rw [fenchelConjugate_of_posHomog hd0 hd_smul]
    refine if_ctx_congr ⟨fun h ↦ ⟨fun Z ↦ ?_, fun V ↦ ?_⟩, fun ⟨hQ', hR'⟩ Θ ↦ ?_⟩
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    · exact (h Z).trans (((dhglPenalty_nonneg_and_le h₁ h₂ h₃ h₄ h₅ Z).2 Z 0 (by simp)).trans_eq
        (by simp))
    · rw [← inner_symSumCLM_eq]
      exact (h (symSumCLM p V)).trans (((dhglPenalty_nonneg_and_le h₁ h₂ h₃ h₄ h₅ _).2 0 V
        (by simp)).trans_eq (by simp))
    · rw [dhglPenalty_def]
      refine le_csInf ⟨_, Θ, 0, by simp, rfl⟩ fun _ ⟨Z, V, hΘ, hr⟩ ↦ ?_
      rw [hr, hΘ, inner_add_left, inner_symSumCLM_eq]; exact add_le_add (hQ' Z) (hR' V)
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_coe_of_sublinear hd_add hd_smul)
    (EReal.continuous_coe_iff.mpr hd_cont).lowerSemicontinuous (fun _ ↦ EReal.coe_ne_bot _)) ΘBar
  have hbiconj_val : TauCeti.fenchelConjugate (innerₗ (SymMatrix p))
      (TauCeti.fenchelConjugate (innerₗ (SymMatrix p)) P_dhgl) ΘBar = (⟪ΘBar, YBar⟫_ℝ : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (SymMatrix p)) fun Y ↦ ?_) ?_
    · rw [hconj Y]; split_ifs with hY
      · rw [innerₗ_apply_apply, sub_zero, EReal.coe_le_coe_iff]
        linarith [hpol_max Y hY, real_inner_comm Y ΘBar]
      · simp
    · rw [TauCeti.fenchelConjugate_apply]; refine le_iSup_of_le YBar ?_
      rw [hconj YBar, ite_eq_left_iff.mpr fun h ↦ absurd hYBar_C h,
        innerₗ_apply_apply, sub_zero, real_inner_comm YBar ΘBar]
  exact ⟨YBar, ΩBar, ΘBar, hYBar_C, rfl, hΩBar_pd, hΘBar_coe,
    EReal.coe_eq_coe_iff.mp (hbiconj.symm.trans hbiconj_val)⟩

theorem exists_isDhglKKT_of_isPrimalOptimal {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    (hopt : IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ Z V)) :
    ∃ Y Ω : SymMatrix p, IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  obtain ⟨YBar, ΩBar, ΘBar, hYBar_C, hΩBar_eq, hΩBar_pd, hΘBar_coe, hdhgl_eq⟩ :=
    exists_dualBar_and_dhglPenalty_eq h₁ h₂ h₃ h₄ h₅ hslater
  have hΘBar_pd : (ΘBar : Matrix (Fin p) (Fin p) ℝ).PosDef := hΘBar_coe ▸ hΩBar_pd.inv
  obtain ⟨hP_feas, hP_min⟩ := (isPrimalOptimal_iff_isMinOn_primalFeasibleSet ..).mp hopt
  have hΘ_pd : (Θ : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    have h1_feas : mkPrimal (symOne p) (symOne p) 0 ∈ primalFeasibleSet p :=
      (mem_primalFeasibleSet_iff _).mpr ⟨by simp, by simpa using Matrix.PosDef.one.posSemidef⟩
    have hle := hP_min h1_feas
    simp only [Set.mem_ofPred_eq, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal] at hle
    refine (symNegLogDet_lt_top_iff Θ).mp ?_; by_contra hnot
    rw [primalObj_def, eq_top_iff.mpr (not_lt.mp hnot),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), primalObj_def, symNegLogDet_symOne,
      add_zero] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  have hval_le_dhgl :
      (⟪S, Θ⟫_ℝ + glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V -
          Real.log (Θ : Matrix (Fin p) (Fin p) ℝ).det) -
        (⟪S, ΘBar⟫_ℝ - Real.log (ΘBar : Matrix (Fin p) (Fin p) ℝ).det) ≤ ⟪ΘBar, YBar⟫_ℝ := by
    rw [← hdhgl_eq, dhglPenalty_def]
    refine le_csInf ⟨_, ΘBar, 0, by simp, rfl⟩ fun _ ⟨Z', V', hZ', hr⟩ ↦ hr ▸ ?_
    have hfeas' : mkPrimal ΘBar Z' V' ∈ primalFeasibleSet p :=
      (mem_primalFeasibleSet_iff _).mpr ⟨by simp [hZ'], by simpa using hΘBar_pd.posSemidef⟩
    have hle := hP_min hfeas'
    simp only [Set.mem_ofPred_eq, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
      primalObj_def, symNegLogDet_of_posDef hΘ_pd, symNegLogDet_of_posDef hΘBar_pd,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have htr_bar : ⟪S, ΘBar⟫_ℝ + ⟪ΘBar, YBar⟫_ℝ = (p : ℝ) := by
    rw [real_inner_comm YBar ΘBar, ← inner_add_left, ← hΩBar_eq, selfAdjoint.inner_eq_trace_mul,
      hΘBar_coe, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin]
  have hlog_bar : -Real.log (ΘBar : Matrix (Fin p) (Fin p) ℝ).det =
      Real.log (ΩBar : Matrix (Fin p) (Fin p) ℝ).det := by
    rw [hΘBar_coe, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg]
  rw [mem_primalFeasibleSet_iff, primalTheta_mkPrimal, primalZ_mkPrimal,
    primalV_mkPrimal] at hP_feas
  have hinner_id := inner_omega_theta_decomp hΩBar_eq hP_feas.1
  have hQ_le := hYBar_C.1 Z; have hR_le := hYBar_C.2 V
  have hlog_le := log_det_omega_add_card_le hΩBar_pd hΘ_pd
  have hmul : (Θ : Matrix (Fin p) (Fin p) ℝ) * (ΩBar : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    have htan_eq : Real.log (Θ : Matrix (Fin p) (Fin p) ℝ).det =
        Real.log (ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹.det +
          (((ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹)⁻¹ *
            ((Θ : Matrix (Fin p) (Fin p) ℝ) - (ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹)).trace := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
        Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne'), mul_sub,
        Matrix.trace_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne'),
        Matrix.trace_one, Fintype.card_fin,
        Matrix.trace_mul_comm (ΩBar : Matrix (Fin p) (Fin p) ℝ), ← selfAdjoint.inner_eq_trace_mul]
      linarith
    rw [← (Matrix.log_det_eq_add_trace_mul_sub_iff hΩBar_pd.inv hΘ_pd).mp htan_eq]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne')
  exact ⟨YBar, ΩBar, (isDhglKKT_iff ..).mpr ⟨hP_feas.1.symm, by rw [hΩBar_eq]; abel, hmul,
    mem_subdifferential_of_polar_eq hYBar_C.1 (by linarith),
    mem_subdifferential_of_polar_eq hYBar_C.2 (by linarith),
    hΘ_pd.posSemidef, hΩBar_pd.posSemidef⟩⟩

theorem isPrimalOptimal_iff_exists_isDhglKKT {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅) :
    IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Θ Z V) ↔
      ∃ Y Ω : SymMatrix p, IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω :=
  ⟨exists_isDhglKKT_of_isPrimalOptimal h₁ h₂ h₃ h₄ h₅ hslater,
    fun ⟨_, _, hkkt⟩ ↦ (isPrimalOptimal_and_isDualOptimal_of_isDhglKKT hkkt).1⟩

theorem exists_isDhglKKT_of_hasDualSlaterCQ {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅) :
    ∃ (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p),
      IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  classical
  obtain ⟨YBar, ΩBar, ΘBar, hYBar_C, hΩBar_eq, hΩBar_pd, hΘBar_coe, hdhgl_eq⟩ :=
    exists_dualBar_and_dhglPenalty_eq h₁ h₂ h₃ h₄ h₅ hslater
  let good : Finset (Fin p) := Finset.univ.filter fun j ↦
    0 < hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j
  let c : ℝ := if h : good.Nonempty then
    good.inf' h (fun j ↦ hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j) else 1
  have hc : 0 < c := by
    dsimp only [c]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
    · exact zero_lt_one
  let B : ℝ := glPenalty lam₁ ΘBar; have hB : 0 ≤ B := glPenalty_nonneg h₁ ΘBar
  let R : ℝ := (p : ℝ) * (‖ΘBar‖ + B / c); have hR : 0 ≤ R := by positivity
  let g : Matrix (Fin p) (Fin p) ℝ → ℝ := fun V ↦
    glPenalty lam₁ (ΘBar - symSumCLM p V) + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V
  have hg_cont : Continuous g :=
    ((continuous_glPenalty lam₁).comp (continuous_const.sub (symSumCLM p).continuous)).add
      (continuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
  obtain ⟨VBar, _, hVBar_min⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hg_cont.continuousOn
  let ZBar : SymMatrix p := ΘBar - symSumCLM p VBar
  have hg_le_all (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (hZV : ΘBar = Z + symSumCLM p V) :
      g VBar ≤ glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
    by_cases hle : glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V ≤ B
    · let V' : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
        if i = j then 0 else if j ∈ good then V i j
        else if i ∈ good then (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j - V j i
        else (1 / 2 : ℝ) * (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
      have hw1_nn (j : Fin p) : 0 ≤ hubWeight1 D lam₂ lam₄ j := hubWeight1_nonneg h₂ h₄ j
      have hw2_nn (j : Fin p) : 0 ≤ hubWeight2 D lam₃ lam₅ j := hubWeight2_nonneg h₃ h₅ j
      have hhub_eq : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' =
          hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
        rw [hubGroupPenalty_def, hubGroupPenalty_def, psiPenalty_def, psiPenalty_def,
          phiPenalty_def, phiPenalty_def]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          (Finset.sum_congr rfl fun j _ ↦ ?_)
        · by_cases hj : j ∈ good
          · rw [show offDiagColCLM j V' = offDiagColCLM j V by
              ext i; by_cases hij : i = j <;> simp [V', hij, hj]]
          · have hsum0 : hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j ≤ 0 := by
              simpa [good] using hj
            rw [show hubWeight1 D lam₂ lam₄ j = 0 by linarith [hw1_nn j, hw2_nn j]]; simp
        · by_cases hj : j ∈ good
          · rw [show offDiagColCLM j V' = offDiagColCLM j V by
              ext i; by_cases hij : i = j <;> simp [V', hij, hj]]
          · have hsum0 : hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j ≤ 0 := by
              simpa [good] using hj
            rw [show hubWeight2 D lam₃ lam₅ j = 0 by linarith [hw1_nn j, hw2_nn j]]; simp
      have hgl_le : glPenalty lam₁ (ΘBar - symSumCLM p V') ≤ glPenalty lam₁ Z := by
        rw [glPenalty_def, glPenalty_def, Matrix.entryL1Norm_def, Matrix.entryL1Norm_def]
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) h₁
        by_cases hij : i = j
        · simp [hij]
        · simp only [offDiagMatrix_apply, hij, ↓reduceIte, Submodule.coe_sub, coe_symSumCLM_apply,
            Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
          by_cases hj : j ∈ good <;> by_cases hi : i ∈ good
          · have hZij : (Z : Matrix (Fin p) (Fin p) ℝ) i j =
                (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j - (V i j + V j i) := by
              have h := congrFun (congrFun (congrArg Subtype.val hZV) i) j
              simp only [Submodule.coe_add, coe_symSumCLM_apply, Matrix.add_apply,
                Matrix.transpose_apply] at h; linarith
            simp [V', hij, Ne.symm hij, hj, hi, hZij]
          · simp [V', hij, Ne.symm hij, hj, hi, selfAdjoint.coe_apply_comm ΘBar i j]
          · simp [V', hij, Ne.symm hij, hj, hi]
          · have h0 : (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j -
                ((1 / 2 : ℝ) * (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j +
                  (1 / 2 : ℝ) * (ΘBar : Matrix (Fin p) (Fin p) ℝ) j i) = 0 := by
              rw [selfAdjoint.coe_apply_comm ΘBar i j]; ring
            simp only [V', Matrix.of_apply, hij, Ne.symm hij, hj, hi, ↓reduceIte]
            rw [h0, abs_zero]; exact abs_nonneg _
      have hV_good {i j : Fin p} (hij : i ≠ j) (hj : j ∈ good) : |V i j| ≤ B / c := by
        rw [le_div_iff₀ hc]
        have hc_le : c ≤ hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j := by
          dsimp only [c]; rw [dite_eq_left ⟨j, hj⟩]; exact Finset.inf'_le _ hj
        have hcol_le : |V i j| ≤ ‖offDiagColCLM j V‖ := by
          simpa [offDiagColCLM_apply, hij, Real.norm_eq_abs] using
            PiLp.norm_apply_le (offDiagColCLM j V) i
        have hterm_le : hubWeight1 D lam₂ lam₄ j * (∑ k : Fin p, |offDiagColCLM j V k|) +
            hubWeight2 D lam₃ lam₅ j * ‖offDiagColCLM j V‖ ≤
            hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
          rw [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def]
          exact add_le_add (Finset.single_le_sum (f := fun k ↦ hubWeight1 D lam₂ lam₄ k *
              ∑ r : Fin p, |offDiagColCLM k V r|)
              (fun k _ ↦ mul_nonneg (hw1_nn k) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              (Finset.mem_univ j))
            (Finset.single_le_sum (f := fun k ↦ hubWeight2 D lam₃ lam₅ k * ‖offDiagColCLM k V‖)
              (fun k _ ↦ mul_nonneg (hw2_nn k) (norm_nonneg _)) (Finset.mem_univ j))
        have h1' : (hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j) * ‖offDiagColCLM j V‖ ≤
            hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
          rw [add_mul]
          exact (add_le_add (mul_le_mul_of_nonneg_left (norm_euclidean_le_l1 _) (hw1_nn j))
            le_rfl).trans hterm_le
        calc |V i j| * c = c * |V i j| := mul_comm _ _
          _ ≤ (hubWeight1 D lam₂ lam₄ j + hubWeight2 D lam₃ lam₅ j) * ‖offDiagColCLM j V‖ :=
              mul_le_mul hc_le hcol_le (abs_nonneg _) (add_nonneg (hw1_nn j) (hw2_nn j))
          _ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := h1'
          _ ≤ B := by linarith [glPenalty_nonneg h₁ Z]
      have hV'_norm : ‖V'‖ ≤ R := by
        refine (sq_le_sq₀ (norm_nonneg _) hR).mp ?_
        rw [← real_inner_self_eq_norm_sq, inner_matrix_apply, ← show
          (∑ _i : Fin p, ∑ _j : Fin p, (‖ΘBar‖ + B / c) ^ 2) = R ^ 2 by
            dsimp only [R]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_; rw [← sq]
        have hent : |V' i j| ≤ ‖ΘBar‖ + B / c := by
          change |if i = j then 0 else if j ∈ good then V i j else
            if i ∈ good then (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j - V j i
            else (1 / 2 : ℝ) * (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j| ≤ ‖ΘBar‖ + B / c
          split_ifs with hij hj hi
          · rw [abs_zero]; positivity
          · exact (hV_good hij hj).trans (by linarith [norm_nonneg ΘBar])
          · have hθ := abs_entry_le_norm (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
            rw [norm_coe_symMatrix] at hθ
            exact (abs_sub _ _).trans (add_le_add hθ (hV_good (Ne.symm hij) hi))
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hθ := abs_entry_le_norm (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
            rw [norm_coe_symMatrix] at hθ
            linarith [div_nonneg hB hc.le, abs_nonneg ((ΘBar : Matrix (Fin p) (Fin p) ℝ) i j)]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ ‖ΘBar‖ + B / c)]; exact hent)
      exact (hVBar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hV'_norm)).trans
        (by dsimp only [g]; linarith)
    · push Not at hle
      exact (hVBar_min (Metric.mem_closedBall_self hR)).trans
        (by simpa [g, B] using hle.le)
  have hg_eq : g VBar = ⟪ΘBar, YBar⟫_ℝ := by
    rw [← hdhgl_eq]; refine le_antisymm ?_
      ((dhglPenalty_nonneg_and_le h₁ h₂ h₃ h₄ h₅ ΘBar).2 ZBar VBar (by dsimp [ZBar]; abel))
    rw [dhglPenalty_def]
    exact le_csInf ⟨_, ΘBar, 0, by simp, rfl⟩ fun _ ⟨Z, V, hZV, hr⟩ ↦ hr ▸ hg_le_all Z V hZV
  have hZBar_Y : ⟪ΘBar, YBar⟫_ℝ = ⟪ZBar, YBar⟫_ℝ + ⟪VBar, symSumAdjCLM p YBar⟫_ℝ := by
    rw [show ΘBar = ZBar + symSumCLM p VBar by dsimp [ZBar]; abel,
      inner_add_left, inner_symSumCLM_eq]
  have hQ_le := hYBar_C.1 ZBar; have hR_le := hYBar_C.2 VBar
  have hΘBar_pd : (ΘBar : Matrix (Fin p) (Fin p) ℝ).PosDef := hΘBar_coe ▸ hΩBar_pd.inv
  exact ⟨ΘBar, ZBar, VBar, YBar, ΩBar, (isDhglKKT_iff ..).mpr
    ⟨by dsimp [ZBar]; abel, by rw [hΩBar_eq]; abel,
     by rw [hΘBar_coe]; exact Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne'),
     mem_subdifferential_of_polar_eq hYBar_C.1 (by dsimp [g, ZBar] at hg_eq; linarith),
     mem_subdifferential_of_polar_eq hYBar_C.2 (by dsimp [g, ZBar] at hg_eq; linarith),
     hΘBar_pd.posSemidef, hΩBar_pd.posSemidef⟩⟩


end
end Papers.arxiv_2308_08852
