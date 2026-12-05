module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.QuantumMMOT
public import Papers.arxiv_2306_16763.SeralmConvergence

/-!
# Equimass Repulsive Coulomb MMOT Model for S-ERALM

Entrywise gradient, objective, Lipschitz, and Gibbs-kernel spectral bounds for the 3-electron
equimass discretized repulsive Coulomb multi-marginal optimal transport (MMOT) objective, together
with the adapted 2-block S-ERALM trajectory and measurable high-degree feasible event construction
under standard Lean axioms.

## Main declarations

* `equimass_margin_and_sampling`: marginal normalization, `minMarginWeight`, uniform shrinkage
  `samplingProb`, and `diamBound` identities on equimass marginals `ρ = (1 / K, ..., 1 / K)`.
* `mmot_coulomb_bounds`: nonnegativity and upper bounds on `mmotGrad`, strict positivity and upper
  bound on `mmotObj` at `X₀`, block Lipschitz constant bounds, and step-size admissibility for the
  repulsive Coulomb MMOT system.
* `exists_equimass_seralm_model`: construction of an adapted 2-block S-ERALM trajectory and
  measurable feasible event `Feas` satisfying `HasSeralmKernelSampling` with uniform inclusion
  probability `n_s / K^2`.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3 and Theorem 2 and Section 5.1:
  `equimass_margin_and_sampling`, `mmot_coulomb_bounds`, `exists_equimass_seralm_model`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-- Marginal normalization, `minMarginWeight`, uniform `samplingProb`, and `diamBound` identities
for equimass marginals `ρ = fun _ ↦ 1 / K` (`1 ≤ K`). -/
theorem equimass_margin_and_sampling {K : ℕ} (hK : 1 ≤ K) :
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    (∀ j, 0 ≤ ρ j) ∧ (∑ j, ρ j = 1) ∧
    minMarginWeight ρ ρ = 1 / ((K : ℝ) * (K : ℝ)) ∧
    (∀ (M : Matrix (Fin K) (Fin K) ℝ) j k,
      samplingProb 0 ρ ρ M j k = 1 / ((K : ℝ) * (K : ℝ))) ∧
    diamBound ρ ρ = 1 / Real.sqrt K := by
  intro ρ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hρ_pos : ∀ j : Fin K, 0 < ρ j := fun _ ↦ one_div_pos.2 hK_pos
  have hw_eq : minMarginWeight ρ ρ = 1 / ((K : ℝ) * (K : ℝ)) := by
    refine le_antisymm
      (minMarginWeight_le_inv_card ⟨⟨0, hK⟩, hρ_pos ⟨0, hK⟩⟩ ⟨⟨0, hK⟩, hρ_pos ⟨0, hK⟩⟩) ?_
    simpa [ρ] using minMarginWeight_ge_of_quasiUniform (q := 1) hK hK hρ_pos hρ_pos
      (fun _ _ ↦ by simp [ρ]) (fun _ _ ↦ by simp [ρ])
  have hsamp : ∀ (M : Matrix (Fin K) (Fin K) ℝ) j k,
      samplingProb 0 ρ ρ M j k = 1 / ((K : ℝ) * (K : ℝ)) := fun M j k ↦ by
    have hsq : ∀ j' k' : Fin K, Real.sqrt (ρ j' * ρ k') = (1 : ℝ) / K := fun _ _ ↦ by
      dsimp only [ρ]; rw [← sq, Real.sqrt_sq (by positivity)]
    simp only [samplingProb_def, zero_mul, sub_zero, one_mul, zero_add, hsq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hK_pos.ne']
  have hvec : ‖ρ‖ = (1 : ℝ) / K := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by simp [ρ])
    (by simpa [ρ, Real.norm_eq_abs, abs_of_pos hK_pos] using norm_le_pi_norm ρ ⟨0, hK⟩)
  have hdiam : diamBound ρ ρ = 1 / Real.sqrt K := by
    rw [diamBound_def, hvec, min_self, eq_div_iff (Real.sqrt_pos.2 hK_pos).ne', mul_assoc,
      mul_comm ((1 : ℝ) / K), ← mul_assoc, Real.mul_self_sqrt hK_pos.le,
      mul_one_div_cancel hK_pos.ne']
  exact ⟨fun j ↦ (hρ_pos j).le, by simp [ρ, Finset.sum_const, mul_inv_cancel₀ hK_pos.ne'],
    hw_eq, hsamp, hdiam⟩

/-- Gradient, objective, Lipschitz-constant, and step-size admissibility bounds for the 2-block
(3-electron) equimass discretized repulsive Coulomb MMOT objective with mesh spacing `1 / scale`
and penalty `β = scale / K`. -/
theorem mmot_coulomb_bounds {K : ℕ} (hK : 2 ≤ K) {scale : ℝ} (hscale : 0 < scale) :
    let m : Fin 2 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let bary : Fin K → ℝ := fun r ↦ (r : ℝ) / scale
    let C : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun r c ↦ if r = c then 0 else |bary r - bary c|⁻¹
    let β : ℝ := scale / K
    let L : ℝ := Real.sqrt (2 : ℕ) *
      (‖fun l : Fin K ↦ (ρ l)⁻¹‖ * matNorm C + |β| * ‖fun l ↦ ((ρ l)⁻¹) ^ 2‖)
    let X₀ : BlockMatrix m m := fun i ↦ outerProd (a i) (a i)
    (∀ r c, 0 ≤ C r c) ∧
    (∀ Y ∈ multiTransportPolytope a a, ∀ i r c,
      0 ≤ mmotGrad C ρ β i Y r c ∧ mmotGrad C ρ β i Y r c ≤ 4 * scale) ∧
    0 < mmotObj C ρ β X₀ ∧ mmotObj C ρ β X₀ ≤ 10 * scale ∧
    0 < L ∧ L ≤ Real.sqrt (2 : ℕ) * ((K : ℝ) ^ 2 * scale + (K : ℝ) * scale) ∧
    (mmotObj C ρ β X₀ - 0) /
      (2 * (maxDiamBound a a) ^ 2 * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1)) ≤ 1 := by
  intro m ρ a bary C β L X₀
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hρ_nn, hρ_sum, _, _, hdiam⟩ := equimass_margin_and_sampling hK1
  have hC_nn : ∀ r c, 0 ≤ C r c := fun r c ↦ by
    dsimp only [C]; rw [Matrix.of_apply]; split_ifs; exacts [le_rfl, inv_nonneg.2 (abs_nonneg _)]
  have hC_hi : ∀ r c, C r c ≤ scale := fun r c ↦ by
    dsimp only [C]; rw [Matrix.of_apply]; split_ifs with hrc
    · exact hscale.le
    · have hge1 : (1 : ℝ) ≤ |(r : ℝ) - (c : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrc) with hlt | hgt
        · have hle : (r.val : ℝ) + 1 ≤ (c.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have hle : (c.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hdiv : (1 : ℝ) / scale ≤ |bary r - bary c| := by
        dsimp only [bary]; rw [← sub_div, abs_div, abs_of_pos hscale]
        exact div_le_div_of_nonneg_right hge1 hscale.le
      exact (inv_anti₀ (one_div_pos.2 hscale) hdiv).trans_eq (by rw [one_div, inv_inv])
  have hβ_pos : 0 < β := div_pos hscale hK_pos
  have hM1 : ∀ r c : Fin K, 0 ≤ (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) r c ∧
      (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) r c ≤ scale := fun r c ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc; simp only [C, Matrix.of_apply, ↓reduceIte, zero_add, Matrix.diagonal_apply_eq,
        ρ, one_div, inv_inv, β]; rw [div_mul_cancel₀ _ hK_pos.ne']; exact ⟨hscale.le, le_rfl⟩
    · simp only [Matrix.diagonal_apply_ne _ hrc, mul_zero, add_zero]; exact ⟨hC_nn r c, hC_hi r c⟩
  have hQ_bd : ∀ {W : Matrix (Fin K) (Fin K) ℝ}, (∀ r c, 0 ≤ W r c) → (∀ r c, W r c ≤ scale) →
      ∀ {M : Matrix (Fin K) (Fin K) ℝ}, M ∈ transportPolytope ρ ρ → ∀ r c,
        0 ≤ (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * M * W +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * M)) r c ∧
        (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * M * W +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * M)) r c ≤ 2 * scale := by
    intro W hW_nn hW_hi M hM r c
    have hM_nn := (mem_transportPolytope_iff.1 hM).1
    have hM_row := ((Matrix.hasMarginals_def M ρ ρ).1 (mem_transportPolytope_iff.1 hM).2).1 r
    have hd1 : Matrix.diagonal (fun l : Fin K ↦ (ρ l)⁻¹) * M =
        Matrix.of fun x l ↦ (K : ℝ) * M x l := by
      ext x l; simp [Matrix.diagonal_mul, ρ]
    have hd2 : Matrix.diagonal (fun l : Fin K ↦ ((ρ l)⁻¹) ^ 2) * M =
        Matrix.of fun x y ↦ (K : ℝ) ^ 2 * M x y := by
      ext x y; simp [Matrix.diagonal_mul, ρ]
    rw [hd1, hd2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    have ht1_hi : ∑ l : Fin K, ((K : ℝ) * M r l) * W l c ≤ scale :=
      (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hW_hi l c)
        (mul_nonneg hK_pos.le (hM_nn r l))).trans_eq
        (by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hM_row, ρ];
            field_simp [hK_pos.ne'])
    have hM_rc_le : M r c ≤ (1 : ℝ) / K :=
      (Finset.single_le_sum (fun l _ ↦ hM_nn r l) (Finset.mem_univ c)).trans_eq hM_row
    have ht2_hi : β * ((K : ℝ) ^ 2 * M r c) ≤ scale :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_rc_le (sq_nonneg _))
        hβ_pos.le).trans_eq (by dsimp only [β]; field_simp [hK_pos.ne'])
    exact ⟨add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg hK_pos.le (hM_nn r l))
      (hW_nn l c)) (mul_nonneg hβ_pos.le (mul_nonneg (sq_nonneg _) (hM_nn r c))), by linarith⟩
  have hgrad_bd : ∀ Y ∈ multiTransportPolytope a a, ∀ i r c,
      0 ≤ mmotGrad C ρ β i Y r c ∧ mmotGrad C ρ β i Y r c ≤ 4 * scale := fun Y hY i r c ↦ by
    rw [mmotGrad_def, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 2 ↦ i < j))
        (Finset.univ.filter (fun j : Fin 2 ↦ j < i)) :=
      Finset.disjoint_left.2 fun j h1 h2 ↦ lt_asymm (Finset.mem_filter.1 h1).2
        (Finset.mem_filter.1 h2).2
    have hcard_le1 : ((Finset.univ.filter (fun j : Fin 2 ↦ i < j)) ∪
        (Finset.univ.filter (fun j : Fin 2 ↦ j < i))).card ≤ 1 := by
      have hsub : (Finset.univ.filter (fun j : Fin 2 ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin 2 ↦ j < i)) ⊆ Finset.univ.erase i := fun j hj ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_erase.2 ⟨hj.elim ne_of_gt ne_of_lt, Finset.mem_univ j⟩
      simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using Finset.card_le_card hsub
    have hsum_2s : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j), (2 * scale)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j < i), (2 * scale)) ≤ 2 * scale := by
      rw [← Finset.sum_union hdisj, Finset.sum_const, nsmul_eq_mul]
      have hc1 : (((Finset.univ.filter (fun j : Fin 2 ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin 2 ↦ j < i))).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard_le1
      nlinarith
    have hs_gt_hi : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * Y j * C +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * Y j)) r c) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j), (2 * scale) :=
      Finset.sum_le_sum fun j _ ↦ (hQ_bd hC_nn hC_hi (hY j) r c).2
    have hs_lt_hi : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j < i),
        (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * Y j * Cᵀ +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * Y j)) r c) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j < i), (2 * scale) :=
      Finset.sum_le_sum fun j _ ↦
        (hQ_bd (W := Cᵀ) (fun x y ↦ hC_nn y x) (fun x y ↦ hC_hi y x) (hY j) r c).2
    exact ⟨add_nonneg (add_nonneg (hM1 r c).1
      (Finset.sum_nonneg fun j _ ↦ (hQ_bd hC_nn hC_hi (hY j) r c).1))
      (Finset.sum_nonneg fun j _ ↦
        (hQ_bd (W := Cᵀ) (fun x y ↦ hC_nn y x) (fun x y ↦ hC_hi y x) (hY j) r c).1),
      by linarith [(hM1 r c).2]⟩
  have hX₀_mem : X₀ ∈ multiTransportPolytope a a :=
    fun _ ↦ outerProd_mem_transportPolytope hρ_nn hρ_nn hρ_sum hρ_sum
  have hinner_nn : ∀ {M W : Matrix (Fin K) (Fin K) ℝ}, M ∈ transportPolytope ρ ρ →
      (∀ r c, 0 ≤ W r c) → 0 ≤ matInner M W := fun hM hW ↦ by
    rw [matInner_def]; exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg ((mem_transportPolytope_iff.1 hM).1 r c) (hW r c)
  have hinner_le : ∀ {M W : Matrix (Fin K) (Fin K) ℝ}, M ∈ transportPolytope ρ ρ →
      {B : ℝ} → (∀ r c, W r c ≤ B) → matInner M W ≤ B := fun {M W} hM {B} hW ↦ by
    rw [matInner_def]
    refine (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hW r c) ((mem_transportPolytope_iff.1 hM).1 r c)).trans_eq ?_
    simp_rw [← Finset.sum_mul]
    rw [(mem_transportPolytope_iff.1 hM).2.sum_sum_eq, hρ_sum, one_mul]
  have hfX₀_hi : mmotObj C ρ β X₀ ≤ 10 * scale := by
    rw [mmotObj_def]
    have hs1 : ∑ i : Fin 2, matInner (X₀ i) (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) ≤
        2 * scale :=
      (Finset.sum_le_sum fun (i : Fin 2) _ ↦ hinner_le (hX₀_mem i) fun r c ↦
        (hM1 r c).2).trans_eq
        (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hs2 : (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        matInner (X₀ i) (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * X₀ j * C +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * X₀ j))) ≤ 8 * scale :=
      (Finset.sum_le_sum fun (i : Fin 2) _ ↦
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          hinner_nn (hX₀_mem i) fun r c ↦ (hQ_bd hC_nn hC_hi (hX₀_mem j) r c).1).trans
        (Finset.sum_le_sum fun j _ ↦ hinner_le (hX₀_mem i) fun r c ↦
          (hQ_bd hC_nn hC_hi (hX₀_mem j) r c).2)).trans_eq
        (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    linarith
  have hfX₀_pos : 0 < mmotObj C ρ β X₀ := by
    rw [mmotObj_def]; let z : Fin K := ⟨0, hK1⟩
    have h00_pos : 0 < X₀ 0 z z * (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) z z := by
      have hx : 0 < X₀ 0 z z := by dsimp only [X₀, a, ρ]; rw [outerProd_apply]; positivity
      have hc : (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) z z = scale := by
        simp [C, ρ, β, div_mul_cancel₀ _ hK_pos.ne']
      rw [hc]; exact mul_pos hx hscale
    have hmat0 : 0 < matInner (X₀ 0) (C + β • Matrix.diagonal (fun l ↦ (ρ l)⁻¹)) := by
      rw [matInner_def]
      exact lt_of_lt_of_le h00_pos ((Finset.single_le_sum (fun c _ ↦ mul_nonneg
        ((mem_transportPolytope_iff.1 (hX₀_mem 0)).1 z c) (hM1 z c).1) (Finset.mem_univ z)).trans
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg
          ((mem_transportPolytope_iff.1 (hX₀_mem 0)).1 r c) (hM1 r c).1) (Finset.mem_univ z)))
    have hs1_pos := lt_of_lt_of_le hmat0 (Finset.single_le_sum
      (fun (i : Fin 2) _ ↦ hinner_nn (hX₀_mem i) fun r c ↦ (hM1 r c).1) (Finset.mem_univ 0))
    have hs2_nn : 0 ≤ ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        matInner (X₀ i) (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) * X₀ j * C +
          β • (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) * X₀ j)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        hinner_nn (hX₀_mem i) fun r c ↦ (hQ_bd hC_nn hC_hi (hX₀_mem j) r c).1
    linarith
  have hv1 : ‖fun l : Fin K ↦ (ρ l)⁻¹‖ = K := le_antisymm
    ((pi_norm_le_iff_of_nonneg hK_pos.le).2 fun _ ↦ by simp [ρ])
    (by simpa [ρ, Real.norm_eq_abs, abs_of_pos hK_pos] using
      norm_le_pi_norm (fun l : Fin K ↦ (ρ l)⁻¹) ⟨0, hK1⟩)
  have hv2 : ‖fun l : Fin K ↦ ((ρ l)⁻¹) ^ 2‖ = (K : ℝ) ^ 2 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun _ ↦ by simp [ρ])
    (by
      have hle := norm_le_pi_norm (fun l : Fin K ↦ ((ρ l)⁻¹) ^ 2) ⟨0, hK1⟩
      simpa only [ρ, one_div, inv_inv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K : ℝ))]
        using hle)
  have hC_norm : matNorm C ≤ (K : ℝ) * scale := by
    refine le_of_sq_le_sq ?_ (by positivity); rw [matNorm_sq]
    exact (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
      pow_le_pow_left₀ (hC_nn r c) (hC_hi r c) 2).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hβK2 : β * (K : ℝ) ^ 2 = (K : ℝ) * scale := by
    dsimp only [β]; field_simp [hK_pos.ne']
  have hL_lo : Real.sqrt (2 : ℕ) * ((K : ℝ) * scale) ≤ L := by
    dsimp only [L]; rw [hv1, hv2, abs_of_pos hβ_pos, hβK2]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hK_pos.le (matNorm_nonneg C))) (Real.sqrt_nonneg _)
  have hL_hi : L ≤ Real.sqrt (2 : ℕ) * ((K : ℝ) ^ 2 * scale + (K : ℝ) * scale) := by
    dsimp only [L]; rw [hv1, hv2, abs_of_pos hβ_pos, hβK2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
  have hmaxD : maxDiamBound a a = 1 / Real.sqrt K := le_antisymm
    ((maxDiamBound_le_iff (by positivity)).2 fun _ ↦ hdiam.le)
    (hdiam ▸ diamBound_le_maxDiamBound a a 0)
  have hstep_le1 : (mmotObj C ρ β X₀ - 0) /
      (2 * (maxDiamBound a a) ^ 2 * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1)) ≤ 1 := by
    have hmaxD_sq : (maxDiamBound a a) ^ 2 = 1 / (K : ℝ) := by
      rw [hmaxD, div_pow, one_pow, Real.sq_sqrt hK_pos.le]
    have hden_ge : 16 * scale ≤
        2 * (maxDiamBound a a) ^ 2 * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1) := by
      rw [hmaxD_sq]
      have h1 : (K : ℝ) * scale * (1 / (K : ℝ)) = scale := by field_simp [hK_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_lo (show (0 : ℝ) ≤ 4 * (1 / (K : ℝ)) by positivity))
        (show (0 : ℝ) ≤ 2 * Real.sqrt (2 : ℕ) + 1 by positivity)
      have h3 : 4 * (1 / (K : ℝ)) * (Real.sqrt (2 : ℕ) * ((K : ℝ) * scale)) *
          (2 * Real.sqrt (2 : ℕ) + 1) = 16 * scale + 4 * Real.sqrt (2 : ℕ) * scale := by
        calc 4 * (1 / (K : ℝ)) * (Real.sqrt (2 : ℕ) * ((K : ℝ) * scale)) *
              (2 * Real.sqrt (2 : ℕ) + 1)
            = 4 * ((K : ℝ) * scale * (1 / (K : ℝ))) *
                (2 * (Real.sqrt (2 : ℕ)) ^ 2 + Real.sqrt (2 : ℕ)) := by ring
          _ = 16 * scale + 4 * Real.sqrt (2 : ℕ) * scale := by
                rw [h1, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (2 : ℕ))]; ring
      have h4 : 0 ≤ 4 * Real.sqrt (2 : ℕ) * scale := by positivity
      calc 16 * scale ≤ 16 * scale + 4 * Real.sqrt (2 : ℕ) * scale := le_add_of_nonneg_right h4
        _ = 4 * (1 / (K : ℝ)) * (Real.sqrt (2 : ℕ) * ((K : ℝ) * scale)) *
              (2 * Real.sqrt (2 : ℕ) + 1) := h3.symm
        _ ≤ 4 * (1 / (K : ℝ)) * L * (2 * Real.sqrt (2 : ℕ) + 1) := h2
        _ = 2 * (1 / (K : ℝ)) * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1) := by ring
    rw [div_le_one (lt_of_lt_of_le (by positivity) hden_ge)]; linarith
  exact ⟨hC_nn, hgrad_bd, hfX₀_pos, hfX₀_hi, lt_of_lt_of_le (by positivity) hL_lo, hL_hi, hstep_le1⟩

private lemma gibbsKernel_opNorm_ge_of_entry_le {K : ℕ} (hK : 1 ≤ K) {lam B : ℝ}
    (hlam : 0 < lam) {M : Matrix (Fin K) (Fin K) ℝ}
    (hM_nn : ∀ r c, 0 ≤ M r c) (hM_hi : ∀ r c, M r c ≤ B * lam) :
    (∀ r c, gibbsKernel M lam r c ∈ Set.Icc (Real.exp (-B)) 1) ∧
    ((K + K : ℕ) : ℝ) ^ (1 : ℝ) / (2 * Real.exp B) ≤ ‖gibbsKernel M lam‖ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  let Ψ := gibbsKernel M lam
  have hIcc : ∀ r c, Ψ r c ∈ Set.Icc (Real.exp (-B)) 1 := fun r c ↦ by
    dsimp only [Ψ]; rw [gibbsKernel_apply]
    refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hM_nn r c)) hlam.le)⟩
    rw [le_div_iff₀ hlam]; linarith [hM_hi r c]
  refine ⟨hIcc, ?_⟩
  let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let z : EuclideanSpace ℝ (Fin K) := (EuclideanSpace.equiv (Fin K) ℝ).symm (Ψ *ᵥ u.ofLp)
  have hu_sq : ‖u‖ ^ 2 = (K : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hz_le : ‖z‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * (K : ℝ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) (Matrix.l2_opNorm_mulVec Ψ u) 2
    rwa [mul_pow, hu_sq] at h1
  have hz_ge : (K : ℝ) * ((K : ℝ) * Real.exp (-B)) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine (le_of_eq ?_).trans (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin K ↦ ((K : ℝ) * Real.exp (-B)) ^ 2) fun r _ ↦ ?_)
    · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr : (K : ℝ) * Real.exp (-B) ≤ z.ofLp r := by
      simp only [z, PiLp.coe_symm_continuousLinearEquiv, Matrix.mulVec, dotProduct, u, mul_one]
      exact (le_of_eq (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])).trans (Finset.sum_le_sum (s := Finset.univ)
          (f := fun _ : Fin K ↦ Real.exp (-B)) fun c _ ↦ (hIcc r c).1)
    simpa [sq] using pow_le_pow_left₀ (by positivity) hr 2
  have hΨ_ge : (K : ℝ) * Real.exp (-B) ≤ ‖Ψ‖ := le_of_sq_le_sq (by nlinarith) (norm_nonneg Ψ)
  refine (le_of_eq ?_).trans hΨ_ge
  rw [Nat.cast_add, Real.rpow_one, Real.exp_neg]; field_simp [(Real.exp_pos B).ne']; ring

private lemma measurable_of_suppHistory {K tMax : ℕ} (pConst : Fin K → Fin K → ℝ)
    (F : (∀ (_ : Fin tMax) (_ : Fin 2), Finset (Fin K × Fin K)) → ℝ) :
    Measurable fun ω : SeralmSampleSpace (fun _ : Fin 2 ↦ K) (fun _ : Fin 2 ↦ K) tMax ↦
      F (fun s l ↦ unifSampledSupport pConst (ω s l)) := by
  intro S _
  let Hist := ∀ (_ : Fin tMax) (_ : Fin 2), Finset (Fin K × Fin K)
  let _ : DecidablePred fun H : Hist ↦ F H ∈ S := Classical.decPred _
  have hfib : ∀ H : Hist, MeasurableSet
      {ω : SeralmSampleSpace (fun _ : Fin 2 ↦ K) (fun _ : Fin 2 ↦ K) tMax |
        (fun s l ↦ unifSampledSupport pConst (ω s l)) = H} := fun H ↦ by
    rw [show {ω : SeralmSampleSpace (fun _ : Fin 2 ↦ K) (fun _ : Fin 2 ↦ K) tMax |
        (fun s l ↦ unifSampledSupport pConst (ω s l)) = H} =
        ⋂ s : Fin tMax, ⋂ l : Fin 2, {ω | unifSampledSupport pConst (ω s l) = H s l} by
      ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun l ↦
      (measurableSet_unifSampledSupport_pred pConst (· = H s l)).preimage
        ((measurable_pi_apply l).comp (measurable_pi_apply s))
  rw [show (fun ω : SeralmSampleSpace (fun _ : Fin 2 ↦ K) (fun _ : Fin 2 ↦ K) tMax ↦
      F (fun s l ↦ unifSampledSupport pConst (ω s l))) ⁻¹' S =
      ⋃ H ∈ (Finset.univ : Finset Hist).filter (fun H ↦ F H ∈ S),
        {ω | (fun s l ↦ unifSampledSupport pConst (ω s l)) = H} by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hS, hH⟩ ↦ hH ▸ hS⟩]
  exact Finset.measurableSet_biUnion _ fun H _ ↦ hfib H

/-- Construction of an adapted 2-block S-ERALM trajectory `(X, Xtilde)` and measurable high-degree
feasible event `Feas` on `SeralmSampleSpace` for equimass marginals `ρ = 1 / K` (`γ = 0`, `ν = 1`,
`ε = 1`), satisfying `HasSeralmKernelSampling`, uniform inclusion probability `n_s / K^2`,
`0 < P.real Feas`, and the high-probability bound when `5 / 8 < n_s / K^2`. -/
theorem exists_equimass_seralm_model {K tMax n_s : ℕ} (hK : 1 ≤ K)
    {alpha lamHat B : ℝ} (halpha : 0 < alpha ∧ alpha ≤ 1) (hlam : 0 < lamHat)
    (grad : ∀ _ : Fin 2, BlockMatrix (fun _ : Fin 2 ↦ K) (fun _ : Fin 2 ↦ K) →
      Matrix (Fin K) (Fin K) ℝ)
    (hgrad : ∀ Y ∈ multiTransportPolytope (fun _ : Fin 2 ↦ fun _ : Fin K ↦ (1 : ℝ) / K)
      (fun _ : Fin 2 ↦ fun _ : Fin K ↦ (1 : ℝ) / K),
      ∀ i r c, 0 ≤ grad i Y r c ∧ grad i Y r c ≤ B * lamHat)
    (hns_lb : 8 * ((K + K : ℕ) : ℝ) ^ (1 - 2 * (1 : ℝ)) *
        (Real.log ((K + K : ℕ) : ℝ)) ^ 4 /
        ((1 - 0) * minMarginWeight (fun _ : Fin K ↦ (1 : ℝ) / K) (fun _ : Fin K ↦ (1 : ℝ) / K) *
          (Real.log (1 + 1)) ^ 4) ≤ (n_s : ℝ))
    (hns_cap : (n_s : ℝ) ≤ (K : ℝ) * (K : ℝ)) :
    let m : Fin 2 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let X₀ : BlockMatrix m m := fun i ↦ outerProd (a i) (a i)
    let pVal : ℝ := (n_s : ℝ) / ((K : ℝ) * (K : ℝ))
    ∃ (X Xtilde : SeralmSampleSpace m m tMax → ℕ → BlockMatrix m m)
      (Feas : Set (SeralmSampleSpace m m tMax)),
      IsAdaptedSeralmTrajectory a a alpha tMax X₀ X Xtilde ∧
      MeasurableSet Feas ∧
      HasSeralmKernelSampling a a grad lamHat 0 1 (2 * Real.exp B) (4 * Real.exp (2 * B)) 1
        (fun _ ↦ n_s) tMax X Xtilde Feas ∧
      (∀ ω (t : Fin tMax) i j k,
        inclusionProb n_s (samplingProb 0 (a i) (a i) (X ω t.val i)) j k = pVal) ∧
      0 < (seralmMeasure m m tMax).real Feas ∧
      (5 / 8 < pVal →
        (max 0 (1 - 2 * (K : ℝ) * Real.exp (-2 * (pVal - 5 / 8) ^ 2 * (K : ℝ)))) ^ (2 * tMax) ≤
          (seralmMeasure m m tMax).real Feas) := by
  classical
  intro m ρ a X₀ pVal
  let pConst : Fin K → Fin K → ℝ := fun _ _ ↦ pVal
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  obtain ⟨hρ_nn, hρ_sum, hw_eq, hsamp_eq, _⟩ := equimass_margin_and_sampling hK
  have hX₀_mem : X₀ ∈ multiTransportPolytope a a :=
    fun _ ↦ outerProd_mem_transportPolytope hρ_nn hρ_nn hρ_sum hρ_sum
  have h2KK : (2 : ℝ) ≤ ((K + K : ℕ) : ℝ) := Nat.cast_le.2 (Nat.add_le_add hK hK)
  have hns_pos : (0 : ℝ) < (n_s : ℝ) := lt_of_lt_of_le (div_pos (mul_pos (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((K + K : ℕ) : ℝ)) _))
    (pow_pos (Real.log_pos (by linarith)) 4))
    (mul_pos (mul_pos (by norm_num) (by rw [hw_eq]; positivity))
      (pow_pos (Real.log_pos (by norm_num)) 4))) hns_lb
  have hpVal_Ioc : pVal ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hns_pos (mul_pos hK_pos hK_pos), (div_le_one (mul_pos hK_pos hK_pos)).2 hns_cap⟩
  have hp_eq : ∀ (M : Matrix (Fin K) (Fin K) ℝ),
      inclusionProb n_s (samplingProb 0 ρ ρ M) = pConst := fun M ↦ by
    ext j k; rw [inclusionProb_def, hsamp_eq,
      min_eq_right ((mul_one_div (n_s : ℝ) _).symm ▸ hpVal_Ioc.2), mul_one_div]
  let solveBlock (C_mat : Matrix (Fin K) (Fin K) ℝ) (S : Finset (Fin K × Fin K)) :
      Matrix (Fin K) (Fin K) ℝ :=
    if (Matrix.sparseTransportPolytope S ρ ρ).Nonempty then
      Matrix.sparseEntropicOpt S lamHat ρ ρ (effectiveCost C_mat lamHat pConst S)
    else outerProd ρ ρ
  have hsolve_mem : ∀ C_mat S, solveBlock C_mat S ∈ transportPolytope ρ ρ := fun C_mat S ↦ by
    dsimp only [solveBlock]; split_ifs with hne
    · exact sparseTransportPolytope_subset_transportPolytope S ρ ρ
        (Matrix.sparseEntropicOpt_mem hlam hne _)
    · exact outerProd_mem_transportPolytope hρ_nn hρ_nn hρ_sum hρ_sum
  let stepRec (Y : BlockMatrix m m) (I_s : Fin 2 → Finset (Fin K × Fin K)) :
      BlockMatrix m m × BlockMatrix m m :=
    let T0 := solveBlock (grad 0 Y) (I_s 0)
    let Y1 : BlockMatrix m m := Function.update Y 0 ((1 - alpha) • Y 0 + alpha • T0)
    let T1 := solveBlock (grad 1 Y1) (I_s 1)
    (fun i ↦ if i = 0 then T0 else T1, Function.update Y1 1 ((1 - alpha) • Y 1 + alpha • T1))
  have hstep_props : ∀ (Y : BlockMatrix m m) (I_s : Fin 2 → Finset (Fin K × Fin K)),
      let p := stepRec Y I_s
      (∀ i, p.1 i ∈ transportPolytope ρ ρ) ∧
      (∀ i, p.2 i = (1 - alpha) • Y i + alpha • p.1 i) ∧
      updatePrefix Y p.2 0 = Y ∧
      updatePrefix Y p.2 1 = Function.update Y 0 ((1 - alpha) • Y 0 + alpha • p.1 0) ∧
      (∀ i, p.1 i = solveBlock (grad i (updatePrefix Y p.2 i.val)) (I_s i)) := by
    intro Y I_s p
    have hp2_0 : p.2 0 = (1 - alpha) • Y 0 + alpha • p.1 0 := by dsimp only [p, stepRec]; simp
    have hp2_1 : p.2 1 = (1 - alpha) • Y 1 + alpha • p.1 1 := by dsimp only [p, stepRec]; simp
    have hup1 : updatePrefix Y p.2 1 = Function.update Y 0 ((1 - alpha) • Y 0 + alpha • p.1 0) := by
      funext j; fin_cases j
      · change updatePrefix Y p.2 1 0 = _
        rw [updatePrefix_apply_lt Y p.2 Nat.zero_lt_one, hp2_0]; simp
      · change updatePrefix Y p.2 1 (1 : Fin 2) = _
        rw [updatePrefix_apply_ge Y p.2 (le_refl 1)]; simp
    refine ⟨fun i ↦ by fin_cases i <;> dsimp only [p, stepRec] <;> simp [hsolve_mem],
      fun i ↦ by fin_cases i; exacts [hp2_0, hp2_1],
      updatePrefix_zero Y p.2, hup1, fun i ↦ ?_⟩
    fin_cases i
    · change p.1 0 = solveBlock (grad 0 (updatePrefix Y p.2 0)) (I_s 0); rw [updatePrefix_zero]; rfl
    · change p.1 1 = solveBlock (grad 1 (updatePrefix Y p.2 1)) (I_s 1)
      rw [hup1]; dsimp only [p, stepRec]; simp
  let runHist (H : ∀ (_ : Fin tMax) (_ : Fin 2), Finset (Fin K × Fin K)) :
      ℕ → BlockMatrix m m × BlockMatrix m m :=
    Nat.rec (X₀, fun _ ↦ outerProd ρ ρ) fun s prev ↦
      if hs : s < tMax then let nxt := stepRec prev.1 (H ⟨s, hs⟩); (nxt.2, nxt.1)
      else (prev.1, fun _ ↦ outerProd ρ ρ)
  let histOf (ω : SeralmSampleSpace m m tMax) :
      ∀ (_ : Fin tMax) (_ : Fin 2), Finset (Fin K × Fin K) :=
    fun s l ↦ unifSampledSupport pConst (ω s l)
  let X : SeralmSampleSpace m m tMax → ℕ → BlockMatrix m m := fun ω s ↦ (runHist (histOf ω) s).1
  let Xtilde : SeralmSampleSpace m m tMax → ℕ → BlockMatrix m m :=
    fun ω s ↦ if hs : s < tMax then (stepRec (X ω s) (histOf ω ⟨s, hs⟩)).1
      else fun _ ↦ outerProd ρ ρ
  have hX_succ : ∀ ω (t : Fin tMax), X ω (t.val + 1) = (stepRec (X ω t.val) (histOf ω t)).2 :=
    fun ω t ↦ by
      have h : runHist (histOf ω) (t.val + 1) =
          if hs : t.val < tMax then
            let nxt := stepRec (runHist (histOf ω) t.val).1 (histOf ω ⟨t.val, hs⟩)
            (nxt.2, nxt.1)
          else ((runHist (histOf ω) t.val).1, fun _ ↦ outerProd ρ ρ) := rfl
      simp only [X, h, t.isLt, ↓reduceDIte]
  have htraj : IsAdaptedSeralmTrajectory a a alpha tMax X₀ X Xtilde := by
    refine ⟨halpha.1, halpha.2, hX₀_mem, fun _ ↦ rfl, fun ω t i ↦ ?_, fun ω t i ↦ ?_,
      fun t i j k ↦ ?_, fun t i ω₁ ω₂ hω ↦ ?_⟩
    · dsimp only [Xtilde]; simp only [t.isLt, ↓reduceDIte]
      exact (hstep_props (X ω t.val) (histOf ω t)).1 i
    · rw [hX_succ ω t]; dsimp only [Xtilde]; simp only [t.isLt, ↓reduceDIte]
      exact (hstep_props (X ω t.val) (histOf ω t)).2.1 i
    · have heq : (fun ω : SeralmSampleSpace m m tMax ↦ Xtilde ω t.val i j k) =
          fun ω ↦ (stepRec (runHist (histOf ω) t.val).1 (histOf ω t)).1 i j k :=
        funext fun ω ↦ by dsimp only [Xtilde]; simp [t.isLt, histOf, X]
      rw [heq]; exact measurable_of_suppHistory pConst fun H ↦
        (stepRec (runHist H t.val).1 (H t)).1 i j k
    · have hX_prev : ∀ s ≤ t.val, X ω₁ s = X ω₂ s := by
        intro s hs; induction s with
        | zero => rfl
        | succ s ih =>
          have hs_lt : s < tMax :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_trans hs (Nat.le_of_lt t.isLt))
          let r : Fin tMax := ⟨s, hs_lt⟩
          have hr_lt : r < t := Fin.mk_lt_mk.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hs)
          have hI_eq : histOf ω₁ r = histOf ω₂ r :=
            funext fun l ↦ congrArg (unifSampledSupport pConst) (hω r l (Or.inl hr_lt))
          rw [show X ω₁ (s + 1) = X ω₁ (r.val + 1) from rfl, hX_succ ω₁ r,
            show X ω₂ (s + 1) = X ω₂ (r.val + 1) from rfl, hX_succ ω₂ r,
            ih (Nat.le_of_succ_le hs), hI_eq]
      have hXt_eq := hX_prev t.val le_rfl
      dsimp only [Xtilde]; simp only [t.isLt, ↓reduceDIte]
      fin_cases i
      · have h0 : histOf ω₁ t 0 = histOf ω₂ t 0 :=
          congrArg (unifSampledSupport pConst) (hω t 0 (Or.inr ⟨rfl, le_rfl⟩))
        dsimp only [stepRec]; simp [hXt_eq, h0]
      · have h0 : histOf ω₁ t 0 = histOf ω₂ t 0 :=
          congrArg (unifSampledSupport pConst) (hω t 0 (Or.inr ⟨rfl, by decide⟩))
        have h1 : histOf ω₁ t 1 = histOf ω₂ t 1 :=
          congrArg (unifSampledSupport pConst) (hω t 1 (Or.inr ⟨rfl, le_rfl⟩))
        dsimp only [stepRec]; simp [hXt_eq, h0, h1]
  let E_f (t : Fin tMax) (i : Fin 2) (ω : SeralmSampleSpace m m tMax) : Prop :=
    let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
    let I := unifSampledSupport pConst (ω t i)
    let Ψhat := sampledKernel (gibbsKernel (grad i P_cur) lamHat) pConst I
    Matrix.HasStrictSupportFeasible I ρ ρ ∧ ∃ uStar vStar,
      IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
      dualScalingFactor lamHat Ψhat uStar vStar ≤ 4 * Real.exp (2 * B)
  let Feas : Set (SeralmSampleSpace m m tMax) := {ω | ∀ t i, E_f t i ω}
  have hEf_meas : ∀ t i, MeasurableSet {ω | E_f t i ω} := fun t i ↦ by
    let indF (H : ∀ (_ : Fin tMax) (_ : Fin 2), Finset (Fin K × Fin K)) : ℝ :=
      let Yt := (runHist H t.val).1
      let P_cur := updatePrefix Yt (stepRec Yt (H t)).2 i.val
      let Ψhat := sampledKernel (gibbsKernel (grad i P_cur) lamHat) pConst (H t i)
      if Matrix.HasStrictSupportFeasible (H t i) ρ ρ ∧ ∃ uStar vStar,
          IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
          dualScalingFactor lamHat Ψhat uStar vStar ≤ 4 * Real.exp (2 * B)
      then 1 else 0
    have hpre : {ω | E_f t i ω} = (fun ω ↦ indF (histOf ω)) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_Ioi, indF]
      rw [← hX_succ ω t]; change E_f t i ω ↔ (if E_f t i ω then (1 : ℝ) else 0) > 0
      split_ifs with h <;> simp [h]
    rw [hpre]; exact measurableSet_Ioi.preimage (measurable_of_suppHistory pConst indF)
  have hFeas_meas : MeasurableSet Feas :=
    (show Feas = ⋂ (t : Fin tMax) (i : Fin 2), {ω | E_f t i ω} by ext ω; simp [Feas]) ▸
      MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun i ↦ hEf_meas t i
  have hC_prop : ∀ ω (t : Fin tMax) (i : Fin 2),
      let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
      (∀ r c, 0 ≤ grad i P_cur r c) ∧
      (((m i + m i : ℕ) : ℝ) ^ (1 : ℝ) / (2 * Real.exp B) ≤ ‖gibbsKernel (grad i P_cur) lamHat‖) ∧
      (∀ r c, gibbsKernel (grad i P_cur) lamHat r c ∈ Set.Icc (Real.exp (-B)) 1) := by
    intro ω t i
    have hP_mem := updatePrefix_mem_multiTransportPolytope
      (htraj.mem_polytope ω t.val (Nat.le_of_lt t.isLt))
      (htraj.mem_polytope ω (t.val + 1) (Nat.succ_le_of_lt t.isLt)) i.val
    obtain ⟨hIcc, hnorm_ge⟩ := gibbsKernel_opNorm_ge_of_entry_le hK hlam
      (fun r c ↦ (hgrad _ hP_mem i r c).1) (fun r c ↦ (hgrad _ hP_mem i r c).2)
    exact ⟨fun r c ↦ (hgrad _ hP_mem i r c).1, hnorm_ge, hIcc⟩
  have hFeas_pos : 0 < (seralmMeasure m m tMax).real Feas := by
    let Cube : Set (SeralmSampleSpace m m tMax) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Iio pVal
    have hCube_sub : Cube ⊆ Feas := fun ω hω t i ↦ by
      have hfull : unifSampledSupport pConst (ω t i) = Finset.univ := by
        ext q; dsimp only [pConst]
        simp only [mem_unifSampledSupport_iff, Finset.mem_univ, iff_true]
        exact hω t trivial i trivial q trivial
      dsimp only [E_f]; rw [hfull]
      obtain ⟨⟨uStar, vStar, hmin⟩, hall⟩ := exists_dualMin_and_dualScalingFactor_le_of_high_degree
        (I := Finset.univ) hK (by omega : 5 * K < 8 * K)
        (fun j ↦ by simp [Finset.filter_true, Finset.card_univ, Fintype.card_fin])
        (fun k ↦ by simp [Finset.filter_true, Finset.card_univ, Fintype.card_fin])
        hlam (Real.exp_pos (-B)) hpVal_Ioc.1 (hC_prop ω t i).2.2
        (fun j k ↦ ⟨le_rfl, le_rfl⟩ : ∀ j k, pConst j k ∈ Set.Icc pVal pVal)
      have hsc_eq : 4 * (pVal / pVal) ^ 2 / (Real.exp (-B)) ^ 2 = 4 * Real.exp (2 * B) := by
        rw [div_self hpVal_Ioc.1.ne', one_pow, mul_one, Real.exp_neg, inv_pow, div_inv_eq_mul,
          ← Real.exp_nat_mul, Nat.cast_ofNat]
      refine ⟨hasStrictSupportFeasible_of_high_degree hK (by omega : K < 2 * K)
        (fun j ↦ by simp [Finset.filter_true, Finset.card_univ, Fintype.card_fin])
        (fun k ↦ by simp [Finset.filter_true, Finset.card_univ, Fintype.card_fin]),
        uStar, vStar, hmin, ?_⟩
      simpa only [hsc_eq] using hall uStar vStar hmin
    have h1d : unif01Measure (Set.Iio pVal) = ENNReal.ofReal pVal := by
      rw [unif01Measure_def, Measure.restrict_apply measurableSet_Iio,
        show Set.Iio pVal ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 pVal from Set.ext fun u ↦
          ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hpVal_Ioc.2⟩⟩,
        Real.volume_Ico, sub_zero]
    have hCube_meas : seralmMeasure m m tMax Cube =
        (ENNReal.ofReal pVal) ^ (tMax * (2 * (K * K))) := by
      dsimp only [m]; simp only [Cube, seralmMeasure_def, unifStepMeasure_def, Measure.pi_pi, h1d,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
      rw [← pow_mul, ← pow_mul]; ring
    have hCube_real_pos : 0 < (seralmMeasure m m tMax).real Cube := by
      rw [Measure.real, hCube_meas, ← ENNReal.ofReal_pow hpVal_Ioc.1.le,
        ENNReal.toReal_ofReal (pow_nonneg hpVal_Ioc.1.le _)]
      exact pow_pos hpVal_Ioc.1 _
    exact lt_of_lt_of_le hCube_real_pos (measureReal_mono hCube_sub)
  have hFeas_high : 5 / 8 < pVal →
      (max 0 (1 - 2 * (K : ℝ) * Real.exp (-2 * (pVal - 5 / 8) ^ 2 * (K : ℝ)))) ^ (2 * tMax) ≤
        (seralmMeasure m m tMax).real Feas := fun hp_min ↦ by
    let θ_base : ℝ := max 0 (1 - 2 * (K : ℝ) * Real.exp (-2 * (pVal - 5 / 8) ^ 2 * (K : ℝ)))
    have hEf_adapt : ∀ t i (ω₁ ω₂ : SeralmSampleSpace m m tMax),
        (∀ t' i', (t' < t ∨ (t' = t ∧ i' ≤ i)) → ω₁ t' i' = ω₂ t' i') →
        (E_f t i ω₁ ↔ E_f t i ω₂) := fun t i ω₁ ω₂ hω ↦ by
      obtain ⟨_, hP⟩ := htraj.predictable_at t i fun t' i' hlt ↦
        hω t' i' (hlt.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2.le⟩)
      dsimp only [E_f]; rw [hP, hω t i (Or.inr ⟨rfl, le_rfl⟩)]
    have hEf_cond : ∀ t i (ω : SeralmSampleSpace m m tMax),
        (∀ t' i', (t' < t ∨ (t' = t ∧ i' < i)) → E_f t' i' ω) →
        θ_base ≤ (unifStepMeasure (m i) (m i)).real
          {u | E_f t i (Function.update ω t (Function.update (ω t) i u))} := fun t i ω _ ↦ by
      have hset_eq : {u | E_f t i (Function.update ω t (Function.update (ω t) i u))} =
          {u |
            let P_cur := updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val
            let I := unifSampledSupport pConst u
            let Ψhat := sampledKernel (gibbsKernel (grad i P_cur) lamHat) pConst I
            Matrix.HasStrictSupportFeasible I ρ ρ ∧ ∃ uStar vStar,
              IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
              dualScalingFactor lamHat Ψhat uStar vStar ≤ 4 * Real.exp (2 * B)} := by
        ext u; let ω' := Function.update ω t (Function.update (ω t) i u)
        obtain ⟨_, hP⟩ := htraj.predictable_at t i (ω₁ := ω') (ω₂ := ω) fun t' i' hlt ↦ by
          rcases hlt with ht' | ⟨rfl, hi'⟩
          · simp [ω', Function.update_of_ne ht'.ne]
          · simp [ω', Function.update_of_ne hi'.ne]
        change E_f t i ω' ↔ _; dsimp only [E_f]; rw [hP, show ω' t i = u by simp [ω']]; rfl
      rw [hset_eq]
      refine max_le measureReal_nonneg ((unifStepMeasure_exists_dualMin_prob_ge hK hlam
        (Real.exp_pos (-B)) hp_min hpVal_Ioc.2 (hC_prop ω t i).2.2
        (fun j k ↦ ⟨le_rfl, le_rfl⟩ : ∀ j k, pConst j k ∈ Set.Icc pVal pVal)).trans
        (measureReal_mono fun u ⟨hs, ⟨uStar, vStar, hmin, hsc⟩, _⟩ ↦ ?_))
      have hsc_eq : 4 * (pVal / pVal) ^ 2 / (Real.exp (-B)) ^ 2 = 4 * Real.exp (2 * B) := by
        rw [div_self hpVal_Ioc.1.ne', one_pow, mul_one, Real.exp_neg, inv_pow, div_inv_eq_mul,
          ← Real.exp_nat_mul, Nat.cast_ofNat]
      exact ⟨hs, uStar, vStar, hmin, hsc.trans_eq hsc_eq⟩
    simpa [Feas, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 tMax]
      using seralmMeasure_forall_ge_prod hEf_meas hEf_adapt (fun _ ↦ le_max_left 0 _) hEf_cond
  refine ⟨X, Xtilde, Feas, htraj, hFeas_meas, ?_, fun ω t i j k ↦
    congrFun (congrFun (hp_eq (X ω t.val i)) j) k, hFeas_pos, hFeas_high⟩
  refine ⟨⟨by norm_num, le_rfl⟩, by positivity, by positivity, ⟨le_rfl, zero_lt_one⟩, zero_lt_one,
    fun _ ↦ by rw [hw_eq]; positivity, fun ω t i ↦ ?_, fun _ ↦ hns_lb, fun ω hF t i ↦ ?_⟩
  · refine ⟨(hC_prop ω t i).1, (hC_prop ω t i).2.1, fun j k ↦ ?_⟩
    rw [hsamp_eq]; exact (mul_one_div (n_s : ℝ) _).trans_le hpVal_Ioc.2
  · obtain ⟨hstrict, uStar, vStar, hmin, hsc⟩ := hF t i
    obtain ⟨Q_feas, hQ_mem, _⟩ := Matrix.hasStrictSupportFeasible_iff.1 hstrict
    have hne : (Matrix.sparseTransportPolytope (unifSampledSupport pConst (ω t i)) ρ ρ).Nonempty :=
      ⟨Q_feas, hQ_mem⟩
    have hXt_eq : Xtilde ω t.val i = Matrix.sparseEntropicOpt
        (unifSampledSupport pConst (ω t i)) lamHat ρ ρ
        (effectiveCost (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val))
          lamHat pConst (unifSampledSupport pConst (ω t i))) := by
      dsimp only [Xtilde]; simp only [t.isLt, ↓reduceDIte]
      rw [(hstep_props (X ω t.val) (histOf ω t)).2.2.2.2 i, ← hX_succ ω t]
      dsimp only [solveBlock, histOf]; simp only [hne, ↓reduceIte]
    have hopt_mem := Matrix.sparseEntropicOpt_mem hlam hne
      (effectiveCost (grad i (updatePrefix (X ω t.val) (X ω (t.val + 1)) i.val))
        lamHat pConst (unifSampledSupport pConst (ω t i)))
    have hopt_min := (eq_sparseEntropicOpt_iff_isMinOn_negEntropy hlam hne _ hopt_mem).1 rfl
    dsimp only; rw [hp_eq (X ω t.val i), hXt_eq]
    exact ⟨hopt_mem, hopt_min, uStar, vStar, hmin, hsc⟩

end Papers.arxiv_2306_16763
