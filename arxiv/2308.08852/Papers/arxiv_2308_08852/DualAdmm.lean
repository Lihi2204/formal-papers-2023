module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_08852/README.md.
-/

public import Papers.arxiv_2308_08852.DualAdmmSetup

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Matrix.PosDef

/-!
# Global Primal–Dual Convergence of Dual ADMM (Theorem 1)

This module establishes Phase I global primal–dual iterate convergence (Theorem 1) for the
repaired dual alternating direction method of multipliers (dADMM) applied to the discriminated
hub graphical lasso (DHGL) model: KKT existence directly from dual optimality and the Slater
constraint qualification for all nonnegative penalties `0 ≤ lam₁, ..., lam₅`, and global
primal–dual convergence of every `IsDualAdmmSeq` iterate sequence for golden-ratio step lengths
`τ ∈ (0, (1 + √5) / 2)`. All declarations and proofs rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Filter Set Topology
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### Theorem 1: Global Primal–Dual Convergence of dADMM -/

section Convergence

variable {p : ℕ}

private lemma continuous_primalTheta : Continuous (primalTheta (p := p)) := by
  rw [show (primalTheta (p := p)) = fun X ↦ (WithLp.ofLp X).1 from funext primalTheta_def]
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

private lemma continuous_primalZ : Continuous (primalZ (p := p)) := by
  rw [show (primalZ (p := p)) = fun X ↦ (WithLp.ofLp (WithLp.ofLp X).2).1 from funext primalZ_def]
  exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))

private lemma continuous_primalV : Continuous (primalV (p := p)) := by
  rw [show (primalV (p := p)) = fun X ↦ (WithLp.ofLp (WithLp.ofLp X).2).2 from funext primalV_def]
  exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_add, EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot]

private lemma dualMinObj_ne_top_iff (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊤ ↔
      symNegLogDet Ω ≠ ⊤ ∧ glConjugate lam₁ Γ ≠ ⊤ ∧
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊤ := by
  have h12 := EReal.add_ne_bot_iff.mpr ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Γ⟩
  have h123 := EReal.add_ne_bot_iff.mpr ⟨h12, hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ⟩
  rw [dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast, ← EReal.coe_neg,
    ereal_add_ne_top_iff h123 (EReal.coe_ne_bot _),
    ereal_add_ne_top_iff h12 (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
    ereal_add_ne_top_iff (symNegLogDet_ne_bot Ω) (glConjugate_ne_bot lam₁ Γ)]
  simp [and_assoc]

private lemma glConjugate_zero_or_top (lam₁ : ℝ) (Γ : SymMatrix p) :
    glConjugate lam₁ Γ = 0 ∨ glConjugate lam₁ Γ = ⊤ := by
  classical
  rw [glConjugate_eq_ite]; split_ifs <;> simp

private lemma hubGroupConjugate_zero_or_top (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = 0 ∨
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = ⊤ := by
  classical
  rw [hubGroupConjugate_eq_ite]; split_ifs <;> simp

private lemma norm_euclidean_le_l1_aux (x : EuclideanSpace ℝ (Fin p)) :
    ‖x‖ ≤ ∑ i : Fin p, |x i| := by
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, sq, Finset.sum_mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq]).trans_le <|
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
      (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

private lemma abs_entry_le_norm_aux (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    |A i j| ≤ ‖A‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, inner_matrix_apply, sq]
  exact (Finset.single_le_sum (f := fun b ↦ A i b * A i b)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b, A a b * A a b)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i))

private lemma dhglPenalty_props {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (0 : SymMatrix p) = 0 ∧
    (∀ Θ Z V, Θ = Z + symSumCLM p V → dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ ≤
      glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V) ∧
    (∀ A B : SymMatrix p, dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (A + B) ≤
      dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A + dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ B) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ A : SymMatrix p, dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (t • A) =
      t * dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A) ∧
    Continuous (dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ : SymMatrix p → ℝ) := by
  let Sset (Θ : SymMatrix p) : Set ℝ :=
    {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ),
      Θ = Z + symSumCLM p V ∧ r = glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V}
  have hne (Θ : SymMatrix p) : (Sset Θ).Nonempty := ⟨_, Θ, 0, by simp, rfl⟩
  have hlb (Θ : SymMatrix p) : ∀ r ∈ Sset Θ, 0 ≤ r := fun _ ⟨Z', V', _, hr⟩ ↦
    hr ▸ add_nonneg (glPenalty_nonneg h₁ Z') (hubGroupPenalty_nonneg h₂ h₃ h₄ h₅ V')
  have hle_all (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (hΘ : Θ = Z + symSumCLM p V) :
      dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ ≤
        glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V :=
    dhglPenalty_def .. ▸ csInf_le ⟨0, hlb Θ⟩ ⟨Z, V, hΘ, rfl⟩
  have h0 : dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (0 : SymMatrix p) = 0 :=
    le_antisymm ((hle_all 0 0 0 (by simp)).trans_eq (by simp))
      (dhglPenalty_def .. ▸ le_csInf (hne 0) (hlb 0))
  have hgl_add (Z₁ Z₂ : SymMatrix p) :
      glPenalty lam₁ (Z₁ + Z₂) ≤ glPenalty lam₁ Z₁ + glPenalty lam₁ Z₂ := by
    have hoff : offDiagMatrix (((Z₁ + Z₂ : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) =
        offDiagMatrix (Z₁ : _) + offDiagMatrix (Z₂ : _) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [glPenalty_def, glPenalty_def, glPenalty_def, hoff, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Matrix.entryL1Norm_add_le _ _) h₁
  have hhub_add (V₁ V₂ : Matrix (Fin p) (Fin p) ℝ) :
      hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (V₁ + V₂) ≤
        hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V₁ + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V₂ := by
    rw [hubGroupPenalty_def, hubGroupPenalty_def, hubGroupPenalty_def, add_add_add_comm]
    refine add_le_add ?_ ?_
    · rw [psiPenalty_def, psiPenalty_def, psiPenalty_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        simpa [map_add] using abs_add_le _ _) (by rw [hubWeight1_apply]; split_ifs <;> assumption)
    · rw [phiPenalty_def, phiPenalty_def, phiPenalty_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_add, map_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (by rw [hubWeight2_apply]; split_ifs <;> assumption)
  have hgl_smul {t : ℝ} (ht : 0 ≤ t) (Z : SymMatrix p) :
      glPenalty lam₁ (t • Z) = t * glPenalty lam₁ Z := by
    have hoff : offDiagMatrix (((t • Z : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ)) =
        t • offDiagMatrix (Z : _) := by ext i j; by_cases hij : i = j <;> simp [hij]
    rw [glPenalty_def, glPenalty_def, hoff, Matrix.entryL1Norm_smul, abs_of_nonneg ht]; ring
  have hhub_smul {t : ℝ} (ht : 0 ≤ t) (V : Matrix (Fin p) (Fin p) ℝ) :
      hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (t • V) =
        t * hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
    rw [hubGroupPenalty_def, hubGroupPenalty_def, psiPenalty_def, psiPenalty_def, phiPenalty_def,
      phiPenalty_def, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht,
        ← Finset.mul_sum]; ring
    · rw [map_smul, norm_smul, Real.norm_of_nonneg ht]; ring
  have hadd (A B : SymMatrix p) : dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (A + B) ≤
      dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A + dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨ZA, VA, hAeq, rfl⟩, hrA⟩ := Real.lt_sInf_add_pos (hne A) (half_pos hε)
    obtain ⟨_, ⟨ZB, VB, hBeq, rfl⟩, hrB⟩ := Real.lt_sInf_add_pos (hne B) (half_pos hε)
    have hAB := hle_all (A + B) (ZA + ZB) (VA + VB) (by rw [hAeq, hBeq, map_add]; abel)
    rw [← dhglPenalty_def] at hrA hrB; linarith [hgl_add ZA ZB, hhub_add VA VB]
  have hsmul (t : ℝ) (ht : 0 ≤ t) (A : SymMatrix p) :
      dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (t • A) =
        t * dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ A := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [h0]
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' ht_pos, dhglPenalty_def D lam₁ lam₂ lam₃ lam₄ lam₅ A]
      refine le_csInf (hne A) fun _ ⟨Z, V, hAeq, hr⟩ ↦ ?_; rw [hr, div_le_iff₀' ht_pos]
      exact (hle_all (t • A) (t • Z) (t • V) (by rw [hAeq, smul_add, map_smul])).trans_eq
        (by rw [hgl_smul ht, hhub_smul ht, mul_add])
    · rw [dhglPenalty_def D lam₁ lam₂ lam₃ lam₄ lam₅ (t • A)]
      refine le_csInf (hne (t • A)) fun _ ⟨Z, V, hAeq, hr⟩ ↦ ?_; rw [hr]
      have h1 := hle_all A (t⁻¹ • Z) (t⁻¹ • V)
        (by rw [map_smul, ← smul_add, ← hAeq, inv_smul_smul₀ ht_pos.ne'])
      rw [hgl_smul (inv_pos.mpr ht_pos).le, hhub_smul (inv_pos.mpr ht_pos).le, ← mul_add] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h2
  have hcont : Continuous (dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ : SymMatrix p → ℝ) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (lam₁ * (p : ℝ) ^ 2))
      fun A B ↦ ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have hgl_bd (X : SymMatrix p) : glPenalty lam₁ X ≤ lam₁ * (p : ℝ) ^ 2 * ‖X‖ := by
      rw [glPenalty_def, Matrix.entryL1Norm_def, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h₁
      rw [← show (∑ _i : Fin p, ∑ _j : Fin p, ‖X‖) = (p : ℝ) ^ 2 * ‖X‖ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · rw [offDiagMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h, abs_zero]
        exact norm_nonneg _
      · rw [offDiagMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, ← norm_coe_symMatrix]
        exact abs_entry_le_norm_aux _ i j
    have hsub_le (X Y : SymMatrix p) :
        dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ X - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Y ≤
          lam₁ * (p : ℝ) ^ 2 * ‖X - Y‖ := by
      have h1' := hadd (X - Y) Y; rw [sub_add_cancel] at h1'
      have h2' : dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (X - Y) ≤ glPenalty lam₁ (X - Y) :=
        (hle_all (X - Y) (X - Y) 0 (by simp)).trans_eq (by simp)
      linarith [hgl_bd (X - Y)]
    have hBA := hsub_le B A; rw [norm_sub_rev] at hBA
    exact abs_le.mpr ⟨by linarith, hsub_le A B⟩
  exact ⟨h0, hle_all, hadd, hsmul, hcont⟩

/-- Existence of a DHGL KKT point directly from dual optimality and `HasDualSlaterCQ`, for all
nonnegative penalties `0 ≤ lam₁, ..., lam₅` (without extra strict-positivity assumptions on
`lam₂ + lam₃` or `lam₄ + lam₅`). -/
theorem exists_isDhglKKT_of_isDualOptimal {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {X_D : DualSpace p} (hopt : IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D) :
    ∃ (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p),
      IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  classical
  obtain ⟨X₀, hΩ₀_pd, hX₀_feas, hQ₀, hR₀⟩ := (hasDualSlaterCQ_iff ..).mp hslater
  obtain ⟨hD_feas, hD_min⟩ := (isDualOptimal_iff ..).mp hopt
  have hXD_lt : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅
      (dualOmega X_D) (dualGamma X_D) (dualLambda X_D) < ⊤ :=
    lt_of_le_of_lt (hD_min hX₀_feas) <| lt_top_iff_ne_top.mpr ((dualMinObj_ne_top_iff ..).mpr
      ⟨by rw [symNegLogDet_of_posDef hΩ₀_pd]; exact EReal.coe_ne_top _, hQ₀.ne, hR₀.ne⟩)
  set YBar : SymMatrix p := dualY X_D; set ΩBar : SymMatrix p := dualOmega X_D
  have hΩBar_eq : ΩBar = S + YBar := dualOmega_eq_of_mem_dualFeasibleSet hD_feas
  have hΓBar_eq : dualGamma X_D = YBar := dualGamma_eq_of_mem_dualFeasibleSet hD_feas
  have hΛBar_eq : dualLambda X_D = symSumAdjCLM p YBar :=
    sub_eq_zero.mp (mem_dualFeasibleSet_iff S X_D |>.mp hD_feas).2.2.1
  obtain ⟨hΩBar_nt, hQBar_nt, hRBar_nt⟩ := (dualMinObj_ne_top_iff ..).mp hXD_lt.ne
  rw [hΓBar_eq] at hQBar_nt; rw [hΛBar_eq] at hRBar_nt
  have hΩBar_pd : (ΩBar : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    (symNegLogDet_lt_top_iff ΩBar).mp (lt_top_iff_ne_top.mpr hΩBar_nt)
  let C : Set (SymMatrix p) :=
    {Y | (∀ Z : SymMatrix p, ⟪Z, Y⟫_ℝ ≤ glPenalty lam₁ Z) ∧
      (∀ V : Matrix (Fin p) (Fin p) ℝ,
        ⟪V, symSumAdjCLM p Y⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V)}
  have hmemC (Y : SymMatrix p) : Y ∈ C ↔
      glConjugate lam₁ Y < ⊤ ∧
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (symSumAdjCLM p Y) < ⊤ := by
    have hQ : glConjugate lam₁ Y < ⊤ ↔ ∀ Z : SymMatrix p, ⟪Z, Y⟫_ℝ ≤ glPenalty lam₁ Z := by
      refine ⟨fun hlt Z ↦ ?_, fun hall ↦ lt_of_le_of_lt ?_ EReal.zero_lt_top⟩
      · have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := innerₗ (SymMatrix p))
          (f := fun Z' ↦ (glPenalty lam₁ Z' : EReal)) (x := Z) (y := Y)
          (EReal.coe_ne_top _) (glConjugate_def lam₁ Y ▸ hlt.ne)
        rw [innerₗ_apply_apply, EReal.toReal_coe, ← glConjugate_def,
          (glConjugate_zero_or_top lam₁ Y).resolve_right hlt.ne, EReal.toReal_zero, add_zero] at hle
        exact hle
      · rw [glConjugate_def]
        exact TauCeti.fenchelConjugate_le (innerₗ (SymMatrix p)) fun Z ↦ by
          rw [innerₗ_apply_apply, ← EReal.coe_sub]
          exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (hall Z))
    have hR : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (symSumAdjCLM p Y) < ⊤ ↔
        ∀ V, ⟪V, symSumAdjCLM p Y⟫_ℝ ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
      rw [hubGroupConjugate_eq_ite]; split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ EReal.zero_lt_top⟩
      · exact ⟨fun h' ↦ absurd h' (lt_irrefl _), fun h' ↦ absurd h' h⟩
    exact (and_congr hQ hR).symm
  have hYBar_C : YBar ∈ C :=
    (hmemC YBar).mpr ⟨lt_top_iff_ne_top.mpr hQBar_nt, lt_top_iff_ne_top.mpr hRBar_nt⟩
  let φ : SymMatrix p → Matrix (Fin p) (Fin p) ℝ := fun Y ↦ ((S + Y : SymMatrix p) : _)
  have hK_conv : Convex ℝ (φ '' C) := by
    rintro _ ⟨Y₁, hY₁, rfl⟩ _ ⟨Y₂, hY₂, rfl⟩ a b ha hb hab
    refine ⟨a • Y₁ + b • Y₂, ⟨fun Z ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hY₁.1 Z) ha)
        (mul_le_mul_of_nonneg_left (hY₂.1 Z) hb)).trans_eq (by rw [← add_mul, hab, one_mul]),
      fun V ↦ by
        rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
        exact (add_le_add (mul_le_mul_of_nonneg_left (hY₁.2 V) ha)
          (mul_le_mul_of_nonneg_left (hY₂.2 V) hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩, ?_⟩
    ext i j; simp only [φ, Submodule.coe_add, Submodule.coe_smul_of_tower, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    linear_combination -((S : Matrix (Fin p) (Fin p) ℝ) i j) * hab
  have hlog_max : ∀ B ∈ φ '' C, B.PosDef →
      Real.log B.det ≤ Real.log (ΩBar : Matrix (Fin p) (Fin p) ℝ).det := by
    rintro _ ⟨Y, hY, rfl⟩ hBpd
    have hfeas : mkDual Y (S + Y) Y (symSumAdjCLM p Y) ∈ dualFeasibleSet S :=
      (mem_dualFeasibleSet_iff S _).mpr ⟨by simp, by simp, by simp,
        by rw [dualOmega_mkDual]; exact hBpd.posSemidef⟩
    have hle : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ ΩBar (dualGamma X_D) (dualLambda X_D) ≤
        dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (S + Y) Y (symSumAdjCLM p Y) := by
      simpa only [Set.mem_ofPred_eq, dualOmega_mkDual, dualGamma_mkDual, dualLambda_mkDual] using
        hD_min hfeas
    have hSY_pd : ((S + Y : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef := hBpd
    rw [dualMinObj_def, dualMinObj_def, hΓBar_eq, hΛBar_eq, symNegLogDet_of_posDef hΩBar_pd,
      symNegLogDet_of_posDef hSY_pd, (glConjugate_zero_or_top lam₁ YBar).resolve_right hQBar_nt,
      (hubGroupConjugate_zero_or_top D lam₂ lam₃ lam₄ lam₅ _).resolve_right hRBar_nt,
      (glConjugate_zero_or_top lam₁ Y).resolve_right ((hmemC Y).mp hY).1.ne,
      (hubGroupConjugate_zero_or_top D lam₂ lam₃ lam₄ lam₅ _).resolve_right ((hmemC Y).mp hY).2.ne,
      add_zero, add_zero, add_zero, add_zero, ← EReal.coe_natCast, ← EReal.coe_sub,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle; linarith
  let ΘBar : SymMatrix p := symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp hΩBar_pd.inv.isHermitian)
  have hΘBar_coe : (ΘBar : Matrix (Fin p) (Fin p) ℝ) = (ΩBar : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
    coe_symOfIsSymm _
  have hpol_max : ∀ Y ∈ C, ⟪ΘBar, Y⟫_ℝ ≤ ⟪ΘBar, YBar⟫_ℝ := fun Y hY ↦ by
    have htr := Matrix.trace_inv_mul_sub_nonpos_of_isMinOn_neg_log_det hK_conv
      ⟨YBar, hYBar_C, by simp [φ, hΩBar_eq]⟩ hΩBar_pd hlog_max ⟨Y, hY, rfl⟩
      (selfAdjoint.isHermitian_coe (S + Y))
    rw [show φ Y - (ΩBar : Matrix (Fin p) (Fin p) ℝ) = ((Y - YBar : SymMatrix p) : _) by
      dsimp only [φ]; rw [hΩBar_eq]; simp, ← hΘBar_coe, ← selfAdjoint.inner_eq_trace_mul,
      inner_sub_left] at htr
    linarith [real_inner_comm Y ΘBar, real_inner_comm YBar ΘBar]
  obtain ⟨hd0, hd_le, hd_add, hd_smul, hd_cont⟩ :=
    dhglPenalty_props (p := p) (D := D) h₁ h₂ h₃ h₄ h₅
  let P_dhgl : SymMatrix p → EReal := fun Θ ↦ (dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ : EReal)
  have hconj (Y : SymMatrix p) :
      TauCeti.fenchelConjugate (innerₗ (SymMatrix p)) P_dhgl Y = if Y ∈ C then 0 else ⊤ := by
    split_ifs with hY
    · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (SymMatrix p)) fun Θ ↦ ?_)
        (by rw [TauCeti.fenchelConjugate_apply]; exact le_iSup_of_le 0 (by simp [P_dhgl, hd0]))
      rw [innerₗ_apply_apply, ← EReal.coe_sub]
      refine EReal.coe_nonpos.mpr (sub_nonpos.mpr (dhglPenalty_def .. ▸
        le_csInf ⟨_, Θ, 0, by simp, rfl⟩ fun _ ⟨Z, V, hΘ, hr⟩ ↦ by
          rw [hr, hΘ, inner_add_left, inner_symSumCLM_eq]; exact add_le_add (hY.1 Z) (hY.2 V)))
    · have hex : ∃ Θ : SymMatrix p, dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ < ⟪Θ, Y⟫_ℝ := by
        by_contra hall; push Not at hall
        exact hY ⟨fun Z ↦ (hall Z).trans ((hd_le Z Z 0 (by simp)).trans_eq (by simp)), fun V ↦ by
          rw [← inner_symSumCLM_eq]
          exact (hall (symSumCLM p V)).trans ((hd_le _ 0 V (by simp)).trans_eq (by simp))⟩
      obtain ⟨Θ₀, hΘ₀⟩ := hex
      have hδ : 0 < ⟪Θ₀, Y⟫_ℝ - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ₀ := sub_pos.mpr hΘ₀
      rw [EReal.eq_top_iff_forall_lt]; intro r
      let t : ℝ := max 0 ((|r| + 1) / (⟪Θ₀, Y⟫_ℝ - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ₀))
      have hlt : r < ⟪t • Θ₀, Y⟫_ℝ - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (t • Θ₀) := calc
        r < |r| + 1 := lt_of_le_of_lt (le_abs_self r) (lt_add_one _)
        _ ≤ t * (⟪Θ₀, Y⟫_ℝ - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ₀) :=
            (div_le_iff₀ hδ).mp (le_max_right _ _)
        _ = ⟪t • Θ₀, Y⟫_ℝ - dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ (t • Θ₀) := by
            rw [real_inner_smul_left, hd_smul t (le_max_left _ _)]; ring
      rw [TauCeti.fenchelConjugate_apply]
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt)
        (le_iSup_of_le (t • Θ₀) (by rw [← EReal.coe_sub, innerₗ_apply_apply]))
  have hconv_P : Convex ℝ {q : SymMatrix p × ℝ | P_dhgl q.1 ≤ q.2} := by
    rintro ⟨A, r₁⟩ hA ⟨B, r₂⟩ hB a b ha hb hab
    simp only [P_dhgl, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hA hB ⊢
    exact (hd_add (a • A) (b • B)).trans <| by
      rw [hd_smul a ha, hd_smul b hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hconv_P (EReal.continuous_coe_iff.mpr hd_cont).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _)) ΘBar
  have hdhgl_eq : dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ ΘBar = ⟪ΘBar, YBar⟫_ℝ := by
    refine EReal.coe_eq_coe_iff.mp (hbiconj.symm.trans (le_antisymm ?_ ?_))
    · refine TauCeti.fenchelConjugate_le (innerₗ (SymMatrix p)) fun Y ↦ ?_
      rw [hconj Y]; split_ifs with hY
      · rw [innerₗ_apply_apply, sub_zero, EReal.coe_le_coe_iff]
        linarith [hpol_max Y hY, real_inner_comm Y ΘBar]
      · simp
    · rw [TauCeti.fenchelConjugate_apply]; refine le_iSup_of_le YBar ?_
      rw [hconj YBar, ite_eq_left_iff.mpr fun h ↦ absurd hYBar_C h,
        innerₗ_apply_apply, sub_zero, real_inner_comm YBar ΘBar]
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
  let gfun : Matrix (Fin p) (Fin p) ℝ → ℝ := fun V ↦
    glPenalty lam₁ (ΘBar - symSumCLM p V) + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V
  have hg_cont : Continuous gfun :=
    ((continuous_glPenalty lam₁).comp (continuous_const.sub (symSumCLM p).continuous)).add
      (continuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
  obtain ⟨VBar, _, hVBar_min⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin p) (Fin p) ℝ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hg_cont.continuousOn
  let ZBar : SymMatrix p := ΘBar - symSumCLM p VBar
  have hg_le_all (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ)
      (hZV : ΘBar = Z + symSumCLM p V) :
      gfun VBar ≤ glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
    by_cases hle : glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V ≤ B
    · let V' : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦
        if i = j then 0 else if j ∈ good then V i j
        else if i ∈ good then (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j - V j i
        else (1 / 2 : ℝ) * (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
      have hw1_nn (j : Fin p) : 0 ≤ hubWeight1 D lam₂ lam₄ j := by
        rw [hubWeight1_apply]; split_ifs <;> assumption
      have hw2_nn (j : Fin p) : 0 ≤ hubWeight2 D lam₃ lam₅ j := by
        rw [hubWeight2_apply]; split_ifs <;> assumption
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
          exact (add_le_add (mul_le_mul_of_nonneg_left (norm_euclidean_le_l1_aux _) (hw1_nn j))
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
          · have hθ := abs_entry_le_norm_aux (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
            rw [norm_coe_symMatrix] at hθ
            exact (abs_sub _ _).trans (add_le_add hθ (hV_good (Ne.symm hij) hi))
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have hθ := abs_entry_le_norm_aux (ΘBar : Matrix (Fin p) (Fin p) ℝ) i j
            rw [norm_coe_symMatrix] at hθ
            linarith [div_nonneg hB hc.le, abs_nonneg ((ΘBar : Matrix (Fin p) (Fin p) ℝ) i j)]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ ‖ΘBar‖ + B / c)]; exact hent)
      exact (hVBar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hV'_norm)).trans
        (by dsimp only [gfun]; linarith)
    · push Not at hle
      exact (hVBar_min (Metric.mem_closedBall_self hR)).trans (by simpa [gfun, B] using hle.le)
  have hg_eq : gfun VBar = ⟪ΘBar, YBar⟫_ℝ := by
    rw [← hdhgl_eq]
    refine le_antisymm ?_ (hd_le ΘBar ZBar VBar (by dsimp only [ZBar]; abel))
    rw [dhglPenalty_def]
    exact le_csInf ⟨_, ΘBar, 0, by simp, rfl⟩ fun _ ⟨Z, V, hZV, hr⟩ ↦ hr ▸ hg_le_all Z V hZV
  have hZBar_Y : ⟪ΘBar, YBar⟫_ℝ = ⟪ZBar, YBar⟫_ℝ + ⟪VBar, symSumAdjCLM p YBar⟫_ℝ := by
    rw [show ΘBar = ZBar + symSumCLM p VBar by dsimp only [ZBar]; abel, inner_add_left,
      inner_symSumCLM_eq]
  have hQ_le := hYBar_C.1 ZBar; have hR_le := hYBar_C.2 VBar
  have hΘBar_pd : (ΘBar : Matrix (Fin p) (Fin p) ℝ).PosDef := hΘBar_coe ▸ hΩBar_pd.inv
  refine ⟨ΘBar, ZBar, VBar, YBar, ΩBar, (isDhglKKT_iff ..).mpr
    ⟨by dsimp only [ZBar]; abel, by rw [hΩBar_eq]; abel,
      by rw [hΘBar_coe]; exact Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr hΩBar_pd.det_pos.ne'),
      ?_, ?_, hΘBar_pd.posSemidef, hΩBar_pd.posSemidef⟩⟩
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro Z
    simp only [innerₗ_apply_apply, inner_sub_left]; dsimp only [gfun, ZBar] at hg_eq
    linarith [hYBar_C.1 Z]
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro V
    simp only [innerₗ_apply_apply, inner_sub_left]; dsimp only [gfun, ZBar] at hg_eq
    linarith [hYBar_C.2 V]

/-- Global primal–dual convergence of dADMM (Theorem 1) from existence of a DHGL KKT point. -/
theorem dualAdmm_convergence_of_exists_kkt {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hkkt : ∃ (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p),
      IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω)
    {X_D : ℕ → DualSpace p} {X_P : ℕ → PrimalSpace p}
    (hseq : IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P) :
    ∃ (X_D_bar : DualSpace p) (X_P_bar : PrimalSpace p),
      IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
      IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
      Tendsto X_D atTop (𝓝 X_D_bar) ∧ Tendsto X_P atTop (𝓝 X_P_bar) := by
  obtain ⟨Θ₀, Z₀, V₀, Y₀, Ω₀, hkkt₀⟩ := hkkt
  have hkkt2 : ∃ y₀ z₀ x₀, Optimization.IsTwoBlockAdmmKKT (fun _ : SymMatrix p ↦ (0 : EReal))
      (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (dualAdmmOpA p) (dualAdmmOpB p)
      (dualAdmmRhs S) y₀ z₀ x₀ :=
    ⟨Y₀, mkPrimal Ω₀ Y₀ (symSumAdjCLM p Y₀), mkPrimal Θ₀ Z₀ V₀,
      (isTwoBlockAdmmKKT_iff_isDhglKKT S D h₁ h₂ h₃ h₄ h₅ Y₀ Ω₀ Y₀ (symSumAdjCLM p Y₀)
        Θ₀ Z₀ V₀).mpr ⟨rfl, rfl, hkkt₀⟩⟩
  obtain ⟨YBar, UBar, X_P_bar, hkkt_bar, hY_lim, hU_lim, hP_lim⟩ :=
    Optimization.twoBlockAdmm_convergence
      (TauCeti.isProper_coe (fun _ : SymMatrix p ↦ (0 : ℝ))) lowerSemicontinuous_const
      (isProper_dualAdmmBlock2Obj h₁ h₂ h₃ h₄ h₅)
      (lowerSemicontinuous_dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅)
      (injective_dualAdmmOpA p) (injective_dualAdmmOpB p) hσ hτ0 hτ_gold hkkt2
      (isTwoBlockAdmmSeq_of_isDualAdmmSeq h₁ h₂ h₃ h₄ h₅ hσ hseq)
  rw [← mkPrimal_eta UBar, ← mkPrimal_eta X_P_bar] at hkkt_bar
  obtain ⟨hΓ_eq, hΛ_eq, hkkt_dhgl⟩ :=
    (isTwoBlockAdmmKKT_iff_isDhglKKT S D h₁ h₂ h₃ h₄ h₅ YBar (primalTheta UBar) (primalZ UBar)
      (primalV UBar) (primalTheta X_P_bar) (primalZ X_P_bar) (primalV X_P_bar)).mp hkkt_bar
  obtain ⟨hP_opt, hD_opt, _⟩ := isPrimalOptimal_and_isDualOptimal_of_isDhglKKT hkkt_dhgl
  set X_D_bar : DualSpace p := mkDual YBar (primalTheta UBar) (primalZ UBar) (primalV UBar)
  have hD_lim : Tendsto X_D atTop (𝓝 X_D_bar) := by
    have hcont_mk : Continuous
        (fun q : SymMatrix p × PrimalSpace p ↦
          mkDual q.1 (primalTheta q.2) (primalZ q.2) (primalV q.2)) := by
      rw [show (fun q : SymMatrix p × PrimalSpace p ↦
            mkDual q.1 (primalTheta q.2) (primalZ q.2) (primalV q.2)) =
          fun q ↦ WithLp.toLp 2 (q.1, WithLp.toLp 2 (primalTheta q.2,
            WithLp.toLp 2 (primalZ q.2, primalV q.2)))
        from funext fun q ↦ mkDual_def q.1 (primalTheta q.2) (primalZ q.2) (primalV q.2)]
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp
          ((continuous_primalTheta.comp continuous_snd).prodMk
            ((WithLp.prod_continuous_toLp 2 _ _).comp
              ((continuous_primalZ.comp continuous_snd).prodMk
                (continuous_primalV.comp continuous_snd))))))
    simpa only [Function.comp_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
      mkDual_eta] using (hcont_mk.tendsto (YBar, UBar)).comp (hY_lim.prodMk_nhds hU_lim)
  exact ⟨X_D_bar, X_P_bar, by simpa only [X_D_bar, hΓ_eq, hΛ_eq] using hD_opt,
    by simpa only [mkPrimal_eta] using hP_opt, hD_lim, hP_lim⟩

/-- **Theorem 1 (Global Convergence of dADMM)**: assuming the dual problem has an optimal solution,
the Slater constraint qualification `HasDualSlaterCQ` holds, `0 ≤ lam₁, ..., lam₅`, `0 < σ`, and
`τ ∈ (0, (1 + √5) / 2)`, every dual ADMM sequence `(X_D, X_P)` converges to an optimal primal–dual
pair `(X_D_bar, X_P_bar)`. -/
theorem dualAdmm_convergence {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hopt : ∃ X_D₀ : DualSpace p, IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D₀)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {X_D : ℕ → DualSpace p} {X_P : ℕ → PrimalSpace p}
    (hseq : IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P) :
    ∃ (X_D_bar : DualSpace p) (X_P_bar : PrimalSpace p),
      IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
      IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
      Tendsto X_D atTop (𝓝 X_D_bar) ∧ Tendsto X_P atTop (𝓝 X_P_bar) :=
  let ⟨_, hX₀⟩ := hopt
  dualAdmm_convergence_of_exists_kkt h₁ h₂ h₃ h₄ h₅ hσ hτ0 hτ_gold
    (exists_isDhglKKT_of_isDualOptimal h₁ h₂ h₃ h₄ h₅ hslater hX₀) hseq

/-- Corollary of Theorem 1 under `HasDualSlaterCQ` and `0 < lam₂ + lam₃`, `0 < lam₄ + lam₅`
(without assuming a priori existence of a dual minimizer). -/
theorem dualAdmm_convergence_of_hasDualSlaterCQ {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (h₂₃ : 0 < lam₂ + lam₃) (h₄₅ : 0 < lam₄ + lam₅)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {X_D : ℕ → DualSpace p} {X_P : ℕ → PrimalSpace p}
    (hseq : IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P) :
    ∃ (X_D_bar : DualSpace p) (X_P_bar : PrimalSpace p),
      IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
      IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
      Tendsto X_D atTop (𝓝 X_D_bar) ∧ Tendsto X_P atTop (𝓝 X_P_bar) :=
  dualAdmm_convergence_of_exists_kkt h₁ h₂ h₃ h₄ h₅ hσ hτ0 hτ_gold
    (exists_isDhglKKT_of_hasDualSlaterCQ h₁ h₂ h₃ h₄ h₅ h₂₃ h₄₅ hslater) hseq

/-- Corollary of Theorem 1 assuming a primal optimal solution exists and `HasDualSlaterCQ` holds. -/
theorem dualAdmm_convergence_of_isPrimalOptimal {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (hσ : 0 < σ) (hτ0 : 0 < τ) (hτ_gold : τ < (1 + Real.sqrt 5) / 2)
    (hopt : ∃ X_P₀ : PrimalSpace p, IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P₀)
    (hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅)
    {X_D : ℕ → DualSpace p} {X_P : ℕ → PrimalSpace p}
    (hseq : IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P) :
    ∃ (X_D_bar : DualSpace p) (X_P_bar : PrimalSpace p),
      IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_D_bar ∧
      IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X_P_bar ∧
      Tendsto X_D atTop (𝓝 X_D_bar) ∧ Tendsto X_P atTop (𝓝 X_P_bar) := by
  obtain ⟨X_P₀, hX₀⟩ := hopt
  rw [← mkPrimal_eta X_P₀] at hX₀
  obtain ⟨Y₀, Ω₀, hkkt₀⟩ := exists_isDhglKKT_of_isPrimalOptimal h₁ h₂ h₃ h₄ h₅ hslater hX₀
  exact dualAdmm_convergence_of_exists_kkt h₁ h₂ h₃ h₄ h₅ hσ hτ0 hτ_gold
    ⟨primalTheta X_P₀, primalZ X_P₀, primalV X_P₀, Y₀, Ω₀, hkkt₀⟩ hseq

end Convergence

end Papers.arxiv_2308_08852
