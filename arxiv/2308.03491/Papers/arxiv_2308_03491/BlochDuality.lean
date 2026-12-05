module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Papers.arxiv_2308_03491.ChevetSapharNorms

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isometric Duality Embeddings and Non-Surjectivity for $p$-Summing Bloch Spaces

Formalizes Section 2.4 (`\subsection{Duality}\label{4}`, lines 955–1055) of
`arXiv:2308.03491v2` under standard Lean axioms, together with explicit counterexamples refuting
surjectivity under the $p^*$-Chevet–Saphar norms $d_{p^*}^{\widehat{\mathcal{B}}}$ (while the
genuine projective-tensor isomorphism of Corollary 2.9 holds in `ProjectiveDuality.lean`):

1. **Isometric duality embedding for $\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$
   (`Theorem 2.8`, lines 959–1038)**:
   `pSummingDualMoleculeIsometry` embeds $\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$
   linearly and isometrically into
   $(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_{p^*}^{\widehat{\mathcal{B}}}} X)^*$ for every
   $1 \le p \le \infty$, and `continuous_eval_of_weakStar_chevetSaphar`,
   `weakStar_chevetSaphar_of_tendsto_eval`, `tendsto_weakStar_chevetSaphar_iff_forall_eval`, and
   `weakStar_closedBall_topology_eq` show that on norm-bounded subsets and the unit ball the
   weak* topology coincides with the topology of pointwise $\sigma(X^*, X)$-convergence.
2. **Isometric duality for $\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ (`Corollary 2.9`, lines
1042–1055)**: under the genuine projective norm $\pi$
   (`ProjectiveDuality.lean`), `normBlochDualProjectiveEquiv` and
   `normBlochDualMoleculeClosureEquiv` establish the full isometric isomorphism
   $\widehat{\mathcal{B}}(\mathbb{D}, X^*) \simeq_{\mathrm{li}}
   (\mathcal{G}(\mathbb{D}) \widehat{\otimes}_\pi X)^* \simeq_{\mathrm{li}}
   (\overline{\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X})^*$. Here,
   `normBlochDualMoleculeIsometry` specializes `pSummingDualMoleculeIsometry` at $p = \infty$
   ($p^* = 1$) into
   $(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_1^{\widehat{\mathcal{B}}}} X)^*$.
3. **Non-surjectivity counterexamples**: `not_surjective_pSummingDualMoleculeIsometry` and
   `not_surjective_normBlochDualMoleculeIsometry` show that for $X = \mathbb{C}$ and every
   $1 \le p \le \infty$, the isometric embedding into the $d_{p^*}^{\widehat{\mathcal{B}}}$
   completion dual is not surjective.

## Main declarations

* `pSummingDualMoleculeIsometry`, `pSummingDualMoleculeIsometry_apply_coe`,
  `pSummingDualMoleculeIsometry_apply_atom`.
* `continuous_eval_of_weakStar_chevetSaphar`, `weakStar_chevetSaphar_of_tendsto_eval`,
  `tendsto_weakStar_chevetSaphar_iff_forall_eval`, `weakStar_closedBall_topology_eq`.
* `normBlochDualMoleculeIsometry`, `normBlochDualMoleculeIsometry_apply_coe`.
* `not_surjective_pSummingDualMoleculeIsometry`,
  `not_surjective_normBlochDualMoleculeIsometry`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Section 2.4
(lines 955–1055): Theorem 2.8 (`\label{messi-10}`,
lines 959–1038) and Corollary 2.9 (`\label{theo-dual-classic}`, lines 1042–1055).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 2.4, Theorem 2.8 (`\label{theo-dual-classic-00}`,
  lines 959–1038) asserts that $\Lambda : \Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*) \to
  (\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_{p^*}^{\widehat{\mathcal{B}}}} X)^*$ is
  surjective, and `main.tex` line 1040 deduces Corollary 2.9 (`\label{theo-dual-classic}`,
  lines 1042–1055) via Theorem 2.8 ($p = \infty$) + Proposition 2.4 + Proposition 2.7 (which
  replaces $\widehat{\otimes}_\pi$ by $\widehat{\otimes}_{d_1^{\widehat{\mathcal{B}}}}$). Theorems
  `not_surjective_pSummingDualMoleculeIsometry` and `not_surjective_normBlochDualMoleculeIsometry`
  refute surjectivity into the $d_{p^*}^{\widehat{\mathcal{B}}}$ completion dual on $X = \mathbb{C}$
  for every $1 \le p \le \infty$ via $\varphi(\gamma_z \otimes 1) = \mathbf{1}_{\{0\}}(z)$.
  By contrast, under the genuine projective tensor norm $\pi$ (`main.tex` lines 700–704),
  Corollary 2.9's isomorphism holds in full (`normBlochDualProjectiveEquiv` and
  `normBlochDualMoleculeClosureEquiv` in `ProjectiveDuality.lean`), noting only that
  `main.tex` lines 967 and 1052 omit the derivative prime on $\Lambda^{-1}(\varphi)$.
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. Private Analytic and Molecule Helpers -/

section DualityHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos_mol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private noncomputable def evalDualCLM (x : X) : StrongDual ℂ X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ℓ ↦ ℓ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖x‖ fun ℓ ↦ (ℓ.le_opNorm x).trans_eq (mul_comm _ _)

private lemma two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma norm_two_pi_I_inv : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

private lemma circleIntegral_sub_inv_diff_le {R r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hRr : R < r) (g : NormBlochSpace (StrongDual ℂ X)) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (0 : ℂ) R) (hw₂ : w₂ ∈ closedBall (0 : ℂ) R) (x : X) :
    ‖deriv g w₁ x - deriv g w₂ x‖ ≤
      r / ((r - R) ^ 2 * (1 - r ^ 2)) * ‖w₁ - w₂‖ * ‖x‖ * ‖g‖ := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hrR : 0 < r - R := sub_pos.mpr hRr
  let G : ℂ → ℂ := fun w ↦ deriv g w x
  have hG_diff : DifferentiableOn ℂ G (closedBall (0 : ℂ) r) :=
    ((evalDualCLM x).differentiable.comp_differentiableOn
      (g.differentiableOn.deriv isOpen_ball)).mono (closedBall_subset_ball hr1)
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) r := (closedBall_subset_ball hRr) hw₁
  have hw₂_ball : w₂ ∈ ball (0 : ℂ) r := (closedBall_subset_ball hRr) hw₂
  have hci₁ := hG_diff.circleIntegral_sub_inv_smul hw₁_ball
  have hci₂ := hG_diff.circleIntegral_sub_inv_smul hw₂_ball
  simp only [smul_eq_mul] at hci₁ hci₂
  have hne₁ : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w₁ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hζ; have h2 := mem_ball_zero_iff.mp hw₁_ball
    rw [sub_eq_zero.mp h0] at h1; linarith
  have hne₂ : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w₂ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hζ; have h2 := mem_ball_zero_iff.mp hw₂_ball
    rw [sub_eq_zero.mp h0] at h1; linarith
  have hG_cont : ContinuousOn G (sphere (0 : ℂ) r) :=
    hG_diff.continuousOn.mono sphere_subset_closedBall
  have hint₁ : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * G ζ) 0 r :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne₁).mul hG_cont).circleIntegrable hr0.le
  have hint₂ : CircleIntegrable (fun ζ ↦ (ζ - w₂)⁻¹ * G ζ) 0 r :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne₂).mul hG_cont).circleIntegrable hr0.le
  have hsub_eq : G w₁ - G w₂ =
      (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ := by
    have h1 : (2 * π * I : ℂ) * (G w₁ - G w₂) =
        ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ := by
      calc
        (2 * π * I : ℂ) * (G w₁ - G w₂)
            = (∮ ζ in C(0, r), (ζ - w₁)⁻¹ * G ζ) - (∮ ζ in C(0, r), (ζ - w₂)⁻¹ * G ζ) := by
              rw [mul_sub, hci₁, hci₂]
        _ = ∮ ζ in C(0, r), ((ζ - w₁)⁻¹ * G ζ - (ζ - w₂)⁻¹ * G ζ) :=
              (circleIntegral.integral_sub hint₁ hint₂).symm
        _ = ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ :=
              circleIntegral.integral_congr hr0.le fun ζ hζ ↦ by
                have h1' := hne₁ ζ hζ; have h2' := hne₂ ζ hζ; field_simp [h1', h2']; ring
    rw [← h1, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  have hbd_sph : ∀ ζ ∈ sphere (0 : ℂ) r,
      ‖((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ‖ ≤
        (‖w₁ - w₂‖ / (r - R) ^ 2) * (‖x‖ * ‖g‖ / (1 - r ^ 2)) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ_norm]; exact hr1
    have hζw₁ : r - R ≤ ‖ζ - w₁‖ := by
      have htri : ‖ζ‖ ≤ ‖ζ - w₁‖ + ‖w₁‖ := by simpa [sub_add_cancel] using norm_add_le (ζ - w₁) w₁
      linarith [mem_closedBall_zero_iff.mp hw₁]
    have hζw₂ : r - R ≤ ‖ζ - w₂‖ := by
      have htri : ‖ζ‖ ≤ ‖ζ - w₂‖ + ‖w₂‖ := by simpa [sub_add_cancel] using norm_add_le (ζ - w₂) w₂
      linarith [mem_closedBall_zero_iff.mp hw₂]
    have hG_bd : ‖G ζ‖ ≤ ‖x‖ * ‖g‖ / (1 - r ^ 2) := by
      have hd := g.one_sub_sq_mul_norm_deriv_le_norm hζ_ball
      rw [hζ_norm] at hd
      calc
        ‖G ζ‖ ≤ ‖deriv g ζ‖ * ‖x‖ := (deriv g ζ).le_opNorm x
        _ ≤ (‖g‖ / (1 - r ^ 2)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀' h1r).mpr hd) (norm_nonneg x)
        _ = ‖x‖ * ‖g‖ / (1 - r ^ 2) := by ring
    rw [norm_mul, norm_div, norm_mul]
    have hker : ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) ≤ ‖w₁ - w₂‖ / (r - R) ^ 2 := by
      refine div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hrR) ?_
      rw [sq]
      exact mul_le_mul hζw₁ hζw₂ hrR.le (norm_nonneg _)
    exact mul_le_mul hker hG_bd (norm_nonneg _) (by positivity)
  rw [show deriv g w₁ x - deriv g w₂ x = G w₁ - G w₂ from rfl, hsub_eq, norm_mul, norm_two_pi_I_inv]
  calc
    (2 * π)⁻¹ * ‖∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ‖
        ≤ (2 * π)⁻¹ * (2 * π * r *
            ((‖w₁ - w₂‖ / (r - R) ^ 2) * (‖x‖ * ‖g‖ / (1 - r ^ 2)))) :=
          mul_le_mul_of_nonneg_left
            (circleIntegral.norm_integral_le_of_norm_le_const hr0.le hbd_sph) (by positivity)
    _ = r / ((r - R) ^ 2 * (1 - r ^ 2)) * ‖w₁ - w₂‖ * ‖x‖ * ‖g‖ := by
          field_simp [Real.pi_ne_zero]

private lemma vectorBlochMoleculeSpace_coe_zero :
    (0 : VectorBlochMoleculeSpace X).1 = 0 := by
  have h := isMoleculeRep_zero (X := X)
  rw [isMoleculeRep_iff] at h
  exact h

private lemma vectorBlochMoleculeSpace_coe_add (γ₁ γ₂ : VectorBlochMoleculeSpace X) :
    (γ₁ + γ₂).1 = γ₁.1 + γ₂.1 :=
  ContinuousLinearMap.ext fun f ↦ by
    have h := map_add (blochMoleculePairing X) γ₁ γ₂
    simp

private lemma vectorBlochMoleculeSpace_coe_smul (c : ℂ) (γ : VectorBlochMoleculeSpace X) :
    (c • γ).1 = c • γ.1 :=
  ContinuousLinearMap.ext fun f ↦ by
    have h := map_smul (blochMoleculePairing X) c γ
    simp

private lemma isMoleculeRep_toMolecule_sum_smul_atom {q : ℝ≥0∞} [Fact (1 ≤ q)] {n : ℕ}
    (c : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (y : Fin n → X) :
    IsMoleculeRep
      (∑ i : Fin n, c i • (⟨blochAtomTensorMol (z i).2 (y i)⟩ :
        ChevetSapharMoleculeSpace q X)).toMolecule
      c z y := by
  rw [isMoleculeRep_iff]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ChevetSapharMoleculeSpace.toMolecule_add, ChevetSapharMoleculeSpace.toMolecule_smul,
      vectorBlochMoleculeSpace_coe_add, vectorBlochMoleculeSpace_coe_smul,
      ChevetSapharMoleculeSpace.toMolecule_mk, coe_blochAtomTensorMol, ih]

end DualityHelpers

/-! ### 2. Duality Embeddings (`Theorem 2.8`, `Corollary 2.9`) and Counterexamples -/

section DualityPre

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma eval_le_pSummingConst_mul_chevetSaphar (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : NormPSummingBlochSpace p (StrongDual ℂ X))
    (γ : ChevetSapharMoleculeSpace (conjExponent p) X) :
    ‖γ.toMolecule.1 f.toNormBlochSpace‖ ≤ ‖f‖ * ‖γ‖ := by
  rw [ChevetSapharMoleculeSpace.norm_def, NormPSummingBlochSpace.norm_def]
  by_cases hf : pSummingBlochConst p f = 0
  · rw [hf, zero_mul, norm_le_zero_iff]
    obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ.toMolecule
    rw [(isMoleculeRep_iff γ.toMolecule lam z x).mp hrep, sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpos := one_sub_sq_pos_mol (z i).2
    have hd := one_sub_sq_mul_norm_deriv_le_pSummingBlochConst f.isPSummingBloch (z i).2
    rw [hf] at hd
    have hd0 : deriv f (z i) = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg (deriv f (z i))])
    rw [smul_apply, blochAtomTensor_apply]
    change lam i • deriv f (z i) (x i) = 0
    rw [hd0]
    simp
  have hf_pos : 0 < pSummingBlochConst p f :=
    lt_of_le_of_ne (pSummingBlochConst_nonneg p f) (Ne.symm hf)
  rw [← div_le_iff₀' hf_pos, chevetSapharBlochNorm_def]
  refine le_csInf (chevetSaphar_set_nonempty (conjExponent p) γ.toMolecule) ?_
  rintro _ ⟨n, lam, z, x, hrep, rfl⟩
  rw [div_le_iff₀' hf_pos, conjExponent_conjExponent,
    (isMoleculeRep_iff γ.toMolecule lam z x).mp hrep, sum_apply]
  have hsum_le : ‖∑ i : Fin n, (lam i • blochAtomTensor (z i).2 (x i)) f.toNormBlochSpace‖ ≤
      ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) * ‖x i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [smul_apply, blochAtomTensor_apply, smul_eq_mul, norm_mul]
    have hfeq : deriv f.toNormBlochSpace (z i) (x i) = deriv f (z i) (x i) := rfl
    rw [hfeq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((deriv f (z i)).le_opNorm (x i)) (norm_nonneg (lam i))
  have hhold : (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) * ‖x i‖) ≤
      pSummingLHS p lam z f * lpFinNorm (conjExponent p) x := by
    by_cases hp1 : p = 1
    · subst hp1
      rw [conjExponent_one, pSummingLHS_of_ne_top ENNReal.one_ne_top, lpFinNorm_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
      cases isEmpty_or_nonempty (Fin n)
      · simp
      · calc
          ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) * ‖x i‖
              ≤ ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) * (⨆ j : Fin n, ‖x j‖) :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                  (le_ciSup (f := fun j : Fin n ↦ ‖x j‖) (Set.toFinite _).bddAbove i)
                  (by positivity)
          _ = (∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖) * (⨆ j : Fin n, ‖x j‖) :=
                (Finset.sum_mul _ _ _).symm
    by_cases hptop : p = ∞
    · subst hptop
      rw [conjExponent_top, pSummingLHS_top, lpFinNorm_of_ne_top ENNReal.one_ne_top]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
      cases isEmpty_or_nonempty (Fin n)
      · simp
      · calc
          ∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) * ‖x i‖
              ≤ ∑ i : Fin n, (⨆ j : Fin n, ‖lam j‖ * ‖deriv f (z j)‖) * ‖x i‖ :=
                Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                  (le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv f (z j)‖)
                    (Set.toFinite _).bddAbove i) (norm_nonneg _)
          _ = (⨆ j : Fin n, ‖lam j‖ * ‖deriv f (z j)‖) * ∑ i : Fin n, ‖x i‖ :=
                (Finset.mul_sum _ _ _).symm
    have hconj := toReal_conjExponent_holderConjugate (p := p) hp1 hptop
    have hqtop : conjExponent p ≠ ∞ := by
      intro htop
      have h0 := hconj.symm.pos
      rw [htop, ENNReal.toReal_top] at h0
      exact lt_irrefl 0 h0
    rw [pSummingLHS_of_ne_top hptop, lpFinNorm_of_ne_top hqtop]
    have h1 : ∀ i : Fin n, |‖lam i‖ * ‖deriv f (z i)‖| = ‖lam i‖ * ‖deriv f (z i)‖ :=
      fun _ ↦ abs_of_nonneg (by positivity)
    have h2 : ∀ i : Fin n, |‖x i‖| = ‖x i‖ := fun _ ↦ abs_of_nonneg (norm_nonneg _)
    simpa only [h1, h2] using Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n))
      (fun i ↦ ‖lam i‖ * ‖deriv f (z i)‖) (fun i ↦ ‖x i‖) hconj
  have hpi : pSummingLHS p lam z f ≤ pSummingBlochConst p f * pSummingRHS p lam z :=
    (isPSummingBlochBound_iff.mp
      (isPSummingBlochBound_pSummingBlochConst f.isPSummingBloch)).2 n lam z
  calc
    ‖∑ i : Fin n, (lam i • blochAtomTensor (z i).2 (x i)) f.toNormBlochSpace‖
        ≤ pSummingLHS p lam z f * lpFinNorm (conjExponent p) x := hsum_le.trans hhold
    _ ≤ (pSummingBlochConst p f * pSummingRHS p lam z) * lpFinNorm (conjExponent p) x :=
          mul_le_mul_of_nonneg_right hpi (lpFinNorm_nonneg (conjExponent p) x)
    _ = pSummingBlochConst p f * (pSummingRHS p lam z * lpFinNorm (conjExponent p) x) := by ring

private noncomputable def pSummingMolFunctionalPre (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : NormPSummingBlochSpace p (StrongDual ℂ X)) :
    StrongDual ℂ (ChevetSapharMoleculeSpace (conjExponent p) X) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ γ.toMolecule.1 f.toNormBlochSpace
      map_add' := fun γ₁ γ₂ ↦ by
        rw [ChevetSapharMoleculeSpace.toMolecule_add, vectorBlochMoleculeSpace_coe_add, add_apply]
      map_smul' := fun c γ ↦ by
        rw [ChevetSapharMoleculeSpace.toMolecule_smul, vectorBlochMoleculeSpace_coe_smul,
          smul_apply, RingHom.id_apply] }
    ‖f‖ (eval_le_pSummingConst_mul_chevetSaphar p f)

private lemma exists_approx_dual_vec (T : StrongDual ℂ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ ≤ 1 + ε ∧ ‖T‖ ≤ ‖T x‖ := by
  by_cases hT : T = 0
  · exact ⟨0, by simp; linarith, by rw [hT]; simp⟩
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hlt : ‖T‖ / (1 + ε) < ‖T‖ := div_lt_self hT_pos (by linarith)
  by_contra hno
  push Not at hno
  have hop : ‖T‖ ≤ ‖T‖ / (1 + ε) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let x : X := (((1 + ε) / ‖y‖ : ℝ) : ℂ) • y
    have hx_norm : ‖x‖ ≤ 1 + ε := by
      dsimp only [x]
      rw [norm_smul, Complex.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
    have hlt_x := hno x hx_norm
    dsimp only [x] at hlt_x
    rw [map_smul, norm_smul, Complex.norm_of_nonneg (by positivity)] at hlt_x
    have h1 : ‖T y‖ < ‖T‖ / (1 + ε) * ‖y‖ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < 1 + ε)]
      have h2 := mul_lt_mul_of_pos_right hlt_x hy_pos
      have h3 : (1 + ε) / ‖y‖ * ‖T y‖ * ‖y‖ = ‖T y‖ * (1 + ε) := by field_simp [hy_pos.ne']
      linarith
    exact h1.le
  linarith

private lemma exists_unit_complex_mul_eq_norm (c : ℂ) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ * c = (‖c‖ : ℂ) := by
  by_cases hc : c = 0
  · exact ⟨1, by simp, by simp [hc]⟩
  refine ⟨(‖c‖ : ℂ) / c, ?_, div_mul_cancel₀ _ hc⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
    div_self (norm_ne_zero_iff.mpr hc)]

private lemma pSummingLHS_le_one_add_mul_opNorm_mul_rhs (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : NormPSummingBlochSpace p (StrongDual ℂ X)) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ) :
    pSummingLHS p lam z f ≤
      (1 + δ) * ‖(pSummingMolFunctionalPre p f).fromCompletion‖ * pSummingRHS p lam z := by
  choose x hx_norm hx_eval using fun i : Fin n ↦ exists_approx_dual_vec (deriv f (z i)) hδ
  by_cases hp1 : p = 1
  · subst hp1
    let φ : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent 1) X)) :=
      (pSummingMolFunctionalPre 1 f).fromCompletion
    have hφ_coe (γ : ChevetSapharMoleculeSpace (conjExponent 1) X) :
        φ (γ : UniformSpace.Completion _) = γ.toMolecule.1 f.toNormBlochSpace := by
      dsimp only [φ]
      rw [ContinuousLinearMap.fromCompletion_apply_coe]
      rfl
    rw [pSummingLHS_of_ne_top ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
    choose θ hθ_norm hθ_mul using fun i : Fin n ↦
      exists_unit_complex_mul_eq_norm (lam i * deriv f (z i) (x i))
    let γ : ChevetSapharMoleculeSpace (conjExponent 1) X :=
      ∑ i : Fin n, (θ i * lam i) •
        (⟨blochAtomTensorMol (z i).2 (x i)⟩ : ChevetSapharMoleculeSpace (conjExponent 1) X)
    have hγ_rep : IsMoleculeRep γ.toMolecule (fun i ↦ θ i * lam i) z x :=
      isMoleculeRep_toMolecule_sum_smul_atom (fun i ↦ θ i * lam i) z x
    have hγ_eval : φ (γ : UniformSpace.Completion _) =
        ((∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i) (x i)‖ : ℝ) : ℂ) := by
      rw [hφ_coe, (isMoleculeRep_iff γ.toMolecule _ z x).mp hγ_rep, sum_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, blochAtomTensor_apply, smul_eq_mul, mul_assoc]
      change (θ i * (lam i * deriv f (z i) (x i))) = _
      rw [hθ_mul i, norm_mul, Complex.ofReal_mul]
    have hγ_norm : ‖γ‖ ≤ pSummingRHS 1 lam z * (1 + δ) := by
      rw [ChevetSapharMoleculeSpace.norm_def]
      refine (chevetSapharBlochNorm_le_of_rep (conjExponent 1)
        (fun i ↦ θ i * lam i) z x hγ_rep).trans ?_
      rw [conjExponent_conjExponent, conjExponent_one]
      have hA_eq : pSummingRHS 1 (fun i ↦ θ i * lam i) z = pSummingRHS 1 lam z := by
        rw [pSummingRHS_def, pSummingRHS_def]; congr 1; ext g
        rw [pSummingLHS_of_ne_top ENNReal.one_ne_top, pSummingLHS_of_ne_top ENNReal.one_ne_top]
        congr 1; congr 1; ext i
        rw [norm_mul, hθ_norm i, one_mul]
      have hB_le : lpFinNorm ∞ x ≤ 1 + δ := by
        rw [lpFinNorm_top]
        cases isEmpty_or_nonempty (Fin n)
        · simp; linarith
        · exact ciSup_le fun i ↦ hx_norm i
      rw [hA_eq]
      exact mul_le_mul_of_nonneg_left hB_le (pSummingRHS_nonneg 1 lam z)
    have hle_op :=
      φ.le_opNorm (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent 1) X))
    rw [UniformSpace.Completion.norm_coe] at hle_op
    calc
      ∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i)‖
          ≤ ∑ i : Fin n, ‖lam i‖ * ‖deriv f (z i) (x i)‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_eval i) (norm_nonneg _)
      _ = ‖φ (γ : UniformSpace.Completion _)‖ := by
            rw [hγ_eval, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      _ ≤ ‖φ‖ * ‖γ‖ := hle_op
      _ ≤ ‖φ‖ * (pSummingRHS 1 lam z * (1 + δ)) :=
            mul_le_mul_of_nonneg_left hγ_norm (norm_nonneg _)
      _ = (1 + δ) * ‖φ‖ * pSummingRHS 1 lam z := by ring
  by_cases hptop : p = ∞
  · subst hptop
    let φ : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent ∞) X)) :=
      (pSummingMolFunctionalPre ∞ f).fromCompletion
    have hφ_coe (γ : ChevetSapharMoleculeSpace (conjExponent ∞) X) :
        φ (γ : UniformSpace.Completion _) = γ.toMolecule.1 f.toNormBlochSpace := by
      dsimp only [φ]
      rw [ContinuousLinearMap.fromCompletion_apply_coe]
      rfl
    rw [pSummingLHS_top]
    cases isEmpty_or_nonempty (Fin n)
    · simp only [iSup, Set.range_eq_empty_iff.mpr ‹IsEmpty (Fin n)›, Real.sSup_empty]
      exact mul_nonneg (by positivity) (pSummingRHS_nonneg ∞ lam z)
    · refine ciSup_le fun i ↦ ?_
      let γi : ChevetSapharMoleculeSpace (conjExponent ∞) X :=
        ⟨blochAtomTensorMol (z i).2 (lam i • x i)⟩
      have hγi_eval : ‖φ (γi : UniformSpace.Completion _)‖ =
          ‖lam i‖ * ‖deriv f (z i) (x i)‖ := by
        rw [hφ_coe]; dsimp only [γi]
        rw [coe_blochAtomTensorMol, blochAtomTensor_apply, map_smul, norm_smul]
        have hfeq : deriv f.toNormBlochSpace (z i) (x i) = deriv f (z i) (x i) := rfl
        rw [hfeq]
      have hγi_norm : ‖γi‖ ≤ pSummingRHS ∞ lam z * (1 + δ) := by
        rw [ChevetSapharMoleculeSpace.norm_def]
        have h1 := ((isBlochReasonableCrossnorm_iff _).mp
          (isBlochReasonableCrossnorm_chevetSapharBlochNorm (X := X) (conjExponent ∞))).1
          (z i).2 (lam i • x i)
        rw [norm_blochAtom, norm_smul] at h1
        have hpt : (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ * ‖lam i‖ ≤ pSummingRHS ∞ lam z := by
          have hpos := one_sub_sq_pos_mol (z i).2
          have htest := pSummingLHS_le_pSummingRHS ∞ lam z (g := blochTestFun (z i).2)
            (norm_blochTestFun (z i).2).le
          rw [pSummingLHS_top] at htest
          have hle_i : ‖lam i‖ * ‖deriv (blochTestFun (z i).2) (z i)‖ ≤
              ⨆ j : Fin n, ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖ :=
            le_ciSup (f := fun j : Fin n ↦ ‖lam j‖ * ‖deriv (blochTestFun (z i).2) (z j)‖)
              (Set.toFinite _).bddAbove i
          rw [deriv_blochTestFun_self (z i).2, norm_inv,
            Complex.norm_of_nonneg hpos.le, mul_comm] at hle_i
          exact hle_i.trans htest
        calc
          chevetSapharBlochNorm (conjExponent ∞) γi.toMolecule
              ≤ (1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ * (‖lam i‖ * ‖x i‖) := h1
          _ = ((1 - ‖(z i : ℂ)‖ ^ 2)⁻¹ * ‖lam i‖) * ‖x i‖ := by ring
          _ ≤ pSummingRHS ∞ lam z * (1 + δ) :=
                mul_le_mul hpt (hx_norm i) (norm_nonneg _) (pSummingRHS_nonneg ∞ lam z)
      have hle_op :=
        φ.le_opNorm (γi : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent ∞) X))
      rw [UniformSpace.Completion.norm_coe] at hle_op
      calc
        ‖lam i‖ * ‖deriv f (z i)‖
            ≤ ‖lam i‖ * ‖deriv f (z i) (x i)‖ :=
              mul_le_mul_of_nonneg_left (hx_eval i) (norm_nonneg _)
        _ = ‖φ (γi : UniformSpace.Completion _)‖ := hγi_eval.symm
        _ ≤ ‖φ‖ * ‖γi‖ := hle_op
        _ ≤ ‖φ‖ * (pSummingRHS ∞ lam z * (1 + δ)) :=
              mul_le_mul_of_nonneg_left hγi_norm (norm_nonneg _)
        _ = (1 + δ) * ‖φ‖ * pSummingRHS ∞ lam z := by ring
  let φ : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X)) :=
    (pSummingMolFunctionalPre p f).fromCompletion
  have hφ_coe (γ : ChevetSapharMoleculeSpace (conjExponent p) X) :
      φ (γ : UniformSpace.Completion _) = γ.toMolecule.1 f.toNormBlochSpace := by
    dsimp only [φ]
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have hconj := toReal_conjExponent_holderConjugate (p := p) hp1 hptop
  have hqtop : conjExponent p ≠ ∞ := by
    intro htop; have h0 := hconj.symm.pos; rw [htop, ENNReal.toReal_top] at h0; exact lt_irrefl 0 h0
  have hpr0 : 0 < p.toReal := hconj.pos
  have hqr0 : 0 < (conjExponent p).toReal := hconj.symm.pos
  let pr : ℝ := p.toReal
  let qr : ℝ := (conjExponent p).toReal
  rw [pSummingLHS_of_ne_top hptop]
  let a (i : Fin n) : ℝ := ‖lam i‖ * ‖deriv f (z i) (x i)‖
  set S : ℝ := ∑ i : Fin n, a i ^ pr
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hlhs_le_S : (∑ i : Fin n, (‖lam i‖ * ‖deriv f (z i)‖) ^ pr) ^ (1 / pr) ≤
      S ^ (1 / pr) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (hx_eval i) (norm_nonneg _)) hpr0.le)
      (div_nonneg zero_le_one hpr0.le)
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · refine hlhs_le_S.trans ?_
    rw [← hS0, Real.zero_rpow (one_div_ne_zero hpr0.ne')]
    exact mul_nonneg (by positivity) (pSummingRHS_nonneg p lam z)
  choose θ hθ_norm hθ_mul using fun i : Fin n ↦
    exists_unit_complex_mul_eq_norm (lam i * deriv f (z i) (x i))
  let t (i : Fin n) : ℝ := a i ^ (pr - 1) * S ^ (-1 / qr)
  have ht_nn (i : Fin n) : 0 ≤ t i :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS_nn _)
  have ht_pow (i : Fin n) : t i ^ qr = a i ^ pr * S⁻¹ := by
    dsimp only [t]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS_nn _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hS_nn]
    have h1 : (pr - 1) * qr = pr := by
      have := hconj.inv_add_inv_eq_one
      have hne1 : pr ≠ 0 := hpr0.ne'; have hne2 : qr ≠ 0 := hqr0.ne'
      field_simp [hne1, hne2] at this; linarith
    have h2 : (-1 / qr) * qr = -1 := by rw [neg_div, neg_mul, one_div_mul_cancel hqr0.ne']
    rw [h1, h2, Real.rpow_neg_one]
  have ht_sum : ∑ i : Fin n, t i ^ qr = 1 := by
    simp_rw [ht_pow, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hSpos.ne'
  let γ : ChevetSapharMoleculeSpace (conjExponent p) X :=
    ∑ i : Fin n, (θ i * lam i) •
      (⟨blochAtomTensorMol (z i).2 ((t i : ℂ) • x i)⟩ :
        ChevetSapharMoleculeSpace (conjExponent p) X)
  have hγ_rep : IsMoleculeRep γ.toMolecule (fun i ↦ θ i * lam i) z (fun i ↦ (t i : ℂ) • x i) :=
    isMoleculeRep_toMolecule_sum_smul_atom (fun i ↦ θ i * lam i) z (fun i ↦ (t i : ℂ) • x i)
  have hγ_eval : φ (γ : UniformSpace.Completion _) = ((S ^ (1 / pr) : ℝ) : ℂ) := by
    rw [hφ_coe, (isMoleculeRep_iff γ.toMolecule _ z _).mp hγ_rep, sum_apply]
    have hterm (i : Fin n) : ((θ i * lam i) • blochAtomTensor (z i).2
        ((t i : ℂ) • x i)) f.toNormBlochSpace = ((a i ^ pr * S ^ (-1 / qr) : ℝ) : ℂ) := by
      rw [smul_apply, blochAtomTensor_apply, map_smul, smul_eq_mul, smul_eq_mul]
      have hfeq : deriv f.toNormBlochSpace (z i) (x i) = deriv f (z i) (x i) := rfl
      rw [hfeq]
      have hrearr : θ i * lam i * ((t i : ℂ) * deriv f (z i) (x i)) =
          (t i : ℂ) * (θ i * (lam i * deriv f (z i) (x i))) := by ring
      rw [hrearr, hθ_mul i, norm_mul, ← Complex.ofReal_mul]
      congr 1
      change t i * a i = a i ^ pr * S ^ (-1 / qr)
      dsimp only [t]
      rcases (show 0 ≤ a i by positivity).eq_or_lt with hai0 | haipos
      · have hpr_gt : 0 < pr - 1 := by
          have hinv : pr⁻¹ + qr⁻¹ = 1 := hconj.inv_add_inv_eq_one
          have hqr_inv : 0 < qr⁻¹ := inv_pos.mpr hqr0
          have hmul : pr⁻¹ * pr = 1 := inv_mul_cancel₀ hpr0.ne'
          nlinarith
        rw [← hai0, Real.zero_rpow hpr_gt.ne', Real.zero_rpow hpr0.ne', zero_mul, zero_mul]
      · rw [mul_comm, ← mul_assoc]
        congr 1
        have ha1 : a i * a i ^ (pr - 1) = a i ^ (1 : ℝ) * a i ^ (pr - 1) := by rw [Real.rpow_one]
        rw [ha1, ← Real.rpow_add haipos]; congr 1; ring
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_mul]
    congr 1
    change S * S ^ (-1 / qr) = S ^ (1 / pr)
    have hS1 : S * S ^ (-1 / qr) = S ^ (1 : ℝ) * S ^ (-1 / qr) := by rw [Real.rpow_one]
    rw [hS1, ← Real.rpow_add hSpos]; congr 1
    have hinv : 1 / pr + 1 / qr = 1 := by
      dsimp only [pr, qr]
      rw [one_div, one_div]
      exact hconj.inv_add_inv_eq_one
    rw [neg_div]
    linarith
  have hγ_norm : ‖γ‖ ≤ pSummingRHS p lam z * (1 + δ) := by
    rw [ChevetSapharMoleculeSpace.norm_def]
    refine (chevetSapharBlochNorm_le_of_rep (conjExponent p)
      (fun i ↦ θ i * lam i) z (fun i ↦ (t i : ℂ) • x i) hγ_rep).trans ?_
    rw [conjExponent_conjExponent]
    have hA_eq : pSummingRHS p (fun i ↦ θ i * lam i) z = pSummingRHS p lam z := by
      rw [pSummingRHS_def, pSummingRHS_def]; congr 1; ext g
      rw [pSummingLHS_of_ne_top hptop, pSummingLHS_of_ne_top hptop]
      congr 1; congr 1; ext i
      rw [norm_mul, hθ_norm i, one_mul]
    have hB_le : lpFinNorm (conjExponent p) (fun i ↦ (t i : ℂ) • x i) ≤ 1 + δ := by
      rw [lpFinNorm_of_ne_top hqtop]
      have hpos_d : 0 < 1 + δ := by linarith
      have hsum_le : (∑ i : Fin n, ‖(t i : ℂ) • x i‖ ^ qr) ≤ (1 + δ) ^ qr := by
        calc
          ∑ i : Fin n, ‖(t i : ℂ) • x i‖ ^ qr
              ≤ ∑ i : Fin n, (t i * (1 + δ)) ^ qr := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_smul, Complex.norm_of_nonneg (ht_nn i)]
                exact Real.rpow_le_rpow (by positivity)
                  (mul_le_mul_of_nonneg_left (hx_norm i) (ht_nn i)) hqr0.le
          _ = (∑ i : Fin n, t i ^ qr) * (1 + δ) ^ qr := by
                simp_rw [Real.mul_rpow (ht_nn _) hpos_d.le, ← Finset.sum_mul]
          _ = (1 + δ) ^ qr := by rw [ht_sum, one_mul]
      calc
        (∑ i : Fin n, ‖(t i : ℂ) • x i‖ ^ qr) ^ (1 / qr)
            ≤ ((1 + δ) ^ qr) ^ (1 / qr) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
                hsum_le (div_nonneg zero_le_one hqr0.le)
        _ = 1 + δ := by
              rw [← Real.rpow_mul hpos_d.le, mul_one_div_cancel (show qr ≠ 0 from hqr0.ne'),
                Real.rpow_one]
    rw [hA_eq]
    exact mul_le_mul_of_nonneg_left hB_le (pSummingRHS_nonneg p lam z)
  refine hlhs_le_S.trans ?_
  have hle_op :=
    φ.le_opNorm (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X))
  rw [UniformSpace.Completion.norm_coe] at hle_op
  calc
    S ^ (1 / pr) =
        ‖φ (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X))‖ := by
      rw [hγ_eval, Complex.norm_of_nonneg (Real.rpow_nonneg hS_nn _)]
    _ ≤ ‖φ‖ * ‖γ‖ := hle_op
    _ ≤ ‖φ‖ * (pSummingRHS p lam z * (1 + δ)) :=
          mul_le_mul_of_nonneg_left hγ_norm (norm_nonneg _)
    _ = (1 + δ) * ‖φ‖ * pSummingRHS p lam z := by ring

end DualityPre

/-- **Theorem 2.8 (`\label{messi-10}`, isometric embedding)**:
For every $1 \le p \le \infty$, the canonical map
$$\Lambda : \Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*) \to_{\mathrm{li}}[\mathbb{C}]
(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_{p^*}^{\widehat{\mathcal{B}}}} X)^*$$
extending $\Lambda_0(f)(\gamma) = \gamma(f)$ from $\mathrm{lin}(\Gamma(\mathbb{D}))
\otimes_{d_{p^*}^{\widehat{\mathcal{B}}}} X$ to its completion is a complex linear isometry
(`main.tex` lines 959–1025). -/
noncomputable def pSummingDualMoleculeIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    NormPSummingBlochSpace p (StrongDual ℂ X) →ₗᵢ[ℂ]
      StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X)) where
  toFun f := (pSummingMolFunctionalPre p f).fromCompletion
  map_add' f g := by
    refine ContinuousLinearMap.fromCompletion_unique _ _ fun γ ↦ ?_
    rw [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.fromCompletion_apply_coe,
      ContinuousLinearMap.fromCompletion_apply_coe]
    dsimp [pSummingMolFunctionalPre]
    exact map_add γ.toMolecule.1 f.toNormBlochSpace g.toNormBlochSpace
  map_smul' c f := by
    refine ContinuousLinearMap.fromCompletion_unique _ _ fun γ ↦ ?_
    rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.fromCompletion_apply_coe]
    dsimp [pSummingMolFunctionalPre]
    exact map_smul γ.toMolecule.1 c f.toNormBlochSpace
  norm_map' f := by
    change ‖(pSummingMolFunctionalPre p f).fromCompletion‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
      refine UniformSpace.Completion.induction_on u
        (isClosed_le (continuous_norm.comp (pSummingMolFunctionalPre p f).fromCompletion.continuous)
          (continuous_const.mul continuous_norm)) fun γ ↦ ?_
      rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
      exact eval_le_pSummingConst_mul_chevetSaphar p f γ
    · rw [NormPSummingBlochSpace.norm_def]
      refine pSummingBlochConst_le_of_bound
        (isPSummingBlochBound_iff.mpr ⟨norm_nonneg _, fun n lam z ↦ ?_⟩)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set C : ℝ := ‖(pSummingMolFunctionalPre p f).fromCompletion‖ * pSummingRHS p lam z
      have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) (pSummingRHS_nonneg p lam z)
      rcases hC_nn.eq_or_lt with hC0 | hCpos
      · have h1 := pSummingLHS_le_one_add_mul_opNorm_mul_rhs p f lam z zero_lt_one
        have hC0' : ‖(pSummingMolFunctionalPre p f).fromCompletion‖ * pSummingRHS p lam z = 0 :=
          hC0.symm
        linarith
      · have hδ : 0 < ε / C := div_pos hε hCpos
        have h1 := pSummingLHS_le_one_add_mul_opNorm_mul_rhs p f lam z hδ
        calc
          pSummingLHS p lam z f ≤ (1 + ε / C) * C := by dsimp [C]; linarith
          _ = C + ε := by rw [add_mul, one_mul, div_mul_cancel₀ _ hCpos.ne']

section DualityMain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Action of `pSummingDualMoleculeIsometry` on embedded molecules
`γ : ChevetSapharMoleculeSpace`. -/
@[simp, grind =] theorem pSummingDualMoleculeIsometry_apply_coe (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : NormPSummingBlochSpace p (StrongDual ℂ X))
    (γ : ChevetSapharMoleculeSpace (conjExponent p) X) :
    pSummingDualMoleculeIsometry p X f (γ : UniformSpace.Completion _) =
      γ.toMolecule.1 f.toNormBlochSpace := by
  change (pSummingMolFunctionalPre p f).fromCompletion (γ : UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- Action of `pSummingDualMoleculeIsometry` on elementary Bloch tensor atoms
$\gamma_z \otimes x$. -/
theorem pSummingDualMoleculeIsometry_apply_atom (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : NormPSummingBlochSpace p (StrongDual ℂ X)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    pSummingDualMoleculeIsometry p X f
        ((⟨blochAtomTensorMol hz x⟩ : ChevetSapharMoleculeSpace (conjExponent p) X) :
          UniformSpace.Completion _) = deriv f z x := by
  rw [pSummingDualMoleculeIsometry_apply_coe, coe_blochAtomTensorMol, blochAtomTensor_apply]
  rfl

/-- **Theorem 2.8 (`\label{theo-dual-classic-00}`, weak*-to-pointwise-$\sigma(X^*, X)$ continuity
on bounded sets / unit ball)**: If a filter of mappings `f α` in a norm-bounded subset of
$\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$ converges weak* via
`pSummingDualMoleculeIsometry p X` to `f`, then `f α z x → f z x` for every $z \in \mathbb{D}$
and $x \in X$ (`main.tex` lines 971 & 1027–1038). -/
theorem continuous_eval_of_weakStar_chevetSaphar (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*}
    {l : Filter ι} {f_net : ι → NormPSummingBlochSpace p (StrongDual ℂ X)}
    {f : NormPSummingBlochSpace p (StrongDual ℂ X)} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᶠ α in l, ‖f_net α‖ ≤ M)
    (hws : ∀ γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X),
      Tendsto (fun α ↦ pSummingDualMoleculeIsometry p X (f_net α) γ) l
        (𝓝 (pSummingDualMoleculeIsometry p X f γ)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    Tendsto (fun α ↦ f_net α z x) l (𝓝 (f z x)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  let ρ : ℝ := (1 + ‖z‖) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  have hz_lt_ρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  let L : ℝ := ρ / ((ρ - ‖z‖) ^ 2 * (1 - ρ ^ 2)) * ‖z‖ * ‖x‖ * (M + ‖f‖)
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (ε / 4))
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hgrid_tend : ∀ k : Fin (N + 1),
      ∀ᶠ α in l, ‖deriv (f_net α) (((k : ℝ) / N : ℝ) • z) x -
        deriv f (((k : ℝ) / N : ℝ) • z) x‖ < ε / 4 := by
    intro k
    have hk_le : (k : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.le_of_lt_succ k.2
    have hk_nn : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hwk_ball : (((k : ℝ) / N : ℝ) • z) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hk_nn]
      exact (mul_le_of_le_one_left hz_nn hk_le).trans_lt hz1
    have ht := hws ((⟨blochAtomTensorMol hwk_ball x⟩ :
      ChevetSapharMoleculeSpace (conjExponent p) X) : UniformSpace.Completion _)
    simp only [pSummingDualMoleculeIsometry_apply_atom, Metric.tendsto_nhds, dist_eq_norm] at ht
    exact ht (ε / 4) (by linarith)
  filter_upwards [hbdd, Filter.eventually_all.mpr hgrid_tend] with α hα_norm hα_grid
  rw [dist_eq_norm]
  let ev := evalDualCLM x
  have hint_fn (g : NormBlochSpace (StrongDual ℂ X)) :
      IntervalIntegrable (fun t : ℝ ↦ z * deriv g ((t : ℂ) * z) x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left hz_nn ht.2).trans_lt hz1
    have h1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * z) t :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    have h2 : ContinuousAt (fun w : ℂ ↦ deriv g w x) ((t : ℂ) * z) :=
      ContinuousAt.comp (g := ev) ev.continuous.continuousAt
        ((g.differentiableOn.deriv isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds htz))
    exact (continuousAt_const.mul (h2.comp (f := fun s : ℝ ↦ (s : ℂ) * z) h1)).continuousWithinAt
  have hftc (g : NormBlochSpace (StrongDual ℂ X)) :
      g z x = ∫ t in (0 : ℝ)..1, z * deriv g ((t : ℂ) * z) x := by
    let F : ℝ → ℂ := (ev ∘ g) ∘ fun s : ℝ ↦ (s : ℂ) * z
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (z * deriv g ((t : ℂ) * z) x) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htz_ball : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left hz_nn ht.2).trans_lt hz1
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have h2 : HasDerivAt (ev ∘ g) (ev (deriv g ((t : ℂ) * z))) ((t : ℂ) * z) :=
        ev.hasFDerivAt.comp_hasDerivAt ((t : ℂ) * z) (g.differentiableAt htz_ball).hasDerivAt
      have hcomp := h2.comp t h1
      convert hcomp using 1
      change z * deriv g ((t : ℂ) * z) x = (ev (deriv g ((t : ℂ) * z))) * z
      exact mul_comm _ _
    have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_fn g)
    change (∫ y in (0 : ℝ)..1, z * deriv g ((y : ℂ) * z) x) =
      (ev ∘ g) (((1 : ℝ) : ℂ) * z) - (ev ∘ g) (((0 : ℝ) : ℂ) * z) at hcalc
    rw [Function.comp_apply, Function.comp_apply, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, g.apply_zero] at hcalc
    change (∫ y in (0 : ℝ)..1, z * deriv g ((y : ℂ) * z) x) = g z x - 0 at hcalc
    rw [sub_zero] at hcalc
    exact hcalc.symm
  have h_eq1 : f_net α z x = (f_net α).toNormBlochSpace z x := rfl
  have h_eq2 : f z x = f.toNormBlochSpace z x := rfl
  rw [h_eq1, h_eq2, hftc (f_net α).toNormBlochSpace, hftc f.toNormBlochSpace]
  have hint_diff :
      (∫ t in (0 : ℝ)..1, z * deriv (f_net α).toNormBlochSpace ((t : ℂ) * z) x) -
      (∫ t in (0 : ℝ)..1, z * deriv f.toNormBlochSpace ((t : ℂ) * z) x) =
      ∫ t in (0 : ℝ)..1, z * (deriv (f_net α) ((t : ℂ) * z) x - deriv f ((t : ℂ) * z) x) := by
    rw [← intervalIntegral.integral_sub (hint_fn (f_net α).toNormBlochSpace)
      (hint_fn f.toNormBlochSpace)]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      change z * deriv (f_net α) ((t : ℂ) * z) x - z * deriv f ((t : ℂ) * z) x = _
      ring
  rw [hint_diff]
  have hpt_bd : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖z * (deriv (f_net α) ((t : ℂ) * z) x - deriv f ((t : ℂ) * z) x)‖ ≤ ε / 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    let k_nat : ℕ := min N ⌊t * N⌋₊
    have hk_lt : k_nat < N + 1 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
    let k : Fin (N + 1) := ⟨k_nat, hk_lt⟩
    let tk : ℝ := (k : ℝ) / N
    have htk_nn : 0 ≤ tk := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have htk_le1 : tk ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.min_le_left N ⌊t * N⌋₊)
    have hdiff_t : |t - tk| ≤ 1 / N := by
      have hk_le_tN : (k_nat : ℝ) ≤ t * N :=
        (Nat.cast_le.mpr (Nat.min_le_right N ⌊t * N⌋₊)).trans
          (Nat.floor_le (mul_nonneg ht0 hN_pos.le))
      have htN_le : t * N ≤ (k_nat : ℝ) + 1 := by
        rcases le_or_gt N ⌊t * N⌋₊ with hge | hlt
        · have hk_eq : k_nat = N := Nat.min_eq_left hge
          rw [hk_eq]; nlinarith
        · have hk_eq : k_nat = ⌊t * N⌋₊ := Nat.min_eq_right hlt.le
          rw [hk_eq]; exact (Nat.lt_floor_add_one (t * N)).le
      rw [abs_le]
      constructor
      · dsimp only [tk]
        have h1 : (-(1 / (N : ℝ))) * (N : ℝ) = -1 := by
          rw [neg_mul, one_div_mul_cancel hN_pos.ne']
        have h2 : (t - (k_nat : ℝ) / (N : ℝ)) * (N : ℝ) = t * (N : ℝ) - (k_nat : ℝ) := by
          rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne']
        exact le_of_mul_le_mul_right (by linarith) hN_pos
      · dsimp only [tk]
        have h1 : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel hN_pos.ne'
        have h2 : (t - (k_nat : ℝ) / (N : ℝ)) * (N : ℝ) = t * (N : ℝ) - (k_nat : ℝ) := by
          rw [sub_mul, div_mul_cancel₀ _ hN_pos.ne']
        exact le_of_mul_le_mul_right (by linarith) hN_pos
    let g_diff : NormBlochSpace (StrongDual ℂ X) :=
      (f_net α).toNormBlochSpace - f.toNormBlochSpace
    have hg_norm : ‖g_diff‖ ≤ M + ‖f‖ :=
      (norm_sub_le _ _).trans (add_le_add
        (((f_net α).norm_toNormBlochSpace_le).trans hα_norm) f.norm_toNormBlochSpace_le)
    have htz_cb : (t : ℂ) * z ∈ closedBall (0 : ℂ) ‖z‖ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left hz_nn ht1
    have htkz_cb : (tk : ℂ) * z ∈ closedBall (0 : ℂ) ‖z‖ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg htk_nn]
      exact mul_le_of_le_one_left hz_nn htk_le1
    have htz_ball : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := (closedBall_subset_ball hz1) htz_cb
    have htkz_ball : (tk : ℂ) * z ∈ ball (0 : ℂ) 1 := (closedBall_subset_ball hz1) htkz_cb
    have hlip := circleIntegral_sub_inv_diff_le hρ_pos hρ_lt1 hz_lt_ρ g_diff htz_cb htkz_cb x
    have hw_dist : ‖(t : ℂ) * z - (tk : ℂ) * z‖ ≤ (1 / N) * ‖z‖ := by
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hdiff_t hz_nn
    have hlip' : ‖deriv g_diff ((t : ℂ) * z) x - deriv g_diff ((tk : ℂ) * z) x‖ < ε / 4 := by
      have h1 : ‖deriv g_diff ((t : ℂ) * z) x - deriv g_diff ((tk : ℂ) * z) x‖ ≤ L * (1 / N) := by
        refine hlip.trans ?_
        dsimp only [L]
        calc
          ρ / ((ρ - ‖z‖) ^ 2 * (1 - ρ ^ 2)) * ‖(t : ℂ) * z - (tk : ℂ) * z‖ * ‖x‖ * ‖g_diff‖
              ≤ ρ / ((ρ - ‖z‖) ^ 2 * (1 - ρ ^ 2)) * ((1 / N) * ‖z‖) * ‖x‖ * (M + ‖f‖) := by
                gcongr
          _ = ρ / ((ρ - ‖z‖) ^ 2 * (1 - ρ ^ 2)) * ‖z‖ * ‖x‖ * (M + ‖f‖) * (1 / N) := by ring
      have h2 : L * (1 / N) < ε / 4 := by
        rw [mul_one_div, div_lt_iff₀ hN_pos]
        have hε4 : 0 < ε / 4 := by linarith
        rw [div_lt_iff₀ hε4] at hN
        linarith
      exact h1.trans_lt h2
    have hgrid_k : ‖deriv g_diff ((tk : ℂ) * z) x‖ < ε / 4 := by
      have hsub_d : deriv g_diff ((tk : ℂ) * z) x =
          deriv (f_net α) (((k : ℝ) / N : ℝ) • z) x - deriv f (((k : ℝ) / N : ℝ) • z) x := by
        dsimp only [g_diff, tk]
        have hgd : deriv ((f_net α).toNormBlochSpace - f.toNormBlochSpace) ((↑↑k / ↑N : ℝ) * z) =
            deriv (f_net α).toNormBlochSpace ((↑↑k / ↑N : ℝ) * z) -
              deriv f.toNormBlochSpace ((↑↑k / ↑N : ℝ) * z) :=
          (f_net α).toNormBlochSpace.deriv_sub_of_mem f.toNormBlochSpace htkz_ball
        rw [hgd, Complex.real_smul]; rfl
      rw [hsub_d]
      exact hα_grid k
    have htri : ‖deriv g_diff ((t : ℂ) * z) x‖ < ε / 2 := by
      have h1 : ‖deriv g_diff ((t : ℂ) * z) x‖ ≤
          ‖deriv g_diff ((t : ℂ) * z) x - deriv g_diff ((tk : ℂ) * z) x‖ +
          ‖deriv g_diff ((tk : ℂ) * z) x‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (deriv g_diff ((t : ℂ) * z) x - deriv g_diff ((tk : ℂ) * z) x)
            (deriv g_diff ((tk : ℂ) * z) x)
      linarith
    have hsub_t : deriv (f_net α) ((t : ℂ) * z) x - deriv f ((t : ℂ) * z) x =
        deriv g_diff ((t : ℂ) * z) x := by
      have hgd : deriv g_diff ((t : ℂ) * z) =
          deriv (f_net α).toNormBlochSpace ((t : ℂ) * z) -
            deriv f.toNormBlochSpace ((t : ℂ) * z) :=
        (f_net α).toNormBlochSpace.deriv_sub_of_mem f.toNormBlochSpace htz_ball
      rw [hgd]; rfl
    rw [norm_mul, hsub_t]
    calc
      ‖z‖ * ‖deriv g_diff ((t : ℂ) * z) x‖ ≤ 1 * ‖deriv g_diff ((t : ℂ) * z) x‖ :=
        mul_le_mul_of_nonneg_right hz1.le (norm_nonneg _)
      _ = ‖deriv g_diff ((t : ℂ) * z) x‖ := one_mul _
      _ ≤ ε / 2 := htri.le
  calc
    ‖∫ t in (0 : ℝ)..1, z * (deriv (f_net α) ((t : ℂ) * z) x - deriv f ((t : ℂ) * z) x)‖
        ≤ (ε / 2) * |1 - (0 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma tendsto_deriv_eval_of_tendsto_eval {ι : Type*} {l : Filter ι}
    {f_net : ι → NormBlochSpace (StrongDual ℂ X)} {f : NormBlochSpace (StrongDual ℂ X)}
    {M : ℝ} (hbdd : ∀ᶠ α in l, ‖f_net α‖ ≤ M)
    (hpw : ∀ w ∈ ball (0 : ℂ) 1, ∀ x : X, Tendsto (fun α ↦ f_net α w x) l (𝓝 (f w x)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    Tendsto (fun α ↦ deriv (f_net α) z x) l (𝓝 (deriv f z x)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (1 - ‖z‖) / 2
  let R : ℝ := (1 + ‖z‖) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have h1R : 0 < 1 - R ^ 2 := by dsimp [R]; nlinarith [norm_nonneg z]
  have hsub_R : closedBall z r ⊆ closedBall (0 : ℂ) R := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    have hwz := mem_closedBall_iff_norm.mp hw
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
    dsimp [r, R] at hwz ⊢; linarith
  have hsub_ball : closedBall z r ⊆ ball (0 : ℂ) 1 := hsub_R.trans (closedBall_subset_ball hR1)
  let ev := evalDualCLM x
  let K : ℝ := max M 0 + ‖f‖
  let L : ℝ := (K / (1 - R ^ 2)) * ‖x‖
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hderiv_ev (g : NormBlochSpace (StrongDual ℂ X)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
      deriv (fun ξ : ℂ ↦ g ξ x) w = deriv g w x :=
    (ev.hasFDerivAt.comp_hasDerivAt w (g.differentiableAt hw).hasDerivAt).deriv
  have hdiff_ev (g : NormBlochSpace (StrongDual ℂ X)) :
      DifferentiableOn ℂ (fun ξ : ℂ ↦ g ξ x) (ball (0 : ℂ) 1) :=
    ev.differentiable.comp_differentiableOn g.differentiableOn
  have hdiff_lip (α : ι) (hα : ‖f_net α‖ ≤ M) {w₁ w₂ : ℂ}
      (hw₁ : w₁ ∈ closedBall z r) (hw₂ : w₂ ∈ closedBall z r) :
      ‖(f_net α w₁ x - f w₁ x) - (f_net α w₂ x - f w₂ x)‖ ≤ L * ‖w₁ - w₂‖ := by
    let g_diff : NormBlochSpace (StrongDual ℂ X) := f_net α - f
    have hg_norm : ‖g_diff‖ ≤ K :=
      (norm_sub_le _ _).trans (add_le_add (hα.trans (le_max_left M 0)) le_rfl)
    have hpt_bd : ∀ w ∈ closedBall z r, ‖deriv (fun ξ : ℂ ↦ g_diff ξ x) w‖ ≤ L := by
      intro w hw
      have hw_ball := hsub_ball hw
      rw [hderiv_ev g_diff hw_ball]
      have h1w : 1 - R ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
        nlinarith [mem_closedBall_zero_iff.mp (hsub_R hw), norm_nonneg w]
      have hd_bd : ‖deriv g_diff w‖ ≤ K / (1 - R ^ 2) := by
        rw [le_div_iff₀' h1R]
        exact ((mul_le_mul_of_nonneg_right h1w (norm_nonneg _)).trans
          (g_diff.one_sub_sq_mul_norm_deriv_le_norm hw_ball)).trans hg_norm
      exact ((deriv g_diff w).le_opNorm x).trans (mul_le_mul_of_nonneg_right hd_bd (norm_nonneg x))
    simpa [g_diff] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hdiff_ev g_diff).differentiableAt (isOpen_ball.mem_nhds (hsub_ball hw)))
      hpt_bd (convex_closedBall z r) hw₂ hw₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := ε * r / 2
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  let δ : ℝ := (ε' / 2) / (L + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere z r).elim_finite_subcover_image
    (b := sphere z r) (c := fun ζ ↦ ball ζ δ)
    (fun _ _ ↦ isOpen_ball) (fun ζ hζ ↦ Set.mem_biUnion hζ (mem_ball_self hδ))
  let tFin : Finset ℂ := ht_fin.toFinset
  have hcov_fin : ∀ w ∈ sphere z r, ∃ ζ ∈ tFin, w ∈ ball ζ δ := fun w hw ↦ by
    obtain ⟨ζ, hζ, hwζ⟩ := Set.mem_iUnion₂.mp (ht_cov hw)
    exact ⟨ζ, ht_fin.mem_toFinset.mpr hζ, hwζ⟩
  have hgrid : ∀ᶠ α in l, ∀ ζ ∈ tFin, ‖f_net α ζ x - f ζ x‖ < ε' / 2 := by
    have hpt : ∀ ζ : tFin, ∀ᶠ α in l, ‖f_net α ζ.1 x - f ζ.1 x‖ < ε' / 2 := fun ζ ↦ by
      have hζ_ball : ζ.1 ∈ ball (0 : ℂ) 1 :=
        hsub_ball (sphere_subset_closedBall (ht_sub (ht_fin.mem_toFinset.mp ζ.2)))
      exact (Metric.tendsto_nhds.mp (hpw ζ.1 hζ_ball x) (ε' / 2) (half_pos hε')).mono
        fun α hα ↦ by simpa [dist_eq_norm] using hα
    filter_upwards [Filter.eventually_all.mpr hpt] with α hα ζ hζ
    exact hα ⟨ζ, hζ⟩
  filter_upwards [hbdd, hgrid] with α hα_norm hα_grid
  rw [dist_eq_norm]
  let g_diff : NormBlochSpace (StrongDual ℂ X) := f_net α - f
  let G : ℂ → ℂ := fun w ↦ g_diff w x
  have hci := ((hdiff_ev g_diff).mono hsub_ball).deriv_eq_smul_circleIntegral hr
  simp only [smul_eq_mul] at hci
  have hderiv_eq : deriv (f_net α) z x - deriv f z x =
      (2 * π * I : ℂ)⁻¹ * ∮ w in C(z, r), (1 / (w - z) ^ 2) * G w := by
    have hdG : deriv G z = deriv (f_net α) z x - deriv f z x := by
      dsimp only [G, g_diff]
      rw [hderiv_ev (f_net α - f) hz, NormBlochSpace.deriv_sub_of_mem _ _ hz]; rfl
    rw [← hdG, hci, inv_mul_cancel_left₀ two_pi_I_ne_zero]
  have hbd_sph : ∀ w ∈ sphere z r, ‖(1 / (w - z) ^ 2) * G w‖ ≤ ε' / r ^ 2 := fun w hw ↦ by
    obtain ⟨ζ, hζt, hwζ⟩ := hcov_fin w hw
    have hlip_w : ‖G w - G ζ‖ ≤ L * δ :=
      (hdiff_lip α hα_norm (sphere_subset_closedBall hw)
        (sphere_subset_closedBall (ht_sub (ht_fin.mem_toFinset.mp hζt)))).trans
        (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hwζ).le hL_nn)
    have hLδ : L * δ < ε' / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith [hε']
    have hGw_lt : ‖G w‖ < ε' := by
      have htri : ‖G w‖ ≤ ‖G w - G ζ‖ + ‖G ζ‖ := by
        simpa [sub_add_cancel] using norm_add_le (G w - G ζ) (G ζ)
      have hGζ_lt : ‖G ζ‖ < ε' / 2 := hα_grid ζ hζt
      linarith
    rw [norm_mul, one_div, norm_inv, norm_pow, mem_sphere_iff_norm.mp hw, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hGw_lt.le (sq_nonneg r)
  rw [hderiv_eq, norm_mul, norm_two_pi_I_inv]
  calc
    (2 * π)⁻¹ * ‖∮ w in C(z, r), (1 / (w - z) ^ 2) * G w‖
        ≤ (2 * π)⁻¹ * (2 * π * r * (ε' / r ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (circleIntegral.norm_integral_le_of_norm_le_const hr.le hbd_sph) (by positivity)
    _ = ε / 2 := by dsimp [ε']; field_simp [Real.pi_pos.ne', hr.ne']
    _ < ε := half_lt_self hε

/-- **Theorem 2.8 (`\label{theo-dual-classic-00}`, pointwise-$\sigma(X^*, X)$-to-weak* continuity
on bounded sets / unit ball)**: If a filter of mappings `f_net α` in a norm-bounded subset of
$\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$ converges pointwise in the $\sigma(X^*, X)$
topology on $\mathbb{D}$ to `f`, then `pSummingDualMoleculeIsometry p X (f_net α)` converges
weak* to `pSummingDualMoleculeIsometry p X f` (`main.tex` lines 971 & 1027–1038). -/
theorem weakStar_chevetSaphar_of_tendsto_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*}
    {l : Filter ι} {f_net : ι → NormPSummingBlochSpace p (StrongDual ℂ X)}
    {f : NormPSummingBlochSpace p (StrongDual ℂ X)} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᶠ α in l, ‖f_net α‖ ≤ M)
    (hpw : ∀ z ∈ ball (0 : ℂ) 1, ∀ x : X, Tendsto (fun α ↦ f_net α z x) l (𝓝 (f z x)))
    (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X)) :
    Tendsto (fun α ↦ pSummingDualMoleculeIsometry p X (f_net α) γ) l
      (𝓝 (pSummingDualMoleculeIsometry p X f γ)) := by
  have hcoe_tend : ∀ γ₀ : ChevetSapharMoleculeSpace (conjExponent p) X,
      Tendsto (fun α ↦ pSummingDualMoleculeIsometry p X (f_net α)
        (γ₀ : UniformSpace.Completion _)) l
        (𝓝 (pSummingDualMoleculeIsometry p X f (γ₀ : UniformSpace.Completion _))) := by
    intro γ₀
    obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ₀.toMolecule
    have heval_eq (g : NormPSummingBlochSpace p (StrongDual ℂ X)) :
        pSummingDualMoleculeIsometry p X g (γ₀ : UniformSpace.Completion _) =
          ∑ i : Fin n, lam i * deriv g (z i) (x i) := by
      rw [pSummingDualMoleculeIsometry_apply_coe, (isMoleculeRep_iff γ₀.toMolecule lam z x).mp hrep,
        sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, blochAtomTensor_apply, smul_eq_mul]; rfl
    simp_rw [heval_eq]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (tendsto_const_nhds.mul (tendsto_deriv_eval_of_tendsto_eval
        (f_net := fun α ↦ (f_net α).toNormBlochSpace) (f := f.toNormBlochSpace)
        (hbdd.mono fun α hα ↦ (f_net α).norm_toNormBlochSpace_le.trans hα)
        hpw (z a).2 (x a))).add ih
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : ℝ := M + ‖f‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ : ℝ := (ε / 3) / B
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨_, ⟨γ₀, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (UniformSpace.Completion.denseRange_coe γ) δ hδ
  have hγ_sub : ‖γ - (γ₀ : UniformSpace.Completion _)‖ < δ := by
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  have hcoe_near : ∀ᶠ α in l, ‖pSummingDualMoleculeIsometry p X (f_net α)
      (γ₀ : UniformSpace.Completion _) -
      pSummingDualMoleculeIsometry p X f (γ₀ : UniformSpace.Completion _)‖ < ε / 3 :=
    (Metric.tendsto_nhds.mp (hcoe_tend γ₀) (ε / 3) (by linarith)).mono
      fun α hα ↦ by simpa [dist_eq_norm] using hα
  filter_upwards [hbdd, hcoe_near] with α hα_norm hα_coe
  rw [dist_eq_norm]
  let Λα := pSummingDualMoleculeIsometry p X (f_net α)
  let Λf := pSummingDualMoleculeIsometry p X f
  have hsplit : Λα γ - Λf γ =
      Λα (γ - (γ₀ : UniformSpace.Completion _)) +
      (Λα (γ₀ : UniformSpace.Completion _) - Λf (γ₀ : UniformSpace.Completion _)) -
      Λf (γ - (γ₀ : UniformSpace.Completion _)) := by
    rw [map_sub, map_sub]; ring
  have h1 : ‖Λα (γ - (γ₀ : UniformSpace.Completion _))‖ ≤
      M * ‖γ - (γ₀ : UniformSpace.Completion _)‖ :=
    (Λα.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (((pSummingDualMoleculeIsometry p X).norm_map _).symm ▸ hα_norm) (norm_nonneg _))
  have h2 : ‖Λf (γ - (γ₀ : UniformSpace.Completion _))‖ ≤
      ‖f‖ * ‖γ - (γ₀ : UniformSpace.Completion _)‖ :=
    (Λf.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((pSummingDualMoleculeIsometry p X).norm_map f).le (norm_nonneg _))
  have hBδ : (M + ‖f‖) * ‖γ - (γ₀ : UniformSpace.Completion _)‖ < ε / 3 := by
    have hle1 : (M + ‖f‖) * ‖γ - (γ₀ : UniformSpace.Completion _)‖ ≤ (M + ‖f‖) * δ :=
      mul_le_mul_of_nonneg_left hγ_sub.le (by positivity)
    have hlt2 : (M + ‖f‖) * δ < B * δ :=
      mul_lt_mul_of_pos_right (by dsimp [B]; linarith) hδ
    have hBδ_eq : B * δ = ε / 3 := by dsimp [δ]; field_simp [hB.ne']
    linarith
  have htri : ‖Λα γ - Λf γ‖ ≤ ‖Λα (γ - (γ₀ : UniformSpace.Completion _))‖ +
      ‖Λα (γ₀ : UniformSpace.Completion _) - Λf (γ₀ : UniformSpace.Completion _)‖ +
      ‖Λf (γ - (γ₀ : UniformSpace.Completion _))‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- **Theorem 2.8 (`\label{theo-dual-classic-00}`, bounded convergence equivalence)**: On any
norm-bounded filter in $\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$, weak* convergence via
`pSummingDualMoleculeIsometry p X` is equivalent to pointwise $\sigma(X^*, X)$-convergence on
$\mathbb{D}$ (`main.tex` line 971). -/
theorem tendsto_weakStar_chevetSaphar_iff_forall_eval (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*}
    {l : Filter ι} {f_net : ι → NormPSummingBlochSpace p (StrongDual ℂ X)}
    {f : NormPSummingBlochSpace p (StrongDual ℂ X)} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᶠ α in l, ‖f_net α‖ ≤ M) :
    (∀ γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X),
      Tendsto (fun α ↦ pSummingDualMoleculeIsometry p X (f_net α) γ) l
        (𝓝 (pSummingDualMoleculeIsometry p X f γ))) ↔
    (∀ z ∈ ball (0 : ℂ) 1, ∀ x : X, Tendsto (fun α ↦ f_net α z x) l (𝓝 (f z x))) :=
  ⟨fun hws _ hz x ↦ continuous_eval_of_weakStar_chevetSaphar p hM hbdd hws hz x,
    fun hpw γ ↦ weakStar_chevetSaphar_of_tendsto_eval p hM hbdd hpw γ⟩

/-- **Theorem 2.8 (`\label{theo-dual-classic-00}`, topological coincidence on closed balls / unit
ball)**: On every closed ball (in particular for $R = 1$, the unit ball) of
$\Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, X^*)$, the weak* topology induced via
`pSummingDualMoleculeIsometry p X` coincides with the topology of pointwise
$\sigma(X^*, X)$-convergence on $\mathbb{D}$ (`main.tex` line 971). -/
theorem weakStar_closedBall_topology_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (R : ℝ) :
    TopologicalSpace.induced
      (fun f : closedBall (0 : NormPSummingBlochSpace p (StrongDual ℂ X)) R ↦
        StrongDual.toWeakDual (pSummingDualMoleculeIsometry p X f.1)) inferInstance =
    TopologicalSpace.induced
      (fun f : closedBall (0 : NormPSummingBlochSpace p (StrongDual ℂ X)) R ↦
        fun q : ball (0 : ℂ) 1 × X ↦ f.1 q.1.1 q.2) inferInstance := by
  let B := closedBall (0 : NormPSummingBlochSpace p (StrongDual ℂ X)) R
  let τ₁ : TopologicalSpace B := TopologicalSpace.induced
    (fun f : B ↦ StrongDual.toWeakDual (pSummingDualMoleculeIsometry p X f.1)) inferInstance
  let τ₂ : TopologicalSpace B := TopologicalSpace.induced
    (fun f : B ↦ fun q : ball (0 : ℂ) 1 × X ↦ f.1 q.1.1 q.2) inferInstance
  change τ₁ = τ₂
  have hM : 0 ≤ max R 0 := le_max_right R 0
  have hbdd₁ (f : B) : ∀ᶠ g in @nhds B τ₁ f, ‖g.1‖ ≤ max R 0 :=
    Eventually.of_forall fun g ↦ (mem_closedBall_zero_iff.mp g.2).trans (le_max_left R 0)
  have hbdd₂ (f : B) : ∀ᶠ g in @nhds B τ₂ f, ‖g.1‖ ≤ max R 0 :=
    Eventually.of_forall fun g ↦ (mem_closedBall_zero_iff.mp g.2).trans (le_max_left R 0)
  refine le_antisymm ?_ ?_
  · refine (@continuous_id_iff_le B τ₁ τ₂).mp
        ((@continuous_iff_continuousAt B B τ₁ τ₂ id).mpr fun f ↦ ?_)
    change Tendsto id (@nhds B τ₁ f) (@nhds B τ₂ f)
    rw [nhds_induced (fun g : B ↦ fun q : ball (0 : ℂ) 1 × X ↦ g.1 q.1.1 q.2) f,
      Filter.tendsto_comap_iff, tendsto_pi_nhds]
    rintro ⟨⟨z, hz⟩, x⟩
    have hws : ∀ γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) X),
        Tendsto (fun g : B ↦ pSummingDualMoleculeIsometry p X g.1 γ) (@nhds B τ₁ f)
          (𝓝 (pSummingDualMoleculeIsometry p X f.1 γ)) := fun γ ↦ by
      have hcomap : Tendsto
          (fun g : B ↦ StrongDual.toWeakDual (pSummingDualMoleculeIsometry p X g.1))
          (@nhds B τ₁ f) (𝓝 (StrongDual.toWeakDual (pSummingDualMoleculeIsometry p X f.1))) := by
        rw [nhds_induced]; exact tendsto_comap
      exact ((WeakDual.eval_continuous γ).tendsto _).comp hcomap
    exact continuous_eval_of_weakStar_chevetSaphar p hM (hbdd₁ f) hws hz x
  · refine (@continuous_id_iff_le B τ₂ τ₁).mp
        ((@continuous_iff_continuousAt B B τ₂ τ₁ id).mpr fun f ↦ ?_)
    change Tendsto id (@nhds B τ₂ f) (@nhds B τ₁ f)
    rw [nhds_induced (fun g : B ↦ StrongDual.toWeakDual (pSummingDualMoleculeIsometry p X g.1)) f,
      Filter.tendsto_comap_iff]
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ _)
      (fun u v huv ↦ ContinuousLinearMap.ext fun γ ↦ by
        simpa [topDualPairing_apply] using LinearMap.congr_fun huv γ)).mpr fun γ ↦ ?_
    have hpw : ∀ z ∈ ball (0 : ℂ) 1, ∀ x : X,
        Tendsto (fun g : B ↦ g.1 z x) (@nhds B τ₂ f) (𝓝 (f.1 z x)) := fun z hz x ↦ by
      have hcomap : Tendsto (fun g : B ↦ fun q : ball (0 : ℂ) 1 × X ↦ g.1 q.1.1 q.2)
          (@nhds B τ₂ f) (𝓝 (fun q : ball (0 : ℂ) 1 × X ↦ f.1 q.1.1 q.2)) := by
        rw [nhds_induced]; exact tendsto_comap
      exact tendsto_pi_nhds.mp hcomap (⟨z, hz⟩, x)
    exact weakStar_chevetSaphar_of_tendsto_eval p hM (hbdd₂ f) hpw γ

private noncomputable def chevetSapharMoleculeCongr {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) :
    ChevetSapharMoleculeSpace p X ≃ₗᵢ[ℂ] ChevetSapharMoleculeSpace q X := by
  subst hpq
  exact LinearIsometryEquiv.refl ℂ _

private lemma chevetSapharMoleculeCongr_toMolecule {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) (γ : ChevetSapharMoleculeSpace p X) :
    (chevetSapharMoleculeCongr hpq γ).toMolecule = γ.toMolecule := by
  subst hpq
  rfl

private noncomputable def chevetSapharCompletionCongr {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) :
    UniformSpace.Completion (ChevetSapharMoleculeSpace p X) →L[ℂ]
      UniformSpace.Completion (ChevetSapharMoleculeSpace q X) :=
  (UniformSpace.Completion.toComplL.comp
    (chevetSapharMoleculeCongr (X := X) hpq).toLinearIsometry.toContinuousLinearMap).fromCompletion

private lemma chevetSapharCompletionCongr_coe {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) (γ : ChevetSapharMoleculeSpace p X) :
    chevetSapharCompletionCongr hpq
        (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace p X)) =
      ((chevetSapharMoleculeCongr hpq γ : ChevetSapharMoleculeSpace q X) :
        UniformSpace.Completion (ChevetSapharMoleculeSpace q X)) := by
  dsimp [chevetSapharCompletionCongr]
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private noncomputable def normBlochToPSummingTop
    (f : NormBlochSpace (StrongDual ℂ X)) :
    NormPSummingBlochSpace ∞ (StrongDual ℂ X) :=
  ⟨f, isPSummingBloch_top_iff.mpr ⟨f.differentiableOn, f.satisfiesVectorBlochBound⟩⟩

private lemma norm_normBlochToPSummingTop
    (f : NormBlochSpace (StrongDual ℂ X)) :
    ‖normBlochToPSummingTop f‖ = ‖f‖ := by
  rw [NormPSummingBlochSpace.norm_def, NormBlochSpace.norm_def]
  exact pSummingBlochConst_top_eq_blochSeminorm f.toVectorBlochSpace

end DualityMain

/-- **Corollary 2.9 (`\label{theo-dual-classic}`, $d_1^{\widehat{\mathcal{B}}}$ embedding)**:
Specialization of `pSummingDualMoleculeIsometry` at $p = \infty$ ($p^* = 1$), embedding
$\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ linearly and isometrically into
$(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_1^{\widehat{\mathcal{B}}}} X)^*$ (`main.tex`
line 1040); for the genuine projective norm $\pi$, see `normBlochDualProjectiveEquiv` and
`normBlochDualMoleculeClosureEquiv` in `ProjectiveDuality.lean`. -/
noncomputable def normBlochDualMoleculeIsometry (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] :
    NormBlochSpace (StrongDual ℂ X) →ₗᵢ[ℂ]
      StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace 1 X)) where
  toFun f :=
    (pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).comp
      (chevetSapharCompletionCongr conjExponent_top.symm)
  map_add' f g := by
    ext u
    rw [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hadd : normBlochToPSummingTop (f + g) =
        normBlochToPSummingTop f + normBlochToPSummingTop g := rfl
    rw [hadd, map_add, FunLike.coe_add, Pi.add_apply]
  map_smul' c f := by
    ext u
    rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hsmul : normBlochToPSummingTop (c • f) = c • normBlochToPSummingTop f := rfl
    rw [hsmul, map_smul, FunLike.coe_smul, Pi.smul_apply]
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
      refine UniformSpace.Completion.induction_on u
        (isClosed_le (continuous_norm.comp
          ((pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).comp
            (chevetSapharCompletionCongr conjExponent_top.symm)).continuous)
          (continuous_const.mul continuous_norm)) fun γ ↦ ?_
      change ‖((pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).comp
        (chevetSapharCompletionCongr conjExponent_top.symm))
        (γ : UniformSpace.Completion (ChevetSapharMoleculeSpace 1 X))‖ ≤
        ‖f‖ * ‖(γ : UniformSpace.Completion (ChevetSapharMoleculeSpace 1 X))‖
      rw [ContinuousLinearMap.comp_apply, chevetSapharCompletionCongr_coe,
        pSummingDualMoleculeIsometry_apply_coe, chevetSapharMoleculeCongr_toMolecule,
        UniformSpace.Completion.norm_coe]
      have hnorm_eq : ‖chevetSapharMoleculeCongr conjExponent_top.symm γ‖ = ‖γ‖ := by
        rw [ChevetSapharMoleculeSpace.norm_def, ChevetSapharMoleculeSpace.norm_def,
          chevetSapharMoleculeCongr_toMolecule]
        exact congrArg (fun q ↦ chevetSapharBlochNorm q γ.toMolecule) conjExponent_top
      have h1 := eval_le_pSummingConst_mul_chevetSaphar ∞
        (normBlochToPSummingTop f) (chevetSapharMoleculeCongr conjExponent_top.symm γ)
      rw [chevetSapharMoleculeCongr_toMolecule, norm_normBlochToPSummingTop, hnorm_eq] at h1
      exact h1
    · rw [← norm_normBlochToPSummingTop f,
        ← (pSummingDualMoleculeIsometry ∞ X).norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      refine UniformSpace.Completion.induction_on v
        (isClosed_le (continuous_norm.comp
          (pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).continuous)
          (continuous_const.mul continuous_norm)) fun γ ↦ ?_
      let γ₁ : ChevetSapharMoleculeSpace 1 X := chevetSapharMoleculeCongr conjExponent_top γ
      have hγ_eq : chevetSapharMoleculeCongr conjExponent_top.symm γ₁ = γ := by
        ext; simp [γ₁, chevetSapharMoleculeCongr_toMolecule]
      let T : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace 1 X)) :=
        (pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).comp
          (chevetSapharCompletionCongr conjExponent_top.symm)
      have h1 := T.le_opNorm (γ₁ : UniformSpace.Completion _)
      dsimp only [T] at h1
      rw [ContinuousLinearMap.comp_apply, chevetSapharCompletionCongr_coe, hγ_eq,
        UniformSpace.Completion.norm_coe] at h1
      have hnorm_eq : ‖γ₁‖ = ‖γ‖ := by
        rw [ChevetSapharMoleculeSpace.norm_def, ChevetSapharMoleculeSpace.norm_def,
          chevetSapharMoleculeCongr_toMolecule]
        exact congrArg (fun q ↦ chevetSapharBlochNorm q γ.toMolecule) conjExponent_top.symm
      change _ ≤ ‖T‖ *
        ‖(γ : UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent ∞) X))‖
      rw [UniformSpace.Completion.norm_coe]
      rwa [hnorm_eq] at h1

section DualityCounterexamples

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

@[simp, grind =] theorem normBlochDualMoleculeIsometry_apply_coe
    (f : NormBlochSpace (StrongDual ℂ X)) (γ : ChevetSapharMoleculeSpace 1 X) :
    normBlochDualMoleculeIsometry X f (γ : UniformSpace.Completion _) = γ.toMolecule.1 f := by
  change ((pSummingDualMoleculeIsometry ∞ X (normBlochToPSummingTop f)).comp
    (chevetSapharCompletionCongr conjExponent_top.symm))
    (γ : UniformSpace.Completion _) = _
  rw [ContinuousLinearMap.comp_apply, chevetSapharCompletionCongr_coe,
    pSummingDualMoleculeIsometry_apply_coe, chevetSapharMoleculeCongr_toMolecule]
  rfl

/-- **Counterexample to Theorem 2.8 (`\label{theo-dual-classic-00}`, `main.tex` lines 959–1038)**:
For $X = \mathbb{C}$ and every $1 \le p \le \infty$, the isometric embedding
`pSummingDualMoleculeIsometry p ℂ` is **not** surjective: the functional
$\varphi(\gamma_z \otimes 1) = \mathbf{1}_{\{0\}}(z)$ extends continuously to
$\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_{p^*}^{\widehat{\mathcal{B}}}} \mathbb{C}$, yet is
discontinuous in $z$ at $0$ and therefore cannot equal $\Lambda(f)$ for any holomorphic
$f \in \Pi_p^{\widehat{\mathcal{B}}}(\mathbb{D}, \mathbb{C}^*)$. -/
theorem not_surjective_pSummingDualMoleculeIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ Function.Surjective (pSummingDualMoleculeIsometry p ℂ) := by
  classical
  intro hsurj
  have hz₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let w₀ : ball (0 : ℂ) 1 := ⟨0, hz₀⟩
  let f₀ : NormBlochSpace ℂ := blochTestFun hz₀
  have hf₀_norm : ‖f₀‖ ≤ 1 := (norm_blochTestFun hz₀).le
  have hf₀_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv f₀ z = 1 := fun z hz ↦ by
    dsimp only [f₀]
    rw [deriv_blochTestFun_of_mem hz₀ hz]
    simp
  have hrep_wellDef : ∀ {n₁ n₂ : ℕ} (lam₁ : Fin n₁ → ℂ) (z₁ : Fin n₁ → ball (0 : ℂ) 1)
      (x₁ : Fin n₁ → ℂ) (lam₂ : Fin n₂ → ℂ) (z₂ : Fin n₂ → ball (0 : ℂ) 1) (x₂ : Fin n₂ → ℂ),
      (∑ i : Fin n₁, lam₁ i • blochAtomTensor (z₁ i).2 (x₁ i)) =
        (∑ j : Fin n₂, lam₂ j • blochAtomTensor (z₂ j).2 (x₂ j)) →
      (∑ i ∈ Finset.univ.filter (fun i ↦ z₁ i = w₀), lam₁ i * x₁ i) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ z₂ j = w₀), lam₂ j * x₂ j) := by
    intro n₁ n₂ lam₁ z₁ x₁ lam₂ z₂ x₂ heq
    let lam' : Fin (n₁ + n₂) → ℂ := Fin.addCases lam₁ (fun j ↦ -lam₂ j)
    let z' : Fin (n₁ + n₂) → ball (0 : ℂ) 1 := Fin.addCases z₁ z₂
    let x' : Fin (n₁ + n₂) → ℂ := Fin.addCases x₁ x₂
    have hzero : (∑ k : Fin (n₁ + n₂), lam' k • blochAtomTensor (z' k).2 (x' k)) = 0 := by
      dsimp only [lam', z', x']
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have hneg : (∑ j : Fin n₂, (-lam₂ j) • blochAtomTensor (z₂ j).2 (x₂ j)) =
          -(∑ j : Fin n₂, lam₂ j • blochAtomTensor (z₂ j).2 (x₂ j)) := by
        simp only [neg_smul, Finset.sum_neg_distrib]
      rw [hneg]
      exact sub_eq_zero.mpr heq
    have hfib := sum_filter_smul_eq_of_isMoleculeRep_eq_zero lam' z' x' hzero w₀
    dsimp only [lam', z', x'] at hfib
    rw [Finset.sum_filter, Fin.sum_univ_add] at hfib
    simp only [Fin.addCases_left, Fin.addCases_right, smul_eq_mul, neg_mul,
      Finset.sum_neg_distrib, ← Finset.sum_filter] at hfib
    exact sub_eq_zero.mp hfib
  let val (γ : VectorBlochMoleculeSpace ℂ) : ℂ :=
    let h := exists_fin_rep_VectorBlochMoleculeSpace γ
    ∑ i ∈ Finset.univ.filter (fun i ↦ h.choose_spec.choose_spec.choose i = w₀),
      h.choose_spec.choose i * h.choose_spec.choose_spec.choose_spec.choose i
  have hval_rep : ∀ (γ : VectorBlochMoleculeSpace ℂ) {n : ℕ} (lam : Fin n → ℂ)
      (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → ℂ),
      IsMoleculeRep γ lam z x →
      val γ = ∑ i ∈ Finset.univ.filter (fun i ↦ z i = w₀), lam i * x i := by
    intro γ n lam z x hrep
    dsimp only [val]
    set h := exists_fin_rep_VectorBlochMoleculeSpace γ
    have hrep₀ := (isMoleculeRep_iff γ _ _ _).mp h.choose_spec.choose_spec.choose_spec.choose_spec
    exact hrep_wellDef _ _ _ lam z x (hrep₀.symm.trans ((isMoleculeRep_iff γ lam z x).mp hrep))
  let φ₀ : ChevetSapharMoleculeSpace (conjExponent p) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun γ ↦ val γ.toMolecule
      map_add' := fun γ₁ γ₂ ↦ by
        obtain ⟨n, lam₁, z₁, x₁, hrep₁⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ₁.toMolecule
        obtain ⟨m, lam₂, z₂, x₂, hrep₂⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ₂.toMolecule
        have hrep₁₂ : IsMoleculeRep (γ₁ + γ₂).toMolecule (Fin.addCases lam₁ lam₂)
            (Fin.addCases z₁ z₂) (Fin.addCases x₁ x₂) := by
          rw [isMoleculeRep_iff, ChevetSapharMoleculeSpace.toMolecule_add,
            vectorBlochMoleculeSpace_coe_add, (isMoleculeRep_iff _ _ _ _).mp hrep₁,
            (isMoleculeRep_iff _ _ _ _).mp hrep₂, Fin.sum_univ_add]
          simp
        rw [hval_rep (γ₁ + γ₂).toMolecule _ _ _ hrep₁₂, hval_rep γ₁.toMolecule _ _ _ hrep₁,
          hval_rep γ₂.toMolecule _ _ _ hrep₂, Finset.sum_filter, Fin.sum_univ_add]
        simp [Finset.sum_filter]
      map_smul' := fun c γ ↦ by
        obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ.toMolecule
        have hrep_c : IsMoleculeRep (c • γ).toMolecule (fun i ↦ c * lam i) z x := by
          rw [isMoleculeRep_iff, ChevetSapharMoleculeSpace.toMolecule_smul,
            vectorBlochMoleculeSpace_coe_smul, (isMoleculeRep_iff _ _ _ _).mp hrep,
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
        rw [RingHom.id_apply, hval_rep (c • γ).toMolecule _ _ _ hrep_c,
          hval_rep γ.toMolecule _ _ _ hrep, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hφ₀_bd : ∀ γ : ChevetSapharMoleculeSpace (conjExponent p) ℂ, ‖φ₀ γ‖ ≤ 1 * ‖γ‖ := by
    intro γ
    rw [one_mul, ChevetSapharMoleculeSpace.norm_def, chevetSapharBlochNorm_def]
    refine le_csInf (chevetSaphar_set_nonempty (conjExponent p) γ.toMolecule) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    change ‖val γ.toMolecule‖ ≤ _
    rw [hval_rep γ.toMolecule lam z x hrep]
    have hsub_le : ‖∑ i ∈ Finset.univ.filter (fun i ↦ z i = w₀), lam i * x i‖ ≤
        ∑ i : Fin n, (‖lam i‖ * ‖deriv f₀ (z i)‖) * ‖x i‖ := by
      calc
        ‖∑ i ∈ Finset.univ.filter (fun i ↦ z i = w₀), lam i * x i‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ z i = w₀), ‖lam i * x i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, ‖lam i * x i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ norm_nonneg _
        _ = ∑ i : Fin n, (‖lam i‖ * ‖deriv f₀ (z i)‖) * ‖x i‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hf₀_deriv (z i) (z i).2, norm_one, mul_one, norm_mul]
    have hholder := holder_pSummingLHS_mul_lpFinNorm (conjExponent p) lam z f₀ x
    have hrhs := pSummingLHS_le_pSummingRHS (conjExponent (conjExponent p)) lam z hf₀_norm
    exact hsub_le.trans (hholder.trans
      (mul_le_mul_of_nonneg_right hrhs (lpFinNorm_nonneg (conjExponent p) x)))
  let φ : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace (conjExponent p) ℂ)) :=
    (LinearMap.mkContinuous φ₀ 1 hφ₀_bd).fromCompletion
  obtain ⟨f, hf⟩ := hsurj φ
  have heval_atom : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
      deriv f z 1 = if z = 0 then 1 else 0 := by
    intro z hz
    have h1 := DFunLike.congr_fun hf
      ((⟨blochAtomTensorMol hz (1 : ℂ)⟩ :
        ChevetSapharMoleculeSpace (conjExponent p) ℂ) : UniformSpace.Completion _)
    rw [pSummingDualMoleculeIsometry_apply_atom] at h1
    dsimp only [φ] at h1
    rw [ContinuousLinearMap.fromCompletion_apply_coe] at h1
    change deriv f z 1 = val (blochAtomTensorMol hz (1 : ℂ)) at h1
    have hrep1 : IsMoleculeRep (blochAtomTensorMol hz (1 : ℂ)) (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ ⟨z, hz⟩) (fun _ : Fin 1 ↦ (1 : ℂ)) := by
      rw [isMoleculeRep_iff]
      simp
    rw [h1, hval_rep _ _ _ _ hrep1, Finset.univ_unique]
    simp only [Finset.filter_singleton, Subtype.mk.injEq, w₀]
    split_ifs <;> simp
  have hcont : ContinuousAt (fun z : ℂ ↦ deriv f z 1) 0 :=
    ContinuousAt.comp (g := evalDualCLM (1 : ℂ)) (evalDualCLM (1 : ℂ)).continuous.continuousAt
      ((f.differentiableOn.deriv isOpen_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz₀))
  have heq_ev : (fun z : ℂ ↦ deriv f z 1) =ᶠ[𝓝 (0 : ℂ)]
      (fun z : ℂ ↦ if z = 0 then (1 : ℂ) else 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz₀, heval_atom⟩
  have hcont_ind : ContinuousAt (fun z : ℂ ↦ if z = 0 then (1 : ℂ) else 0) 0 :=
    hcont.congr heq_ev
  have htend_seq : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, Complex.norm_of_nonneg (by positivity), one_div,
      inv_lt_comm₀ (by positivity) hε]
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [one_div] at hN
    linarith
  have hlim : Tendsto (fun n : ℕ ↦
      if (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) = 0 then (1 : ℂ) else 0) atTop (𝓝 1) := by
    have hcomp : Tendsto ((fun z : ℂ ↦ if z = 0 then (1 : ℂ) else 0) ∘
        fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop
        (𝓝 (if (0 : ℂ) = 0 then (1 : ℂ) else 0)) :=
      hcont_ind.tendsto.comp htend_seq
    have h0 : (if (0 : ℂ) = 0 then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rwa [h0] at hcomp
  have hseq_zero : (fun n : ℕ ↦
      (if (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) = 0 then (1 : ℂ) else 0)) = fun _ ↦ 0 := by
    ext n
    have hne : (((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [hseq_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **Counterexample to Corollary 2.9's $d_1^{\widehat{\mathcal{B}}}$ deduction route (`main.tex`
lines 1040–1055)**: For $X = \mathbb{C}$, the isometric embedding `normBlochDualMoleculeIsometry ℂ`
into $(\mathcal{G}(\mathbb{D}) \widehat{\otimes}_{d_1^{\widehat{\mathcal{B}}}} \mathbb{C})^*$ is
**not** surjective (whereas `normBlochDualProjectiveEquiv` and `normBlochDualMoleculeClosureEquiv`
in `ProjectiveDuality.lean` prove surjectivity under the genuine projective norm $\pi$). -/
theorem not_surjective_normBlochDualMoleculeIsometry :
    ¬ Function.Surjective (normBlochDualMoleculeIsometry ℂ) := by
  intro hsurj
  refine not_surjective_pSummingDualMoleculeIsometry ∞ fun φ ↦ ?_
  let ψ : StrongDual ℂ (UniformSpace.Completion (ChevetSapharMoleculeSpace 1 ℂ)) :=
    φ.comp (chevetSapharCompletionCongr conjExponent_top.symm)
  obtain ⟨f, hf⟩ := hsurj ψ
  refine ⟨normBlochToPSummingTop f, ?_⟩
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((pSummingDualMoleculeIsometry ∞ ℂ
      (normBlochToPSummingTop f)).continuous) φ.continuous)
    fun γ ↦ ?_
  let γ₁ : ChevetSapharMoleculeSpace 1 ℂ := chevetSapharMoleculeCongr conjExponent_top γ
  have h1 := DFunLike.congr_fun hf (γ₁ : UniformSpace.Completion _)
  rw [normBlochDualMoleculeIsometry_apply_coe] at h1
  dsimp only [ψ] at h1
  rw [ContinuousLinearMap.comp_apply, chevetSapharCompletionCongr_coe] at h1
  have hγ_eq : chevetSapharMoleculeCongr conjExponent_top.symm γ₁ = γ := by
    ext; simp [γ₁, chevetSapharMoleculeCongr_toMolecule]
  rw [hγ_eq] at h1
  rw [pSummingDualMoleculeIsometry_apply_coe]
  change γ.toMolecule.1 f = φ (γ : UniformSpace.Completion _)
  rwa [chevetSapharMoleculeCongr_toMolecule] at h1

end DualityCounterexamples

end Papers.arxiv_2308_03491
