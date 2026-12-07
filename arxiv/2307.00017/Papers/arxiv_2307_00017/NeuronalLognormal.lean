module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v2), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00017.Preliminaries
public import Papers.arxiv_2307_00017.TridiagonalAndKMS

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Lognormal Neuronal Activity Model and Wilkinson Moment Matching (Eqs. (23)–(28))

This module formalizes KMS positive definiteness and the lognormal presynaptic-postsynaptic model
of Section IV.A of Chwiłka and Karbowski (`arXiv:2307.00017v2`), including the postsynaptic firing
rate `Y = ∑ i, w_i f_i` (Eq. (23)), exact lognormal input moments (Eq. (24)), first and second
moments of `Y` (Eq. (25)), Wilkinson moment-matched log-variance `σ_Y^2` (Eq. (26)),
cross-covariances `Cov(Y, f_i)` (Eq. (27)), and moment-matched log-covariances `(Cov_{Y f})_i`
(Eq. (28)).

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2307_00017

private lemma natAbs_sub_symm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by
  rw [← Int.natAbs_neg (a - b), neg_sub]

/-! ### 0. Positive definiteness of Kac–Murdock–Szegő matrices -/

section KMSPositivity

/-- The `n × n` Kac–Murdock–Szegő matrix is symmetric. -/
@[simp]
theorem kmsMatrix_transpose (n : ℕ) (σSq γ : ℝ) :
    (kmsMatrix n σSq γ)ᵀ = kmsMatrix n σSq γ := by
  ext i j
  rw [Matrix.transpose_apply, kmsMatrix_apply, kmsMatrix_apply, natAbs_sub_symm]

/-- The explicit inverse `kmsInv n σSq γ` is symmetric. -/
@[simp]
theorem kmsInv_transpose (n : ℕ) (σSq γ : ℝ) :
    (kmsInv n σSq γ)ᵀ = kmsInv n σSq γ := by
  ext i j
  rw [Matrix.transpose_apply, kmsInv_def]
  split_ifs with hn
  · simp
  · simp only [Matrix.of_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hij' : i = j := Fin.ext hij
      subst hij'
      simp
    · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases hord : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
      · simp [hord, Or.symm hord]
      · have hord' : ¬((j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)) := fun h ↦ hord (Or.symm h)
        simp [hord, hord']

private lemma kmsInv_quadForm_eq {m : ℕ} (hm : 1 ≤ m) {σSq γ : ℝ} (hσ : 0 < σSq)
    (hγ : |γ| < 1) (v : Fin (m + 1) → ℝ) :
    σSq * (1 - γ ^ 2) * (star v ⬝ᵥ (kmsInv (m + 1) σSq γ).mulVec v) =
      (∑ k : Fin m, (v k.castSucc - γ * v k.succ) ^ 2) +
        (1 - γ ^ 2) * (v (Fin.last m)) ^ 2 := by
  have hn : 2 ≤ m + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith [abs_lt.mp hγ]
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by linarith
  let c : ℝ := σSq * (1 - γ ^ 2)
  have hc_ne : c ≠ 0 := mul_ne_zero hσ.ne' h1γ2
  have hterm : ∀ i j : Fin (m + 1),
      c * (v i * kmsInv (m + 1) σSq γ i j * v j) =
        (if i = j then
          v i ^ 2 * (1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
            (if (i : ℕ) = m then 1 else 0))) else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then -γ * v i * v j else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then -γ * v i * v j else 0) := by
    intro i j
    rw [kmsInv_apply_of_two_le hn]
    by_cases hij : i = j
    · subst hij
      have hn1 : ¬((i : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [↓reduceIte, hn1, add_zero]
      change c * (v i * ((1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
        (if (i : ℕ) = m then 1 else 0))) / c) * v i) = _
      field_simp [hc_ne]
    · have hijv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      rw [ite_eq_right hijv, ite_eq_right hij]
      by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · have hn2 : ¬((j : ℕ) + 1 = (i : ℕ)) := by omega
        rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right hn2, add_zero, zero_add]
        change c * (v i * (-γ / c) * v j) = _
        field_simp [hc_ne]
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add, zero_add]
          change c * (v i * (-γ / c) * v j) = _
          field_simp [hc_ne]
        · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]
          ring
  have hlhs : c * (star v ⬝ᵥ (kmsInv (m + 1) σSq γ).mulVec v) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), c * (v i * kmsInv (m + 1) σSq γ i j * v j) := by
    dsimp only [dotProduct, Matrix.mulVec]
    rw [star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i = j then v i ^ 2 * (1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
        (if (i : ℕ) = m then 1 else 0))) else 0) =
      (∑ k : Fin m, v k.castSucc ^ 2) + (∑ k : Fin m, γ ^ 2 * v k.succ ^ 2) +
        (1 - γ ^ 2) * v (Fin.last m) ^ 2 := by
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 1), if i = j then v i ^ 2 * (1 + γ ^ 2 * (1 -
          (if (i : ℕ) = 0 then 1 else 0) - (if (i : ℕ) = m then 1 else 0))) else 0) =
        (if i = Fin.last m then 0 else v i ^ 2) + (if i = 0 then 0 else γ ^ 2 * v i ^ 2) +
          (if i = Fin.last m then (1 - γ ^ 2) * v i ^ 2 else 0) := by
      intro i
      rw [Finset.sum_ite_eq Finset.univ i _]
      simp only [Finset.mem_univ, ↓reduceIte]
      have h0l : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      by_cases hi0 : i = 0
      · subst hi0
        simp [h0l, hm0.symm]
      · by_cases hil : i = Fin.last m
        · subst hil
          simp [h0l.symm, hm0]
          ring
        · have hi0v : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hilv : (i : ℕ) ≠ m := fun h ↦ hil (Fin.ext h)
          simp [hi0, hil, hi0v, hilv]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
    simp only [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin (m + 1), if i = Fin.last m then 0 else v i ^ 2) =
        ∑ k : Fin m, v k.castSucc ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [ite_eq_right k.castSucc_ne_last]
    have hs2 : (∑ i : Fin (m + 1), if i = 0 then 0 else γ ^ 2 * v i ^ 2) =
        ∑ k : Fin m, γ ^ 2 * v k.succ ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [ite_eq_right (Fin.succ_ne_zero k)]
    have hs3 : (∑ i : Fin (m + 1), if i = Fin.last m then (1 - γ ^ 2) * v i ^ 2 else 0) =
        (1 - γ ^ 2) * v (Fin.last m) ^ 2 := by
      rw [Finset.sum_ite_eq' Finset.univ (Fin.last m) _]
      simp
    rw [hs1, hs2, hs3]
  have hsup : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (i : ℕ) + 1 = (j : ℕ) then -γ * v i * v j else 0) =
      ∑ k : Fin m, -γ * v k.castSucc * v k.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast0 : (∑ j : Fin (m + 1),
        if ((Fin.last m : Fin (m + 1)) : ℕ) + 1 = (j : ℕ) then
          -γ * v (Fin.last m) * v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by simp; omega)
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.succ]
    · simp [Fin.val_castSucc, Fin.val_succ]
    · intro j _ hj
      refine ite_eq_right fun heq ↦ hj (Fin.ext ?_)
      simpa [Fin.val_castSucc, Fin.val_succ] using heq.symm
    · intro h; exact absurd (Finset.mem_univ k.succ) h
  have hsub : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (j : ℕ) + 1 = (i : ℕ) then -γ * v i * v j else 0) =
      ∑ k : Fin m, -γ * v k.succ * v k.castSucc := by
    rw [Fin.sum_univ_succ]
    have hzero0 : (∑ j : Fin (m + 1),
        if (j : ℕ) + 1 = ((0 : Fin (m + 1)) : ℕ) then -γ * v 0 * v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by simp)
    rw [hzero0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.castSucc]
    · simp [Fin.val_castSucc, Fin.val_succ]
    · intro j _ hj
      refine ite_eq_right fun heq ↦ hj (Fin.ext ?_)
      have : (j : ℕ) + 1 = (k : ℕ) + 1 := by simpa [Fin.val_succ] using heq
      simp [Fin.val_castSucc]; omega
    · intro h; exact absurd (Finset.mem_univ k.castSucc) h
  rw [hdiag, hsup, hsub]
  have hexp : (∑ k : Fin m, (v k.castSucc - γ * v k.succ) ^ 2) =
      (∑ k : Fin m, v k.castSucc ^ 2) + (∑ k : Fin m, γ ^ 2 * v k.succ ^ 2) +
        (∑ k : Fin m, -γ * v k.castSucc * v k.succ) +
        (∑ k : Fin m, -γ * v k.succ * v k.castSucc) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma kmsInv_posDef {n : ℕ} {σSq γ : ℝ} (hσ : 0 < σSq) (hγ : |γ| < 1) :
    (kmsInv n σSq γ).PosDef := by
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith [abs_lt.mp hγ]
  have h1γ2 : 0 < 1 - γ ^ 2 := by linarith
  rcases n with _ | _ | k
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact Fin.elim0 i, fun v hv ↦ absurd (funext fun i ↦ Fin.elim0 i) hv⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, kmsInv_transpose]
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
      have hq : star v ⬝ᵥ (kmsInv 1 σSq γ).mulVec v = v 0 ^ 2 / σSq := by
        simp [dotProduct, Matrix.mulVec, kmsInv_def, sq]
        ring
      rw [hq]
      exact div_pos (sq_pos_of_ne_zero hv0) hσ
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, kmsInv_transpose]
    · let m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_pos k
      have hq := kmsInv_quadForm_eq hm1 hσ hγ v
      have hc_pos : 0 < σSq * (1 - γ ^ 2) := mul_pos hσ h1γ2
      have hrhs_nonneg : 0 ≤ (∑ j : Fin m, (v j.castSucc - γ * v j.succ) ^ 2) +
          (1 - γ ^ 2) * (v (Fin.last m)) ^ 2 :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg h1γ2.le (sq_nonneg _))
      have hrhs_pos : 0 < (∑ j : Fin m, (v j.castSucc - γ * v j.succ) ^ 2) +
          (1 - γ ^ 2) * (v (Fin.last m)) ^ 2 := by
        refine lt_of_le_of_ne hrhs_nonneg fun heq ↦ hv (funext fun i ↦ ?_)
        have hsum0 : (∑ j : Fin m, (v j.castSucc - γ * v j.succ) ^ 2) = 0 := by
          have h1 : 0 ≤ (1 - γ ^ 2) * (v (Fin.last m)) ^ 2 :=
            mul_nonneg h1γ2.le (sq_nonneg _)
          have h2 : 0 ≤ ∑ j : Fin m, (v j.castSucc - γ * v j.succ) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have hlast0 : v (Fin.last m) = 0 := by
          have hterm : (1 - γ ^ 2) * (v (Fin.last m)) ^ 2 = 0 := by linarith
          rcases mul_eq_zero.mp hterm with h | h
          · linarith
          · exact sq_eq_zero_iff.mp h
        have hstep : ∀ j : Fin m, v j.castSucc = γ * v j.succ := by
          intro j
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun (l : Fin m) _ ↦
            sq_nonneg (v l.castSucc - γ * v l.succ)).mp hsum0 j (Finset.mem_univ j)
          linarith [sq_eq_zero_iff.mp hterm]
        have hback : ∀ d : ℕ, ∀ j : ℕ, (hj : j < m + 1) → m - j = d → v ⟨j, hj⟩ = 0 := by
          intro d
          induction d with
          | zero =>
            intro j hj hd
            have : j = m := by omega
            subst this; exact hlast0
          | succ d ih =>
            intro j hj hd
            have hj1 : j < m := by omega
            have := hstep ⟨j, hj1⟩
            have hnext : v ⟨j + 1, by omega⟩ = 0 := ih (j + 1) (by omega) (by omega)
            change v ⟨j, hj⟩ = γ * v ⟨j + 1, by omega⟩ at this
            rw [this, hnext, mul_zero]
        simpa [Fin.eta] using hback (m - i) i i.isLt rfl
      rw [← hq] at hrhs_pos
      exact pos_of_mul_pos_right hrhs_pos hc_pos.le

/-- The Kac–Murdock–Szegő matrix `kmsMatrix n σSq γ` is positive definite whenever `0 < σSq` and
`|γ| < 1`. -/
theorem kmsMatrix_posDef {n : ℕ} {σSq γ : ℝ} (hσ : 0 < σSq) (hγ : |γ| < 1) :
    (kmsMatrix n σSq γ).PosDef := by
  have hγ2_lt : γ ^ 2 < 1 := by nlinarith [abs_lt.mp hγ]
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by linarith
  have hinv : (kmsInv n σSq γ)⁻¹ = kmsMatrix n σSq γ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← kmsMatrix_transpose, ← kmsInv_transpose, ← Matrix.transpose_mul,
      kmsMatrix_mul_kmsInv hσ.ne' h1γ2, Matrix.transpose_one]
  rw [← hinv]
  exact (kmsInv_posDef hσ hγ).inv

/-- The Kac–Murdock–Szegő matrix `kmsMatrix n σSq γ` is positive semidefinite whenever `0 ≤ σSq`
and `|γ| < 1`. -/
theorem kmsMatrix_posSemidef {n : ℕ} {σSq γ : ℝ} (hσ : 0 ≤ σSq) (hγ : |γ| < 1) :
    (kmsMatrix n σSq γ).PosSemidef := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hz : kmsMatrix n 0 γ = 0 := by ext i j; simp [kmsMatrix_apply]
    rw [hz]; exact Matrix.PosSemidef.zero
  · exact (kmsMatrix_posDef hσ_pos hγ).posSemidef

end KMSPositivity

/-! ### 1. Postsynaptic firing-rate model & lognormal synaptic input moments (Eqs. (23)–(28)) -/

section LognormalNeuronalModel

/-- Joint log-mean vector for `n` presynaptic firing rates `f` (mean `μf`) and `n` synaptic
weights `w` (mean `μw`) on `Fin n ⊕ Fin n`. -/
def neuronalMeanVec (n : ℕ) (μf μw : ℝ) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ μf) (fun _ ↦ μw))

/-- Definitional equation for `neuronalMeanVec`. -/
theorem neuronalMeanVec_def (n : ℕ) (μf μw : ℝ) :
    neuronalMeanVec n μf μw = WithLp.toLp 2 (Sum.elim (fun _ ↦ μf) (fun _ ↦ μw)) := (rfl)

@[simp]
theorem neuronalMeanVec_apply_inl (n : ℕ) (μf μw : ℝ) (i : Fin n) :
    neuronalMeanVec n μf μw (Sum.inl i) = μf := (rfl)

@[simp]
theorem neuronalMeanVec_apply_inr (n : ℕ) (μf μw : ℝ) (i : Fin n) :
    neuronalMeanVec n μf μw (Sum.inr i) = μw := (rfl)

/-- Joint log-covariance matrix on `Fin n ⊕ Fin n` with KMS presynaptic log-covariance
`kmsMatrix n σfSq γ`, independent diagonal synaptic log-covariance `σwSq • 1`, and zero
cross-covariance. -/
def neuronalCovMatrix (n : ℕ) (σfSq σwSq γ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  blockCovMatrix (kmsMatrix n σfSq γ) 0 (Matrix.diagonal fun _ ↦ σwSq)

/-- Definitional equation for `neuronalCovMatrix`. -/
theorem neuronalCovMatrix_def (n : ℕ) (σfSq σwSq γ : ℝ) :
    neuronalCovMatrix n σfSq σwSq γ =
      blockCovMatrix (kmsMatrix n σfSq γ) 0 (Matrix.diagonal fun _ ↦ σwSq) := (rfl)

@[simp]
theorem neuronalCovMatrix_apply_inl_inl (n : ℕ) (σfSq σwSq γ : ℝ) (i j : Fin n) :
    neuronalCovMatrix n σfSq σwSq γ (Sum.inl i) (Sum.inl j) = kmsMatrix n σfSq γ i j := by
  simp [neuronalCovMatrix_def]

@[simp]
theorem neuronalCovMatrix_apply_inl_inr (n : ℕ) (σfSq σwSq γ : ℝ) (i j : Fin n) :
    neuronalCovMatrix n σfSq σwSq γ (Sum.inl i) (Sum.inr j) = 0 := by
  simp [neuronalCovMatrix_def]

@[simp]
theorem neuronalCovMatrix_apply_inr_inl (n : ℕ) (σfSq σwSq γ : ℝ) (i j : Fin n) :
    neuronalCovMatrix n σfSq σwSq γ (Sum.inr i) (Sum.inl j) = 0 := by
  simp [neuronalCovMatrix_def]

@[simp]
theorem neuronalCovMatrix_apply_inr_inr (n : ℕ) (σfSq σwSq γ : ℝ) (i j : Fin n) :
    neuronalCovMatrix n σfSq σwSq γ (Sum.inr i) (Sum.inr j) =
      if i = j then σwSq else 0 := by
  simp [neuronalCovMatrix_def, Matrix.diagonal_apply]

/-- `neuronalCovMatrix n σfSq σwSq γ` is positive semidefinite whenever `kmsMatrix n σfSq γ` is
positive semidefinite and `0 ≤ σwSq`. -/
theorem neuronalCovMatrix_posSemidef {n : ℕ} {σfSq σwSq γ : ℝ}
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) :
    (neuronalCovMatrix n σfSq σwSq γ).PosSemidef := by
  rw [neuronalCovMatrix_def, blockCovMatrix_def, Matrix.transpose_zero,
    Matrix.PosSemidef.fromBlocks_diagonal_iff]
  exact ⟨hf, Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hw⟩

/-- Postsynaptic firing rate `Y = ∑ i, w_i * f_i` (Eq. (23)), where `x (Sum.inl i) = f_i` and
`x (Sum.inr i) = w_i`. -/
def postsynapticRate (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  ∑ i : Fin n, x (Sum.inr i) * x (Sum.inl i)

/-- Definitional equation for `postsynapticRate`. -/
theorem postsynapticRate_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    postsynapticRate n x = ∑ i : Fin n, x (Sum.inr i) * x (Sum.inl i) := (rfl)

private lemma inner_single_toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (u v : ι) :
    ⟪EuclideanSpace.single u (1 : ℝ), S.toEuclideanLin (EuclideanSpace.single v 1)⟫ = S u v := by
  rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, Matrix.toLpLin_apply]
  change (∑ j : ι, S u j * EuclideanSpace.single v (1 : ℝ) j) = S u v
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ v) h

private lemma prod_rpow_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : EuclideanSpace ℝ ι} (_hx : ∀ w, 0 < x w) (u : ι) :
    (∏ w : ι, (x w) ^ ((EuclideanSpace.single u (1 : ℝ)) w)) = x u := by
  rw [Finset.prod_eq_single u]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma integrable_mul_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (u v : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x u * x v)
      (TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  let q : EuclideanSpace ℝ ι := EuclideanSpace.single u 1 + EuclideanSpace.single v 1
  refine (TauCeti.Probability.integrable_prod_rpow_multivariateLogNormalMeasure m q S).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S] with x hx
  have hprod : ∏ w : ι, (x w) ^ (q w) =
      (∏ w : ι, (x w) ^ (EuclideanSpace.single u (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single v (1 : ℝ) w)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    exact Real.rpow_add (hx w) _ _
  rw [hprod, prod_rpow_single_eq hx u, prod_rpow_single_eq hx v]

private lemma integrable_triple_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b c : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x a * x b * x c)
      (TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  let q : EuclideanSpace ℝ ι :=
    EuclideanSpace.single a 1 + EuclideanSpace.single b 1 + EuclideanSpace.single c 1
  refine (TauCeti.Probability.integrable_prod_rpow_multivariateLogNormalMeasure m q S).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S] with x hx
  have hprod : ∏ w : ι, (x w) ^ (q w) =
      (∏ w : ι, (x w) ^ (EuclideanSpace.single a (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single b (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single c (1 : ℝ) w)) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change (x w) ^ (EuclideanSpace.single a (1 : ℝ) w + EuclideanSpace.single b 1 w +
      EuclideanSpace.single c 1 w) = _
    rw [Real.rpow_add (hx w), Real.rpow_add (hx w)]
  rw [hprod, prod_rpow_single_eq hx a, prod_rpow_single_eq hx b, prod_rpow_single_eq hx c]

private lemma integrable_quad_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (a b c d : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x a * x b * x c * x d)
      (TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  let q : EuclideanSpace ℝ ι :=
    EuclideanSpace.single a 1 + EuclideanSpace.single b 1 +
      EuclideanSpace.single c 1 + EuclideanSpace.single d 1
  refine (TauCeti.Probability.integrable_prod_rpow_multivariateLogNormalMeasure m q S).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S] with x hx
  have hprod : ∏ w : ι, (x w) ^ (q w) =
      (∏ w : ι, (x w) ^ (EuclideanSpace.single a (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single b (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single c (1 : ℝ) w)) *
        (∏ w : ι, (x w) ^ (EuclideanSpace.single d (1 : ℝ) w)) := by
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    change (x w) ^ (EuclideanSpace.single a (1 : ℝ) w + EuclideanSpace.single b 1 w +
      EuclideanSpace.single c 1 w + EuclideanSpace.single d 1 w) = _
    rw [Real.rpow_add (hx w), Real.rpow_add (hx w), Real.rpow_add (hx w)]
  rw [hprod, prod_rpow_single_eq hx a, prod_rpow_single_eq hx b,
    prod_rpow_single_eq hx c, prod_rpow_single_eq hx d]

private lemma memLp_two_mul_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (u v : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x u * x v) 2
      (TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  refine (integrable_quad_eval_multivariateLogNormal m S u v u v).congr ?_
  filter_upwards with x
  ring

private lemma integral_triple_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b c : ι) :
    ∫ x, x a * x b * x c ∂TauCeti.Probability.multivariateLogNormalMeasure m S =
      Real.exp (m a + m b + m c +
        (S a a + S b b + S c c + 2 * (S a b + S a c + S b c)) / 2) := by
  have hsym : ∀ u v : ι, S u v = S v u := fun u v ↦ by
    simpa using hS.isHermitian.apply v u
  let ea := EuclideanSpace.single a (1 : ℝ)
  let eb := EuclideanSpace.single b (1 : ℝ)
  let ec := EuclideanSpace.single c (1 : ℝ)
  let q : EuclideanSpace ℝ ι := ea + eb + ec
  have hcongr : ∫ x, x a * x b * x c ∂TauCeti.Probability.multivariateLogNormalMeasure m S =
      ∫ x, ∏ w : ι, (x w) ^ (q w) ∂TauCeti.Probability.multivariateLogNormalMeasure m S := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S] with x hx
    have hprod : ∏ w : ι, (x w) ^ (q w) =
        (∏ w : ι, (x w) ^ (ea w)) * (∏ w : ι, (x w) ^ (eb w)) *
          (∏ w : ι, (x w) ^ (ec w)) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      change (x w) ^ (ea w + eb w + ec w) = _
      rw [Real.rpow_add (hx w), Real.rpow_add (hx w)]
    rw [hprod, prod_rpow_single_eq hx a, prod_rpow_single_eq hx b, prod_rpow_single_eq hx c]
  rw [hcongr, TauCeti.Probability.integral_prod_rpow_multivariateLogNormalMeasure m q hS]
  have hm_eq : ⟪q, m⟫ = m a + m b + m c := by
    simp only [q, inner_add_left, ea, eb, ec, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul]
  have hqS_eq : ⟪q, S.toEuclideanLin q⟫ =
      S a a + S b b + S c c + 2 * (S a b + S a c + S b c) := by
    simp only [q, map_add, inner_add_left, inner_add_right, ea, eb, ec,
      inner_single_toEuclideanLin_single]
    rw [hsym b a, hsym c a, hsym c b]
    ring
  rw [hm_eq, hqS_eq]

private lemma integral_quad_eval_multivariateLogNormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b c d : ι) :
    ∫ x, x a * x b * x c * x d ∂TauCeti.Probability.multivariateLogNormalMeasure m S =
      Real.exp (m a + m b + m c + m d +
        (S a a + S b b + S c c + S d d +
          2 * (S a b + S a c + S a d + S b c + S b d + S c d)) / 2) := by
  have hsym : ∀ u v : ι, S u v = S v u := fun u v ↦ by
    simpa using hS.isHermitian.apply v u
  let ea := EuclideanSpace.single a (1 : ℝ)
  let eb := EuclideanSpace.single b (1 : ℝ)
  let ec := EuclideanSpace.single c (1 : ℝ)
  let ed := EuclideanSpace.single d (1 : ℝ)
  let q : EuclideanSpace ℝ ι := ea + eb + ec + ed
  have hcongr : ∫ x, x a * x b * x c * x d ∂TauCeti.Probability.multivariateLogNormalMeasure m S =
      ∫ x, ∏ w : ι, (x w) ^ (q w) ∂TauCeti.Probability.multivariateLogNormalMeasure m S := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S] with x hx
    have hprod : ∏ w : ι, (x w) ^ (q w) =
        (∏ w : ι, (x w) ^ (ea w)) * (∏ w : ι, (x w) ^ (eb w)) *
          (∏ w : ι, (x w) ^ (ec w)) * (∏ w : ι, (x w) ^ (ed w)) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      change (x w) ^ (ea w + eb w + ec w + ed w) = _
      rw [Real.rpow_add (hx w), Real.rpow_add (hx w), Real.rpow_add (hx w)]
    rw [hprod, prod_rpow_single_eq hx a, prod_rpow_single_eq hx b,
      prod_rpow_single_eq hx c, prod_rpow_single_eq hx d]
  rw [hcongr, TauCeti.Probability.integral_prod_rpow_multivariateLogNormalMeasure m q hS]
  have hm_eq : ⟪q, m⟫ = m a + m b + m c + m d := by
    simp only [q, inner_add_left, ea, eb, ec, ed, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul]
  have hqS_eq : ⟪q, S.toEuclideanLin q⟫ =
      S a a + S b b + S c c + S d d +
        2 * (S a b + S a c + S a d + S b c + S b d + S c d) := by
    simp only [q, map_add, inner_add_left, inner_add_right, ea, eb, ec, ed,
      inner_single_toEuclideanLin_single]
    rw [hsym b a, hsym c a, hsym d a, hsym c b, hsym d b, hsym d c]
    ring
  rw [hm_eq, hqS_eq]

/-- Mean presynaptic firing rate `⟨f_i⟩ = exp (μf + σfSq / 2)` (Eq. (24)). -/
theorem neuronal_mean_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    ∫ x, x (Sum.inl i) ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (μf + σfSq / 2) := by
  rw [lognormal_mean_eq _ (neuronalCovMatrix_posSemidef hf hw)]
  simp [kmsMatrix_apply]

/-- Mean synaptic weight `⟨w_i⟩ = exp (μw + σwSq / 2)` (Eq. (24)). -/
theorem neuronal_mean_w (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    ∫ x, x (Sum.inr i) ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (μw + σwSq / 2) := by
  rw [lognormal_mean_eq _ (neuronalCovMatrix_posSemidef hf hw)]
  simp

/-- Second moment of a presynaptic firing rate `⟨f_i^2⟩ = exp (2 * μf + 2 * σfSq)` (Eq. (24)). -/
theorem neuronal_sq_mean_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    ∫ x, (x (Sum.inl i)) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (2 * μf + 2 * σfSq) := by
  simp_rw [sq]
  rw [TauCeti.Probability.integral_mul_eval_multivariateLogNormalMeasure _
    (neuronalCovMatrix_posSemidef hf hw)]
  simp only [neuronalMeanVec_apply_inl, neuronalCovMatrix_apply_inl_inl, kmsMatrix_apply,
    sub_self, Int.natAbs_zero, pow_zero, mul_one]
  congr 1; ring

/-- Second moment of a synaptic weight `⟨w_i^2⟩ = exp (2 * μw + 2 * σwSq)` (Eq. (24)). -/
theorem neuronal_sq_mean_w (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    ∫ x, (x (Sum.inr i)) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (2 * μw + 2 * σwSq) := by
  simp_rw [sq]
  rw [TauCeti.Probability.integral_mul_eval_multivariateLogNormalMeasure _
    (neuronalCovMatrix_posSemidef hf hw)]
  simp only [neuronalMeanVec_apply_inr, neuronalCovMatrix_apply_inr_inr, ↓reduceIte]
  congr 1; ring

/-- Pairwise product moment of presynaptic firing rates
`⟨f_i f_j⟩ = exp (2 * μf + σfSq * (1 + γ ^ |i - j|))` (Eq. (24)). -/
theorem neuronal_prod_mean_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i j : Fin n) :
    ∫ x, x (Sum.inl i) * x (Sum.inl j) ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (2 * μf + σfSq * (1 + γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
  rw [TauCeti.Probability.integral_mul_eval_multivariateLogNormalMeasure _
    (neuronalCovMatrix_posSemidef hf hw)]
  simp only [neuronalMeanVec_apply_inl, neuronalCovMatrix_apply_inl_inl, kmsMatrix_apply,
    sub_self, Int.natAbs_zero, pow_zero, mul_one]
  congr 1; ring

/-- Independence factorization `⟨w_i f_j⟩ = ⟨w_i⟩ ⟨f_j⟩`. -/
theorem neuronal_prod_w_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i j : Fin n) :
    ∫ x, x (Sum.inr i) * x (Sum.inl j) ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      (∫ x, x (Sum.inr i) ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) *
        (∫ x, x (Sum.inl j) ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) := by
  rw [TauCeti.Probability.integral_mul_eval_multivariateLogNormalMeasure _
    (neuronalCovMatrix_posSemidef hf hw),
    neuronal_mean_w n μf μw σfSq σwSq γ hf hw i,
    neuronal_mean_f n μf μw σfSq σwSq γ hf hw j, ← Real.exp_add]
  simp only [neuronalMeanVec_apply_inr, neuronalMeanVec_apply_inl, neuronalCovMatrix_apply_inr_inr,
    neuronalCovMatrix_apply_inl_inl, neuronalCovMatrix_apply_inr_inl, kmsMatrix_apply,
    sub_self, Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte, add_zero]
  congr 1; ring

/-- Independence factorization `⟨w_i^2 f_i^2⟩ = ⟨w_i^2⟩ ⟨f_i^2⟩`. -/
theorem neuronal_sq_prod_w_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    ∫ x, (x (Sum.inr i)) ^ 2 * (x (Sum.inl i)) ^ 2
        ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      (∫ x, (x (Sum.inr i)) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) *
        (∫ x, (x (Sum.inl i)) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
      (x (Sum.inr i)) ^ 2 * (x (Sum.inl i)) ^ 2) =
      fun x ↦ x (Sum.inr i) * x (Sum.inr i) * x (Sum.inl i) * x (Sum.inl i) := funext fun x ↦ by
    ring
  rw [heq, integral_quad_eval_multivariateLogNormal _ (neuronalCovMatrix_posSemidef hf hw),
    neuronal_sq_mean_w n μf μw σfSq σwSq γ hf hw i,
    neuronal_sq_mean_f n μf μw σfSq σwSq γ hf hw i, ← Real.exp_add]
  simp only [neuronalMeanVec_apply_inr, neuronalMeanVec_apply_inl, neuronalCovMatrix_apply_inr_inr,
    neuronalCovMatrix_apply_inl_inl, neuronalCovMatrix_apply_inr_inl, kmsMatrix_apply, sub_self,
    Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte, add_zero]
  congr 1; ring

/-- Independence factorization `⟨w_i w_j f_i f_j⟩ = ⟨w_i⟩ ⟨w_j⟩ ⟨f_i f_j⟩` for `i ≠ j`. -/
theorem neuronal_cross_prod_w_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))
        ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      (∫ x, x (Sum.inr i) ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) *
        (∫ x, x (Sum.inr j) ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) *
        (∫ x, x (Sum.inl i) * x (Sum.inl j)
          ∂TauCeti.Probability.multivariateLogNormalMeasure
            (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
      (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))) =
      fun x ↦ x (Sum.inr i) * x (Sum.inr j) * x (Sum.inl i) * x (Sum.inl j) := funext fun x ↦ by
    ring
  rw [heq, integral_quad_eval_multivariateLogNormal _ (neuronalCovMatrix_posSemidef hf hw),
    neuronal_mean_w n μf μw σfSq σwSq γ hf hw i,
    neuronal_mean_w n μf μw σfSq σwSq γ hf hw j,
    neuronal_prod_mean_f n μf μw σfSq σwSq γ hf hw i j, ← Real.exp_add, ← Real.exp_add]
  simp only [neuronalMeanVec_apply_inr, neuronalMeanVec_apply_inl, neuronalCovMatrix_apply_inr_inr,
    neuronalCovMatrix_apply_inl_inl, neuronalCovMatrix_apply_inr_inl, kmsMatrix_apply, sub_self,
    Int.natAbs_zero, pow_zero, mul_one, ↓reduceIte, hij]
  congr 1; ring

/-- First moment of the postsynaptic firing rate (Eq. (25)):
`⟨Y⟩ = n * exp (μf + μw) * exp ((σfSq + σwSq) / 2)`. -/
theorem integral_postsynapticRate (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) :
    ∫ x, postsynapticRate n x ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      (n : ℝ) * Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2) := by
  simp_rw [postsynapticRate_def]
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
    (f := fun (i : Fin n) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ↦
      x (Sum.inr i) * x (Sum.inl i))
    fun i _ ↦ integrable_mul_eval_multivariateLogNormal _ _ (Sum.inr i) (Sum.inl i)]
  have hterm : ∀ i : Fin n,
      (∫ x, x (Sum.inr i) * x (Sum.inl i) ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) =
        Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2) := fun i ↦ by
    rw [neuronal_prod_w_f n μf μw σfSq σwSq γ hf hw i i,
      neuronal_mean_w n μf μw σfSq σwSq γ hf hw i,
      neuronal_mean_f n μf μw σfSq σwSq γ hf hw i, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_erase_eq_two_mul_filter_lt {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j, F i j = F j i) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ i < j), F i j := by
  have hsplit : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, F i j) =
        (∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ i < j), F i j) +
          (∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j < i), F i j) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ i < j)
        (Finset.univ.filter fun j : Fin n ↦ j < i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2
    have hunion : Finset.univ.erase i =
        (Finset.univ.filter fun j : Fin n ↦ i < j) ∪
          (Finset.univ.filter fun j : Fin n ↦ j < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        and_true, true_and]
      rw [ne_comm]
      exact ne_iff_lt_or_gt (a := i) (b := j)
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j < i), F i j) =
      ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ i < j), F i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hF j i]
  rw [hswap]
  ring

/-- Second moment of the postsynaptic firing rate (Eq. (25)). -/
theorem integral_sq_postsynapticRate (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) :
    ∫ x, (postsynapticRate n x) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) *
        ((n : ℝ) * Real.exp (σfSq + σwSq) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
  let μ := TauCeti.Probability.multivariateLogNormalMeasure
    (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)
  have hint_prod : ∀ i j : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))) μ := fun i j ↦
    (integrable_quad_eval_multivariateLogNormal _ _
      (Sum.inr i) (Sum.inl i) (Sum.inr j) (Sum.inl j)).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have heq : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (postsynapticRate n x) ^ 2) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j)) := funext fun x ↦ by
    simp_rw [postsynapticRate_def, sq, Finset.sum_mul, Finset.mul_sum]
  rw [heq]
  have hsum1 : ∫ x, (∑ i : Fin n, ∑ j : Fin n,
        (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))) ∂μ =
      ∑ i : Fin n, ∫ x, (∑ j : Fin n,
        (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))) ∂μ :=
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  rw [hsum1]
  have hsum2 : ∀ i : Fin n,
      (∫ x, (∑ j : Fin n,
        (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j))) ∂μ) =
      ∑ j : Fin n, ∫ x, (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j)) ∂μ :=
    fun i ↦ MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j
  simp_rw [hsum2]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, ∫ x, (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j)) ∂μ) =
        (∫ x, (x (Sum.inr i)) ^ 2 * (x (Sum.inl i)) ^ 2 ∂μ) +
          ∑ j ∈ Finset.univ.erase i,
            ∫ x, (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j)) ∂μ := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin n, ∫ x, (x (Sum.inr i)) ^ 2 * (x (Sum.inl i)) ^ 2 ∂μ) =
      (n : ℝ) * Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) * Real.exp (σfSq + σwSq) := by
    have ht : ∀ i : Fin n, ∫ x, (x (Sum.inr i)) ^ 2 * (x (Sum.inl i)) ^ 2 ∂μ =
        Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) * Real.exp (σfSq + σwSq) := fun i ↦ by
      rw [neuronal_sq_prod_w_f n μf μw σfSq σwSq γ hf hw i,
        neuronal_sq_mean_w n μf μw σfSq σwSq γ hf hw i,
        neuronal_sq_mean_f n μf μw σfSq σwSq γ hf hw i,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hoff : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ∫ x, (x (Sum.inr i) * x (Sum.inl i)) * (x (Sum.inr j) * x (Sum.inl j)) ∂μ) =
      Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [neuronal_cross_prod_w_f n μf μw σfSq σwSq γ hf hw hij,
      neuronal_mean_w n μf μw σfSq σwSq γ hf hw i,
      neuronal_mean_w n μf μw σfSq σwSq γ hf hw j,
      neuronal_prod_mean_f n μf μw σfSq σwSq γ hf hw i j,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hdiag, hoff]
  ring

/-- Ordered double-sum form of the second moment of `postsynapticRate` (Eq. (25)). -/
theorem integral_sq_postsynapticRate_ordered (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) :
    ∫ x, (postsynapticRate n x) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ) =
      Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) *
        ((n : ℝ) * Real.exp (σfSq + σwSq) +
          2 * ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ i < j),
            Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
  rw [integral_sq_postsynapticRate n μf μw σfSq σwSq γ hf hw,
    sum_erase_eq_two_mul_filter_lt _ fun i j ↦ by rw [natAbs_sub_symm]]

/-- Wilkinson moment-matched log-variance `σ_Y^2` for `Y = ∑ i, w_i f_i` (Eq. (26)). -/
def wilkinsonLogVarY (n : ℕ) (σfSq σwSq γ : ℝ) : ℝ :=
  Real.log ((1 / (n : ℝ)) * Real.exp (σfSq + σwSq) +
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))

/-- Definitional equation for `wilkinsonLogVarY`. -/
theorem wilkinsonLogVarY_def (n : ℕ) (σfSq σwSq γ : ℝ) :
    wilkinsonLogVarY n σfSq σwSq γ =
      Real.log ((1 / (n : ℝ)) * Real.exp (σfSq + σwSq) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := (rfl)

/-- Ordered upper-triangular double-sum form of `wilkinsonLogVarY` (Eq. (26)). -/
theorem wilkinsonLogVarY_eq_ordered (n : ℕ) (σfSq σwSq γ : ℝ) :
    wilkinsonLogVarY n σfSq σwSq γ =
      Real.log ((1 / (n : ℝ)) * Real.exp (σfSq + σwSq) +
        (2 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ i < j),
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
  rw [wilkinsonLogVarY_def,
    sum_erase_eq_two_mul_filter_lt _ fun i j ↦ by rw [natAbs_sub_symm]]
  congr 1; ring

/-- Wilkinson moment-matching characterization: any scalar lognormal law matching the first and
second moments of `postsynapticRate n` has log-variance
`(vY : ℝ) = wilkinsonLogVarY n σfSq σwSq γ`. -/
theorem wilkinsonLogVarY_moment_matching {n : ℕ} (hn : 1 ≤ n) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (μY : ℝ) (vY : ℝ≥0)
    (hm1 : ∫ y, y ∂TauCeti.Probability.logNormalMeasure μY vY =
      ∫ x, postsynapticRate n x ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ))
    (hm2 : ∫ y, y ^ 2 ∂TauCeti.Probability.logNormalMeasure μY vY =
      ∫ x, (postsynapticRate n x) ^ 2 ∂TauCeti.Probability.multivariateLogNormalMeasure
        (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) :
    (vY : ℝ) = wilkinsonLogVarY n σfSq σwSq γ := by
  rw [TauCeti.Probability.integral_id_logNormalMeasure,
    integral_postsynapticRate n μf μw σfSq σwSq γ hf hw] at hm1
  rw [TauCeti.Probability.integral_sq_logNormalMeasure,
    integral_sq_postsynapticRate n μf μw σfSq σwSq γ hf hw] at hm2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hquot : Real.exp (2 * μY + 2 * (vY : ℝ)) / (Real.exp (μY + (vY : ℝ) / 2)) ^ 2 =
      Real.exp (vY : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; ring
  have h1 : (Real.exp (μY + (vY : ℝ) / 2)) ^ 2 =
      (n : ℝ) ^ 2 * Real.exp (2 * (μf + μw)) * Real.exp (σfSq + σwSq) := by
    rw [hm1]
    have hexp : (Real.exp ((σfSq + σwSq) / 2)) ^ 2 = Real.exp (σfSq + σwSq) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp2 : (Real.exp (μf + μw)) ^ 2 = Real.exp (2 * (μf + μw)) := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    rw [mul_pow, mul_pow, hexp, hexp2]
  set S : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))
  have hval : Real.exp (vY : ℝ) =
      (1 / (n : ℝ)) * Real.exp (σfSq + σwSq) + (1 / (n : ℝ) ^ 2) * S := by
    rw [← hquot, hm2, h1]
    have hex1 : Real.exp (2 * (μf + μw)) ≠ 0 := (Real.exp_pos _).ne'
    have hex2 : Real.exp (σfSq + σwSq) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hn_pos.ne', hex1, hex2]
  rw [wilkinsonLogVarY_def, ← hval, Real.log_exp]

/-- Covariance between `postsynapticRate n` and presynaptic activity `f_i` (Eq. (27)). -/
theorem cov_postsynapticRate_f (n : ℕ) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    cov[postsynapticRate n, fun x ↦ x (Sum.inl i);
        TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)] =
      Real.exp (μw + σwSq / 2) * Real.exp (2 * (μf + σfSq)) *
        (1 - Real.exp (-σfSq) * ((n : ℝ) -
          ∑ j ∈ Finset.univ.erase i, Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) := by
  let μ := TauCeti.Probability.multivariateLogNormalMeasure
    (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)
  have hmem_term : ∀ j : Fin n, MemLp (fun x ↦ x (Sum.inr j) * x (Sum.inl j)) 2 μ :=
    fun j ↦ memLp_two_mul_eval_multivariateLogNormal _ _ _ _
  have hmem_Y : MemLp (postsynapticRate n) 2 μ := by
    have hY_eq : postsynapticRate n =
        fun x ↦ ∑ j : Fin n, x (Sum.inr j) * x (Sum.inl j) := funext fun x ↦
      postsynapticRate_def n x
    rw [hY_eq]
    exact memLp_finsetSum Finset.univ fun j _ ↦ hmem_term j
  have hmem_f : MemLp (fun x ↦ x (Sum.inl i)) 2 μ :=
    TauCeti.Probability.memLp_two_eval_multivariateLogNormalMeasure _ _ _
  rw [covariance_eq_sub hmem_Y hmem_f]
  have hprod_eq :
      (postsynapticRate n * fun y : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ y (Sum.inl i)) =
        fun x ↦ postsynapticRate n x * x (Sum.inl i) := rfl
  rw [hprod_eq]
  have hEYf : ∫ x, postsynapticRate n x * x (Sum.inl i) ∂μ =
      (∫ x, x (Sum.inr i) * (x (Sum.inl i)) ^ 2 ∂μ) +
        ∑ j ∈ Finset.univ.erase i, ∫ x, x (Sum.inr j) * x (Sum.inl j) * x (Sum.inl i) ∂μ := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ postsynapticRate n x * x (Sum.inl i)) =
        fun x ↦ ∑ j : Fin n, x (Sum.inr j) * x (Sum.inl j) * x (Sum.inl i) := funext fun x ↦ by
      simp_rw [postsynapticRate_def, Finset.sum_mul]
    rw [heq, MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun (j : Fin n) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) ↦
          x (Sum.inr j) * x (Sum.inl j) * x (Sum.inl i))
        fun j _ ↦ integrable_triple_eval_multivariateLogNormal _ _
          (Sum.inr j) (Sum.inl j) (Sum.inl i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have htriple : ∀ j : Fin n,
      ∫ x, x (Sum.inr j) * x (Sum.inl j) * x (Sum.inl i) ∂μ =
        Real.exp (μw + σwSq / 2) *
          Real.exp (2 * μf + σfSq * (1 + γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
    intro j
    rw [integral_triple_eval_multivariateLogNormal _ (neuronalCovMatrix_posSemidef hf hw),
      ← Real.exp_add]
    simp only [neuronalMeanVec_apply_inr, neuronalMeanVec_apply_inl,
      neuronalCovMatrix_apply_inr_inr, neuronalCovMatrix_apply_inr_inl,
      neuronalCovMatrix_apply_inl_inl, kmsMatrix_apply, sub_self, Int.natAbs_zero, pow_zero,
      mul_one, ↓reduceIte, add_zero, zero_add]
    rw [natAbs_sub_symm j i]
    congr 1; ring
  have hi_diag : ∫ x, x (Sum.inr i) * (x (Sum.inl i)) ^ 2 ∂μ =
      Real.exp (μw + σwSq / 2) * Real.exp (2 * (μf + σfSq)) := by
    have heq2 : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        x (Sum.inr i) * (x (Sum.inl i)) ^ 2) =
        fun x ↦ x (Sum.inr i) * x (Sum.inl i) * x (Sum.inl i) := funext fun x ↦ by ring
    rw [heq2, htriple i, sub_self, Int.natAbs_zero, pow_zero,
      show 2 * μf + σfSq * (1 + 1) = 2 * (μf + σfSq) by ring]
  rw [hEYf, hi_diag, integral_postsynapticRate n μf μw σfSq σwSq γ hf hw,
    neuronal_mean_f n μf μw σfSq σwSq γ hf hw i]
  have hsum_j : (∑ j ∈ Finset.univ.erase i,
      ∫ x, x (Sum.inr j) * x (Sum.inl j) * x (Sum.inl i) ∂μ) =
      Real.exp (μw + σwSq / 2) * Real.exp (2 * (μf + σfSq)) * Real.exp (-σfSq) *
        ∑ j ∈ Finset.univ.erase i, Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htriple j, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hprod_EYEf : (n : ℝ) * Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2) *
      Real.exp (μf + σfSq / 2) =
      Real.exp (μw + σwSq / 2) * Real.exp (2 * (μf + σfSq)) * Real.exp (-σfSq) * (n : ℝ) := by
    have h1 : Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2) * Real.exp (μf + σfSq / 2) =
        Real.exp (μw + σwSq / 2) * Real.exp (2 * (μf + σfSq)) * Real.exp (-σfSq) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [mul_assoc (n : ℝ), mul_assoc (n : ℝ), h1]
    ring
  rw [hsum_j, hprod_EYEf]
  ring

/-- Wilkinson moment-matched log-covariance vector `Cov_{Y f} ∈ ℝ^{n × 1}` (Eq. (28)). -/
def wilkinsonLogCovYf (n : ℕ) (σfSq γ : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin n) (_ : Fin 1) ↦
    Real.log ((1 / (n : ℝ)) * (Real.exp σfSq +
      ∑ j ∈ Finset.univ.erase i, Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)))))

/-- Definitional equation for `wilkinsonLogCovYf`. -/
theorem wilkinsonLogCovYf_def (n : ℕ) (σfSq γ : ℝ) :
    wilkinsonLogCovYf n σfSq γ =
      Matrix.of fun (i : Fin n) (_ : Fin 1) ↦
        Real.log ((1 / (n : ℝ)) * (Real.exp σfSq +
          ∑ j ∈ Finset.univ.erase i,
            Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))) := (rfl)

@[simp]
theorem wilkinsonLogCovYf_apply (n : ℕ) (σfSq γ : ℝ) (i : Fin n) (j : Fin 1) :
    wilkinsonLogCovYf n σfSq γ i j =
      Real.log ((1 / (n : ℝ)) * (Real.exp σfSq +
        ∑ k ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (k : ℤ))))) := (rfl)

/-- Wilkinson log-covariance moment-matching identity (Eqs. (2), (27), (28)):
`(exp (Cov_{Yf})_i - 1) * ⟨Y⟩ * ⟨f_i⟩ = Cov(Y, f_i)`. -/
theorem wilkinsonLogCovYf_moment_matching {n : ℕ} (hn : 1 ≤ n) (μf μw σfSq σwSq γ : ℝ)
    (hf : (kmsMatrix n σfSq γ).PosSemidef) (hw : 0 ≤ σwSq) (i : Fin n) :
    (Real.exp (wilkinsonLogCovYf n σfSq γ i 0) - 1) *
        (∫ x, postsynapticRate n x ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) *
        (∫ x, x (Sum.inl i) ∂TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)) =
      cov[postsynapticRate n, fun x ↦ x (Sum.inl i);
        TauCeti.Probability.multivariateLogNormalMeasure
          (neuronalMeanVec n μf μw) (neuronalCovMatrix n σfSq σwSq γ)] := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set S : ℝ := ∑ k ∈ Finset.univ.erase i,
    Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (k : ℤ)))
  have harg_pos : 0 < (1 / (n : ℝ)) * (Real.exp σfSq + S) :=
    mul_pos (one_div_pos.mpr hn_pos)
      (add_pos_of_pos_of_nonneg (Real.exp_pos _)
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
  rw [wilkinsonLogCovYf_apply, Real.exp_log harg_pos,
    integral_postsynapticRate n μf μw σfSq σwSq γ hf hw,
    neuronal_mean_f n μf μw σfSq σwSq γ hf hw i,
    cov_postsynapticRate_f n μf μw σfSq σwSq γ hf hw i]
  have hexp_l : Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2) * Real.exp (μf + σfSq / 2) =
      Real.exp (μw + σwSq / 2) * Real.exp (2 * μf + σfSq) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_f : Real.exp (2 * (μf + σfSq)) = Real.exp (2 * μf + σfSq) * Real.exp σfSq := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_neg : Real.exp (-σfSq) = (Real.exp σfSq)⁻¹ := Real.exp_neg σfSq
  have hmul_lhs :
      ((1 / (n : ℝ)) * (Real.exp σfSq + S) - 1) *
          ((n : ℝ) * Real.exp (μf + μw) * Real.exp ((σfSq + σwSq) / 2)) *
          Real.exp (μf + σfSq / 2) =
        ((1 / (n : ℝ)) * (Real.exp σfSq + S) - 1) * (n : ℝ) *
          (Real.exp (μw + σwSq / 2) * Real.exp (2 * μf + σfSq)) := by
    rw [← hexp_l]; ring
  rw [hmul_lhs, hexp_f, hexp_neg]
  field_simp [hn_pos.ne', (Real.exp_pos σfSq).ne']
  ring

end LognormalNeuronalModel

end Papers.arxiv_2307_00017
