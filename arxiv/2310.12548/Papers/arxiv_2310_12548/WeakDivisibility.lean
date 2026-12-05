module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs
public import Papers.arxiv_2310_12548.MatrixStabilization
public import Papers.arxiv_2310_12548.ProjComplement
public import Papers.arxiv_2310_12548.SimpleCuntzStructure
public import Papers.arxiv_2310_12548.WeakDivisibilityCombine
public import Papers.arxiv_2310_12548.WeakDivisibilityHelpers
public import Papers.arxiv_2310_12548.WeakDivisibilitySplit

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Preservation of Weak $(2, m)$-Almost Divisibility under $\mathrm{gTA}\Omega$

Formalizes **Theorem 3.4** from Section 3 of George A. Elliott, Qingzhai Fan,
and Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`):

- `isWeaklyAlmostDivisible_of_inGTA`: if $\Omega$ is a class of $m$-almost divisible
  $C^*$-algebras and $A$ is a $C^*$-algebra such that $\mathrm{M}_n(A) \in \mathrm{gTA}\Omega$
  for all $n \ge 1$ (in particular when $A$ is simple and stably finite as stated in the source),
  then $A$ is weakly $(2, m)$-almost divisible.

## Main declarations

- `Papers.arxiv_2310_12548.isWeaklyAlmostDivisible_of_inGTA`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:3.4}`: `isWeaklyAlmostDivisible_of_inGTA`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

section LocalHelpers

variable {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

private lemma cutDown_le_cutDown_of_le {x : E} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    CStarAlgebra.cutDown s₂ x ≤ CStarAlgebra.cutDown s₁ x := by
  rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
  refine cfcₙ_mono (fun t _ ↦ ?_)
    (CStarAlgebra.continuous_cutFun s₂).continuousOn
    (CStarAlgebra.continuous_cutFun s₁).continuousOn
    (CStarAlgebra.cutFun_zero_of_nonneg (hs₁.trans hs))
    (CStarAlgebra.cutFun_zero_of_nonneg hs₁)
  rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
  exact max_le_max_right 0 (by linarith)

private lemma padToMatrix_cuntzSubequiv_self_imp_zero {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n M : ℕ} (hnM : n ≤ M)
    {u : CStarMatrix (Fin n) (Fin n) A}
    (hsub : CStarAlgebra.CuntzSubequiv (padToMatrix M u) (0 : CStarMatrix (Fin M) (Fin M) A)) :
    u = 0 := by
  have hpad : padToMatrix M u = 0 := CStarAlgebra.cuntzSubequiv_zero_right_iff.mp hsub
  ext i j
  have h := congrFun (congrFun hpad ⟨i.1, Nat.lt_of_lt_of_le i.2 hnM⟩)
    ⟨j.1, Nat.lt_of_lt_of_le j.2 hnM⟩
  rw [padToMatrix_apply] at h
  simpa only [i.2, j.2, ↓reduceDIte, Fin.eta, CStarMatrix.zero_apply] using h

private lemma cutDown_a'_le_a_mat {a₀ a'_pos a'' : E} (ha₀ : 0 ≤ a₀) (ha'_pos : 0 ≤ a'_pos)
    (ha'' : 0 ≤ a'') {ε₀ s : ℝ} (hε₀ : 0 < ε₀) (hs : ε₀ ≤ s)
    (ha₀_split : ‖a₀ - (a'_pos + a'')‖ < ε₀) :
    CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown s a'_pos) a₀ :=
  (CStarAlgebra.CuntzSubequiv.of_le (CStarAlgebra.cutDown_nonneg s a'_pos)
    (cutDown_le_cutDown_of_le hε₀.le hs)).trans
    ((cutDown_cuntzSubequiv_of_le ha'_pos (le_add_of_nonneg_right ha'') hε₀.le).trans
      (cutDown_cuntzSubequiv_of_norm_lt (add_nonneg ha'_pos ha'') ha₀
        (by rwa [norm_sub_rev] at ha₀_split)))

private lemma c_left_k_bound {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {k c_size n : ℕ}
    {c_A : CStarMatrix (Fin (c_size * n)) (Fin (c_size * n)) A} (hc_A_nn : 0 ≤ c_A)
    {a_mat cut3 : CStarMatrix (Fin n) (Fin n) A}
    (hc_k : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (2 * k * c_size) 1 * n) (repeatBlockMatrix (2 * k) c_A))
      (padToMatrix (max (2 * k * c_size) 1 * n) cut3))
    (hcut3_a : CStarAlgebra.CuntzSubequiv cut3 a_mat) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * (c_size + c_size)) 1 * n)
        (repeatBlockMatrix k (blockDiagMatrix c_A c_A)))
      (padToMatrix (max (k * (c_size + c_size)) 1 * n) a_mat) := by
  let M₁ := max (2 * k * c_size) 1 * n
  have hdim_eq : k * (c_size + c_size) = 2 * k * c_size := by ring
  have hM_eq : max (k * (c_size + c_size)) 1 * n = M₁ := by rw [hdim_eq]
  rw [hM_eq]
  have hL_le : k * (c_size * n + c_size * n) ≤ M₁ := by
    calc k * (c_size * n + c_size * n) = (2 * k * c_size) * n := by ring
      _ ≤ max (2 * k * c_size) 1 * n := Nat.mul_le_mul_right n (le_max_left _ _)
  have hkk_le : (k + k) * (c_size * n) ≤ M₁ := by
    calc (k + k) * (c_size * n) = (2 * k * c_size) * n := by ring
      _ ≤ M₁ := Nat.mul_le_mul_right n (le_max_left _ _)
  have hsum_le : k * (c_size * n) + k * (c_size * n) ≤ M₁ := by
    calc k * (c_size * n) + k * (c_size * n) = (2 * k * c_size) * n := by ring
      _ ≤ M₁ := Nat.mul_le_mul_right n (le_max_left _ _)
  have h1 := padToMatrix_cuntzSubequiv hL_le
    (repeatBlockMatrix_blockDiagMatrix_cuntzEquiv k (c_size * n) (c_size * n) hc_A_nn hc_A_nn).1
  have hreidx1 := (padToMatrix_reindexMatrix_cuntzEquiv hL_le hsum_le
    (finCongr (Nat.mul_add k (c_size * n) (c_size * n)))
    (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg k hc_A_nn)
      (repeatBlockMatrix_nonneg k hc_A_nn))).1
  have hreidx2 := (padToMatrix_reindexMatrix_cuntzEquiv hkk_le hsum_le
    (finCongr (Nat.add_mul k k (c_size * n)))
    (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg k hc_A_nn)
      (repeatBlockMatrix_nonneg k hc_A_nn))).2
  have hadd := padToMatrix_cuntzSubequiv hkk_le (repeatBlockMatrix_add_cuntzEquiv k k hc_A_nn).2
  have h2k_eq : k + k = 2 * k := (Nat.two_mul k).symm
  have hcut_pad := padToMatrix_cuntzSubequiv
    (N := max (2 * k * c_size) 1 * n)
    (by calc n = 1 * n := (one_mul n).symm
        _ ≤ max (2 * k * c_size) 1 * n := Nat.mul_le_mul_right n (le_max_right _ _))
    hcut3_a
  have hbd_sub :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix M₁
          (blockDiagMatrix (repeatBlockMatrix k c_A) (repeatBlockMatrix k c_A)))
        (padToMatrix M₁ (repeatBlockMatrix (2 * k) c_A)) := by
    rw [← h2k_eq]
    exact hreidx2.trans hadd
  exact h1.trans (hreidx1.trans (hbd_sub.trans (hc_k.trans hcut_pad)))

private lemma padToMatrix_repeatBlockMatrix_one {A : Type u} [NonUnitalCStarAlgebra A]
    {M R : ℕ} (X : CStarMatrix (Fin M) (Fin M) A) :
    padToMatrix R (repeatBlockMatrix 1 X) = padToMatrix R X := by
  ext i j
  rw [padToMatrix_apply, padToMatrix_apply]
  by_cases hi : i.1 < M
  · have hi1 : i.1 < 1 * M := by simpa only [one_mul] using hi
    by_cases hj : j.1 < M
    · have hj1 : j.1 < 1 * M := by simpa only [one_mul] using hj
      simp only [hi, hj, hi1, hj1, ↓reduceDIte, repeatBlockMatrix_apply,
        finProdFinEquiv_symm_apply, Fin.modNat]
      split_ifs with h
      · exact congr_arg₂ (fun p q ↦ X p q)
          (Fin.ext (Nat.mod_eq_of_lt hi)) (Fin.ext (Nat.mod_eq_of_lt hj))
      · exact absurd (Subsingleton.elim _ _) h
    · have hj1 : ¬ j.1 < 1 * M := by simpa only [one_mul] using hj
      simp only [hi, hj, hi1, hj1, ↓reduceDIte]
  · have hi1 : ¬ i.1 < 1 * M := by simpa only [one_mul] using hi
    simp only [hi, hi1, ↓reduceDIte]

private lemma c_left_km_bound {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {k m c_size n : ℕ}
    {c_A : CStarMatrix (Fin (c_size * n)) (Fin (c_size * n)) A} (hc_A_nn : 0 ≤ c_A)
    {u₄ : CStarMatrix (Fin n) (Fin n) A} (hu₄_nn : 0 ≤ u₄)
    (hc_km : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 ((2 * k + 1) * (m + 1) * c_size) * n) u₄)
      (padToMatrix (max 1 ((2 * k + 1) * (m + 1) * c_size) * n)
        (repeatBlockMatrix ((2 * k + 1) * (m + 1)) c_A))) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (1 + c_size) ((k + 1) * (m + 1) * (c_size + c_size)) * n)
        (blockDiagMatrix u₄ c_A))
      (padToMatrix (max (1 + c_size) ((k + 1) * (m + 1) * (c_size + c_size)) * n)
        (repeatBlockMatrix ((k + 1) * (m + 1)) (blockDiagMatrix c_A c_A))) := by
  let rkm := (k + 1) * (m + 1)
  let rkm1 := (2 * k + 1) * (m + 1)
  let M₂ := max (1 + c_size) (rkm * (c_size + c_size)) * n
  let M_km := max 1 (rkm1 * c_size) * n
  have hrkm_bd_eq : rkm * (c_size + c_size) = (rkm1 + (m + 1)) * c_size := by
    dsimp [rkm, rkm1]; ring
  have h1m_le : 1 * (c_size * n) ≤ (m + 1) * (c_size * n) :=
    Nat.mul_le_mul_right (c_size * n) (Nat.succ_pos m)
  have hcm_le : c_size * n ≤ (m + 1) * (c_size * n) := by simpa only [one_mul] using h1m_le
  have h_c_pad :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix ((m + 1) * (c_size * n)) c_A)
        (repeatBlockMatrix (m + 1) c_A) := by
    rw [← padToMatrix_repeatBlockMatrix_one c_A]
    exact CStarAlgebra.CuntzSubequiv.of_le
      (padToMatrix_nonneg h1m_le (repeatBlockMatrix_nonneg 1 hc_A_nn))
      (padToMatrix_repeatBlockMatrix_le hc_A_nn)
  have hbd_step := blockDiagMatrix_cuntzSubequiv hc_km h_c_pad
  have hn_Mkm : n ≤ M_km := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ M_km := Nat.mul_le_mul_right n (le_max_left _ _)
  have hbd_L := (padToMatrix_blockDiagMatrix_cuntzEquiv hn_Mkm hcm_le hu₄_nn hc_A_nn).1
  have hrkm1_Mkm : rkm1 * (c_size * n) ≤ M_km := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (le_max_right _ _)
  have hpad_same :
      padToMatrix ((m + 1) * (c_size * n)) (repeatBlockMatrix (m + 1) c_A) =
        repeatBlockMatrix (m + 1) c_A := by
    ext i j
    simp [padToMatrix_apply, i.2, j.2]
  have hbd_R := (padToMatrix_blockDiagMatrix_cuntzEquiv hrkm1_Mkm
    (le_refl ((m + 1) * (c_size * n)))
    (repeatBlockMatrix_nonneg rkm1 hc_A_nn)
    (repeatBlockMatrix_nonneg (m + 1) hc_A_nn)).2
  rw [hpad_same] at hbd_R
  let S_tot := M_km + (m + 1) * (c_size * n)
  have hadd_le_S : (rkm1 + (m + 1)) * (c_size * n) ≤ S_tot := by
    rw [Nat.add_mul]; exact Nat.add_le_add_right hrkm1_Mkm _
  have hsum_le_S : rkm1 * (c_size * n) + (m + 1) * (c_size * n) ≤ S_tot :=
    Nat.add_le_add_right hrkm1_Mkm _
  have hadd_R :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S_tot
          (blockDiagMatrix (repeatBlockMatrix rkm1 c_A) (repeatBlockMatrix (m + 1) c_A)))
        (padToMatrix S_tot (repeatBlockMatrix (rkm1 + (m + 1)) c_A)) := by
    have hre := (padToMatrix_reindexMatrix_cuntzEquiv hadd_le_S hsum_le_S
      (finCongr (Nat.add_mul rkm1 (m + 1) (c_size * n)))
      (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg rkm1 hc_A_nn)
        (repeatBlockMatrix_nonneg (m + 1) hc_A_nn))).2
    have hadd := padToMatrix_cuntzSubequiv hadd_le_S
      (repeatBlockMatrix_add_cuntzEquiv rkm1 (m + 1) hc_A_nn).2
    exact hre.trans hadd
  have hS_comb :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S_tot (blockDiagMatrix u₄ c_A))
        (padToMatrix S_tot (repeatBlockMatrix (rkm1 + (m + 1)) c_A)) :=
    hbd_L.trans (hbd_step.trans (hbd_R.trans hadd_R))
  have h1c_le_M₂ : n + c_size * n ≤ M₂ := by
    calc n + c_size * n = (1 + c_size) * n := by ring
      _ ≤ M₂ := Nat.mul_le_mul_right n (le_max_left _ _)
  have hS_to_M₂ :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix M₂ (blockDiagMatrix u₄ c_A))
        (padToMatrix M₂ (repeatBlockMatrix (rkm1 + (m + 1)) c_A)) :=
    stabCuntzSubequiv_change_pad (Nat.add_le_add hn_Mkm hcm_le) hadd_le_S h1c_le_M₂
      (by calc (rkm1 + (m + 1)) * (c_size * n) = (rkm1 + (m + 1)) * c_size * n := by ring
            _ = rkm * (c_size + c_size) * n := by rw [← hrkm_bd_eq]
            _ ≤ M₂ := Nat.mul_le_mul_right n (le_max_right _ _))
      hS_comb
  have h2_block :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix M₂ (repeatBlockMatrix (rkm1 + (m + 1)) c_A))
        (padToMatrix M₂ (repeatBlockMatrix rkm (blockDiagMatrix c_A c_A))) := by
    have hrkm_le : rkm * (c_size * n + c_size * n) ≤ M₂ := by
      calc rkm * (c_size * n + c_size * n) = rkm * (c_size + c_size) * n := by ring
        _ ≤ M₂ := Nat.mul_le_mul_right n (le_max_right _ _)
    have hrkm_sum_le : rkm * (c_size * n) + rkm * (c_size * n) ≤ M₂ := by
      calc rkm * (c_size * n) + rkm * (c_size * n) = rkm * (c_size + c_size) * n := by ring
        _ ≤ M₂ := Nat.mul_le_mul_right n (le_max_right _ _)
    have hr2_le : (rkm + rkm) * (c_size * n) ≤ M₂ := by
      calc (rkm + rkm) * (c_size * n) = rkm * (c_size + c_size) * n := by ring
        _ ≤ M₂ := Nat.mul_le_mul_right n (le_max_right _ _)
    have hsplit :
        CStarAlgebra.CuntzSubequiv
          (padToMatrix M₂ (repeatBlockMatrix (rkm + rkm) c_A))
          (padToMatrix M₂ (blockDiagMatrix (repeatBlockMatrix rkm c_A)
            (repeatBlockMatrix rkm c_A))) := by
      have ha1 := padToMatrix_cuntzSubequiv hr2_le
        (repeatBlockMatrix_add_cuntzEquiv rkm rkm hc_A_nn).1
      have ha2 := (padToMatrix_reindexMatrix_cuntzEquiv hr2_le hrkm_sum_le
        (finCongr (Nat.add_mul rkm rkm (c_size * n)))
        (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg rkm hc_A_nn)
          (repeatBlockMatrix_nonneg rkm hc_A_nn))).1
      exact ha1.trans ha2
    have hjoin := (padToMatrix_reindexMatrix_cuntzEquiv hrkm_le hrkm_sum_le
      (finCongr (Nat.mul_add rkm (c_size * n) (c_size * n)))
      (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg rkm hc_A_nn)
        (repeatBlockMatrix_nonneg rkm hc_A_nn))).2
    have hperm := padToMatrix_cuntzSubequiv hrkm_le
      (repeatBlockMatrix_blockDiagMatrix_cuntzEquiv rkm (c_size * n) (c_size * n)
        hc_A_nn hc_A_nn).2
    have hrr : rkm1 + (m + 1) = rkm + rkm := by dsimp [rkm1, rkm]; ring
    rw [hrr]
    exact hsplit.trans (hjoin.trans hperm)
  exact hS_to_M₂.trans h2_block

private lemma lift_c_k_A {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n k c_size : ℕ}
    {c_F : CStarMatrix (Fin c_size) (Fin c_size) (CStarMatrix (Fin n) (Fin n) A)}
    (hc_F_nn : 0 ≤ c_F) {x : CStarMatrix (Fin n) (Fin n) A} (hx : 0 ≤ x)
    (hc_k_F : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * c_size) 1) (repeatBlockMatrix k c_F))
      (padToMatrix (max (k * c_size) 1) (StabilizedPos.ofOne hx).mat)) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * c_size) 1 * n) (repeatBlockMatrix k (flattenEquiv c_size n c_F)))
      (padToMatrix (max (k * c_size) 1 * n) x) := by
  have hc_A_nn : 0 ≤ flattenEquiv c_size n c_F := flattenEquiv_nonneg hc_F_nn
  have h1 := flattenEquiv_cuntzSubequiv (n := n) (k := max (k * c_size) 1) hc_k_F
  rw [flattenEquiv_padToMatrix, flattenEquiv_padToMatrix_ofOne] at h1
  have hperm := padToMatrix_cuntzSubequiv
    (Nat.mul_le_mul_right n (le_max_left (k * c_size) 1))
    (flattenEquiv_repeatBlockMatrix_cuntzEquiv (k := k) (N := c_size) (n := n) hc_F_nn).2
  have hreidx := padToMatrix_reindexMatrix_cuntzEquiv
    (Nat.mul_le_mul_right n (le_max_left (k * c_size) 1))
    (show k * (c_size * n) ≤ max (k * c_size) 1 * n by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (le_max_left (k * c_size) 1))
    (finCongr (Nat.mul_assoc k c_size n))
    (repeatBlockMatrix_nonneg k hc_A_nn)
  exact hreidx.2.trans (hperm.trans h1)

private lemma lift_c_km_A {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n rkm c_size : ℕ}
    {c_F : CStarMatrix (Fin c_size) (Fin c_size) (CStarMatrix (Fin n) (Fin n) A)}
    (hc_F_nn : 0 ≤ c_F) {x : CStarMatrix (Fin n) (Fin n) A} (hx : 0 ≤ x)
    (hc_km_F : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 (rkm * c_size)) (StabilizedPos.ofOne hx).mat)
      (padToMatrix (max 1 (rkm * c_size)) (repeatBlockMatrix rkm c_F))) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 (rkm * c_size) * n) x)
      (padToMatrix (max 1 (rkm * c_size) * n)
        (repeatBlockMatrix rkm (flattenEquiv c_size n c_F))) := by
  have hc_A_nn : 0 ≤ flattenEquiv c_size n c_F := flattenEquiv_nonneg hc_F_nn
  have h1 := flattenEquiv_cuntzSubequiv (n := n) (k := max 1 (rkm * c_size)) hc_km_F
  rw [flattenEquiv_padToMatrix_ofOne, flattenEquiv_padToMatrix] at h1
  have hperm := padToMatrix_cuntzSubequiv
    (Nat.mul_le_mul_right n (le_max_right 1 (rkm * c_size)))
    (flattenEquiv_repeatBlockMatrix_cuntzEquiv (k := rkm) (N := c_size) (n := n) hc_F_nn).1
  have hreidx := padToMatrix_reindexMatrix_cuntzEquiv
    (Nat.mul_le_mul_right n (le_max_right 1 (rkm * c_size)))
    (show rkm * (c_size * n) ≤ max 1 (rkm * c_size) * n by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (le_max_right 1 (rkm * c_size)))
    (finCongr (Nat.mul_assoc rkm c_size n))
    (repeatBlockMatrix_nonneg rkm hc_A_nn)
  exact h1.trans (hperm.trans hreidx.1)

end LocalHelpers

/-! ### Weak $(2, m)$-Almost Divisibility under $\mathrm{gTA}\Omega$ (Theorem 3.4) -/

section MainTheorem

/-- **Theorem 3.4**: Let $\Omega$ be a class of $C^*$-algebras which are
$m$-almost divisible. Let $A$ be a $C^*$-algebra such that for every $n \ge 1$ the matrix algebra
$\mathrm{M}_n(A)$ belongs to $\mathrm{gTA}\Omega$ (in the paper stated for simple stably finite
$A \in \mathrm{gTA}\Omega$; simplicity is already satisfied by $\mathrm{M}_1(A) \in
\mathrm{gTA}\Omega$ and stable finiteness is not needed in the proof). Then $A$ is weakly
$(2, m)$-almost divisible. -/
theorem isWeaklyAlmostDivisible_of_inGTA (Ω : NonUnitalCStarClass.{u}) (m : ℕ)
    (hΩ_ad : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → IsAlmostDivisible B m)
    (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hMn_gta : ∀ (n : ℕ), 1 ≤ n → InGTA Ω (CStarMatrix (Fin n) (Fin n) A)) :
    IsWeaklyAlmostDivisible A 2 m := by
  intro a k ε hε
  let n := a.size
  have hn : 1 ≤ n := a.size_pos
  let F := CStarMatrix (Fin n) (Fin n) A
  by_cases ha_norm : ‖a.mat‖ ≤ ε
  · refine ⟨{ size := n, size_pos := hn, mat := 0, nonneg := le_rfl }, ?_, ?_⟩
    · have h0 : repeatBlockMatrix k (0 : F) = 0 := by
        ext i j; rw [repeatBlockMatrix_apply]; split_ifs <;> rfl
      rw [h0]
      have hpad0 : padToMatrix (max (k * n) (2 * n))
          (0 : CStarMatrix (Fin (k * n)) (Fin (k * n)) A) = 0 := by
        ext i j; rw [padToMatrix_apply]; split_ifs <;> rfl
      rw [hpad0]
      exact CStarAlgebra.cuntzSubequiv_zero_left _
    · have hcut0 : CStarAlgebra.cutDown ε a.mat = 0 :=
        (CStarAlgebra.cutDown_eq_zero_iff a.nonneg hε.le).mpr ha_norm
      rw [hcut0]
      have hpad0 : padToMatrix (max n ((k + 1) * (m + 1) * n)) (0 : F) = 0 := by
        ext i j; rw [padToMatrix_apply]; split_ifs <;> rfl
      rw [hpad0]
      exact CStarAlgebra.cuntzSubequiv_zero_left _
  push Not at ha_norm
  have ha0 : a.mat ≠ 0 := fun h0 ↦ by simp [h0] at ha_norm; linarith
  let ε₀ : ℝ := ε / 20
  have hε₀ : 0 < ε₀ := by positivity
  have h20ε₀ : 20 * ε₀ = ε := by dsimp [ε₀]; ring
  obtain ⟨B, hB_closed, a'_pos, a'', q, hB_Ω, ha'_pos_mem, ha'_pos_nn, ha''_nn, hq_sa,
    ha''_qq, ha₀_split, _, ha'_norm_ge⟩ :=
    exists_gta_first_split Ω (hMn_gta n hn) a.nonneg ha0 hε₀
  let u₄ : F := CStarAlgebra.cutDown (4 * ε₀) a'_pos
  have hu₄_nn : 0 ≤ u₄ := CStarAlgebra.cutDown_nonneg (4 * ε₀) a'_pos
  have hu₄_ne : u₄ ≠ 0 := by
    intro h0
    have hle := (CStarAlgebra.cutDown_eq_zero_iff ha'_pos_nn (by positivity)).mp h0
    linarith
  obtain ⟨c_size, hc_pos, c_F, hc_F_nn, hc_k_F, hc_km_F⟩ :=
    @subalgebra_almostDivisible_cutDown34 F _ _ _ Ω m (2 * k) hΩ_ad B hB_closed hB_Ω
      a'_pos ha'_pos_mem ε₀ hε₀
  let c_A : CStarMatrix (Fin (c_size * n)) (Fin (c_size * n)) A := flattenEquiv c_size n c_F
  have hc_A_nn : 0 ≤ c_A := flattenEquiv_nonneg hc_F_nn
  let rkm1 := (2 * k + 1) * (m + 1)
  have hc_k_A :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max (2 * k * c_size) 1 * n) (repeatBlockMatrix (2 * k) c_A))
        (padToMatrix (max (2 * k * c_size) 1 * n) (CStarAlgebra.cutDown (3 * ε₀) a'_pos)) :=
    lift_c_k_A hc_F_nn (CStarAlgebra.cutDown_nonneg (3 * ε₀) a'_pos) hc_k_F
  have hc_km_A :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max 1 (rkm1 * c_size) * n) u₄)
        (padToMatrix (max 1 (rkm1 * c_size) * n) (repeatBlockMatrix rkm1 c_A)) :=
    lift_c_km_A hc_F_nn hu₄_nn hc_km_F
  have hc_A_ne : c_A ≠ 0 := by
    intro hc0
    apply hu₄_ne
    have hrc0 : repeatBlockMatrix rkm1 c_A = 0 := by
      ext i j; rw [repeatBlockMatrix_apply]; simp only [hc0, CStarMatrix.zero_apply, ite_self]
    rw [hrc0] at hc_km_A
    have hpad0 : padToMatrix (max 1 (rkm1 * c_size) * n)
        (0 : CStarMatrix (Fin (rkm1 * (c_size * n))) (Fin (rkm1 * (c_size * n))) A) = 0 := by
      ext i j; rw [padToMatrix_apply]; split_ifs <;> rfl
    rw [hpad0] at hc_km_A
    have hn_Mkm : n ≤ max 1 (rkm1 * c_size) * n :=
      Nat.le_mul_of_pos_left n (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    exact padToMatrix_cuntzSubequiv_self_imp_zero hn_Mkm hc_km_A
  have hcut_a'_le_a :
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown (3 * ε₀) a'_pos) a.mat :=
    cutDown_a'_le_a_mat a.nonneg ha'_pos_nn ha''_nn hε₀ (by linarith) ha₀_split
  let N_left := c_size + c_size
  let b_left_A : CStarMatrix (Fin (N_left * n)) (Fin (N_left * n)) A :=
    reindexMatrix (finCongr (Nat.add_mul c_size c_size n)) (blockDiagMatrix c_A c_A)
  have hb_left_A_nn : 0 ≤ b_left_A :=
    reindexMatrix_nonneg _ (blockDiagMatrix_nonneg hc_A_nn hc_A_nn)
  have hpad_left (r M : ℕ) :
      padToMatrix M (repeatBlockMatrix r b_left_A) =
        padToMatrix M (repeatBlockMatrix r (blockDiagMatrix c_A c_A)) := by
    have heq_dim : N_left * n = c_size * n + c_size * n := Nat.add_mul c_size c_size n
    have hb_eq : ∀ (p q : Fin (N_left * n)),
        b_left_A p q =
          blockDiagMatrix c_A c_A (finCongr heq_dim p) (finCongr heq_dim q) := fun p q ↦ by
      simp [b_left_A, reindexMatrix_apply]
    ext i j
    rw [padToMatrix_apply, padToMatrix_apply]
    by_cases hi : i.1 < r * (N_left * n)
    · have hi' : i.1 < r * (c_size * n + c_size * n) := by rw [← heq_dim]; exact hi
      by_cases hj : j.1 < r * (N_left * n)
      · have hj' : j.1 < r * (c_size * n + c_size * n) := by rw [← heq_dim]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte, repeatBlockMatrix_apply,
          finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
        split_ifs with h1 h2 h2'
        · rw [hb_eq]
          refine congr_arg₂ (fun p q ↦ blockDiagMatrix c_A c_A p q)
            (Fin.ext ?_) (Fin.ext ?_) <;> simp [heq_dim]
        · exfalso; apply h2; exact Fin.ext (by
            have hv := congrArg Fin.val h1; dsimp at hv; rw [heq_dim] at hv; exact hv)
        · exfalso; apply h1; exact Fin.ext (by
            have hv := congrArg Fin.val h2'; dsimp at hv; rw [← heq_dim] at hv; exact hv)
        · rfl
      · have hj' : ¬ j.1 < r * (c_size * n + c_size * n) := by rw [← heq_dim]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte]
    · have hi' : ¬ i.1 < r * (c_size * n + c_size * n) := by rw [← heq_dim]; exact hi
      simp only [hi, hi', ↓reduceDIte]
  have hleft_k_bound := c_left_k_bound hc_A_nn hc_k_A hcut_a'_le_a
  have hleft_km_bound := c_left_km_bound hc_A_nn hu₄_nn hc_km_A
  refine combineWeakDivisibilitySplit Ω hΩ_ad hMn_gta hε₀ h20ε₀
    ha'_pos_nn ha''_nn hq_sa ha₀_split ha''_qq
    (by omega : 1 ≤ N_left) hc_pos b_left_A hb_left_A_nn c_A hc_A_nn hc_A_ne
    (by positivity : 0 < 4 * ε₀) (by linarith) ?_ ?_
  · rw [hpad_left k (max (k * N_left) 1 * n)]
    exact hleft_k_bound
  · rw [hpad_left ((k + 1) * (m + 1)) (max (1 + c_size) ((k + 1) * (m + 1) * N_left) * n)]
    exact hleft_km_bound

end MainTheorem

end Papers.arxiv_2310_12548
