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

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorSpace.Choi
public import Papers.arxiv_2310_12548.Defs
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2310_12548.CuntzCalculus

/-!
# Order-Zero Matrix-Unit Calculus, Cone Synthesis, and Orthogonalization

Develops the algebraic and functional-calculus prerequisites for **Theorem 2.15** and the
unital/non-unital tracial $\mathcal{Z}$-absorption equivalence (Remark after `\label{def:2.6}`)
in George A. Elliott, Qingzhai Fan, and Xiaochun Fang,
*Non unital generalized tracially approximated $C^*$-algebras* (`arXiv:2310.12548`):

- Matrix-unit multiplication laws for any order-zero completely positive map
  $\varphi_0 : \mathrm{M}_n(\mathbb{C}) \to A$, including centrality of $\varphi_0(1)$
  (`orderZero_comm_map_one`) and the Winter–Zacharias relation
  $\varphi_0(e_{j,m}) \varphi_0(e_{m,k}) = \varphi_0(e_{j,k}) \varphi_0(e_{k,k})$
  (`orderZero_stdBasis_mul_stdBasis`).
- Cone matrix-unit synthesis (`exists_orderZero_cpc_of_coneMatrixUnits`): constructing an
  order-zero c.p.c. map $\varphi : \mathrm{M}_n(\mathbb{C}) \to B$ from elements $c_j \in B$
  satisfying $c_j^* c_k = \delta_{j,k} h$ with $0 \le h$, $\|h\| \le 1$.
- Uniform approximate-to-exact orthogonalization of positive contractions
  (`exists_delta_orthogonalize_pos`).

## Main declarations

- `Papers.arxiv_2310_12548.cp_map_star`
- `Papers.arxiv_2310_12548.orderZero_diag_mul_diag`
- `Papers.arxiv_2310_12548.orderZero_diag_mul_offDiag_eq`
- `Papers.arxiv_2310_12548.orderZero_offDiag_mul_star`
- `Papers.arxiv_2310_12548.orderZero_comm_map_one`
- `Papers.arxiv_2310_12548.orderZero_stdBasis_mul_stdBasis`
- `Papers.arxiv_2310_12548.exists_orderZero_cpc_of_coneMatrixUnits`
- `Papers.arxiv_2310_12548.exists_delta_orthogonalize_pos`
- `Papers.arxiv_2310_12548.mul_cfcₙ_eq_zero_of_mul_eq_zero`
- `Papers.arxiv_2310_12548.cfcₙ_sqrt_eq_cfcₙ_real`
- `Papers.arxiv_2310_12548.norm_one_sub_cfc_mul_le`
- `Papers.arxiv_2310_12548.norm_mul_one_sub_cfc_le`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Order-zero matrix-unit relations supporting `\label{thm:2.15}` and the Remark following
    `\label{def:2.6}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

/-! ### Matrix-Unit Algebra of an Order-Zero C.P. Map -/

section OrderZeroMatrixUnits

/-- Every completely positive map between $C^*$-algebras preserves adjoints. -/
theorem cp_map_star {A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂]
    [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂]
    (φ : A₁ →CP A₂) (a : A₁) : φ (star a) = star (φ a) :=
  LinearMap.map_star_of_cstarMatrix_fin_two φ.toLinearMap
    (fun M hM ↦ φ.map_cstarMatrix_nonneg' 2 M hM) a

private def rankOneMat {n : ℕ} (j k : Fin n) (c : ℂ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  (c • CStarMatrix.stdBasis j k + CStarMatrix.stdBasis k k) *
    star (c • CStarMatrix.stdBasis j k + CStarMatrix.stdBasis k k)

private def orthoRankOneMat {n : ℕ} (j k : Fin n) (c : ℂ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  (CStarMatrix.stdBasis j k - star c • CStarMatrix.stdBasis k k) *
    star (CStarMatrix.stdBasis j k - star c • CStarMatrix.stdBasis k k)

private lemma rankOneMat_nonneg {n : ℕ} (j k : Fin n) (c : ℂ) : 0 ≤ rankOneMat j k c :=
  mul_star_self_nonneg _

private lemma orthoRankOneMat_nonneg {n : ℕ} (j k : Fin n) (c : ℂ) :
    0 ≤ orthoRankOneMat j k c :=
  mul_star_self_nonneg _

private lemma rankOneMat_eq {n : ℕ} (j k : Fin n) (c : ℂ) :
    rankOneMat j k c =
      (c * star c) • CStarMatrix.stdBasis j j + c • CStarMatrix.stdBasis j k +
      star c • CStarMatrix.stdBasis k j + CStarMatrix.stdBasis k k := by
  dsimp [rankOneMat]
  rw [star_add, star_smul, CStarMatrix.star_stdBasis, CStarMatrix.star_stdBasis,
    add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_mul_assoc, mul_smul_comm, CStarMatrix.stdBasis_mul, CStarMatrix.stdBasis_mul,
    CStarMatrix.stdBasis_mul, CStarMatrix.stdBasis_mul]
  simp only [↓reduceIte, Complex.star_def]
  module

private lemma orthoRankOneMat_eq {n : ℕ} (j k : Fin n) (c : ℂ) :
    orthoRankOneMat j k c =
      CStarMatrix.stdBasis j j - c • CStarMatrix.stdBasis j k -
      star c • CStarMatrix.stdBasis k j + (star c * c) • CStarMatrix.stdBasis k k := by
  dsimp [orthoRankOneMat]
  rw [star_sub, star_smul, CStarMatrix.star_stdBasis, CStarMatrix.star_stdBasis,
    sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, CStarMatrix.stdBasis_mul, CStarMatrix.stdBasis_mul,
    CStarMatrix.stdBasis_mul, CStarMatrix.stdBasis_mul]
  simp only [↓reduceIte, Complex.star_def, starRingEnd_self_apply]
  module

private lemma rankOneMat_mul_orthoRankOneMat {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (c : ℂ) :
    rankOneMat j k c * orthoRankOneMat j k c = 0 := by
  rw [rankOneMat_eq, orthoRankOneMat_eq]
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    CStarMatrix.stdBasis_mul, hjk, hjk.symm, ↓reduceIte, smul_zero, add_zero, zero_add,
    Complex.star_def]
  rw [mul_comm c ((starRingEnd ℂ) c)]
  module

/-- Orthogonality of distinct diagonal matrix units under an order-zero map. -/
theorem orderZero_diag_mul_diag {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hoz : φ₀.IsOrderZero)
    {l k : Fin n} (hlk : l ≠ k) :
    φ₀ (CStarMatrix.stdBasis l l) * φ₀ (CStarMatrix.stdBasis k k) = 0 :=
  hoz _ _ (CStarMatrix.stdBasis_diag_nonneg l) (CStarMatrix.stdBasis_diag_nonneg k)
    (by simp [CStarMatrix.stdBasis_mul, hlk])

private lemma orderZero_diag_mul_offDiag_left {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) {l k : Fin n} (hlk : l ≠ k) :
    φ₀ (CStarMatrix.stdBasis k k) * φ₀ (CStarMatrix.stdBasis l k) = 0 := by
  let w (a b : Fin n) : A := φ₀ (CStarMatrix.stdBasis a b)
  let M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) ℂ) :=
    CStarMatrix.twoByTwo (CStarMatrix.stdBasis l l) (CStarMatrix.stdBasis l k)
      (CStarMatrix.stdBasis k l) (CStarMatrix.stdBasis k k)
  let V : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) ℂ) :=
    CStarMatrix.twoByTwo (CStarMatrix.stdBasis l l) (CStarMatrix.stdBasis l k) 0 0
  have hM_eq : M = star V * V := by
    dsimp [M, V]
    rw [CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul]
    simp
  have hM_nn : 0 ≤ M := hM_eq.symm ▸ star_mul_self_nonneg V
  let φU : CStarMatrix (Fin n) (Fin n) ℂ →CP Unitization ℂ A :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom (Unitization.inrNonUnitalStarAlgHom ℂ A)).comp φ₀
  have hφM : 0 ≤ M.map φU := φU.map_cstarMatrix_nonneg' 2 M hM_nn
  have hquad := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hφM
  have hda : w k k * w l l = 0 := orderZero_diag_mul_diag hoz hlk.symm
  have hcd_star : w k l = star (w l k) := by
    dsimp [w]; rw [← cp_map_star, CStarMatrix.star_stdBasis]
  have hd_sa : IsSelfAdjoint (w k k) :=
    (map_nonneg φ₀ (CStarMatrix.stdBasis_diag_nonneg k)).isSelfAdjoint
  let db : A := w k k * w l k
  have hpos_t : ∀ t : ℝ,
      (0 : Unitization ℂ A) ≤ (w k k : Unitization ℂ A) -
        (2 * t) • ((w k l * db : A) : Unitization ℂ A) := by
    intro t
    have h0 := hquad ![((t : ℂ) • (db : Unitization ℂ A)), -(1 : Unitization ℂ A)]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      CStarMatrix.map_apply, M, CStarMatrix.twoByTwo_apply, ↓reduceIte, one_ne_zero,
      φU, CompletelyPositiveMap.comp_apply, CompletelyPositiveMap.ofNonUnitalStarAlgHom_apply,
      Unitization.inrNonUnitalStarAlgHom_apply] at h0
    have h00 : star ((t : ℂ) • (db : Unitization ℂ A)) * (w l l : Unitization ℂ A) *
        ((t : ℂ) • (db : Unitization ℂ A)) = 0 := by
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
        ← Unitization.inr_star, ← Unitization.inr_mul, ← Unitization.inr_mul]
      have hmul0 : star db * w l l * db = 0 := by
        dsimp [db]; rw [star_mul, hd_sa.star_eq, mul_assoc, mul_assoc, ← mul_assoc (w k k),
          hda, zero_mul, mul_zero]
      rw [hmul0, Unitization.inr_zero, smul_zero]
    have h01 : star ((t : ℂ) • (db : Unitization ℂ A)) * (w l k : Unitization ℂ A) *
        -(1 : Unitization ℂ A) = -((t : ℂ) • ((w k l * db : A) : Unitization ℂ A)) := by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, mul_neg, mul_one, smul_mul_assoc,
        ← Unitization.inr_star, ← Unitization.inr_mul]
      have hmul : star db * w l k = w k l * db := by
        dsimp [db]; rw [star_mul, hd_sa.star_eq, ← hcd_star, mul_assoc]
      rw [hmul]
    have h10 : star (-(1 : Unitization ℂ A)) * (w k l : Unitization ℂ A) *
        ((t : ℂ) • (db : Unitization ℂ A)) = -((t : ℂ) • ((w k l * db : A) : Unitization ℂ A)) := by
      rw [star_neg, star_one, neg_mul, one_mul, mul_smul_comm, neg_mul, ← Unitization.inr_mul,
        smul_neg]
    have h11 : star (-(1 : Unitization ℂ A)) * (w k k : Unitization ℂ A) *
        -(1 : Unitization ℂ A) = (w k k : Unitization ℂ A) := by
      rw [star_neg, star_one, neg_mul, one_mul, neg_mul, mul_neg, neg_neg, mul_one]
    rw [h00, h01, h10, h11] at h0
    have h2t : -((t : ℂ) • ((w k l * db : A) : Unitization ℂ A)) +
        -((t : ℂ) • ((w k l * db : A) : Unitization ℂ A)) =
        -((2 * t) • ((w k l * db : A) : Unitization ℂ A)) := by
      have hts : (t : ℂ) • ((w k l * db : A) : Unitization ℂ A) =
          t • ((w k l * db : A) : Unitization ℂ A) := algebraMap_smul ℂ t _
      rw [hts, ← neg_add, ← add_smul, two_mul]
    rw [zero_add, ← add_assoc, h2t, add_comm, ← sub_eq_add_neg] at h0
    exact h0
  have hcdb_nn : 0 ≤ w k l * db := by
    have h1 : w k l * db = star (CFC.sqrt (w k k) * w l k) * (CFC.sqrt (w k k) * w l k) := by
      dsimp [db]
      rw [star_mul, (CFC.sqrt_nonneg (w k k)).isSelfAdjoint.star_eq, ← hcd_star,
        mul_assoc, ← mul_assoc (CFC.sqrt (w k k)),
        CFC.sqrt_mul_sqrt_self (w k k) (map_nonneg φ₀ (CStarMatrix.stdBasis_diag_nonneg k))]
    exact h1 ▸ star_mul_self_nonneg _
  have hcdb_zero : w k l * db = 0 := by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun r hr ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    let t : ℝ := (‖w k k‖ + 1) / r
    have ht_pos : 0 < t := by positivity
    have hle : (2 * t) • ((w k l * db : A) : Unitization ℂ A) ≤ (w k k : Unitization ℂ A) :=
      sub_nonneg.mp (hpos_t t)
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
      (smul_nonneg (by positivity) (Unitization.inr_nonneg _ hcdb_nn))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Unitization.norm_inr,
      Unitization.norm_inr] at hnorm
    have hlt : ‖w k l * db‖ ≤ ‖w k k‖ / (2 * t) := by
      rw [le_div_iff₀' (by positivity)]; exact hnorm
    refine hlt.trans_lt ?_
    dsimp [t]
    have hcalc : ‖w k k‖ / (2 * ((‖w k k‖ + 1) / r)) = (‖w k k‖ / (2 * (‖w k k‖ + 1))) * r := by
      field_simp
    rw [hcalc]
    have hfrac : ‖w k k‖ / (2 * (‖w k k‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [norm_nonneg (w k k)]
    nlinarith
  have hdb_sq_le : star db * db ≤ ‖w k k‖ • (w k l * db) := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_smul]
    have h1 : star db * db = star (w l k) * (w k k * w k k) * w l k := by
      dsimp [db]; rw [star_mul, hd_sa.star_eq]; simp only [mul_assoc]
    have h2 : w k l * db = star (w l k) * w k k * w l k := by
      dsimp [db]; rw [hcd_star, mul_assoc]
    rw [h1, h2]
    simp only [Unitization.inr_mul, Unitization.inr_star]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    have hwk_nn : (0 : Unitization ℂ A) ≤ (w k k : Unitization ℂ A) :=
      Unitization.inr_nonneg _ (map_nonneg φ₀ (CStarMatrix.stdBasis_diag_nonneg k))
    have hwk_le : (w k k : Unitization ℂ A) ≤ ‖w k k‖ • (1 : Unitization ℂ A) := by
      have h0 := (IsSelfAdjoint.inr ℂ hd_sa).le_algebraMap_norm_self
      rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr] at h0
      exact h0
    have hmul_le : (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A) ≤
        ‖w k k‖ • (w k k : Unitization ℂ A) := by
      have h3 := (CFC.sqrt_nonneg (w k k : Unitization ℂ A)).isSelfAdjoint.conjugate_le_conjugate
        hwk_le
      have hlhs : CFC.sqrt (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A) *
          CFC.sqrt (w k k : Unitization ℂ A) =
          (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A) := by
        calc CFC.sqrt (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A) *
              CFC.sqrt (w k k : Unitization ℂ A)
            = CFC.sqrt (w k k : Unitization ℂ A) *
                (CFC.sqrt (w k k : Unitization ℂ A) * CFC.sqrt (w k k : Unitization ℂ A)) *
                CFC.sqrt (w k k : Unitization ℂ A) := by
              rw [CFC.sqrt_mul_sqrt_self _ hwk_nn]
          _ = (CFC.sqrt (w k k : Unitization ℂ A) * CFC.sqrt (w k k : Unitization ℂ A)) *
                (CFC.sqrt (w k k : Unitization ℂ A) * CFC.sqrt (w k k : Unitization ℂ A)) := by
              noncomm_ring
          _ = (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A) := by
              rw [CFC.sqrt_mul_sqrt_self _ hwk_nn]
      have hrhs : CFC.sqrt (w k k : Unitization ℂ A) * (‖w k k‖ • (1 : Unitization ℂ A)) *
          CFC.sqrt (w k k : Unitization ℂ A) = ‖w k k‖ • (w k k : Unitization ℂ A) := by
        rw [mul_smul_comm, mul_one, smul_mul_assoc, CFC.sqrt_mul_sqrt_self _ hwk_nn]
      rwa [hlhs, hrhs] at h3
    have hconj := star_left_conjugate_nonneg (sub_nonneg.mpr hmul_le) (w l k : Unitization ℂ A)
    have hsub_eq : star (w l k : Unitization ℂ A) *
        (‖w k k‖ • (w k k : Unitization ℂ A) -
          (w k k : Unitization ℂ A) * (w k k : Unitization ℂ A)) *
        (w l k : Unitization ℂ A) =
        star (w l k : Unitization ℂ A) * (‖w k k‖ • (w k k : Unitization ℂ A)) *
          (w l k : Unitization ℂ A) -
        star (w l k : Unitization ℂ A) * ((w k k : Unitization ℂ A) * (w k k : Unitization ℂ A)) *
          (w l k : Unitization ℂ A) := by
      rw [mul_sub, sub_mul]
    rwa [hsub_eq, sub_nonneg] at hconj
  have hdb_norm_sq : ‖db‖ * ‖db‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self]
    have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hdb_sq_le (star_mul_self_nonneg db)
    rw [hcdb_zero, smul_zero, norm_zero] at hn
    exact le_antisymm hn (norm_nonneg _)
  have hdb_zero : ‖db‖ = 0 := by nlinarith [norm_nonneg db]
  exact norm_eq_zero.mp hdb_zero

private lemma orderZero_offDiag_mul_diag_right {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) {l k : Fin n} (hlk : l ≠ k) :
    φ₀ (CStarMatrix.stdBasis l k) * φ₀ (CStarMatrix.stdBasis l l) = 0 := by
  have h0 := congrArg star (orderZero_diag_mul_offDiag_left hoz hlk.symm)
  rw [star_mul, star_zero, ← cp_map_star, ← cp_map_star, CStarMatrix.star_stdBasis,
    CStarMatrix.star_stdBasis] at h0
  exact h0

private lemma orderZero_diag_mul_offDiag_outside_left {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) {r l k : Fin n} (hrl : r ≠ l) (hrk : r ≠ k) :
    φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k) = 0 := by
  have hrel : ∀ c : ℂ,
      φ₀ (CStarMatrix.stdBasis r r) * φ₀ (rankOneMat l k c) = 0 := fun c ↦ by
    refine hoz _ _ (CStarMatrix.stdBasis_diag_nonneg r) (rankOneMat_nonneg l k c) ?_
    rw [rankOneMat_eq]
    simp only [mul_add, mul_smul_comm, CStarMatrix.stdBasis_mul, hrl, hrk, ↓reduceIte,
      smul_zero, add_zero]
  have h1 := hrel 1
  have hm1 := hrel (-1)
  rw [rankOneMat_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, mul_add, mul_add,
    mul_add] at h1 hm1
  have hdiff : (2 : ℂ) • (φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k) +
      φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis k l)) = 0 := by
    have hsub := congrArg₂ (· - ·) h1 hm1
    simp only [sub_self, one_mul, star_one, neg_mul, mul_neg, star_neg, neg_neg, one_smul,
      neg_smul] at hsub
    convert hsub using 1
    module
  have hsum_zero : φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k) +
      φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis k l) = 0 :=
    smul_eq_zero_iff_right (by norm_num) |>.mp hdiff
  have hrelI : φ₀ (CStarMatrix.stdBasis r r) * φ₀ (rankOneMat l k Complex.I) = 0 := hrel Complex.I
  have hrelmI : φ₀ (CStarMatrix.stdBasis r r) * φ₀ (rankOneMat l k (-Complex.I)) = 0 :=
    hrel (-Complex.I)
  rw [rankOneMat_eq, map_add, map_add, map_add, map_smul, map_smul, map_smul, mul_add, mul_add,
    mul_add] at hrelI hrelmI
  have hdiffI : (2 * Complex.I) • (φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k) -
      φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis k l)) = 0 := by
    have hsub := congrArg₂ (· - ·) hrelI hrelmI
    simp only [sub_self, Complex.star_def, map_neg, Complex.conj_I, neg_neg, mul_neg, neg_mul,
      neg_smul, mul_smul_comm] at hsub
    convert hsub using 1
    module
  have hsub_zero : φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k) -
      φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis k l) = 0 :=
    smul_eq_zero_iff_right (mul_ne_zero (by norm_num) Complex.I_ne_zero) |>.mp hdiffI
  have h2 : (2 : ℂ) • (φ₀ (CStarMatrix.stdBasis r r) * φ₀ (CStarMatrix.stdBasis l k)) = 0 := by
    have hadd := congrArg₂ (· + ·) hsum_zero hsub_zero
    rw [zero_add] at hadd
    convert hadd using 1
    module
  exact smul_eq_zero_iff_right (by norm_num) |>.mp h2

private lemma orderZero_diag_mul_offDiag_outside_right {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) {r l k : Fin n} (hrl : r ≠ l) (hrk : r ≠ k) :
    φ₀ (CStarMatrix.stdBasis l k) * φ₀ (CStarMatrix.stdBasis r r) = 0 := by
  have h0 := congrArg star (orderZero_diag_mul_offDiag_outside_left hoz hrk hrl)
  rw [star_mul, star_zero, ← cp_map_star, ← cp_map_star, CStarMatrix.star_stdBasis,
    CStarMatrix.star_stdBasis] at h0
  exact h0

private lemma orderZero_two_by_two_identities {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) {l k : Fin n} (hlk : l ≠ k) :
    let a := φ₀ (CStarMatrix.stdBasis l l)
    let b := φ₀ (CStarMatrix.stdBasis l k)
    let c := φ₀ (CStarMatrix.stdBasis k l)
    let d := φ₀ (CStarMatrix.stdBasis k k)
    b * b = 0 ∧ a * b = b * d ∧ b * c = a * a := by
  let a := φ₀ (CStarMatrix.stdBasis l l)
  let b := φ₀ (CStarMatrix.stdBasis l k)
  let c := φ₀ (CStarMatrix.stdBasis k l)
  let d := φ₀ (CStarMatrix.stdBasis k k)
  have had : a * d = 0 := orderZero_diag_mul_diag hoz hlk
  have hda : d * a = 0 := orderZero_diag_mul_diag hoz hlk.symm
  have hdb : d * b = 0 := orderZero_diag_mul_offDiag_left hoz hlk
  have hac : a * c = 0 := orderZero_diag_mul_offDiag_left hoz hlk.symm
  have hba : b * a = 0 := orderZero_offDiag_mul_diag_right hoz hlk
  have hcd : c * d = 0 := orderZero_offDiag_mul_diag_right hoz hlk.symm
  let x₀ : A := a * a - b * c - c * b + d * d
  let x₁ : A := b * d - a * b
  let y₁ : A := c * a - d * c
  let x₂ : A := -(b * b)
  let y₂ : A := -(c * c)
  have hP : ∀ z : ℂ,
      (z * star z) • x₀ + (z * star z * z) • x₁ + star z • y₁ +
        (z * z) • x₂ + (star z * star z) • y₂ = 0 := fun z ↦ by
    have h0 := hoz _ _ (rankOneMat_nonneg l k z) (orthoRankOneMat_nonneg l k z)
      (rankOneMat_mul_orthoRankOneMat hlk z)
    rw [rankOneMat_eq, orthoRankOneMat_eq] at h0
    simp only [map_add, map_sub, map_smul] at h0
    change ((z * star z) • a + z • b + star z • c + d) *
        (a - z • b - star z • c + (star z * z) • d) = 0 at h0
    have hexp : ((z * star z) • a + z • b + star z • c + d) *
        (a - z • b - star z • c + (star z * z) • d) =
        (z * star z) • x₀ + (z * star z * z) • x₁ + star z • y₁ +
          (z * z) • x₂ + (star z * star z) • y₂ := by
      simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
        had, hda, hdb, hac, hba, hcd, smul_zero, add_zero, zero_add]
      dsimp only [x₀, x₁, y₁, x₂, y₂]
      simp only [Complex.star_def, mul_comm z ((starRingEnd ℂ) z)]
      module
    exact hexp.symm.trans h0
  have h1 := hP 1
  have hm1 := hP (-1)
  have hI := hP Complex.I
  have hmI := hP (-Complex.I)
  have h1I := hP (1 + Complex.I)
  have hm1I := hP (-(1 + Complex.I))
  have h2 := hP 2
  have hsum1 : (2 : ℂ) • (x₀ + x₂ + y₂) = 0 := by
    have h := congrArg₂ (· + ·) h1 hm1
    simp only [add_zero, one_mul, star_one, neg_mul, mul_neg, star_neg, neg_neg, one_smul,
      neg_smul] at h
    convert h using 1
    module
  have hsumI : (2 : ℂ) • (x₀ - x₂ - y₂) = 0 := by
    have h := congrArg₂ (· + ·) hI hmI
    simp only [add_zero, Complex.star_def, map_neg, Complex.conj_I, neg_mul, mul_neg, neg_neg,
      Complex.I_mul_I, neg_smul, one_smul] at h
    convert h using 1
    module
  have hX0_add : x₀ + x₂ + y₂ = 0 := smul_eq_zero_iff_right (by norm_num) |>.mp hsum1
  have hX0_sub : x₀ - x₂ - y₂ = 0 := smul_eq_zero_iff_right (by norm_num) |>.mp hsumI
  have hx0 : x₀ = 0 := by
    have h := congrArg₂ (· + ·) hX0_add hX0_sub
    rw [zero_add] at h
    have h2' : (2 : ℂ) • x₀ = 0 := by convert h using 1; module
    exact smul_eq_zero_iff_right (by norm_num) |>.mp h2'
  have hx2_add_y2 : x₂ + y₂ = 0 := by
    rw [hx0, zero_add] at hX0_add
    exact hX0_add
  have hx2_sub_y2 : x₂ - y₂ = 0 := by
    have h := congrArg₂ (· + ·) h1I hm1I
    rw [add_zero, hx0, smul_zero, smul_zero, zero_add, zero_add] at h
    have hc1 : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
      calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I * Complex.I := by ring
        _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_mul_I]
        _ = 2 * Complex.I := by ring
    have hc2 : star (1 + Complex.I) * star (1 + Complex.I) = -(2 * Complex.I) := by
      simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
      calc (1 + -Complex.I) * (1 + -Complex.I)
          = 1 - 2 * Complex.I + Complex.I * Complex.I := by ring
        _ = 1 - 2 * Complex.I + (-1) := by rw [Complex.I_mul_I]
        _ = -(2 * Complex.I) := by ring
    have hc3 : (-(1 + Complex.I)) * (-(1 + Complex.I)) = 2 * Complex.I := by
      rw [neg_mul_neg, hc1]
    have hc4 : star (-(1 + Complex.I)) * star (-(1 + Complex.I)) = -(2 * Complex.I) := by
      rw [star_neg, neg_mul_neg, hc2]
    have h4 : (4 * Complex.I) • (x₂ - y₂) = 0 := by
      rw [hc1, hc2, hc3, hc4] at h
      simp only [neg_mul, mul_neg, star_neg, neg_neg, neg_smul] at h
      convert h using 1
      module
    exact smul_eq_zero_iff_right (mul_ne_zero (by norm_num) Complex.I_ne_zero) |>.mp h4
  have hx2 : x₂ = 0 := by
    have h := congrArg₂ (· + ·) hx2_add_y2 hx2_sub_y2
    rw [zero_add] at h
    have h2' : (2 : ℂ) • x₂ = 0 := by convert h using 1; module
    exact smul_eq_zero_iff_right (by norm_num) |>.mp h2'
  have hy2 : y₂ = 0 := by
    rw [hx2, zero_add] at hx2_add_y2; exact hx2_add_y2
  have hbb : b * b = 0 := neg_eq_zero.mp hx2
  have hcc : c * c = 0 := neg_eq_zero.mp hy2
  have hx1_add_y1 : x₁ + y₁ = 0 := by
    rw [hx0, hx2, hy2] at h1
    simpa only [one_mul, star_one, one_smul, smul_zero, zero_add, add_zero] using h1
  have hx1_2 : (8 : ℂ) • x₁ + (2 : ℂ) • y₁ = 0 := by
    rw [hx0, hx2, hy2] at h2
    have hs2 : star (2 : ℂ) = 2 := by simp
    rw [hs2] at h2
    simp only [smul_zero, zero_add, add_zero] at h2
    convert h2 using 1
    norm_num
  have hx1 : x₁ = 0 := by
    have h6 : (6 : ℂ) • x₁ = 0 := by
      have hsub := congrArg₂ (· - ·) hx1_2 (congrArg ((2 : ℂ) • ·) hx1_add_y1)
      rw [smul_zero, sub_self] at hsub
      convert hsub using 1
      module
    exact smul_eq_zero_iff_right (by norm_num) |>.mp h6
  have hab_eq : a * b = b * d := (sub_eq_zero.mp hx1).symm
  have hbc_eq : b * c = a * a := by
    let u : A := a * a - b * c
    have hu_eq : u = c * b - d * d := by
      have h : u - (c * b - d * d) = x₀ := by dsimp [u, x₀]; abel
      exact sub_eq_zero.mp (h.trans hx0)
    have hu_sa : IsSelfAdjoint u := by
      have ha_sa : IsSelfAdjoint a :=
        (map_nonneg φ₀ (CStarMatrix.stdBasis_diag_nonneg l)).isSelfAdjoint
      have hc_star : star b = c := by
        dsimp [b, c]; rw [← cp_map_star, CStarMatrix.star_stdBasis]
      have hb_star : star c = b := by
        dsimp [b, c]; rw [← cp_map_star, CStarMatrix.star_stdBasis]
      rw [IsSelfAdjoint, star_sub, star_mul, star_mul, ha_sa.star_eq, hc_star, hb_star]
    have hu_sq : star u * u = 0 := by
      rw [hu_sa.star_eq]
      nth_rw 2 [hu_eq]
      dsimp [u]
      have h1' : a * a * (c * b) = 0 := by
        calc a * a * (c * b) = a * (a * c) * b := by noncomm_ring
          _ = 0 := by rw [hac, mul_zero, zero_mul]
      have h2' : a * a * (d * d) = 0 := by
        calc a * a * (d * d) = a * (a * d) * d := by noncomm_ring
          _ = 0 := by rw [had, mul_zero, zero_mul]
      have h3' : b * c * (c * b) = 0 := by
        calc b * c * (c * b) = b * (c * c) * b := by noncomm_ring
          _ = 0 := by rw [hcc, mul_zero, zero_mul]
      have h4' : b * c * (d * d) = 0 := by
        calc b * c * (d * d) = b * (c * d) * d := by noncomm_ring
          _ = 0 := by rw [hcd, mul_zero, zero_mul]
      rw [sub_mul, mul_sub, mul_sub, h1', h2', h3', h4', sub_self]
    have hu0 : u = 0 := by
      have hn := CStarRing.norm_star_mul_self (x := u)
      rw [hu_sq, norm_zero] at hn
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm)
    exact (sub_eq_zero.mp hu0).symm
  exact ⟨hbb, hab_eq, hbc_eq⟩

/-- Diagonal-off-diagonal intertwining: $\varphi_0(e_{l,l}) \varphi_0(e_{l,k}) =
\varphi_0(e_{l,k}) \varphi_0(e_{k,k})$. -/
theorem orderZero_diag_mul_offDiag_eq {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hoz : φ₀.IsOrderZero)
    (l k : Fin n) :
    φ₀ (CStarMatrix.stdBasis l l) * φ₀ (CStarMatrix.stdBasis l k) =
      φ₀ (CStarMatrix.stdBasis l k) * φ₀ (CStarMatrix.stdBasis k k) := by
  by_cases hlk : l = k
  · subst hlk; rfl
  · exact (orderZero_two_by_two_identities hoz hlk).2.1

/-- Adjoint matrix-unit square: $\varphi_0(e_{l,k}) \varphi_0(e_{k,l}) =
\varphi_0(e_{l,l})^2$. -/
theorem orderZero_offDiag_mul_star {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hoz : φ₀.IsOrderZero)
    (l k : Fin n) :
    φ₀ (CStarMatrix.stdBasis l k) * φ₀ (CStarMatrix.stdBasis k l) =
      φ₀ (CStarMatrix.stdBasis l l) * φ₀ (CStarMatrix.stdBasis l l) := by
  by_cases hlk : l = k
  · subst hlk; rfl
  · exact (orderZero_two_by_two_identities hoz hlk).2.2

/-- Left multiplication by $\varphi_0(1)$ on a matrix unit picks out the left diagonal unit. -/
theorem orderZero_map_one_mul_stdBasis {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) (l k : Fin n) :
    φ₀ 1 * φ₀ (CStarMatrix.stdBasis l k) =
      φ₀ (CStarMatrix.stdBasis l l) * φ₀ (CStarMatrix.stdBasis l k) := by
  rw [CStarMatrix.one_eq_sum_stdBasis, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_single l (fun r _ hrl ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ l)))
  by_cases hrk : r = k
  · subst hrk; exact orderZero_diag_mul_offDiag_left hoz (Ne.symm hrl)
  · exact orderZero_diag_mul_offDiag_outside_left hoz hrl hrk

/-- Right multiplication by $\varphi_0(1)$ on a matrix unit picks out the right diagonal unit. -/
theorem orderZero_stdBasis_mul_map_one {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) (l k : Fin n) :
    φ₀ (CStarMatrix.stdBasis l k) * φ₀ 1 =
      φ₀ (CStarMatrix.stdBasis l k) * φ₀ (CStarMatrix.stdBasis k k) := by
  rw [CStarMatrix.one_eq_sum_stdBasis, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_single k (fun r _ hrk ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ k)))
  by_cases hrl : r = l
  · subst hrl; exact orderZero_offDiag_mul_diag_right hoz hrk
  · exact orderZero_diag_mul_offDiag_outside_right hoz hrl hrk

/-- Centrality of $\varphi_0(1)$ in the image of any order-zero completely positive map
$\varphi_0 : \mathrm{M}_n(\mathbb{C}) \to A$. -/
theorem orderZero_comm_map_one {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A} (hoz : φ₀.IsOrderZero)
    (z : CStarMatrix (Fin n) (Fin n) ℂ) :
    φ₀ 1 * φ₀ z = φ₀ z * φ₀ 1 := by
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis z]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis z]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orderZero_map_one_mul_stdBasis hoz l k, orderZero_stdBasis_mul_map_one hoz l k,
    orderZero_diag_mul_offDiag_eq hoz l k]

/-- Winter–Zacharias triple matrix-unit product:
$\varphi_0(e_{j,m}) \varphi_0(e_{m,k}) = \varphi_0(e_{j,k}) \varphi_0(e_{k,k})$ for all
$j, m, k \in \mathrm{Fin}\, n$. -/
theorem orderZero_stdBasis_mul_stdBasis {n : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ₀ : CStarMatrix (Fin n) (Fin n) ℂ →CP A}
    (hoz : φ₀.IsOrderZero) (j m k : Fin n) :
    φ₀ (CStarMatrix.stdBasis j m) * φ₀ (CStarMatrix.stdBasis m k) =
      φ₀ (CStarMatrix.stdBasis j k) * φ₀ (CStarMatrix.stdBasis k k) := by
  by_cases hjm : j = m
  · subst hjm; exact orderZero_diag_mul_offDiag_eq hoz j k
  by_cases hmk : m = k
  · subst hmk; rfl
  by_cases hjk : j = k
  · subst hjk; exact orderZero_offDiag_mul_star hoz j m
  let w (a b : Fin n) : A := φ₀ (CStarMatrix.stdBasis a b)
  let P₁ (t : ℂ) : CStarMatrix (Fin n) (Fin n) ℂ :=
    (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
      star (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m)
  let P₂ (t c : ℂ) : CStarMatrix (Fin n) (Fin n) ℂ :=
    (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m + c • CStarMatrix.stdBasis k m) *
      star (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m + c • CStarMatrix.stdBasis k m)
  have hP₁_eq (t : ℂ) (ht : star t * t = 1) :
      P₁ t = CStarMatrix.stdBasis j j + star t • CStarMatrix.stdBasis j m +
        t • CStarMatrix.stdBasis m j + CStarMatrix.stdBasis m m := by
    dsimp [P₁]
    rw [star_add, star_smul, CStarMatrix.star_stdBasis, CStarMatrix.star_stdBasis]
    have ht' : (starRingEnd ℂ) t * t = 1 := by simpa [Complex.star_def] using ht
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      CStarMatrix.stdBasis_mul, ↓reduceIte, Complex.star_def, ht', one_smul]
    module
  have hP₂_diff (t c : ℂ) :
      P₂ t c - P₂ t (-c) =
        (2 * star c) • (CStarMatrix.stdBasis j k - t • CStarMatrix.stdBasis m k) +
        (2 * c) • (CStarMatrix.stdBasis k j - star t • CStarMatrix.stdBasis k m) := by
    dsimp [P₂]
    simp only [star_add, star_sub, star_smul, star_neg, CStarMatrix.star_stdBasis,
      add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
      CStarMatrix.stdBasis_mul, ↓reduceIte, Complex.star_def]
    module
  have hP₁P₂ (t c : ℂ) (ht : star t * t = 1) : P₁ t * P₂ t c = 0 := by
    dsimp [P₁, P₂]
    have hmid : star (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
        (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m +
          c • CStarMatrix.stdBasis k m) = 0 := by
      rw [star_add, star_smul, CStarMatrix.star_stdBasis, CStarMatrix.star_stdBasis]
      simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        CStarMatrix.stdBasis_mul, hjm, Ne.symm hjm, hmk, hjk,
        ↓reduceIte, smul_zero, add_zero, zero_add]
      have ht' : t * star t = 1 := (mul_comm t (star t)).trans ht
      rw [ht', one_smul, sub_self]
    calc (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
            star (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
          ((CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m +
              c • CStarMatrix.stdBasis k m) *
            star (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m +
              c • CStarMatrix.stdBasis k m))
        = (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
            (star (CStarMatrix.stdBasis j m + t • CStarMatrix.stdBasis m m) *
              (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m +
                c • CStarMatrix.stdBasis k m)) *
            star (CStarMatrix.stdBasis j m - t • CStarMatrix.stdBasis m m +
              c • CStarMatrix.stdBasis k m) := by noncomm_ring
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  have hF (t : ℂ) (ht : star t * t = 1) :
      φ₀ (P₁ t) * (w j k - t • w m k) = 0 := by
    have hmul0 (c : ℂ) : φ₀ (P₁ t) * φ₀ (P₂ t c) = 0 :=
      hoz _ _ (mul_star_self_nonneg _) (mul_star_self_nonneg _) (hP₁P₂ t c ht)
    have hdiff (c : ℂ) :
        (2 * star c) • (φ₀ (P₁ t) * (w j k - t • w m k)) +
        (2 * c) • (φ₀ (P₁ t) * (w k j - star t • w k m)) = 0 := by
      have h0 : φ₀ (P₁ t) * φ₀ (P₂ t c - P₂ t (-c)) = 0 := by
        rw [map_sub, mul_sub, hmul0 c, hmul0 (-c), sub_self]
      rw [hP₂_diff t c, map_add, map_smul, map_smul, map_sub, map_sub, map_smul, map_smul,
        mul_add, mul_smul_comm, mul_smul_comm] at h0
      exact h0
    have hd1 := hdiff 1
    have hdI := hdiff Complex.I
    simp only [star_one, mul_one, Complex.star_def, Complex.conj_I] at hd1 hdI
    have h4 : (4 : ℂ) • (φ₀ (P₁ t) * (w j k - t • w m k)) = 0 := by
      have hcomb := congrArg₂ (· + ·) hd1 (congrArg (Complex.I • ·) hdI)
      rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul] at hcomb
      have hc1 : Complex.I * (2 * -Complex.I) = 2 := by
        calc Complex.I * (2 * -Complex.I) = -2 * (Complex.I * Complex.I) := by ring
          _ = -2 * (-1) := by rw [Complex.I_mul_I]
          _ = 2 := by ring
      have hc2 : Complex.I * (2 * Complex.I) = -2 := by
        calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
          _ = 2 * (-1) := by rw [Complex.I_mul_I]
          _ = -2 := by ring
      rw [hc1, hc2] at hcomb
      convert hcomb using 1
      module
    exact smul_eq_zero_iff_right (by norm_num) |>.mp h4
  have hF_exp (t : ℂ) (ht : star t * t = 1) :
      (w j j * w j k - w j m * w m k) +
      t • (w m j * w j k - w j j * w m k - w m m * w m k) +
      star t • (w j m * w j k) -
      (t * t) • (w m j * w m k) = 0 := by
    have h0 := hF t ht
    have hmm_jk : w m m * w j k = 0 := orderZero_diag_mul_offDiag_outside_left hoz (Ne.symm hjm) hmk
    rw [hP₁_eq t ht, map_add, map_add, map_add, map_smul, map_smul] at h0
    change (w j j + star t • w j m + t • w m j + w m m) * (w j k - t • w m k) = 0 at h0
    have hexp : (w j j + star t • w j m + t • w m j + w m m) * (w j k - t • w m k) =
        (w j j * w j k - w j m * w m k) +
        t • (w m j * w j k - w j j * w m k - w m m * w m k) +
        star t • (w j m * w j k) -
        (t * t) • (w m j * w m k) := by
      have ht' : t * star t = 1 := (mul_comm t (star t)).trans ht
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hmm_jk,
        ht', one_smul]
      module
    exact hexp.symm.trans h0
  have h1 := hF_exp 1 (by simp)
  have hm1 := hF_exp (-1) (by simp)
  have hI := hF_exp Complex.I (by simp [Complex.I_mul_I])
  have hmI := hF_exp (-Complex.I) (by simp [Complex.I_mul_I])
  have h4 : (4 : ℂ) • (w j j * w j k - w j m * w m k) = 0 := by
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 hm1) (congrArg₂ (· + ·) hI hmI)
    simp only [add_zero, one_mul, star_one, neg_mul, mul_neg, star_neg, neg_neg, one_smul,
      neg_smul, Complex.star_def, Complex.conj_I, Complex.I_mul_I] at hsum
    convert hsum using 1
    module
  have heq : w j j * w j k = w j m * w m k :=
    sub_eq_zero.mp (smul_eq_zero_iff_right (by norm_num) |>.mp h4)
  exact heq.symm.trans (orderZero_diag_mul_offDiag_eq hoz j k)

end OrderZeroMatrixUnits

/-! ### Cone Matrix-Unit Synthesis -/

section ConeSynthesis

/-- Given elements $c : \mathrm{Fin}\, n \to B$ and a positive contraction $h \in B_+$
($\|h\| \le 1$) satisfying $c_j^* c_k = \delta_{j,k} h$, constructs an order-zero completely
positive contraction $\varphi : \mathrm{M}_n(\mathbb{C}) \to B$ with
$\varphi(e_{j,k}) = c_j c_k^*$. -/
theorem exists_orderZero_cpc_of_coneMatrixUnits {n : ℕ} {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (c : Fin n → B) (h : B) (hh_nn : 0 ≤ h)
    (hh_norm : ‖h‖ ≤ 1)
    (hc : ∀ j k : Fin n, star (c j) * c k = if j = k then h else 0) :
    ∃ φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B,
      φ.IsContractive ∧ φ.IsOrderZero ∧
      ∀ z : CStarMatrix (Fin n) (Fin n) ℂ,
        φ z = ∑ j : Fin n, ∑ k : Fin n, z j k • (c j * star (c k)) := by
  let Φ : CStarMatrix (Fin n) (Fin n) ℂ →ₗ[ℂ] B :=
    { toFun z := ∑ j : Fin n, ∑ k : Fin n, z j k • (c j * star (c k))
      map_add' x y := by
        simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' r x := by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          smul_smul] }
  have hΦ_std (j k : Fin n) : Φ (CStarMatrix.stdBasis j k) = c j * star (c k) := by
    change ∑ j' : Fin n, ∑ k' : Fin n,
        (CStarMatrix.stdBasis j k) j' k' • (c j' * star (c k')) = c j * star (c k)
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [hk'.symm]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k' _ ↦ by simp [hj'.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hchoi : 0 ≤ CStarMatrix.choiMatrix Φ := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hsum : (∑ j : Fin n, ∑ k : Fin n, star (v j) * CStarMatrix.choiMatrix Φ j k * v k) =
        star (∑ j : Fin n, star (c j) * v j) * (∑ k : Fin n, star (c k) * v k) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [CStarMatrix.choiMatrix_apply, hΦ_std, star_mul, star_star, mul_assoc]
    exact hsum ▸ star_mul_self_nonneg _
  let φ : CStarMatrix (Fin n) (Fin n) ℂ →CP B := CompletelyPositiveMap.ofChoiNonneg Φ hchoi
  have hφ_apply (z : CStarMatrix (Fin n) (Fin n) ℂ) :
      φ z = ∑ j : Fin n, ∑ k : Fin n, z j k • (c j * star (c k)) := rfl
  have hφ_mul (a b : CStarMatrix (Fin n) (Fin n) ℂ) :
      φ a * φ b = ∑ j : Fin n, ∑ m : Fin n, (a * b) j m • (c j * h * star (c m)) := by
    rw [hφ_apply a, hφ_apply b]
    calc (∑ j : Fin n, ∑ k : Fin n, a j k • (c j * star (c k))) *
            (∑ l : Fin n, ∑ m : Fin n, b l m • (c l * star (c m)))
        = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
            (a j k * b l m) • (c j * star (c k) * (c l * star (c m))) := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_comm (b l m) (a j k)]
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
            (a j k * b k m) • (c j * h * star (c m)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            have h1 : c j * star (c k) * (c k * star (c m)) = c j * h * star (c m) := by
              calc c j * star (c k) * (c k * star (c m))
                  = c j * (star (c k) * c k) * star (c m) := by noncomm_ring
                _ = c j * h * star (c m) := by simp [hc k k]
            rw [h1]
          · intro l _ hlk
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have h0 : c j * star (c k) * (c l * star (c m)) = 0 := by
              calc c j * star (c k) * (c l * star (c m))
                  = c j * (star (c k) * c l) * star (c m) := by noncomm_ring
                _ = 0 := by simp [hc k l, hlk.symm]
            rw [h0, smul_zero]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
      _ = ∑ j : Fin n, ∑ m : Fin n, (∑ k : Fin n, a j k * b k m) • (c j * h * star (c m)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_smul]
      _ = ∑ j : Fin n, ∑ m : Fin n, (a * b) j m • (c j * h * star (c m)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rfl
  have hφ_oz : φ.IsOrderZero := fun a b _ _ hab ↦ by
    rw [hφ_mul a b, hab]
    simp
  have hφ_contr : φ.IsContractive := by
    let φU : CStarMatrix (Fin n) (Fin n) ℂ →CP Unitization ℂ B :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom (Unitization.inrNonUnitalStarAlgHom ℂ B)).comp φ
    have hφ1_le : φ 1 * φ 1 ≤ φ 1 := by
      rw [hφ_mul 1 1, mul_one, hφ_apply 1]
      rw [← Unitization.inr_le_inr_iff]
      change Unitization.inrNonUnitalStarAlgHom ℂ B _ ≤ Unitization.inrNonUnitalStarAlgHom ℂ B _
      rw [map_sum, map_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hjm : j = m
      · subst hjm
        change (((1 : CStarMatrix (Fin n) (Fin n) ℂ) j j • (c j * h * star (c j)) : B) :
            Unitization ℂ B) ≤
          (((1 : CStarMatrix (Fin n) (Fin n) ℂ) j j • (c j * star (c j)) : B) :
            Unitization ℂ B)
        simp only [CStarMatrix.one_apply_eq, one_smul, Unitization.inr_mul, Unitization.inr_star]
        have hh_le_one : (h : Unitization ℂ B) ≤ 1 := by
          have h0 := (hh_nn.isSelfAdjoint.inr ℂ).le_algebraMap_norm_self
          rw [Algebra.algebraMap_eq_smul_one, Unitization.norm_inr] at h0
          exact h0.trans
            ((smul_le_smul_of_nonneg_right hh_norm zero_le_one).trans_eq (one_smul _ _))
        have hconj := star_right_conjugate_nonneg (sub_nonneg.mpr hh_le_one) (c j : Unitization ℂ B)
        have hsub : (c j : Unitization ℂ B) * (1 - (h : Unitization ℂ B)) *
            star (c j : Unitization ℂ B) =
            (c j : Unitization ℂ B) * star (c j : Unitization ℂ B) -
              (c j : Unitization ℂ B) * (h : Unitization ℂ B) * star (c j : Unitization ℂ B) := by
          rw [mul_sub, mul_one, sub_mul]
        rwa [hsub, sub_nonneg] at hconj
      · simp [CStarMatrix.one_apply_ne hjm]
    have hφ1_nn : 0 ≤ φ 1 := map_nonneg φ zero_le_one
    have hφ1_norm : ‖φ 1‖ ≤ 1 := by
      have hsq_nn : 0 ≤ φ 1 * φ 1 := by
        have h := star_mul_self_nonneg (φ 1)
        rwa [hφ1_nn.isSelfAdjoint.star_eq] at h
      have hsq : ‖φ 1‖ * ‖φ 1‖ ≤ ‖φ 1‖ := by
        rw [← CStarRing.norm_star_mul_self, hφ1_nn.isSelfAdjoint.star_eq]
        exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hφ1_le hsq_nn
      nlinarith [norm_nonneg (φ 1)]
    have hU_contr : φU.IsContractive := by
      rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le]
      change ‖(φ 1 : Unitization ℂ B)‖ ≤ 1
      rwa [Unitization.norm_inr]
    intro z
    have hz := hU_contr z
    change ‖(φ z : Unitization ℂ B)‖ ≤ ‖z‖ at hz
    rwa [Unitization.norm_inr] at hz
  exact ⟨φ, hφ_contr, hφ_oz, hφ_apply⟩

end ConeSynthesis

/-! ### Uniform Approximate-to-Exact Orthogonalization of Positive Contractions -/

section Orthogonalization

private lemma poly_mul_norm_bound {M : ℝ} (hM : 0 ≤ M) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Type*} [CStarAlgebra U] [Nontrivial U] {a b : U},
      IsSelfAdjoint a → ‖a‖ ≤ M →
      ‖cfc (fun t : ℝ ↦ p.eval t - p.eval 0) a * b‖ ≤ C * ‖a * b‖ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, h1⟩ := ih₁
    obtain ⟨C₂, hC₂, h2⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {U} _ _ {a b} ha haM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t - (p₁ + p₂).eval 0) =
        fun t : ℝ ↦ (p₁.eval t - p₁.eval 0) + (p₂.eval t - p₂.eval 0) := by
      ext t; simp only [Polynomial.eval_add]; ring
    rw [hfun,
      cfc_add (f := fun t ↦ p₁.eval t - p₁.eval 0) (g := fun t ↦ p₂.eval t - p₂.eval 0) a
        (p₁.continuous.sub continuous_const).continuousOn
        (p₂.continuous.sub continuous_const).continuousOn,
      add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 ha haM) (h2 ha haM))
  | monomial k c =>
    cases k with
    | zero =>
      refine ⟨0, le_rfl, fun {U} _ _ {a b} _ _ ↦ ?_⟩
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial 0 c).eval t -
          (Polynomial.monomial 0 c).eval 0) = (0 : ℝ → ℝ) := by
        ext t; simp
      rw [hfun, cfc_zero, zero_mul, norm_zero, zero_mul]
    | succ m =>
      refine ⟨|c| * M ^ m, by positivity, fun {U} _ _ {a b} ha haM ↦ ?_⟩
      have hfun : (fun t : ℝ ↦ (Polynomial.monomial (m + 1) c).eval t -
          (Polynomial.monomial (m + 1) c).eval 0) = fun t : ℝ ↦ c * t ^ (m + 1) := by
        ext t; simp [zero_pow (Nat.succ_ne_zero m)]
      rw [hfun,
        cfc_const_mul c (fun t : ℝ ↦ t ^ (m + 1)) a (continuous_pow (m + 1)).continuousOn,
        cfc_pow (fun t : ℝ ↦ t) (m + 1) a continuousOn_id,
        cfc_id' ℝ a ha, smul_mul_assoc, norm_smul, Real.norm_eq_abs, pow_succ, mul_assoc]
      have hpow : ‖a ^ m‖ ≤ M ^ m :=
        (norm_pow_le a m).trans (pow_le_pow_left₀ (norm_nonneg a) haM m)
      calc |c| * ‖a ^ m * (a * b)‖
          ≤ |c| * (‖a ^ m‖ * ‖a * b‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg c)
        _ ≤ |c| * (M ^ m * ‖a * b‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
              (abs_nonneg c)
        _ = |c| * M ^ m * ‖a * b‖ := by ring

/-- Uniform smallness of $\|f(a) b\|$ from $\|a b\| < \delta$ when $f(0) = 0$. -/
theorem exists_delta_norm_cfcₙ_mul_lt {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) (hf0 : f 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] {a b : A}, IsSelfAdjoint a → ‖a‖ ≤ M → ‖b‖ ≤ M →
      ‖a * b‖ < δ → ‖cfcₙ f a * b‖ < θ := by
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn (-M) M f hf (θ / (4 * M)) (by positivity)
  obtain ⟨C₀, hC₀, hp_bound⟩ := poly_mul_norm_bound hM.le p
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (θ / (2 * C)), by positivity, fun {A} _ _ _ {a b} ha haM hbM hab ↦ ?_⟩
  rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_mul,
    Unitization.real_cfcₙ_eq_cfc_inr a f hf0]
  rcases subsingleton_or_nontrivial (Unitization ℂ A) with hsub | hnontriv
  · rw [Subsingleton.elim (cfc f (a : Unitization ℂ A) * (b : Unitization ℂ A)) 0, norm_zero]
    exact hθ
  have : Nontrivial (Unitization ℂ A) := hnontriv
  let g : ℝ → ℝ := fun t ↦ p.eval t - p.eval 0
  have hg_c : Continuous g := p.continuous.sub continuous_const
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, by linarith⟩
  have hf_cont : ContinuousOn f (spectrum ℝ (a : Unitization ℂ A)) := hf.mono fun t ht ↦ by
    have ht_norm := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le, Unitization.norm_inr] at ht_norm
    exact ⟨by linarith, by linarith⟩
  have happrox : ‖cfc f (a : Unitization ℂ A) - cfc g (a : Unitization ℂ A)‖ ≤ θ / (2 * M) := by
    rw [← cfc_sub f g (a : Unitization ℂ A) hf_cont hg_c.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_norm := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le, Unitization.norm_inr] at ht_norm
    have hpt := hp t ⟨by linarith, by linarith⟩
    have hp0 := hp 0 h0_mem
    rw [abs_sub_comm] at hpt
    have hdiff : f t - g t = (f t - p.eval t) + (p.eval 0 - f 0) := by
      dsimp [g]; rw [hf0]; ring
    rw [Real.norm_eq_abs, hdiff]
    exact ((abs_add_le _ _).trans (add_le_add hpt.le hp0.le)).trans_eq (by ring)
  have hsplit : cfc f (a : Unitization ℂ A) * (b : Unitization ℂ A) =
      (cfc f (a : Unitization ℂ A) - cfc g (a : Unitization ℂ A)) * (b : Unitization ℂ A) +
      cfc g (a : Unitization ℂ A) * (b : Unitization ℂ A) := by
    rw [sub_mul]; abel
  rw [hsplit]
  have hpg : ‖cfc g (a : Unitization ℂ A) * (b : Unitization ℂ A)‖ ≤ C * ‖a * b‖ := by
    have h1 := hp_bound (a := (a : Unitization ℂ A)) (b := (b : Unitization ℂ A))
      (ha.inr ℂ) (by rwa [Unitization.norm_inr])
    rw [← Unitization.inr_mul, Unitization.norm_inr] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  calc ‖(cfc f (a : Unitization ℂ A) - cfc g (a : Unitization ℂ A)) * (b : Unitization ℂ A) +
          cfc g (a : Unitization ℂ A) * (b : Unitization ℂ A)‖
      ≤ ‖cfc f (a : Unitization ℂ A) - cfc g (a : Unitization ℂ A)‖ * ‖(b : Unitization ℂ A)‖ +
          ‖cfc g (a : Unitization ℂ A) * (b : Unitization ℂ A)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (θ / (2 * M)) * M + C * ‖a * b‖ := by
        rw [Unitization.norm_inr]
        exact add_le_add (mul_le_mul happrox hbM (norm_nonneg b) (by positivity)) hpg
    _ < (θ / (2 * M)) * M + C * (θ / (2 * C)) := by
        have hlt : ‖a * b‖ < θ / (2 * C) := lt_of_lt_of_le hab (min_le_right _ _)
        gcongr
    _ = θ := by field_simp; ring

private def orthAnnihilatorSubalgebra {B : Type*} [NonUnitalCStarAlgebra B] (a₀ : B)
    (ha₀ : IsSelfAdjoint a₀) : NonUnitalStarSubalgebra ℂ B where
  carrier := { b : B | a₀ * b = 0 ∧ b * a₀ = 0 }
  mul_mem' {x y} hx hy := ⟨by rw [← mul_assoc, hx.1, zero_mul], by rw [mul_assoc, hy.2, mul_zero]⟩
  zero_mem' := ⟨mul_zero a₀, zero_mul a₀⟩
  add_mem' {x y} hx hy :=
    ⟨by rw [mul_add, hx.1, hy.1, add_zero], by rw [add_mul, hx.2, hy.2, add_zero]⟩
  smul_mem' c {x} hx :=
    ⟨by rw [mul_smul_comm, hx.1, smul_zero], by rw [smul_mul_assoc, hx.2, smul_zero]⟩
  star_mem' {x} hx :=
    ⟨by rw [← ha₀.star_eq, ← star_mul, hx.2, star_zero],
     by rw [← ha₀.star_eq, ← star_mul, hx.1, star_zero]⟩

private lemma isClosed_orthAnnihilatorSubalgebra {B : Type*} [NonUnitalCStarAlgebra B] (a₀ : B)
    (ha₀ : IsSelfAdjoint a₀) : IsClosed (orthAnnihilatorSubalgebra a₀ ha₀ : Set B) :=
  (isClosed_eq (continuous_const_mul a₀) continuous_const).inter
    (isClosed_eq (continuous_mul_const a₀) continuous_const)

/-- Uniform approximate-to-exact orthogonalization of positive contractions: for any
$m \in \mathbb{N}$ and $\theta > 0$, there exists $\delta > 0$ uniformly across all $C^*$-algebras
$B$ such that any family $d : \mathrm{Fin}\, m \to B_+$ of positive contractions with
$\|d_i d_j\| < \delta$ ($i \ne j$) can be perturbed within $\theta$ to mutually orthogonal
positive contractions $a : \mathrm{Fin}\, m \to B_+$. -/
theorem exists_delta_orthogonalize_pos (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
      [StarOrderedRing B] (d : Fin m → B),
      (∀ i, 0 ≤ d i) → (∀ i, ‖d i‖ ≤ 1) → (∀ i j, i ≠ j → ‖d i * d j‖ < δ) →
      ∃ a : Fin m → B, (∀ i, 0 ≤ a i) ∧ (∀ i, ‖a i‖ ≤ 1) ∧
        (∀ i j, i ≠ j → a i * a j = 0) ∧ (∀ i, ‖a i - d i‖ < θ) := by
  induction m generalizing θ with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ ↦
      ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  | succ m ih =>
    let η : ℝ := min (θ / 2) (1 / 4)
    have hη : 0 < η := by positivity
    obtain ⟨δ_ih, hδ_ih, h_ih⟩ := ih (half_pos hθ)
    let τ : ℝ := min (θ / 8) (δ_ih / 12)
    have hτ : 0 < τ := by positivity
    obtain ⟨δ_p, hδ_p, h_p⟩ := exists_delta_norm_cfcₙ_mul_lt (M := 1) zero_lt_one
      (CStarAlgebra.continuous_plateauFun (η / 2)).continuousOn
      (CStarAlgebra.plateauFun_zero (η / 2)) hτ
    let δ : ℝ := min δ_p (δ_ih / 4)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun {B} _ _ _ d hd_nn hd_norm hd_orth ↦ ?_⟩
    let a₀ : B := CStarAlgebra.cutDown η (d 0)
    have ha₀_nn : 0 ≤ a₀ := CStarAlgebra.cutDown_nonneg η (d 0)
    have ha₀_norm : ‖a₀‖ ≤ 1 :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (CStarAlgebra.cutDown_le_self (hd_nn 0) hη.le)
        ha₀_nn).trans (hd_norm 0)
    have ha₀_close : ‖a₀ - d 0‖ < θ :=
      (CStarAlgebra.norm_cutDown_sub_self_le (hd_nn 0) hη.le).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hθ))
    let p : B := cfcₙ (CStarAlgebra.plateauFun (η / 2)) (d 0)
    have hp_sa : IsSelfAdjoint p := IsSelfAdjoint.cfcₙ
    have hp_norm : ‖p‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
      rw [Real.norm_of_nonneg (CStarAlgebra.plateauFun_nonneg (η / 2) t)]
      exact CStarAlgebra.plateauFun_le_one (η / 2) t
    have ha₀_p : a₀ * p = a₀ ∧ p * a₀ = a₀ := by
      have h1 : a₀ * p = a₀ := by
        dsimp [a₀, p]; rw [CStarAlgebra.cutDown_def,
          ← cfcₙ_mul (CStarAlgebra.cutFun η) (CStarAlgebra.plateauFun (η / 2)) (d 0)
            (CStarAlgebra.continuous_cutFun η).continuousOn
            (CStarAlgebra.cutFun_zero_of_nonneg hη.le)
            (CStarAlgebra.continuous_plateauFun (η / 2)).continuousOn
            (CStarAlgebra.plateauFun_zero (η / 2))]
        refine cfcₙ_congr fun t _ ↦ ?_
        by_cases ht : t ≤ η
        · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr ht), zero_mul]
        · push Not at ht
          have hpl : CStarAlgebra.plateauFun (η / 2) t = 1 := by
            rw [CStarAlgebra.plateauFun_apply]
            have hge : 1 ≤ t / (η / 2) := (one_le_div (half_pos hη)).mpr (by linarith)
            rw [max_eq_left (zero_le_one.trans hge), min_eq_right hge]
          rw [hpl, mul_one]
      have h2 : p * a₀ = a₀ := by
        simpa only [star_mul, ha₀_nn.isSelfAdjoint.star_eq, hp_sa.star_eq] using congrArg star h1
      exact ⟨h1, h2⟩
    let B₀ : NonUnitalStarSubalgebra ℂ B := orthAnnihilatorSubalgebra a₀ ha₀_nn.isSelfAdjoint
    have hB₀_closed : IsClosed (B₀ : Set B) :=
      isClosed_orthAnnihilatorSubalgebra a₀ ha₀_nn.isSelfAdjoint
    let _ : NonUnitalCStarAlgebra B₀ := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B₀
    let _ : StarOrderedRing B₀ :=
      @instStarOrderedRingNonUnitalStarSubalgebra B _ _ _ B₀ hB₀_closed
    let d'Val (i : Fin m) : B :=
      d i.succ - p * d i.succ - d i.succ * p + p * d i.succ * p
    have hd'_inr (i : Fin m) : (d'Val i : Unitization ℂ B) =
        ((1 : Unitization ℂ B) - (p : Unitization ℂ B)) * (d i.succ : Unitization ℂ B) *
          ((1 : Unitization ℂ B) - (p : Unitization ℂ B)) := by
      dsimp [d'Val]
      simp only [Unitization.inr_add, Unitization.inr_sub, Unitization.inr_mul]
      noncomm_ring
    have hd'_mem (i : Fin m) : d'Val i ∈ B₀ := by
      refine ⟨?_, ?_⟩
      · calc a₀ * d'Val i
            = a₀ * d i.succ - (a₀ * p) * d i.succ - a₀ * d i.succ * p +
                (a₀ * p) * d i.succ * p := by dsimp [d'Val]; noncomm_ring
          _ = 0 := by rw [ha₀_p.1]; abel
      · calc d'Val i * a₀
            = d i.succ * a₀ - p * d i.succ * a₀ - d i.succ * (p * a₀) +
                p * d i.succ * (p * a₀) := by dsimp [d'Val]; noncomm_ring
          _ = 0 := by rw [ha₀_p.2]; abel
    have h1p_norm : ‖(1 : Unitization ℂ B) - (p : Unitization ℂ B)‖ ≤ 1 := by
      have hp_cfc : (p : Unitization ℂ B) =
          cfc (CStarAlgebra.plateauFun (η / 2)) (d 0 : Unitization ℂ B) :=
        Unitization.real_cfcₙ_eq_cfc_inr (d 0) (CStarAlgebra.plateauFun (η / 2))
          (CStarAlgebra.plateauFun_zero (η / 2))
      rw [hp_cfc, ← cfc_one ℝ (d 0 : Unitization ℂ B) (ha := (hd_nn 0).isSelfAdjoint.inr ℂ),
        ← cfc_sub (1 : ℝ → ℝ) (CStarAlgebra.plateauFun (η / 2)) (d 0 : Unitization ℂ B)
          continuousOn_const (CStarAlgebra.continuous_plateauFun (η / 2)).continuousOn]
      refine norm_cfc_le zero_le_one fun t _ ↦ ?_
      have h0 := CStarAlgebra.plateauFun_nonneg (η / 2) t
      have h1 := CStarAlgebra.plateauFun_le_one (η / 2) t
      rw [Pi.one_apply, Real.norm_of_nonneg (by linarith)]
      linarith
    have hd'_nn (i : Fin m) : 0 ≤ d'Val i := by
      rw [← Unitization.inr_nonneg_iff, hd'_inr i]
      have h1p_sa : IsSelfAdjoint ((1 : Unitization ℂ B) - (p : Unitization ℂ B)) := by
        rw [IsSelfAdjoint, star_sub, star_one, (hp_sa.inr ℂ).star_eq]
      have hconj := star_right_conjugate_nonneg (Unitization.inr_nonneg _ (hd_nn i.succ))
        ((1 : Unitization ℂ B) - (p : Unitization ℂ B))
      rwa [h1p_sa.star_eq] at hconj
    have hd'_norm (i : Fin m) : ‖d'Val i‖ ≤ 1 := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), hd'_inr i]
      calc ‖((1 : Unitization ℂ B) - (p : Unitization ℂ B)) * (d i.succ : Unitization ℂ B) *
              ((1 : Unitization ℂ B) - (p : Unitization ℂ B))‖
          ≤ ‖(1 : Unitization ℂ B) - (p : Unitization ℂ B)‖ * ‖(d i.succ : Unitization ℂ B)‖ *
              ‖(1 : Unitization ℂ B) - (p : Unitization ℂ B)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * 1 := by
            rw [Unitization.norm_inr]
            have h12 : ‖(1 : Unitization ℂ B) - (p : Unitization ℂ B)‖ * ‖d i.succ‖ ≤ 1 :=
              (mul_le_mul h1p_norm (hd_norm i.succ) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul 1)
            exact (mul_le_mul h12 h1p_norm (norm_nonneg _) zero_le_one).trans_eq (by ring)
        _ = 1 := by ring
    have hd'_close (i : Fin m) : ‖d'Val i - d i.succ‖ < 3 * τ := by
      have hpdi : ‖p * d i.succ‖ < τ :=
        h_p (hd_nn 0).isSelfAdjoint (hd_norm 0) (hd_norm i.succ)
          ((hd_orth 0 i.succ (Fin.succ_ne_zero i).symm).trans_le (min_le_left _ _))
      have hdip : ‖d i.succ * p‖ < τ := by
        have hst : d i.succ * p = star (p * d i.succ) := by
          rw [star_mul, hp_sa.star_eq, (hd_nn i.succ).isSelfAdjoint.star_eq]
        rwa [hst, norm_star]
      have hsub : d'Val i - d i.succ = -(p * d i.succ) - d i.succ * p + p * d i.succ * p := by
        dsimp [d'Val]; abel
      rw [hsub]
      calc ‖-(p * d i.succ) - d i.succ * p + p * d i.succ * p‖
          ≤ ‖-(p * d i.succ) - d i.succ * p‖ + ‖p * d i.succ * p‖ := norm_add_le _ _
        _ ≤ ‖-(p * d i.succ)‖ + ‖d i.succ * p‖ + ‖p * d i.succ‖ * ‖p‖ :=
            add_le_add (norm_sub_le _ _) (norm_mul_le _ _)
        _ ≤ ‖p * d i.succ‖ + ‖d i.succ * p‖ + ‖p * d i.succ‖ * 1 := by
            rw [norm_neg]
            gcongr
        _ < τ + τ + τ * 1 := by linarith
        _ = 3 * τ := by ring
    let d' : Fin m → B₀ := fun i ↦ ⟨d'Val i, hd'_mem i⟩
    have hd'_orth : ∀ i j : Fin m, i ≠ j → ‖d' i * d' j‖ < δ_ih := fun i j hij ↦ by
      change ‖d'Val i * d'Val j‖ < δ_ih
      have hdecomp : d'Val i * d'Val j =
          (d'Val i - d i.succ) * d'Val j + d i.succ * (d'Val j - d j.succ) +
          d i.succ * d j.succ := by noncomm_ring
      rw [hdecomp]
      have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective m h)
      have h1 : ‖d i.succ * d j.succ‖ < δ_ih / 4 :=
        (hd_orth i.succ j.succ hne).trans_le (min_le_right _ _)
      have h3τ : 3 * τ ≤ δ_ih / 4 := by
        have : τ ≤ δ_ih / 12 := min_le_right _ _
        linarith
      calc ‖(d'Val i - d i.succ) * d'Val j + d i.succ * (d'Val j - d j.succ) +
              d i.succ * d j.succ‖
          ≤ ‖(d'Val i - d i.succ) * d'Val j + d i.succ * (d'Val j - d j.succ)‖ +
              ‖d i.succ * d j.succ‖ := norm_add_le _ _
        _ ≤ ‖d'Val i - d i.succ‖ * ‖d'Val j‖ + ‖d i.succ‖ * ‖d'Val j - d j.succ‖ +
              ‖d i.succ * d j.succ‖ :=
            add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
              le_rfl
        _ ≤ ‖d'Val i - d i.succ‖ * 1 + 1 * ‖d'Val j - d j.succ‖ + ‖d i.succ * d j.succ‖ := by
            gcongr
            · exact hd'_norm j
            · exact hd_norm i.succ
        _ < 3 * τ + 3 * τ + δ_ih / 4 := by linarith [hd'_close i, hd'_close j]
        _ ≤ δ_ih / 4 + δ_ih / 4 + δ_ih / 4 := by linarith
        _ < δ_ih := by linarith
    obtain ⟨a', ha'_nn, ha'_norm, ha'_orth, ha'_close⟩ :=
      h_ih d' hd'_nn hd'_norm hd'_orth
    let a : Fin (m + 1) → B := Fin.cons a₀ (fun i ↦ (a' i : B))
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ha₀_nn (fun j ↦ ha'_nn j) i
    · intro i
      refine Fin.cases ha₀_norm (fun j ↦ ha'_norm j) i
    · intro i j hij
      refine Fin.cases (fun j' h0j' ↦ ?_) (fun i' j' hi'j' ↦ ?_) i j hij
      · refine Fin.cases (fun h ↦ False.elim (h rfl)) (fun k _ ↦ (a' k).2.1) j' h0j'
      · refine Fin.cases (fun _ ↦ (a' i').2.2) (fun k hik ↦ ?_) j' hi'j'
        have hne : i' ≠ k := fun h ↦ hik (congrArg Fin.succ h)
        exact congrArg Subtype.val (ha'_orth i' k hne)
    · intro i
      refine Fin.cases ha₀_close (fun j ↦ ?_) i
      change ‖(a' j : B) - d j.succ‖ < θ
      have hsplit : (a' j : B) - d j.succ = ((a' j : B) - d'Val j) + (d'Val j - d j.succ) := by
        abel
      rw [hsplit]
      have h3τ : 3 * τ ≤ 3 * (θ / 8) := by
        have : τ ≤ θ / 8 := min_le_left _ _
        linarith
      calc ‖((a' j : B) - d'Val j) + (d'Val j - d j.succ)‖
          ≤ ‖(a' j : B) - d'Val j‖ + ‖d'Val j - d j.succ‖ := norm_add_le _ _
        _ < θ / 2 + 3 * τ := add_lt_add (ha'_close j) (hd'_close j)
        _ ≤ θ / 2 + 3 * (θ / 8) := by linarith
        _ < θ := by linarith

end Orthogonalization

/-! ### Functional-Calculus Annihilation and Left/Right Absorption Bounds -/

section FunctionalAbsorption

/-- If `b * r = 0` with `r` self-adjoint and `f 0 = 0`, then `b * cfcₙ f r = 0`. -/
theorem mul_cfcₙ_eq_zero_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {b r : A} (hr : IsSelfAdjoint r) (hbr : b * r = 0)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    b * cfcₙ f r = 0 := by
  let M : ℝ := max (max ‖r‖ ‖b‖) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun θ hθ ↦ ?_) (norm_nonneg _))
  obtain ⟨δ, hδ, hmul⟩ := exists_delta_norm_cfcₙ_mul_lt hM hf.continuousOn hf0 hθ
  have hrs : ‖r * star b‖ < δ := by
    have h0 : r * star b = 0 := by
      simpa only [star_mul, hr.star_eq, star_zero] using congrArg star hbr
    rwa [h0, norm_zero]
  have hlt := hmul hr (le_trans (le_max_left _ _) (le_max_left _ _))
    (by rw [norm_star]; exact le_trans (le_max_right _ _) (le_max_left _ _)) hrs
  have hstar : star (b * cfcₙ f r) = cfcₙ f r * star b := by
    rw [star_mul, (IsSelfAdjoint.cfcₙ (f := f) (a := r)).star_eq]
  rwa [← norm_star, hstar, zero_add]

/-- Representation of `CFC.sqrt a` (`0 ≤ a`) via real non-unital functional calculus. -/
theorem cfcₙ_sqrt_eq_cfcₙ_real {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) :
    CFC.sqrt a = cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0)) a := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0)) (quasispectrum ℝ a) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
  refine CFC.sqrt_unique (a := a) (b := cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0)) a) ?_
    (cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  rw [← cfcₙ_mul (fun t : ℝ ↦ Real.sqrt (max t 0)) (fun t : ℝ ↦ Real.sqrt (max t 0)) a
    hcont (by simp) hcont (by simp)]
  calc cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0) * Real.sqrt (max t 0)) a
      = cfcₙ (fun t : ℝ ↦ t) a := cfcₙ_congr fun t ht ↦ by
        have ht0 := quasispectrum_nonneg_of_nonneg a ha t ht
        rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
    _ = a := cfcₙ_id' ℝ a ha.isSelfAdjoint

/-- Left plateau absorption bound: if `t * (1 - f t) ≤ η` on `t ≥ 0` and
`‖z * star z - a * a‖ < δ`, then `‖z - cfcₙ f a * z‖ ≤ √(η ^ 2 + δ)`. -/
theorem norm_one_sub_cfc_mul_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hf_range : ∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1) {η : ℝ} (hη : 0 < η)
    (hrem : ∀ t : ℝ, 0 ≤ t → t * (1 - f t) ≤ η) {z : A} {δ : ℝ}
    (hdiff : ‖z * star z - a * a‖ < δ) :
    ‖z - cfcₙ f a * z‖ ≤ Real.sqrt (η ^ 2 + δ) := by
  let r : A := cfcₙ f a
  have hr_sa : IsSelfAdjoint r := IsSelfAdjoint.cfcₙ
  have h1r_norm : ‖(1 : Unitization ℂ A) - (r : Unitization ℂ A)‖ ≤ 1 := by
    rw [show (r : Unitization ℂ A) = cfc f (a : Unitization ℂ A) from
      Unitization.real_cfcₙ_eq_cfc_inr a f hf0,
      ← cfc_one ℝ (a : Unitization ℂ A) (ha := ha.isSelfAdjoint.inr ℂ),
      ← cfc_sub (1 : ℝ → ℝ) f (a : Unitization ℂ A) continuousOn_const hf.continuousOn]
    refine norm_cfc_le zero_le_one fun t _ ↦ ?_
    rw [Pi.one_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf_range t).2)]
    linarith [(hf_range t).1]
  have ha_sq : ‖((1 : Unitization ℂ A) - (r : Unitization ℂ A)) * ((a * a : A) : Unitization ℂ A) *
      ((1 : Unitization ℂ A) - (r : Unitization ℂ A))‖ ≤ η ^ 2 := by
    let remFun : ℝ → ℝ := fun t ↦ t ^ 2 * (1 - f t) ^ 2
    have hrem0 : remFun 0 = 0 := by dsimp [remFun]; simp
    have hprod_eq : ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) *
          ((a * a : A) : Unitization ℂ A) * ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) =
        ((cfcₙ remFun a : A) : Unitization ℂ A) := by
      rw [Unitization.real_cfcₙ_eq_cfc_inr a remFun hrem0,
        show (r : Unitization ℂ A) = cfc f (a : Unitization ℂ A) from
          Unitization.real_cfcₙ_eq_cfc_inr a f hf0,
        ← cfc_one ℝ (a : Unitization ℂ A) (ha := ha.isSelfAdjoint.inr ℂ),
        ← cfc_sub (1 : ℝ → ℝ) f (a : Unitization ℂ A) continuousOn_const hf.continuousOn,
        Unitization.inr_mul]
      have hid : (a : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (a : Unitization ℂ A) :=
        (cfc_id' ℝ (a : Unitization ℂ A) (ha.isSelfAdjoint.inr ℂ)).symm
      have h1r : ContinuousOn (fun t : ℝ ↦ (1 : ℝ → ℝ) t - f t)
          (spectrum ℝ (a : Unitization ℂ A)) := continuousOn_const.sub hf.continuousOn
      conv_lhs => enter [1, 2]; rw [hid, ← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) _ continuousOn_id
        continuousOn_id]
      rw [← cfc_mul (fun t : ℝ ↦ (1 : ℝ → ℝ) t - f t) (fun t : ℝ ↦ t * t) _
          h1r (continuousOn_id.mul continuousOn_id),
        ← cfc_mul (fun t : ℝ ↦ ((1 : ℝ → ℝ) t - f t) * (t * t)) (fun t : ℝ ↦ (1 : ℝ → ℝ) t - f t)
          _ (h1r.mul (continuousOn_id.mul continuousOn_id)) h1r]
      exact cfc_congr fun t _ ↦ by dsimp [remFun]; ring
    rw [hprod_eq, Unitization.norm_inr]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
    rw [Real.norm_of_nonneg (by dsimp [remFun]; positivity)]
    have hnn : 0 ≤ t * (1 - f t) := mul_nonneg ht0 (sub_nonneg.mpr (hf_range t).2)
    calc remFun t = (t * (1 - f t)) ^ 2 := by dsimp [remFun]; ring
      _ ≤ η ^ 2 := pow_le_pow_left₀ hnn (hrem t ht0) 2
  have hsq_le : ‖z - r * z‖ * ‖z - r * z‖ ≤ η ^ 2 + δ := by
    rw [← Unitization.norm_inr (𝕜 := ℂ), ← CStarRing.norm_self_mul_star]
    have hdiff_inr : ((z - r * z : A) : Unitization ℂ A) =
        ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) * (z : Unitization ℂ A) := by
      rw [Unitization.inr_sub, Unitization.inr_mul, sub_mul, one_mul]
    have h1r_sa : IsSelfAdjoint ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) := by
      rw [IsSelfAdjoint, star_sub, star_one, (hr_sa.inr ℂ).star_eq]
    rw [hdiff_inr, star_mul, h1r_sa.star_eq]
    have hsplit : ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) * (z : Unitization ℂ A) *
          (star (z : Unitization ℂ A) * ((1 : Unitization ℂ A) - (r : Unitization ℂ A))) =
        ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) * ((z * star z - a * a : A) :
          Unitization ℂ A) * ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) +
        ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) * ((a * a : A) : Unitization ℂ A) *
          ((1 : Unitization ℂ A) - (r : Unitization ℂ A)) := by
      rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_star]
      noncomm_ring
    rw [hsplit]
    have herr : ‖((1 : Unitization ℂ A) - (r : Unitization ℂ A)) *
          ((z * star z - a * a : A) : Unitization ℂ A) *
          ((1 : Unitization ℂ A) - (r : Unitization ℂ A))‖ ≤ δ := by
      calc ‖((1 : Unitization ℂ A) - (r : Unitization ℂ A)) *
              ((z * star z - a * a : A) : Unitization ℂ A) *
              ((1 : Unitization ℂ A) - (r : Unitization ℂ A))‖
          ≤ ‖(1 : Unitization ℂ A) - (r : Unitization ℂ A)‖ *
              ‖((z * star z - a * a : A) : Unitization ℂ A)‖ *
              ‖(1 : Unitization ℂ A) - (r : Unitization ℂ A)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖z * star z - a * a‖ * 1 := by rw [Unitization.norm_inr]; gcongr
        _ = ‖z * star z - a * a‖ := by ring
        _ ≤ δ := hdiff.le
    exact (norm_add_le _ _).trans ((add_le_add herr ha_sq).trans_eq (add_comm _ _))
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hdiff
  nlinarith [norm_nonneg (z - r * z), Real.sqrt_nonneg (η ^ 2 + δ),
    Real.mul_self_sqrt (show 0 ≤ η ^ 2 + δ by positivity)]

/-- Right plateau absorption bound: if `t * (1 - f t) ≤ η` on `t ≥ 0` and
`‖star z * z - a * a‖ < δ`, then `‖z - z * cfcₙ f a‖ ≤ √(η ^ 2 + δ)`. -/
theorem norm_mul_one_sub_cfc_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hf_range : ∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1) {η : ℝ} (hη : 0 < η)
    (hrem : ∀ t : ℝ, 0 ≤ t → t * (1 - f t) ≤ η) {z : A} {δ : ℝ}
    (hdiff : ‖star z * z - a * a‖ < δ) :
    ‖z - z * cfcₙ f a‖ ≤ Real.sqrt (η ^ 2 + δ) := by
  let r : A := cfcₙ f a
  have hr_sa : IsSelfAdjoint r := IsSelfAdjoint.cfcₙ
  have hstar_diff : ‖star z * star (star z) - a * a‖ < δ := by simpa only [star_star] using hdiff
  have hleft := norm_one_sub_cfc_mul_le ha hf hf0 hf_range hη hrem hstar_diff
  have heq : z - z * r = star (star z - r * star z) := by
    rw [star_sub, star_mul, star_star, hr_sa.star_eq]
  rwa [heq, norm_star]

/-- Remainder bound $t (1 - \mathrm{plateauFun}\,\eta\,t) \le \eta$ for $t \ge 0$. -/
theorem oz_one_sub_plateau_mul_le {η₃ : ℝ} (hη₃ : 0 < η₃) {t : ℝ} (ht : 0 ≤ t) :
    t * (1 - CStarAlgebra.plateauFun η₃ t) ≤ η₃ := by
  rw [CStarAlgebra.plateauFun_apply]
  by_cases htη : t ≤ η₃
  · have h1 : 1 - min (max (t / η₃) 0) 1 ≤ 1 := by
      linarith [le_min (le_max_right (t / η₃) 0) zero_le_one]
    exact (mul_le_of_le_one_right ht h1).trans htη
  · push Not at htη
    have hge : 1 ≤ t / η₃ := (one_le_div hη₃).mpr htη.le
    rw [max_eq_left (zero_le_one.trans hge), min_eq_right hge, sub_self, mul_zero]
    exact hη₃.le

end FunctionalAbsorption

end Papers.arxiv_2310_12548
