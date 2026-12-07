module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.DiracInteractionOp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Adjoint Pairing Bounds on $W_\Sigma$ and Section 7–8 Erratum Counterexamples

This module formalizes the finite-sum sectorwise orthogonality, Young-type tower estimates,
and master adjoint pairing inequality on $W_\Sigma$ from Section 8 of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), proved under standard Lean axioms.

It also provides genuine-carrier counterexamples for two Section 7–8 statement discrepancies: the
missing coordinate supremum in the Section 7 unit-shell bound
(`not_norm_shellPiece_aPlusSector_sq_le_at_index`) and the $\ell^1$/$\ell^2$ denominator mismatch
in the Section 8 $W_\Sigma$ remainder estimate
(`exists_sum_base_norm_gt_norm_sum_mkCandidateChi`).

## Main declarations and source correspondence

* Section 8, Eqs. `\label{chi_norm_bound_simult}`, `\label{hat_A_chi_v2}`,
  `\label{functional_for_W_Sigma}`, `\label{psi_prime_braket}`:
  `norm_sum_ketSector_idx_sq`, `norm_sum_ketSector_sq`, `norm_sum_mkCandidateChi_le`,
  `norm_sum_mkCandidateChi_sq_le_constC2`, `norm_sum_offLastAMinusKet_le`,
  `aOpFockKet_mkCandidateChi`, `norm_sum_inner_adjoint_candidate_le`.
* Counterexamples for source discrepancies:
  `not_norm_shellPiece_aPlusSector_sq_le_at_index` (Section 7, `\label{braket_bound_v1}`),
  `exists_sum_base_norm_gt_norm_sum_mkCandidateChi` (Section 8, lines 2390–2405).

## Formalization notes

* Section 7, lines 1812–1832 (`\label{braket_bound_v1}`, `arXiv:2311.12870v4`): after summing over
  $l$, the displayed bound leaves the factor $(2i_l + 1)$ unmaximized; for an arbitrary fixed index
  (e.g. $l = 0$ on $X_{2,(0,10)}$), the inequality fails
  (`not_norm_shellPiece_aPlusSector_sq_le_at_index`), whereas `Finset.univ.sup i` repairs the
  uniform bound (`memLp_shellBox_aPlusSector`, `norm_shellPiece_cutoffAPlusLp_sq_le`).
* Section 8, lines 2390–2405 (`arXiv:2311.12870v4`): bounding $\|\psi\|^{-1}$ above by
  $(\sum_{m=0}^M \|\chi^{(m)}_m\|)^{-1}$ implicitly assumes
  $\sum_{m=0}^M \|\chi^{(m)}_m\| \le \|\psi\|$, which fails already for four equal unit-norm base
  sectors (`exists_sum_base_norm_gt_norm_sum_mkCandidateChi`). Grouping the tower by fixed step $k$
  instead gives sectorwise orthogonality (`norm_sum_mkCandidateChi_le`,
  `norm_sum_offLastAMinusKet_le`), bounding both $\|\psi\|$ and the off-last remainder by constant
  multiples of $\|\sum_{m=0}^M \ket{\chi_m}\| = \sqrt{\sum_{m=0}^M \|\chi_m\|^2}$.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem enorm_sq_eq_ofReal_ap (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq_ap {n : ℕ} (f : SectorHilbert n) :
    (∫⁻ x : ConfigSpace n, ‖f x‖ₑ ^ 2 ∂volume) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← lp_lintegral_ofReal_norm_sq f]
  refine lintegral_congr fun x ↦ enorm_sq_eq_ofReal_ap _

private theorem lp_apply_finset_sum_ap {ι : Type*} (s : Finset ι) (u : ι → FockHilbert)
    (n : ℕ) : (∑ i ∈ s, u i) n = ∑ i ∈ s, u i n := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, Finset.sum_cons, ih]

/-! ### 1. Section 8 $W_\Sigma$ Orthogonality, Young Bounds, and Operator Action -/

/-- Sectorwise $L^2$ orthogonality for any finite Fock-sector sum along an injective index
function `idx : Fin (M + 1) → ℕ`. -/
theorem norm_sum_ketSector_idx_sq {M : ℕ} (idx : Fin (M + 1) → ℕ)
    (hidx : Function.Injective idx) (v : ∀ m : Fin (M + 1), SectorHilbert (idx m)) :
    ‖∑ m : Fin (M + 1), ketSector (idx m) (v m)‖ ^ 2 = ∑ m : Fin (M + 1), ‖v m‖ ^ 2 := by
  let ψ := ∑ m : Fin (M + 1), ketSector (idx m) (v m)
  rw [fock_norm_sq_eq_tsum]
  have hsupp : Function.support (fun s : ℕ ↦ ‖ψ s‖ ^ 2) ⊆ Set.range idx := by
    intro s hs
    by_contra hnot
    apply hs
    dsimp only [ψ]
    rw [lp_apply_finset_sum_ap]
    have hzero : (∑ m : Fin (M + 1), ketSector (idx m) (v m) s) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ ketSector_apply_of_ne _ fun heq ↦ hnot ⟨m, heq.symm⟩
    rw [hzero, norm_zero, zero_pow two_ne_zero]
  rw [← hidx.tsum_eq hsupp, tsum_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [ψ]
  rw [lp_apply_finset_sum_ap, Finset.sum_eq_single m]
  · rw [ketSector_apply_self]
  · intro m' _ hm'
    exact ketSector_apply_of_ne _ fun heq ↦ hm' (hidx heq.symm)
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ m))

/-- Sectorwise orthogonality for shifted finite Fock-sector sums
$\sum_{m=0}^M \ket{v_{m+c}}$. -/
theorem norm_sum_ketSector_offset_sq (M c : ℕ)
    (v : ∀ m : Fin (M + 1), SectorHilbert (m.1 + c)) :
    ‖∑ m : Fin (M + 1), ketSector (m.1 + c) (v m)‖ ^ 2 =
      ∑ m : Fin (M + 1), ‖v m‖ ^ 2 :=
  norm_sum_ketSector_idx_sq (fun m ↦ m.1 + c) (fun _ _ h ↦ Fin.ext (by dsimp only at h; omega)) v

/-- Sectorwise $L^2$ orthogonality for unshifted finite sums of base kets
$\|\sum_{m=0}^M \ket{\chi_m}\|^2 = \sum_{m=0}^M \|\chi_m\|^2$. -/
theorem norm_sum_ketSector_sq (M : ℕ) (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ ^ 2 = ∑ m : Fin (M + 1), ‖χ m‖ ^ 2 :=
  norm_sum_ketSector_idx_sq (fun m ↦ m.1) Fin.val_injective χ

/-- Exact norm formula
$\|\sum_{m=0}^M \ket{\chi_m}\| = \sqrt{\sum_{m=0}^M \|\chi_m\|^2}$. -/
theorem norm_sum_ketSector_eq_sqrt (M : ℕ) (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ =
      Real.sqrt (∑ m : Fin (M + 1), ‖χ m‖ ^ 2) := by
  rw [← norm_sum_ketSector_sq M χ, Real.sqrt_sq (norm_nonneg _)]

/-- Tail deviation bound in $W_\Sigma$ via fixed-step sectorwise orthogonality:
$\|\sum_{m=0}^M (\ket{\chi^{(m)}} - \ket{\chi_m})\| \le
\frac{1}{5} \|\sum_{m=0}^M \ket{\chi_m}\|$. -/
theorem norm_sum_mkCandidateChi_sub_le (M : ℕ)
    (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1))) (hD : ∀ m, MeasurableSet (D m))
    (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖(∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)) -
        ∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ ≤
      (1 / 5 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ := by
  set χ0 : FockHilbert := ∑ m : Fin (M + 1), ketSector m.1 (χ m)
  let tailPiece : ℕ → Fin (M + 1) → FockHilbert := fun k m ↦
    ketSector (m.1 + 2 * (k + 1)) (chiTowerLp m.1 (D m) (hD m) (χ m) (k + 1))
  have hsum_tail : ∀ m : Fin (M + 1),
      mkCandidateChi m.1 (D m) (hD m) (χ m) - ketSector m.1 (χ m) =
        ∑' k : ℕ, tailPiece k m := fun m ↦ by
    have hs := summable_ketSector_chiTowerLp m.1 (D m) (hD m) (χ m)
    rw [mkCandidateChi_def, hs.tsum_eq_zero_add]
    simp [tailPiece]
  have hs_m : ∀ m : Fin (M + 1), Summable (fun k : ℕ ↦ tailPiece k m) := fun m ↦ by
    have hs := summable_ketSector_chiTowerLp m.1 (D m) (hD m) (χ m)
    rwa [← summable_nat_add_iff 1] at hs
  have hsub_eq : (∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)) - χ0 =
      ∑' k : ℕ, ∑ m : Fin (M + 1), tailPiece k m := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hsum_tail]
    exact (Summable.tsum_finsetSum (fun m _ ↦ hs_m m)).symm
  have hstep_norm : ∀ k : ℕ, ‖∑ m : Fin (M + 1), tailPiece k m‖ ≤
      (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖ := fun k ↦ by
    have hsq : ‖∑ m : Fin (M + 1), tailPiece k m‖ ^ 2 ≤
        ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖) ^ 2 := by
      have horth := norm_sum_ketSector_idx_sq (fun m : Fin (M + 1) ↦ m.1 + 2 * (k + 1))
        (fun _ _ h ↦ Fin.ext (by dsimp only at h; omega))
        (fun m ↦ chiTowerLp m.1 (D m) (hD m) (χ m) (k + 1))
      have hterm_sq : ∀ m : Fin (M + 1),
          ‖chiTowerLp m.1 (D m) (hD m) (χ m) (k + 1)‖ ^ 2 ≤
            ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ m‖ ^ 2 := fun m ↦ by
        have h1 := norm_chiTowerLp_succ_le_geom m.1 (D m) (hD m) (χ m) k
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
      calc ‖∑ m : Fin (M + 1), tailPiece k m‖ ^ 2
          = ∑ m : Fin (M + 1), ‖chiTowerLp m.1 (D m) (hD m) (χ m) (k + 1)‖ ^ 2 := horth
        _ ≤ ∑ m : Fin (M + 1), ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ m‖ ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ hterm_sq m
        _ = ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ0‖ ^ 2 := by
            rw [← Finset.mul_sum, ← norm_sum_ketSector_sq M χ]
        _ = ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hmaj : Summable (fun k : ℕ ↦ (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖χ0‖)) :=
    ((summable_geometric_two).mul_right ‖χ0‖).mul_left (1 / 10 : ℝ)
  have hs_tot : Summable (fun k : ℕ ↦ ‖∑ m : Fin (M + 1), tailPiece k m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hstep_norm k).trans_eq (by ring)) hmaj
  rw [hsub_eq]
  refine (norm_tsum_le_tsum_norm hs_tot).trans ?_
  calc ∑' k : ℕ, ‖∑ m : Fin (M + 1), tailPiece k m‖
      ≤ ∑' k : ℕ, (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖χ0‖) :=
        hs_tot.tsum_le_tsum (fun k ↦ (hstep_norm k).trans_eq (by ring)) hmaj
    _ = (1 / 10 : ℝ) * ((∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ‖χ0‖) := by
        rw [tsum_mul_left, tsum_mul_right]
    _ = (1 / 5 : ℝ) * ‖χ0‖ := by rw [tsum_geometric_two]; ring

private theorem norm_le_add_sub_norm_ap {E : Type*} [NormedAddCommGroup E] (x y : E) {r : ℝ}
    (h : ‖x - y‖ ≤ r) : ‖x‖ ≤ r + ‖y‖ := by
  calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ r + ‖y‖ := add_le_add h le_rfl

/-- Uniform norm bound in $W_\Sigma$:
$\|\sum_{m=0}^M \ket{\chi^{(m)}}\| \le \frac{6}{5} \|\sum_{m=0}^M \ket{\chi_m}\|$. -/
theorem norm_sum_mkCandidateChi_le (M : ℕ)
    (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1))) (hD : ∀ m, MeasurableSet (D m))
    (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)‖ ≤
      (6 / 5 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ := by
  have h1 := norm_le_add_sub_norm_ap
    (∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m))
    (∑ m : Fin (M + 1), ketSector m.1 (χ m))
    (norm_sum_mkCandidateChi_sub_le M D hD χ)
  linarith

private theorem thirtySix_div_twentyFive_le_constC2 : (36 / 25 : ℝ) ≤ constC2 := by
  have hC : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  have hsum := summable_decayProd hC 0
  have h01 : decayProd ((2 * Real.pi) ^ 2) 0 0 + decayProd ((2 * Real.pi) ^ 2) 0 1 ≤ constC2 := by
    rw [constC2_def, ← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ decayProd_nonneg hC 0 (k + 2))
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have he : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpow : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
    norm_num at hpow ⊢; linarith
  have hdecay1 : decayProd ((2 * Real.pi) ^ 2) 0 1 =
      (2 * Real.pi) ^ 2 * 2 * Real.exp (-4) := by
    rw [decayProd_succ, decayProd_zero, one_mul]
    congr 1
    · ring
    · congr 1; norm_num
  have hterm1 : (11 / 25 : ℝ) ≤ decayProd ((2 * Real.pi) ^ 2) 0 1 := by
    rw [hdecay1]
    have h16 : (16 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    have h32 : (32 : ℝ) ≤ (2 * Real.pi) ^ 2 * 2 := by nlinarith
    have hexp_inv : (1 / 55 : ℝ) ≤ Real.exp (-4) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 4)]
      exact he
    have hlow : (11 / 25 : ℝ) ≤ 32 * (1 / 55 : ℝ) := by norm_num
    exact hlow.trans (mul_le_mul h32 hexp_inv (by positivity) (by positivity))
  have hterm0 : (1 : ℝ) = decayProd ((2 * Real.pi) ^ 2) 0 0 := (decayProd_zero _ 0).symm
  linarith

/-- Squared `constC2` bound across $W_\Sigma$ matching Section 8,
Eq. `\label{chi_norm_bound_simult}` (`main.tex` line 2378):
$\|\sum_{m=0}^M \ket{\chi^{(m)}}\|^2 \le C_2 \|\sum_{m=0}^M \ket{\chi_m}\|^2$. -/
theorem norm_sum_mkCandidateChi_sq_le_constC2 (M : ℕ)
    (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1))) (hD : ∀ m, MeasurableSet (D m))
    (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)‖ ^ 2 ≤
      constC2 * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_mkCandidateChi_le M D hD χ) 2
  have h2 : ((6 / 5 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖) ^ 2 =
      (36 / 25 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ ^ 2 := by ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right thirtySix_div_twentyFive_le_constC2 (sq_nonneg _))

/-- Uniform Young-style bound on the off-last annihilation remainder across $W_\Sigma$:
$\|\sum_{m=0}^M \mathrm{offLastAMinusKet}\, m\, D_m\, \chi_m\| \le
\frac{1}{2} \|\sum_{m=0}^M \ket{\chi_m}\|$. -/
theorem norm_sum_offLastAMinusKet_le (M : ℕ)
    (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1))) (hD : ∀ m, MeasurableSet (D m))
    (χ : ∀ m : Fin (M + 1), SectorHilbert m.1) :
    ‖∑ m : Fin (M + 1), offLastAMinusKet m.1 (D m) (hD m) (χ m)‖ ≤
      (1 / 2 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ := by
  set χ0 : FockHilbert := ∑ m : Fin (M + 1), ketSector m.1 (χ m)
  let offPiece : ℕ → Fin (M + 1) → FockHilbert := fun k m ↦
    ketSector (m.1 + 2 * k + 1) (offLastAMinusTowerLp m.1 (D m) (hD m) (χ m) k)
  have hs_m : ∀ m : Fin (M + 1), Summable (fun k : ℕ ↦ offPiece k m) := fun m ↦
    summable_ketSector_offLastAMinusTowerLp m.1 (D m) (hD m) (χ m)
  have hoff_eq : (∑ m : Fin (M + 1), offLastAMinusKet m.1 (D m) (hD m) (χ m)) =
      ∑' k : ℕ, ∑ m : Fin (M + 1), offPiece k m := by
    simp_rw [offLastAMinusKet_def]
    exact (Summable.tsum_finsetSum (fun m _ ↦ hs_m m)).symm
  have hstep_norm : ∀ k : ℕ, ‖∑ m : Fin (M + 1), offPiece k m‖ ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖ := fun k ↦ by
    have hsq : ‖∑ m : Fin (M + 1), offPiece k m‖ ^ 2 ≤
        ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖) ^ 2 := by
      have horth := norm_sum_ketSector_idx_sq (fun m : Fin (M + 1) ↦ m.1 + 2 * k + 1)
        (fun _ _ h ↦ Fin.ext (by dsimp only at h; omega))
        (fun m ↦ offLastAMinusTowerLp m.1 (D m) (hD m) (χ m) k)
      have hterm_sq : ∀ m : Fin (M + 1),
          ‖offLastAMinusTowerLp m.1 (D m) (hD m) (χ m) k‖ ^ 2 ≤
            ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ m‖ ^ 2 := fun m ↦ by
        have h1 := norm_offLastAMinusTowerLp_le_geom m.1 (D m) (hD m) (χ m) k
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
      calc ‖∑ m : Fin (M + 1), offPiece k m‖ ^ 2
          = ∑ m : Fin (M + 1), ‖offLastAMinusTowerLp m.1 (D m) (hD m) (χ m) k‖ ^ 2 := horth
        _ ≤ ∑ m : Fin (M + 1), ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ m‖ ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ hterm_sq m
        _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 * ‖χ0‖ ^ 2 := by
            rw [← Finset.mul_sum, ← norm_sum_ketSector_sq M χ]
        _ = ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χ0‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hmaj : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖χ0‖)) :=
    ((summable_geometric_two).mul_right ‖χ0‖).mul_left (1 / 4 : ℝ)
  have hs_tot : Summable (fun k : ℕ ↦ ‖∑ m : Fin (M + 1), offPiece k m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hstep_norm k).trans_eq (by ring)) hmaj
  rw [hoff_eq]
  refine (norm_tsum_le_tsum_norm hs_tot).trans ?_
  calc ∑' k : ℕ, ‖∑ m : Fin (M + 1), offPiece k m‖
      ≤ ∑' k : ℕ, (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖χ0‖) :=
        hs_tot.tsum_le_tsum (fun k ↦ (hstep_norm k).trans_eq (by ring)) hmaj
    _ = (1 / 4 : ℝ) * ((∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ‖χ0‖) := by
        rw [tsum_mul_left, tsum_mul_right]
    _ = (1 / 2 : ℝ) * ‖χ0‖ := by rw [tsum_geometric_two]; ring

/-- Exact `aOpFockKet` identification on single candidate states:
`aOpFockKet (mkCandidateChi m D hD χm) hU = aOpCandidateKet m D hD χm hMinus hPlus`. -/
theorem aOpFockKet_mkCandidateChi {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) {χm : SectorHilbert m} (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume)
    (hU : inDomainU (mkCandidateChi m D hD χm)) :
    aOpFockKet (mkCandidateChi m D hD χm) hU =
      aOpCandidateKet m D hD χm hMinus hPlus := by
  apply lp.ext; funext s; apply Lp.ext
  exact (coeFn_aOpFockKet (mkCandidateChi m D hD χm) hU s).trans
    (aOpFockFn_mkCandidateChi_ae m D hD χm hMinus hPlus s)

/-! ### 2. Master Adjoint Pairing Bound and Erratum Counterexamples -/

/-- Master Section 8 pairing inequality for $\phi \in \mathrm{Dom}(\hat H_\mathrm{I}^*)$ against
any finite sum of candidate states $\psi \in W_\Sigma$. -/
theorem norm_sum_inner_adjoint_candidate_le {φ : FockHilbert}
    (hφ : φ ∈ diracInteractionOp.adjoint.domain) (M : ℕ)
    (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1))) (hD : ∀ m, MeasurableSet (D m))
    (hFD : ∀ m, setF (m.1 + 1) ⊆ D m) (χ : ∀ m : Fin (M + 1), SectorHilbert m.1)
    (hMinus : ∀ m, aMinusBaseMemLp m.1 (χ m))
    (hPlus : ∀ m, MemLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))) 2 volume) :
    ‖∑ m : Fin (M + 1),
        (inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
          inner ℂ φ (ketSector (m.1 + 1)
            ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))))))‖ ≤
      ((6 / 5 : ℝ) * ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ + (1 / 2 : ℝ) * ‖φ‖) *
        Real.sqrt (∑ m : Fin (M + 1), ‖χ m‖ ^ 2) := by
  let ψ := ∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)
  let offSum := ∑ m : Fin (M + 1), offLastAMinusKet m.1 (D m) (hD m) (χ m)
  let candSum := ∑ m : Fin (M + 1),
    aOpCandidateKet m.1 (D m) (hD m) (χ m) (hMinus m) (hPlus m)
  have hm_dom : ∀ m : Fin (M + 1),
      mkCandidateChi m.1 (D m) (hD m) (χ m) ∈ diracInteractionOp.domain := fun m ↦
    (mem_diracInteractionOp_domain_iff _).mpr
      (inDomainH_mkCandidateChi (hD m) (hFD m) (hMinus m) (hPlus m))
  let x_m : Fin (M + 1) → diracInteractionOp.domain := fun m ↦
    ⟨mkCandidateChi m.1 (D m) (hD m) (χ m), hm_dom m⟩
  have hψ_dom : ψ ∈ diracInteractionOp.domain := by
    rw [mem_diracInteractionOp_domain_iff]
    exact inDomainH_finset_sum Finset.univ _ fun m _ ↦
      inDomainH_mkCandidateChi (hD m) (hFD m) (hMinus m) (hPlus m)
  have hsum_dom : (⟨ψ, hψ_dom⟩ : diracInteractionOp.domain) = ∑ m : Fin (M + 1), x_m m := by
    apply Subtype.ext
    change ψ = (∑ m : Fin (M + 1), x_m m : diracInteractionOp.domain).1
    rw [Submodule.coe_sum]
  have hop_eq : diracInteractionOp ⟨ψ, hψ_dom⟩ = candSum := by
    rw [hsum_dom]
    change diracInteractionOp.toFun (∑ m : Fin (M + 1), x_m m) = candSum
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change diracInteractionOp (x_m m) = _
    rw [diracInteractionOp_apply]
    exact aOpFockKet_mkCandidateChi (hD m) (hMinus m) (hPlus m) _
  have hadj :=
    (diracInteractionOp.adjoint_isFormalAdjoint dense_domain_diracInteractionOp)
      ⟨φ, hφ⟩ ⟨ψ, hψ_dom⟩
  change inner ℂ (diracInteractionOp.adjoint ⟨φ, hφ⟩) ψ =
    inner ℂ φ (diracInteractionOp ⟨ψ, hψ_dom⟩) at hadj
  rw [hop_eq] at hadj
  have hsplit_cand : candSum =
      (∑ m : Fin (M + 1),
        (aMinusBaseKet m.1 (χ m) (hMinus m) +
          ketSector (m.1 + 1)
            ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m)))))) +
        offSum := by
    dsimp [candSum, offSum]
    simp_rw [aOpCandidateKet_def, Finset.sum_add_distrib]
  have hinner_id :
      (∑ m : Fin (M + 1),
        (inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
          inner ℂ φ (ketSector (m.1 + 1)
            ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))))))) =
      inner ℂ (diracInteractionOp.adjoint ⟨φ, hφ⟩) ψ - inner ℂ φ offSum := by
    rw [hsplit_cand, inner_add_right] at hadj
    have hsum_r : inner ℂ φ (∑ m : Fin (M + 1),
          (aMinusBaseKet m.1 (χ m) (hMinus m) +
            ketSector (m.1 + 1)
              ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m)))))) =
        ∑ m : Fin (M + 1),
          (inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
            inner ℂ φ (ketSector (m.1 + 1)
              ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m)))))) := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun m _ ↦ inner_add_right _ _ _
    rw [hsum_r] at hadj
    exact eq_sub_of_add_eq hadj.symm
  rw [hinner_id, ← norm_sum_ketSector_eq_sqrt M χ]
  calc ‖inner ℂ (diracInteractionOp.adjoint ⟨φ, hφ⟩) ψ - inner ℂ φ offSum‖
      ≤ ‖inner ℂ (diracInteractionOp.adjoint ⟨φ, hφ⟩) ψ‖ + ‖inner ℂ φ offSum‖ :=
        norm_sub_le _ _
    _ ≤ ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ * ‖ψ‖ + ‖φ‖ * ‖offSum‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ *
          ((6 / 5 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖) +
          ‖φ‖ * ((1 / 2 : ℝ) * ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (norm_sum_mkCandidateChi_le M D hD χ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_sum_offLastAMinusKet_le M D hD χ) (norm_nonneg _))
    _ = ((6 / 5 : ℝ) * ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ + (1 / 2 : ℝ) * ‖φ‖) *
          ‖∑ m : Fin (M + 1), ketSector m.1 (χ m)‖ := by ring

/-- Helper constructing a unit-norm smooth compactly supported base sector state `χm` satisfying all
`candidateSetW` conditions on `repairedSetD m R'`. -/
theorem exists_unit_norm_smooth_candidate_base (m : ℕ) :
    ∃ (χm : SectorHilbert m) (f : ConfigSpace m → ℂ) (R : ℝ),
      0 < R ∧ ‖χm‖ = 1 ∧ Continuous f ∧ HasCompactSupport f ∧
      (χm : ConfigSpace m → ℂ) =ᵐ[volume] f ∧
      (∀ x : ConfigSpace m, (∃ j : Fin m, R ≤ ‖x.1 j‖) → f x = 0) ∧
      aMinusBaseMemLp m χm ∧
      ∀ R' : ℝ, Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m)) ≤ R' →
        MemLp ((repairedSetD m R' ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume := by
  let S : Set (ConfigSpace m) := ballBox m 1 ×ˢ ball3 1
  have hS_meas : MeasurableSet S := (measurableSet_ballBox m 1).prod (measurableSet_ball3 1)
  have hS_fin : (volume : Measure (ConfigSpace m)) S ≠ ⊤ := by
    have hsub : ballBox m 1 ⊆ Metric.ball (0 : PhotonMomenta m) 1 := by
      intro k hk; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      exact (mem_ballBox_iff m 1 k).mp hk
    rw [Measure.volume_eq_prod, Measure.prod_prod, ball3_def]
    exact (ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)
      measure_ball_lt_top).ne
  have hS_pos : 0 < (volume : Measure (ConfigSpace m)) S := by
    have ho1 : IsOpen (ballBox m 1) := by
      have : ballBox m 1 = Set.pi Set.univ fun _ : Fin m ↦ Metric.ball (0 : Vec3) 1 := by
        ext k; simp [mem_ballBox_iff]
      rw [this]
      exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
    have hopen : IsOpen S := ho1.prod (by rw [ball3_def]; exact Metric.isOpen_ball)
    have hne : S.Nonempty := ⟨(fun _ ↦ 0, 0),
      (mem_ballBox_iff m 1 _).mpr fun _ ↦ by simp [zero_lt_one],
      (mem_ball3_iff 1 0).mpr (by simp [zero_lt_one])⟩
    exact (hopen.measure_ne_zero volume hne).bot_lt
  let g₀ : SectorHilbert m := indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
  have hg₀_nz : g₀ ≠ 0 := by
    intro h0
    have hnorm : ‖g₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      MeasureTheory.measureReal_def] at hnorm
    simp only [ENNReal.toReal_ofNat] at hnorm
    have hfin_pos : 0 < ((volume : Measure (ConfigSpace m)) S).toReal :=
      ENNReal.toReal_pos hS_pos.ne' hS_fin
    exact (Real.rpow_pos_of_pos hfin_pos (1 / 2 : ℝ)).ne' hnorm
  let g : SectorHilbert m := (‖g₀‖⁻¹ : ℂ) • g₀
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg₀_nz)]
  obtain ⟨f₀, R, hR, hf₀_cd, hf₀_cs, hf₀_van, hf₀_lp, hf₀_approx⟩ :=
    exists_contDiff_hasCompactSupport_sectorHilbert_approx m g (by norm_num : (0 : ℝ) < 1 / 2)
  let χ₀ : SectorHilbert m := hf₀_lp.toLp f₀
  have hχ₀_pos : 0 < ‖χ₀‖ := by
    have h := norm_add_le χ₀ (g - χ₀)
    rw [add_sub_cancel, norm_sub_rev] at h
    have : ‖χ₀ - g‖ < 1 / 2 := hf₀_approx
    linarith [hg_norm]
  let c : ℝ := ‖χ₀‖⁻¹
  let f : ConfigSpace m → ℂ := (c : ℂ) • f₀
  let χm : SectorHilbert m := (c : ℂ) • χ₀
  have hχm_norm : ‖χm‖ = 1 := by
    change ‖(c : ℂ) • χ₀‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ hχ₀_pos.ne'
  have hf_cont : Continuous f := continuous_const.smul hf₀_cd.continuous
  have hf_cs : HasCompactSupport f := hf₀_cs.smul_left
  have hχm_ae : (χm : ConfigSpace m → ℂ) =ᵐ[volume] f := by
    filter_upwards [Lp.coeFn_smul (c : ℂ) χ₀, MemLp.coeFn_toLp hf₀_lp] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    rfl
  have hf_van : ∀ x : ConfigSpace m, (∃ j : Fin m, R ≤ ‖x.1 j‖) → f x = 0 := fun x hx ↦ by
    simp [f, hf₀_van x hx]
  have hMinus : aMinusBaseMemLp m χm := by
    cases m with
    | zero => rw [aMinusBaseMemLp_zero]; trivial
    | succ m' =>
      rw [aMinusBaseMemLp_succ]
      exact (memLp_aMinusSector_of_continuous_hasCompactSupport hf_cont hf_cs).ae_eq
        (aMinusSector_congr_ae hχm_ae.symm)
  have hPlus : ∀ R' : ℝ, Real.exp (Real.exp (m + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m)) ≤ R' →
      MemLp ((repairedSetD m R' ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume := by
    intro R' hR'
    have h1 := (aPlusSector_congr_ae hχm_ae).indicator (s := repairedSetD m R' ×ˢ Set.univ)
    have hpt := indicator_repairedSetD_aPlusSector_eq_ballBox hR hR' hf_van
    rw [← repairedSetD_def] at hpt
    have h2 := (aPlusSector_congr_ae hχm_ae.symm).indicator (s := ballBox (m + 1) R' ×ˢ Set.univ)
    exact (memLp_indicator_ballBox_aPlusSector m R' χm).ae_eq
      ((h1.trans ((EventuallyEq.of_eq hpt).trans h2)).symm)
  exact ⟨χm, f, R, hR, hχm_norm, hf_cont, hf_cs, hχm_ae, hf_van, hMinus, hPlus⟩

/-- **Counterexample for Section 8 Erratum** (`main.tex` lines 2390–2405, `arXiv:2311.12870v4`):
there exists a genuine vector $\psi = \sum_{m=0}^M \ket{\chi^{(m)}} \in W_\Sigma \subseteq
\mathrm{Dom}(\hat H_\mathrm{I})$ (with $M = 3$ and unit-norm base sectors $\|\chi_m\| = 1$)
for which $\|\psi\| < \sum_{m=0}^M \|\chi_m\|$. -/
theorem exists_sum_base_norm_gt_norm_sum_mkCandidateChi :
    ∃ (M : ℕ) (D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1)))
      (hD : ∀ m, MeasurableSet (D m)) (χ : ∀ m : Fin (M + 1), SectorHilbert m.1),
      (∀ m, setF (m.1 + 1) ⊆ D m) ∧ (∀ m, symmetrizeSet (D m) = D m) ∧
      (∀ m, aMinusBaseMemLp m.1 (χ m)) ∧
      (∀ m, MemLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))) 2 volume) ∧
      ‖∑ m : Fin (M + 1), mkCandidateChi m.1 (D m) (hD m) (χ m)‖ <
        ∑ m : Fin (M + 1), ‖χ m‖ := by
  have hbase : ∀ m : Fin 4, ∃ (χm : SectorHilbert m.1) (D : Set (PhotonMomenta (m.1 + 1)))
      (hD : MeasurableSet D), setF (m.1 + 1) ⊆ D ∧ symmetrizeSet D = D ∧
      aMinusBaseMemLp m.1 χm ∧
      MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m.1 χm)) 2 volume ∧ ‖χm‖ = 1 := by
    intro m
    obtain ⟨χm, _, R, _, hnorm, _, _, _, _, hMinus, hPlus⟩ :=
      exists_unit_norm_smooth_candidate_base m.1
    let R' := Real.exp (Real.exp (m.1 + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * m.1))
    exact ⟨χm, repairedSetD m.1 R', measurableSet_repairedSetD m.1 R',
      setF_subset_repairedSetD m.1 R', symmetrizeSet_repairedSetD m.1 R',
      hMinus, hPlus R' le_rfl, hnorm⟩
  choose χ D hD hFD hSym hMinus hPlus hnorm using hbase
  refine ⟨3, D, hD, χ, hFD, hSym, hMinus, hPlus, ?_⟩
  have hsum_norm : ∑ m : Fin 4, ‖χ m‖ = 4 := by
    simp [hnorm]
  have hket_norm : ‖∑ m : Fin 4, ketSector m.1 (χ m)‖ = 2 := by
    rw [norm_sum_ketSector_eq_sqrt]
    have hsq : ∑ m : Fin 4, ‖χ m‖ ^ 2 = 4 := by simp [hnorm]
    rw [hsq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpsi_le : ‖∑ m : Fin 4, mkCandidateChi m.1 (D m) (hD m) (χ m)‖ ≤ (12 / 5 : ℝ) := by
    calc ‖∑ m : Fin 4, mkCandidateChi m.1 (D m) (hD m) (χ m)‖
        ≤ (6 / 5 : ℝ) * ‖∑ m : Fin 4, ketSector m.1 (χ m)‖ :=
          norm_sum_mkCandidateChi_le 3 D hD χ
      _ = 12 / 5 := by rw [hket_norm]; norm_num
  rw [hsum_norm]
  linarith

/-- **Counterexample for Section 7 Erratum** (`main.tex` lines 1812–1832, `\label{braket_bound_v1}`,
`arXiv:2311.12870v4`): without taking `Finset.univ.sup i` over the shell coordinates, the
unit-shell upper bound for the symmetric cutoff $\hat A^{R+}_1$ (`r = 1 / R`, $R \ge 11$) fails at
fixed coordinate index `l = 0` (`m = 1`, `i = ![0, 10]`). -/
theorem not_norm_shellPiece_aPlusSector_sq_le_at_index {R : ℝ} (hR : 11 ≤ R) :
    ∃ (g : SectorHilbert 1) (i : Fin 2 → ℕ) (l : Fin 2),
      2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * (2 * (i l : ℝ) + 1) * ‖g‖ ^ 2 <
        ‖shellPiece 2 i (cutoffAPlusLp 1 (1 / R) R g)‖ ^ 2 := by
  let S : Set (ConfigSpace 1) := {k : PhotonMomenta 1 | k 0 ∈ shellIoo3 (1 / 2) 1} ×ˢ ball3 1
  have hS_meas : MeasurableSet S :=
    ((measurable_pi_apply (0 : Fin 1)) (measurableSet_shellIoo3 (1 / 2) 1)).prod
      (measurableSet_ball3 1)
  have hS_sub : S ⊆ ballBox 1 1 ×ˢ ball3 1 := fun ⟨k, p⟩ ⟨hk, hp⟩ ↦ by
    have hk0 : k 0 ∈ shellIoo3 (1 / 2) 1 := hk
    rw [mem_shellIoo3_iff] at hk0
    refine ⟨(mem_ballBox_iff 1 1 k).mpr fun j ↦ ?_, hp⟩
    fin_cases j
    simpa using hk0.2
  have hS_fin : (volume : Measure (ConfigSpace 1)) S ≠ ⊤ := by
    have hsub : ballBox 1 1 ⊆ Metric.ball (0 : PhotonMomenta 1) 1 := fun k hk ↦ by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      exact (mem_ballBox_iff 1 1 k).mp hk
    have htop : (volume : Measure (ConfigSpace 1)) (ballBox 1 1 ×ˢ ball3 1) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, ball3_def]
      exact ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)
        measure_ball_lt_top
    exact (lt_of_le_of_lt (measure_mono hS_sub) htop).ne
  let g : SectorHilbert 1 := indicatorConstLp 2 hS_meas hS_fin (1 : ℂ)
  have hg_pos : 0 < ‖g‖ ^ 2 := by
    have hpos_m : 0 < (volume : Measure (ConfigSpace 1)) S := by
      have heqShell : {k : PhotonMomenta 1 | k 0 ∈ shellIoo3 (1 / 2 : ℝ) 1} =
          {k : PhotonMomenta 1 | k 0 ∈ (fun v : Vec3 ↦ ‖v‖) ⁻¹' Ioo (1 / 2) 1} := by
        ext k; simp [mem_shellIoo3_iff]
      have ho1 : IsOpen {k : PhotonMomenta 1 | k 0 ∈ shellIoo3 (1 / 2 : ℝ) 1} := by
        rw [heqShell]
        exact (isOpen_Ioo.preimage continuous_norm).preimage (continuous_apply 0)
      have hoS : IsOpen S := by
        simpa [S, ball3_def] using ho1.prod Metric.isOpen_ball
      let v₀ : Vec3 := (3 / 4 : ℝ) • EuclideanSpace.single 0 1
      have hv₀ : ‖v₀‖ = 3 / 4 := by
        simp [v₀, norm_smul, PiLp.norm_single]
      have hne : S.Nonempty := ⟨(fun _ ↦ v₀, 0),
        ⟨by change v₀ ∈ shellIoo3 (1 / 2) 1; rw [mem_shellIoo3_iff, hv₀]; norm_num,
          by rw [mem_ball3_iff, norm_zero]; norm_num⟩⟩
      exact (hoS.measure_ne_zero volume hne).bot_lt
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      MeasureTheory.measureReal_def, ENNReal.toReal_ofNat]
    have hm : 0 < ((volume : Measure (ConfigSpace 1)) S).toReal :=
      ENNReal.toReal_pos hpos_m.ne' hS_fin
    exact pow_pos (Real.rpow_pos_of_pos hm _) 2
  let i : Fin 2 → ℕ := ![0, 10]
  refine ⟨g, i, 0, ?_⟩
  have hnorm_ge :
      (21 * Real.pi) * ‖g‖ ^ 2 ≤ ‖shellPiece 2 i (cutoffAPlusLp 1 (1 / R) R g)‖ ^ 2 := by
    have hae_g : (g : ConfigSpace 1 → ℂ) =ᵐ[volume] S.indicator 1 := indicatorConstLp_coeFn
    have hle_piece : (∫⁻ y : ConfigSpace 2,
        ENNReal.ofReal (‖(shellBox 2 i ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusTerm 1 1 (S.indicator 1)) y‖ ^ 2)) ≤
        ENNReal.ofReal (‖shellPiece 2 i (cutoffAPlusLp 1 (1 / R) R g)‖ ^ 2) := by
      rw [← lintegral_enorm_sq_eq_ofReal_norm_sq_ap (shellPiece 2 i (cutoffAPlusLp 1 (1 / R) R g))]
      refine lintegral_mono_ae ?_
      filter_upwards [coeFn_shellPiece 2 i (cutoffAPlusLp 1 (1 / R) R g),
        coeFn_cutoffAPlusLp 1 (1 / R) R g,
        aPlusTerm_congr_ae (0 : Fin 2) hae_g,
        aPlusTerm_congr_ae (1 : Fin 2) hae_g] with y hy_sh hy_cut hy_t0 hy_t1
      rw [hy_sh]
      by_cases hy : y ∈ shellBox 2 i ×ˢ (Set.univ : Set Vec3)
      · by_cases hy_ann : y.1 ∈ annulusBox 2 (1 / R) R
        · have hy_ann_prod : y ∈ annulusBox 2 (1 / R) R ×ˢ (Set.univ : Set Vec3) :=
            ⟨hy_ann, trivial⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hy_cut, cutoffAPlusFn_apply,
            Set.indicator_of_mem hy_ann_prod, aPlusSector_apply, Fin.sum_univ_two, hy_t0, hy_t1]
          have hre0 : 0 ≤ (aPlusTerm 1 0 (S.indicator (1 : ConfigSpace 1 → ℂ)) y).re := by
            by_cases hmem : (removeCoord 0 y.1, y.2 + y.1 0) ∈ S
            · rw [aPlusTerm_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
                Complex.ofReal_re]
              positivity
            · simp [aPlusTerm_apply, Set.indicator_of_notMem hmem]
          have him0 : (aPlusTerm 1 0 (S.indicator (1 : ConfigSpace 1 → ℂ)) y).im = 0 := by
            by_cases hmem : (removeCoord 0 y.1, y.2 + y.1 0) ∈ S <;>
              simp [aPlusTerm_apply, hmem]
          have hre1 : 0 ≤ (aPlusTerm 1 1 (S.indicator (1 : ConfigSpace 1 → ℂ)) y).re := by
            by_cases hmem : (removeCoord 1 y.1, y.2 + y.1 1) ∈ S
            · rw [aPlusTerm_apply, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
                Complex.ofReal_re]
              positivity
            · simp [aPlusTerm_apply, Set.indicator_of_notMem hmem]
          have him1 : (aPlusTerm 1 1 (S.indicator (1 : ConfigSpace 1 → ℂ)) y).im = 0 := by
            by_cases hmem : (removeCoord 1 y.1, y.2 + y.1 1) ∈ S <;>
              simp [aPlusTerm_apply, hmem]
          rw [enorm_sq_eq_ofReal_ap]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, him0, him1, add_zero, mul_zero]
          nlinarith
        · have hnotS : (removeCoord 1 y.1, y.2 + y.1 1) ∉ S := by
            intro hmem
            apply hy_ann
            rw [mem_annulusBox_iff]
            intro j
            fin_cases j
            · have hk0 : y.1 0 ∈ shellIoo3 (1 / 2) 1 := by
                have hrem : removeCoord (1 : Fin 2) y.1 0 = y.1 0 := by
                  rw [removeCoord_apply]; rfl
                simpa [hrem] using hmem.1
              rw [mem_shellIoo3_iff] at hk0
              change ‖y.1 0‖ < R ∧ 1 / R ≤ ‖y.1 0‖
              have h1R : (1 / R : ℝ) ≤ 1 / 2 := by
                rw [one_div, one_div, inv_le_inv₀ (by linarith) (by norm_num)]; linarith
              exact ⟨hk0.2.trans_le (by linarith), h1R.trans hk0.1.le⟩
            · have hk1 := (mem_unitShell3_iff 10 _).mp ((mem_shellBox_iff 2 i y.1).mp hy.1 1)
              change ‖y.1 1‖ < R ∧ 1 / R ≤ ‖y.1 1‖
              have h1R : (1 / R : ℝ) ≤ 10 := by
                have : (1 / R : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              exact ⟨by push_cast at hk1; linarith [hk1.1],
                h1R.trans (by push_cast at hk1; exact hk1.2)⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, aPlusTerm_apply,
            Set.indicator_of_notMem hnotS, mul_zero, norm_zero, zero_pow two_ne_zero,
            ENNReal.ofReal_zero]
          exact zero_le
      · simp [Set.indicator_of_notMem hy]
    have hlow_int : ENNReal.ofReal (21 * Real.pi * ‖g‖ ^ 2) ≤
        ∫⁻ y : ConfigSpace 2,
          ENNReal.ofReal (‖(shellBox 2 i ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusTerm 1 1 (S.indicator 1)) y‖ ^ 2) := by
      have hasm : AEStronglyMeasurable (S.indicator (1 : ConfigSpace 1 → ℂ)) volume :=
        aestronglyMeasurable_const.indicator hS_meas
      rw [lintegral_norm_sq_indicator_aPlusTerm (1 : Fin 2) (measurableSet_shellBox 2 i) hasm]
      have hterm_ge : ∀ x : ConfigSpace 1,
          ENNReal.ofReal (21 * Real.pi) *
            ENNReal.ofReal ‖S.indicator (1 : ConfigSpace 1 → ℂ) x‖ ^ 2 ≤
          ENNReal.ofReal ((((1 : ℕ) : ℝ) + 1)⁻¹ *
              ‖S.indicator (1 : ConfigSpace 1 → ℂ) x‖ ^ 2) *
            ∫⁻ q : Vec3, {q : Vec3 | insertCoord (1 : Fin 2) q x.1 ∈ shellBox 2 i}.indicator
              (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q := fun x ↦ by
        by_cases hx : x ∈ S
        · have hsub_q : shellIoo3 (10 : ℝ) 11 ⊆
              {q : Vec3 | insertCoord (1 : Fin 2) q x.1 ∈ shellBox 2 i} := by
            intro q hq
            rw [mem_shellIoo3_iff] at hq
            rw [Set.mem_ofPred_eq, mem_shellBox_iff]
            intro j
            fin_cases j
            · have hrem : insertCoord (1 : Fin 2) q x.1 0 = x.1 0 := by
                rw [show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl,
                  insertCoord_apply_succAbove]
              have hi0 : i 0 = 0 := rfl
              have hx0 : x.1 0 ∈ shellIoo3 (1 / 2) 1 := hx.1
              rw [mem_shellIoo3_iff] at hx0
              change insertCoord (1 : Fin 2) q x.1 0 ∈ unitShell3 (i 0)
              rw [hrem, hi0, mem_unitShell3_iff]
              exact ⟨by push_cast; linarith [hx0.2], by push_cast; linarith [hx0.1]⟩
            · have hself : insertCoord (1 : Fin 2) q x.1 1 = q :=
                insertCoord_apply_self (1 : Fin 2) q x.1
              have hi1 : i 1 = 10 := rfl
              change insertCoord (1 : Fin 2) q x.1 1 ∈ unitShell3 (i 1)
              rw [hself, mem_unitShell3_iff, hi1]
              exact ⟨by push_cast; linarith [hq.2], by push_cast; linarith [hq.1]⟩
          have hq_int : ENNReal.ofReal (42 * Real.pi) ≤
              ∫⁻ q : Vec3, {q : Vec3 | insertCoord (1 : Fin 2) q x.1 ∈ shellBox 2 i}.indicator
                (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q := by
            have h1 := lintegral_indicator_inv_norm_eq (measurableSet_shellIoo3 (10 : ℝ) 11)
              (integrableOn_inv_norm_shellIoo3 10 11)
            have h2 := integral_shellIoo3_inv_norm (a := 10) (b := 11) (by norm_num) (by norm_num)
            have hval : 2 * Real.pi * (11 ^ 2 - 10 ^ 2 : ℝ) = 42 * Real.pi := by ring
            rw [hval] at h2
            rw [h2] at h1
            rw [← h1]
            exact lintegral_mono (Set.indicator_le_indicator_of_subset hsub_q fun _ ↦ zero_le)
          rw [Set.indicator_of_mem hx, Pi.one_apply, norm_one, one_pow, mul_one,
            ENNReal.ofReal_one, one_pow, mul_one]
          have hpi_eq : ENNReal.ofReal (21 * Real.pi) =
              ENNReal.ofReal ((((1 : ℕ) : ℝ) + 1)⁻¹) * ENNReal.ofReal (42 * Real.pi) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; norm_num; ring
          rw [hpi_eq]
          exact mul_le_mul_of_nonneg_left hq_int zero_le
        · simp [hx]
      refine le_trans ?_ (lintegral_mono hterm_ge)
      have hm_ind : AEMeasurable
          (fun a : ConfigSpace 1 ↦ ENNReal.ofReal ‖S.indicator (1 : ConfigSpace 1 → ℂ) a‖ ^ 2)
          volume :=
        ((ENNReal.measurable_ofReal.comp
          (measurable_norm.comp (measurable_const.indicator hS_meas))).pow_const 2).aemeasurable
      rw [lintegral_const_mul'' _ hm_ind]
      have hnorm_eq : (∫⁻ x : ConfigSpace 1,
          ENNReal.ofReal ‖S.indicator (1 : ConfigSpace 1 → ℂ) x‖ ^ 2) =
          ENNReal.ofReal (‖g‖ ^ 2) := by
        rw [← lintegral_enorm_sq_eq_ofReal_norm_sq_ap g]
        refine lintegral_congr_ae (hae_g.mono fun x hx ↦ ?_)
        dsimp only; rw [hx, enorm_sq_eq_ofReal_ap, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hnorm_eq, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hcomp := hlow_int.trans hle_piece
    rwa [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcomp
  have hi0 : i 0 = 0 := rfl
  have h1 : 2 * Real.pi * ((1 + 1 : ℕ) : ℝ) * (2 * (i 0 : ℝ) + 1) * ‖g‖ ^ 2 =
      (4 * Real.pi) * ‖g‖ ^ 2 := by
    rw [hi0]; push_cast; ring
  rw [h1]
  have hlt : 4 * Real.pi * ‖g‖ ^ 2 < 21 * Real.pi * ‖g‖ ^ 2 := by nlinarith [Real.pi_pos]
  exact hlt.trans_le hnorm_ge

end Papers.arxiv_2311_12870
end
end
