module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v2),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.CompactBanach

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Reversals for Banach's Theorem on Compact Metric Spaces

This module proves the $[0, 1]$ and $2^{\mathbb{N}}$ reversals and the four-way equivalence of
Theorem 6.8 from Section 6 of Jeffry L. Hirst and Carl Mummert,
*Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v2`), together with concrete
satisfaction and refutation witnesses on `TypeStructure.full` and `TypeStructure.continuous`.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 eval_app eval_val eval_here eval_v1 v1)
open ExpArith (exp2 exp2_pos exp2_mono exp2_add exp2_succ_eq_two_mul subM add_one_le_iff
  lt_add_one_iff)

section Helpers

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem app_nat1 {M : TypeStructure} {op : M.carrier (.base ⇒ .base)}
    {f : M.natCarrier → M.natCarrier} (h : ∀ a, M.app op (M.ofNat a) = M.ofNat (f a))
    (x : M.carrier .base) : M.app op x = M.ofNat (f (M.toNat x)) := by
  conv_lhs => rw [← M.ofNat_toNat x, h]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.carrier .base) [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

end Helpers

/-! ### 4. Reversals on $[0, 1]$ and $2^{\mathbb{N}}$ and Theorem 6.8 -/

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

/-- Reversal on $[0, 1]$ (`main.tex` Theorem 6.8, `(3) → (1)`): $(\mathsf{B}_{[0,1]})$ implies
Kleene's $(\exists^2)$ over $\mathsf{RCA}_0^\omega$ via $f(x) = g(x) = x / 2$ and
$x_n = \frac{1}{2} + \frac{1}{2^{n+2}} \to \frac{1}{2}$. -/
theorem modelsExists2_of_banachCompact_unitInterval {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hB : ModelsBanachCompact (unitIntervalCSMS hRCA)) : M.ModelsExists2 := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨B, hB_spec⟩ := hB
  let X := unitIntervalCSMS hRCA
  let halfOp := halfUnitInterval hC hA
  let idMod := combI hC .base
  have hHalf_map : X.IsMap X halfOp :=
    (X.isMap_iff X).mpr ⟨(X.mapsPoints_iff X).mpr fun x hx ↦ isPoint_halfUnitInterval hRCA hx,
      (X.respectsPointEq_iff X).mpr fun x y hx hy hxy ↦
        (unitIntervalCSMS_pointEq_halfUnitInterval_iff hRCA hx hy).mpr hxy⟩
  have hHalf_inj : X.IsInj X halfOp :=
    (X.isInj_iff X).mpr ⟨hHalf_map, fun x y hx hy hxy ↦
      (unitIntervalCSMS_pointEq_halfUnitInterval_iff hRCA hx hy).mp hxy⟩
  have hHalf_mod : X.IsModulusUniformCont X halfOp idMod :=
    (X.isModulusUniformCont_iff X).mpr fun k x y hx hy hxy ↦ by
      have hk : M.evalNat1 idMod k = k := by
        simp only [idMod, M.evalNat1_def, app_combI, M.toNat_ofNat]
      exact unitIntervalCSMS_distLtPow2_halfUnitInterval hRCA hx hy (hk ▸ hxy)
  obtain ⟨hH_bij, hH_disj⟩ :=
    hB_spec halfOp halfOp idMod hHalf_inj hHalf_inj hHalf_mod hHalf_mod
  obtain ⟨hH_inj, hH_surj0⟩ := (X.isBij_iff X).mp hH_bij
  have hH_map : X.IsMap X (M.app (M.app (M.app B halfOp) halfOp) idMod) :=
    ((X.isInj_iff X).mp hH_inj).1
  have hH_pt := (X.mapsPoints_iff X).mp ((X.isMap_iff X).mp hH_map).1
  have hH_res := (X.respectsPointEq_iff X).mp ((X.isMap_iff X).mp hH_map).2
  have hH_surj := ((X.isSurj_iff X).mp hH_surj0).2
  set H := M.app (M.app (M.app B halfOp) halfOp) idMod
  -- `H(1/2) =_X 1`
  obtain ⟨x₁, hx₁, hHx₁⟩ := hH_surj (unitIntervalOne hRCA) (isPoint_unitIntervalOne hRCA)
  have hx₁_eq_half : X.PointEq (M.app halfOp (unitIntervalOne hRCA)) x₁ := by
    rcases hH_disj x₁ hx₁ with hfx₁ | hgx₁
    · exfalso; exact not_pointEq_halfUnitInterval_unitIntervalOne hRCA hx₁
        (X.pointEq_trans (isPoint_halfUnitInterval hRCA hx₁) (hH_pt x₁ hx₁)
          (isPoint_unitIntervalOne hRCA)
          (X.pointEq_symm (hH_pt x₁ hx₁) (isPoint_halfUnitInterval hRCA hx₁) hfx₁) hHx₁)
    · exact X.pointEq_trans (isPoint_halfUnitInterval hRCA (isPoint_unitIntervalOne hRCA))
        (isPoint_halfUnitInterval hRCA (hH_pt x₁ hx₁)) hx₁
        ((unitIntervalCSMS_pointEq_halfUnitInterval_iff hRCA (isPoint_unitIntervalOne hRCA)
          (hH_pt x₁ hx₁)).mpr
          (X.pointEq_symm (hH_pt x₁ hx₁) (isPoint_unitIntervalOne hRCA) hHx₁)) hgx₁
  have hhalf_one : M.app halfOp (unitIntervalOne hRCA) = unitIntervalHalf hRCA := by
    have h1_in : X.InBase (qMake 1 0) := by
      rw [show X.InBase _ ↔ _ from unitIntervalCSMS_inBase_iff hRCA, qNum_qMake hI0, qDen_qMake hI0,
        zero_add]
    have hhalf_in : X.InBase (qMake 1 1) := by
      rw [show X.InBase _ ↔ _ from unitIntervalCSMS_inBase_iff hRCA, qNum_qMake hI0, qDen_qMake hI0]
      exact le_self_add
    refine M.ext_evalNat1 fun k ↦ ?_
    rw [evalNat1_app_halfUnitInterval hC hA hQF hI0, unitIntervalOne_def, unitIntervalPointOfQ_def,
      X.evalNat1_ofBase_of_inBase hC hA h1_in, unitIntervalHalf_def, unitIntervalPointOfQ_def,
      X.evalNat1_ofBase_of_inBase hC hA hhalf_in, qNum_qMake hI0, qDen_qMake hI0, zero_add, mul_one,
      show subM (2 : M.natCarrier) 1 = 1 from
        (ExpArith.subM_eq_iff (by rw [← one_add_one_eq_two]; exact le_self_add)).mpr
          one_add_one_eq_two]
  have hH_half : X.PointEq (M.app H (unitIntervalHalf hRCA)) (unitIntervalOne hRCA) := by
    rw [← hhalf_one]
    exact X.pointEq_trans (hH_pt _ (hhalf_one.symm ▸ isPoint_unitIntervalHalf hRCA))
      (hH_pt x₁ hx₁) (isPoint_unitIntervalOne hRCA)
      (hH_res _ x₁ (hhalf_one.symm ▸ isPoint_unitIntervalHalf hRCA) hx₁ hx₁_eq_half) hHx₁
  -- Sequence `P(n) = 1/2 + 1/2^{n+2}`
  let qSeq : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.app (.val (opMPair hC hA))
      (.app (.app (.val (opAdd hA)) (.app (.val (opExp2 hA))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1))))) (.val (M.ofNat 1))))
      (.app (.app (.val (opSub hC hA)) (.app (.val (opExp2 hA))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 2))))) (.val (M.ofNat 1)))).compile
  let P : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| .app (.val (X.ofBaseOp hC hA)) (.app (.val qSeq) .here)).compile
  have hqSeq_ev (n : M.natCarrier) :
      M.evalNat1 qSeq n = qMake (exp2 (n + 1) + 1) (subM (exp2 (n + 2)) 1) := by
    simp only [qSeq, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
      app_opExp2, app_opSub hC hA hQF, toNat_app_opMPair hC hA hQF, qMake_def]
  have hP_app (n : M.natCarrier) :
      M.app P (M.ofNat n) = X.ofBase hC hA (qMake (exp2 (n + 1) + 1) (subM (exp2 (n + 2)) 1)) := by
    simp only [P, compile_lam, eval_app, eval_val, eval_here, app_base_b qSeq, hqSeq_ev,
      CodedCSMS.app_ofBaseOp, M.toNat_ofNat]
  have hqn_in (n : M.natCarrier) :
      X.InBase (qMake (exp2 (n + 1) + 1) (subM (exp2 (n + 2)) 1)) := by
    rw [show X.InBase _ ↔ _ from unitIntervalCSMS_inBase_iff hRCA, qNum_qMake hI0, qDen_qMake hI0,
      ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (exp2_pos _))),
      show n + 2 = (n + 1) + 1 by ring, exp2_succ_eq_two_mul (n + 1), two_mul]
    exact add_le_add le_rfl (one_le_of_ne_zero (ne_of_gt (exp2_pos (n + 1))))
  have hP_pt (n : M.natCarrier) : X.IsPoint (M.app P (M.ofNat n)) := by
    rw [hP_app]; exact X.isPoint_ofBase hC hA _
  -- `P(n) → 1/2`
  have hP_tend : X.TendstoMetric P (unitIntervalHalf hRCA) := by
    rw [X.tendstoMetric_iff]; intro m; refine ⟨m + 2, fun n hn ↦ ?_⟩
    rw [hP_app, X.distLtPow2_iff]; refine ⟨n, ?_⟩
    have hhalf_in : X.InBase (qMake 1 1) := by
      rw [show X.InBase _ ↔ _ from unitIntervalCSMS_inBase_iff hRCA, qNum_qMake hI0, qDen_qMake hI0]
      exact le_self_add
    have hd_eq : X.dNum (X.ofBase hC hA (qMake (exp2 (n + 1) + 1) (subM (exp2 (n + 2)) 1)))
        (unitIntervalHalf hRCA) n = 2 := by
      rw [X.dNum_def, X.evalNat1_ofBase_of_inBase hC hA (hqn_in n), unitIntervalHalf_def,
        unitIntervalPointOfQ_def, X.evalNat1_ofBase_of_inBase hC hA hhalf_in,
        unitIntervalCSMS_u_eq hRCA, qNum_qMake hI0, qNum_qMake hI0, qDen_qMake hI0, qDen_qMake hI0,
        ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (exp2_pos _))),
        one_add_one_eq_two, one_mul,
        show (exp2 (n + 1) + 1) * 2 = 2 + exp2 (n + 2) by
          rw [show n + 2 = (n + 1) + 1 by ring, exp2_succ_eq_two_mul (n + 1)]; ring,
        ExpArith.add_subM_cancel_right, ExpArith.subM_eq_zero_of_le le_add_self, add_zero,
        show exp2 (n + 2) * 2 = exp2 (n + 3) by
          rw [show n + 3 = (n + 2) + 1 by ring, exp2_succ_eq_two_mul (n + 2)]; ring]
      exact (ExpArith.divM_eq_and_modM_eq (q := 2) (r := 0) (by ring) (exp2_pos (n + 3))).1
    rw [hd_eq]
    have hm5 : (2 + 8) * exp2 m < exp2 (m + 5) := by
      have h32 : exp2 (m + 5) = 32 * exp2 m := by
        rw [show m + 5 = ((((m + 1) + 1) + 1) + 1) + 1 by ring]
        simp only [exp2_succ_eq_two_mul]; ring
      rw [h32, show (2 : M.natCarrier) + 8 = 10 by ring]
      exact mul_lt_mul_of_pos_right
        (by rw [show (32 : M.natCarrier) = 10 + 21 + 1 by ring]
            exact lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)) (exp2_pos m)
    exact lt_of_lt_of_le hm5 (exp2_mono (by
      have h1 := add_le_add_left hn 3; rwa [show m + 2 + 3 = m + 5 by ring] at h1))
  have hdiv_ge {A D Q : M.natCarrier} (hD : 0 < D) (h : D * Q ≤ A) : Q ≤ ExpArith.divM A D := by
    by_contra hlt
    have hdiv := ExpArith.mul_divM_add_modM hI0 hD (a := A)
    have hrem := ExpArith.modM_lt hI0 hD (a := A)
    have hbad : A < D * Q := calc
      A = D * ExpArith.divM A D + ExpArith.modM A D := hdiv.symm
      _ < D * ExpArith.divM A D + D := add_lt_add_right hrem _
      _ = D * (ExpArith.divM A D + 1) := by ring
      _ ≤ D * Q := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr (not_le.mp hlt)) zero_le
    exact not_lt_of_ge h hbad
  have hnot_ran (n : M.natCarrier) (z : M.carrier (.base ⇒ .base)) (hz : X.IsPoint z) :
      ¬ X.PointEq (M.app halfOp z) (M.app P (M.ofNat n)) := by
    intro hpeq
    obtain ⟨k, hk⟩ := (X.distLtPow2_iff).mp (((X.pointEq_iff).mp hpeq) (n + 3))
    have hkn : n + 2 ≤ k := by
      by_contra hlt
      have hk_le : k + 3 ≤ n + 4 := by
        have h1 := lt_add_one_iff.mp (by
          rw [show (n + 1) + 1 = n + 2 by ring]; exact not_le.mp hlt)
        exact (add_le_add_left h1 3).trans_eq (by ring)
      have h8 : exp2 (n + 6) ≤ (X.dNum (M.app halfOp z) (M.app P (M.ofNat n)) k + 8) *
          exp2 (n + 3) := by
        have he6 : exp2 (n + 6) = 8 * exp2 (n + 3) := by
          rw [show n + 6 = (((n + 3) + 1) + 1) + 1 by ring]
          simp only [exp2_succ_eq_two_mul]; ring
        rw [he6]; exact mul_le_mul_of_nonneg_right le_add_self zero_le
      exact not_lt_of_ge (le_trans (exp2_mono (le_trans hk_le
        (by rw [show n + 6 = (n + 4) + 2 by ring]; exact le_self_add))) h8) hk
    obtain ⟨d, hd⟩ := exists_add_of_le hkn
    set q := M.evalNat1 z (k + 3)
    have hq_le : qNum q ≤ qDen q :=
      (unitIntervalCSMS_inBase_iff hRCA).mp (((X.isPoint_iff).mp hz).1 (k + 3))
    have hd_ge : exp2 (d + 2) ≤ X.dNum (M.app halfOp z) (M.app P (M.ofNat n)) k := by
      rw [hP_app, X.dNum_def, evalNat1_app_halfUnitInterval hC hA hQF hI0,
        X.evalNat1_ofBase_of_inBase hC hA (hqn_in n), unitIntervalCSMS_u_eq hRCA,
        qNum_qMake hI0, qNum_qMake hI0, qDen_qMake hI0, qDen_qMake hI0,
        ExpArith.subM_add_cancel
          (one_le_of_ne_zero (ne_of_gt (mul_pos ExpArith.two_pos (qDen_pos q)))),
        ExpArith.subM_add_cancel (one_le_of_ne_zero (ne_of_gt (exp2_pos _)))]
      set A := qNum q * exp2 (n + 2)
      set B := (exp2 (n + 1) + 1) * (2 * qDen q)
      have hAB : A + 2 * qDen q ≤ B := by
        have hB_eq : B = qDen q * exp2 (n + 2) + 2 * qDen q := by
          dsimp only [B]
          rw [show n + 2 = (n + 1) + 1 by ring, exp2_succ_eq_two_mul (n + 1)]; ring
        rw [hB_eq]; exact add_le_add_left (mul_le_mul_of_nonneg_right hq_le zero_le) _
      have hsub : 2 * qDen q ≤ subM A B + subM B A := by
        refine le_trans ?_ le_add_self
        by_contra hlt
        have h1 := add_lt_add_right (not_le.mp hlt) A
        rw [add_comm A _, ExpArith.subM_add_cancel (le_trans le_self_add hAB)] at h1
        exact not_le_of_gt h1 hAB
      refine hdiv_ge (mul_pos (mul_pos ExpArith.two_pos (qDen_pos q)) (exp2_pos _)) ?_
      have hk3 : 2 * exp2 (n + 2) * exp2 (d + 2) = exp2 (k + 3) := by
        rw [hd, show n + 2 + d + 3 = ((n + 2) + (d + 2)) + 1 by ring,
          exp2_succ_eq_two_mul ((n + 2) + (d + 2)), exp2_add (n + 2) (d + 2)]; ring
      calc (2 * qDen q * exp2 (n + 2)) * exp2 (d + 2)
          = (2 * exp2 (n + 2) * exp2 (d + 2)) * qDen q := by ring
        _ = exp2 (k + 3) * qDen q := by rw [hk3]
        _ ≤ exp2 (k + 3) * (2 * qDen q) :=
          mul_le_mul_of_nonneg_left (by rw [two_mul]; exact le_self_add) zero_le
        _ ≤ exp2 (k + 3) * (subM A B + subM B A) := mul_le_mul_of_nonneg_left hsub zero_le
    have hbad : exp2 (k + 3) ≤
        (X.dNum (M.app halfOp z) (M.app P (M.ofNat n)) k + 8) * exp2 (n + 3) := calc
      exp2 (k + 3) = exp2 ((d + 2) + (n + 3)) := by
        rw [hd, show n + 2 + d + 3 = (d + 2) + (n + 3) by ring]
      _ = exp2 (d + 2) * exp2 (n + 3) := exp2_add _ _
      _ ≤ (X.dNum (M.app halfOp z) (M.app P (M.ofNat n)) k + 8) * exp2 (n + 3) :=
        mul_le_mul_of_nonneg_right (le_trans hd_ge le_self_add) zero_le
    exact not_lt_of_ge hbad hk
  have hnot_dist1 (z : M.carrier (.base ⇒ .base)) (hz : X.IsPoint z) :
      ¬ X.DistLtPow2 (M.app halfOp z) (unitIntervalOne hRCA) 1 := by
    intro hd
    obtain ⟨k, hk⟩ := (X.distLtPow2_iff).mp hd
    set q := M.evalNat1 z (k + 3)
    have hq_le : qNum q ≤ qDen q :=
      (unitIntervalCSMS_inBase_iff hRCA).mp (((X.isPoint_iff).mp hz).1 (k + 3))
    have h1_in : X.InBase (qMake 1 0) := by
      rw [show X.InBase _ ↔ _ from unitIntervalCSMS_inBase_iff hRCA, qNum_qMake hI0, qDen_qMake hI0,
        zero_add]
    have hd_ge : exp2 (k + 2) ≤ X.dNum (M.app halfOp z) (unitIntervalOne hRCA) k := by
      rw [X.dNum_def, evalNat1_app_halfUnitInterval hC hA hQF hI0, unitIntervalOne_def,
        unitIntervalPointOfQ_def, X.evalNat1_ofBase_of_inBase hC hA h1_in,
        unitIntervalCSMS_u_eq hRCA, qNum_qMake hI0, qNum_qMake hI0, qDen_qMake hI0, qDen_qMake hI0,
        zero_add, mul_one, one_mul,
        ExpArith.subM_add_cancel
          (one_le_of_ne_zero (ne_of_gt (mul_pos ExpArith.two_pos (qDen_pos q))))]
      have hAB : qNum q + qDen q ≤ 2 * qDen q := by
        rw [two_mul]; exact add_le_add_left hq_le _
      have hsub : qDen q ≤ subM (qNum q) (2 * qDen q) + subM (2 * qDen q) (qNum q) := by
        refine le_trans ?_ le_add_self
        by_contra hlt
        have h1 := add_lt_add_right (not_le.mp hlt) (qNum q)
        rw [add_comm (qNum q) _, ExpArith.subM_add_cancel (le_trans le_self_add hAB)] at h1
        exact not_le_of_gt h1 hAB
      refine hdiv_ge (mul_pos (mul_pos ExpArith.two_pos (qDen_pos q)) zero_lt_one) ?_
      calc (2 * qDen q * 1) * exp2 (k + 2)
          = exp2 (k + 3) * qDen q := by
            rw [show k + 3 = (k + 2) + 1 by ring, exp2_succ_eq_two_mul (k + 2)]; ring
        _ ≤ exp2 (k + 3) * (subM (qNum q) (2 * qDen q) + subM (2 * qDen q) (qNum q)) :=
          mul_le_mul_of_nonneg_left hsub zero_le
    exact not_lt_of_ge (by
      rw [show k + 3 = (k + 2) + 1 by ring, exp2_succ_eq_two_mul (k + 2), ExpArith.exp2_one,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans hd_ge le_self_add) zero_le) hk
  refine X.modelsExists2_of_not_isSeqCont hRCA hH_map fun hSeq ↦ ?_
  obtain ⟨N, hN⟩ := ((X.isSeqCont_iff X).mp hSeq).2.2 P (unitIntervalHalf hRCA) hP_pt
    (isPoint_unitIntervalHalf hRCA) hP_tend 3
  have hH_PN : X.PointEq (M.app H (M.app P (M.ofNat N))) (M.app halfOp (M.app P (M.ofNat N))) :=
    (hH_disj _ (hP_pt N)).resolve_right (hnot_ran N _ (hH_pt _ (hP_pt N)))
  have h21_3 : (2 : M.natCarrier) + 1 = 3 := by ring
  have hd_2 : X.DistLtPow2 (M.app halfOp (M.app P (M.ofNat N)))
      (M.app H (unitIntervalHalf hRCA)) 2 :=
    X.distLtPow2_triangle (isPoint_halfUnitInterval hRCA (hP_pt N)) (hH_pt _ (hP_pt N))
      (hH_pt _ (isPoint_unitIntervalHalf hRCA))
      (X.distLtPow2_symm (hH_pt _ (hP_pt N)) (isPoint_halfUnitInterval hRCA (hP_pt N))
        (h21_3.symm ▸ (X.pointEq_iff).mp hH_PN 3)) (h21_3.symm ▸ hN N le_rfl)
  have h11_2 : (1 : M.natCarrier) + 1 = 2 := one_add_one_eq_two
  exact hnot_dist1 _ (hP_pt N)
    (X.distLtPow2_triangle (isPoint_halfUnitInterval hRCA (hP_pt N))
      (hH_pt _ (isPoint_unitIntervalHalf hRCA))
      (isPoint_unitIntervalOne hRCA)
      (h11_2.symm ▸ hd_2)
      (h11_2.symm ▸ (X.pointEq_iff).mp hH_half 2))

/-- Reversal on Cantor space $2^{\mathbb{N}}$ (`main.tex` Theorem 6.8, `(4) → (1)`):
$(\mathsf{B}_{2^{\mathbb{N}}})$ implies Kleene's $(\exists^2)$ over $\mathsf{RCA}_0^\omega$ via the
zero-padding injection $P_{\mathrm{pad}}(x)(2m) = x(m)$, $P_{\mathrm{pad}}(x)(2m + 1) = 0$ and the
approximating sequence $\sigma_n = (10)^n 11 0^\omega \to (10)^\omega$. -/
theorem modelsExists2_of_banachCompact_cantor {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hB : ModelsBanachCompact (cantorCSMS hRCA)) : M.ModelsExists2 := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨B, hB_spec⟩ := hB
  let X := cantorCSMS hRCA
  let rawPad : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.app (.app (.val (opIte01 hC hA))
      (.app (.val (opMod2 hC hA)) .here)) (.val (M.ofNat 0)))
      (.app v1 (.app (.val (opDiv2 hC hA)) .here))).compile
  have hrawPad_ev (b : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
      M.evalNat1 (M.app rawPad b) n =
        if ExpArith.modM n 2 = 0 then M.evalNat1 b (ExpArith.divM n 2) else 0 := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [rawPad, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_nat1 (fun a ↦ ofNat_toNat_eq _ _ (evalNat1_opMod2 hC hA hQF a)),
      app_nat1 (fun a ↦ ofNat_toNat_eq _ _ (evalNat1_opDiv2 hC hA hQF a)),
      app_base_b b, app_opIte01_b, M.toNat_ofNat]
  have hrawPad_bin (b : M.carrier (.base ⇒ .base)) (hb : M.IsBinSeq b) :
      M.IsBinSeq (M.app rawPad b) := fun n ↦ by
    rw [hrawPad_ev]; split_ifs <;> [exact hb _; exact zero_le]
  let padOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| .app (.val (toCantorPoint hC hA))
      (.app (.val rawPad) (.app (.val (fromCantorPoint hC hA)) .here))).compile
  have hpad_app (p : M.carrier (.base ⇒ .base)) :
      M.app padOp p = M.app (toCantorPoint hC hA)
        (M.app rawPad (M.app (fromCantorPoint hC hA) p)) := by
    simp only [padOp, compile_lam, eval_app, eval_val, eval_here]
  let h₂ : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 2))).compile
  have hh₂_ev (k : M.natCarrier) : M.evalNat1 h₂ k = k + 2 := by
    simp only [h₂, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
      M.toNat_ofNat]
  have hpad_pt (p : M.carrier (.base ⇒ .base)) : X.IsPoint (M.app padOp p) := by
    rw [hpad_app]; exact isPoint_toCantorPoint hRCA _
  have hpad_map : X.MapsPoints X padOp :=
    (X.mapsPoints_iff X).mpr fun p _ ↦ hpad_pt p
  have hpad_mod : X.IsModulusUniformCont X padOp h₂ :=
    (X.isModulusUniformCont_iff X).mpr fun k p q hp hq hpq ↦ by
      rw [hh₂_ev] at hpq
      set bp := M.app (fromCantorPoint hC hA) p; set bq := M.app (fromCantorPoint hC hA) q
      have hbp := isBinSeq_fromCantorPoint hC hA hQF hI0 p
      have hbq := isBinSeq_fromCantorPoint hC hA hQF hI0 q
      have htp := toCantorPoint_fromCantorPoint_pointEq hRCA hp
      have htq := toCantorPoint_fromCantorPoint_pointEq hRCA hq
      have hk12 : (k + 1) + 1 = k + 2 := by ring
      have hd_mid : X.DistLtPow2 (M.app (toCantorPoint hC hA) bp) q (k + 1) :=
        X.distLtPow2_triangle (isPoint_toCantorPoint hRCA bp) hp hq
          (hk12.symm ▸ (X.pointEq_iff).mp htp (k + 2)) (hk12.symm ▸ hpq)
      have hd_pq : X.DistLtPow2 (M.app (toCantorPoint hC hA) bp)
          (M.app (toCantorPoint hC hA) bq) k :=
        X.distLtPow2_triangle (isPoint_toCantorPoint hRCA bp) hq (isPoint_toCantorPoint hRCA bq)
          hd_mid (X.distLtPow2_symm (isPoint_toCantorPoint hRCA bq) hq
            ((X.pointEq_iff).mp htq (k + 1)))
      have hagree := (cantorCSMS_distLtPow2_toCantorPoint_iff hRCA hbp hbq k).mp hd_pq
      rw [hpad_app, hpad_app, cantorCSMS_distLtPow2_toCantorPoint_iff hRCA
        (hrawPad_bin bp hbp) (hrawPad_bin bq hbq) k]
      intro i hik; rw [hrawPad_ev, hrawPad_ev]
      split_ifs with hm
      · exact hagree _ (lt_of_le_of_lt (ExpArith.divM_le hI0 ExpArith.two_pos) hik)
      · rfl
  have hpad_inj : X.IsInj X padOp := by
    refine (X.isInj_iff X).mpr ⟨(hpad_mod.isCont hpad_map).isMap, fun p q hp hq hpq ↦ ?_⟩
    set bp := M.app (fromCantorPoint hC hA) p; set bq := M.app (fromCantorPoint hC hA) q
    have hbp := isBinSeq_fromCantorPoint hC hA hQF hI0 p
    have hbq := isBinSeq_fromCantorPoint hC hA hQF hI0 q
    rw [hpad_app, hpad_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA
      (hrawPad_bin bp hbp) (hrawPad_bin bq hbq)] at hpq
    have hb_eq : bp = bq := M.ext_evalNat1 fun m ↦ by
      have hev := congrArg (fun s ↦ M.evalNat1 s (2 * m)) hpq
      have hdm := ExpArith.divM_eq_and_modM_eq (a := 2 * m) (b := 2) (q := m) (r := 0)
        (by ring) ExpArith.two_pos
      simpa only [hrawPad_ev, ite_eq_left hdm.2, hdm.1] using hev
    exact X.pointEq_trans hp (isPoint_toCantorPoint hRCA bp) hq
      (X.pointEq_symm (isPoint_toCantorPoint hRCA bp) hp
        (toCantorPoint_fromCantorPoint_pointEq hRCA hp))
      (hb_eq ▸ toCantorPoint_fromCantorPoint_pointEq hRCA hq)
  obtain ⟨hH_bij, hH_disj⟩ :=
    hB_spec padOp padOp h₂ hpad_inj hpad_inj hpad_mod hpad_mod
  obtain ⟨hH_inj, hH_surj0⟩ := (X.isBij_iff X).mp hH_bij
  have hH_map := ((X.isInj_iff X).mp hH_inj).1
  have hH_pt := (X.mapsPoints_iff X).mp ((X.isMap_iff X).mp hH_map).1
  have hH_res := (X.respectsPointEq_iff X).mp ((X.isMap_iff X).mp hH_map).2
  have hH_surj := ((X.isSurj_iff X).mp hH_surj0).2
  set H := M.app (M.app (M.app B padOp) padOp) h₂
  have hodd_mod (n : M.natCarrier) : ExpArith.modM (2 * n + 1) 2 = 1 :=
    (ExpArith.divM_eq_and_modM_eq (q := n) (r := 1) rfl
      (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)).2
  -- No point with bit `1` at an odd index `2 * n + 1` is in `ran(padOp)`
  have hnot_pad {s : M.carrier (.base ⇒ .base)} (hs : M.IsBinSeq s) (n : M.natCarrier)
      (hbit : M.evalNat1 s (2 * n + 1) = 1) (z : M.carrier (.base ⇒ .base)) :
      ¬ X.PointEq (M.app padOp z) (M.app (toCantorPoint hC hA) s) := by
    intro hpeq
    have hb := isBinSeq_fromCantorPoint hC hA hQF hI0 z
    rw [hpad_app, cantorCSMS_pointEq_toCantorPoint_iff hRCA (hrawPad_bin _ hb) hs] at hpeq
    have hev := congrArg (fun u ↦ M.evalNat1 u (2 * n + 1)) hpeq
    have hodd_ne : ExpArith.modM (2 * n + 1) 2 ≠ 0 := by rw [hodd_mod n]; exact one_ne_zero
    rw [hrawPad_ev, ite_eq_right hodd_ne, hbit] at hev
    exact zero_ne_one hev
  -- `H(padOp(1^ω)) =_X 1^ω`
  let onePt := cantorOnePoint hC hA
  let oSeq := M.app (combK hC .base .base) (M.ofNat 1)
  have hoSeq_bin : M.IsBinSeq oSeq := fun _ ↦ by
    simp only [oSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]; exact le_rfl
  obtain ⟨x₁, hx₁, hHx₁⟩ := hH_surj onePt (isPoint_cantorOnePoint hRCA)
  have hx₁_eq : X.PointEq (M.app padOp onePt) x₁ := by
    rcases hH_disj x₁ hx₁ with hfx₁ | hgx₁
    · exfalso
      refine hnot_pad hoSeq_bin 0 (by simp [oSeq, M.evalNat1_def]) x₁ ?_
      dsimp only [onePt] at hHx₁
      rw [cantorOnePoint_def, cantorConstPoint_def] at hHx₁
      exact X.pointEq_trans (hpad_pt x₁) (hH_pt x₁ hx₁) (isPoint_toCantorPoint hRCA oSeq)
        (X.pointEq_symm (hH_pt x₁ hx₁) (hpad_pt x₁) hfx₁) hHx₁
    · exact X.pointEq_trans (hpad_pt onePt) (hpad_pt (M.app H x₁)) hx₁
        (((X.respectsPointEq_iff X).mp (hpad_mod.isCont hpad_map).respectsPointEq) _ _
          (isPoint_cantorOnePoint hRCA) (hH_pt x₁ hx₁)
          (X.pointEq_symm (hH_pt x₁ hx₁) (isPoint_cantorOnePoint hRCA) hHx₁)) hgx₁
  have hH_lim : X.PointEq (M.app H (M.app padOp onePt)) onePt :=
    X.pointEq_trans (hH_pt _ (hpad_pt onePt)) (hH_pt x₁ hx₁) (isPoint_cantorOnePoint hRCA)
      (hH_res _ x₁ (hpad_pt onePt) hx₁ hx₁_eq) hHx₁
  -- `rawSigma n i = 1` if `i ≤ 2*n+1 ∧ (i = 2*n+1 ∨ modM i 2 = 0)`, else `0`
  let rawSigma : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      let twoN1 := .app (.app (.val (opAdd hA))
        (.app (.app (.val (opMul hA)) (.val (M.ofNat 2))) v1)) (.val (M.ofNat 1))
      .app (.app (.val (opAnd01 hC hA)) (.app (.app (.val (opLeInd hA)) .here) twoN1))
        (.app (.app (.val (opOr01 hC hA)) (.app (.app (.val (opEqInd hA)) .here) twoN1))
          (.app (.val (opNot01 hC hA)) (.app (.val (opMod2 hC hA)) .here)))).compile
  have hrawSigma_ev (n i : M.natCarrier) :
      M.evalNat1 (M.app rawSigma (M.ofNat n)) i =
        if i ≤ 2 * n + 1 ∧ (i = 2 * n + 1 ∨ ExpArith.modM i 2 = 0) then 1 else 0 := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [rawSigma, compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_opMul, app_opAdd,
      app_nat1 (fun a ↦ ofNat_toNat_eq _ _ (evalNat1_opMod2 hC hA hQF a)),
      app_opLeInd_b, app_opNot01_b, M.toNat_ofNat]
    set a := if i ≤ 2 * n + 1 then (1 : M.natCarrier) else 0
    set e := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat (2 * n + 1)))
    set m0 := if ExpArith.modM i 2 = 0 then (1 : M.natCarrier) else 0
    set b := M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat e)) (M.ofNat m0))
    rw [show M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat (2 * n + 1)) = M.ofNat e from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (opOr01 hC hA) (M.ofNat e)) (M.ofNat m0) = M.ofNat b from
        (M.ofNat_toNat _).symm]
    have he_iff : e ≠ 0 ↔ i = 2 * n + 1 :=
      (⟨eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩ :
        e ≠ 0 ↔ e = 1).trans (eval_opEqInd_eq_one_iff hA _ _)
    have hb_iff : b ≠ 0 ↔ i = 2 * n + 1 ∨ ExpArith.modM i 2 = 0 := by
      rw [show (b ≠ 0) ↔ b = 1 from
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opOr01_le hC hA e m0), fun h1 ↦ h1 ▸ one_ne_zero⟩,
        toNat_app_opOr01_eq_one_iff]
      exact or_congr he_iff (by dsimp only [m0]; split_ifs with hm <;> simp [hm])
    have hand := toNat_app_opAnd01_eq_one_iff hC hA a b
    have hle := toNat_app_opAnd01_le hC hA a b
    by_cases hc : i ≤ 2 * n + 1 ∧ (i = 2 * n + 1 ∨ ExpArith.modM i 2 = 0)
    · rw [ite_eq_left hc]; exact hand.mpr ⟨by dsimp [a]; rw [ite_eq_left hc.1]; exact one_ne_zero,
        hb_iff.mpr hc.2⟩
    · rw [ite_eq_right hc]
      refine eq_zero_of_le_one_of_ne_one hle (mt hand.mp fun ⟨ha, hb⟩ ↦ hc ⟨?_, hb_iff.mp hb⟩)
      by_contra hni; dsimp [a] at ha; rw [ite_eq_right hni] at ha; exact ha rfl
  have hrawSigma_bin (n : M.natCarrier) : M.IsBinSeq (M.app rawSigma (M.ofNat n)) := fun i ↦ by
    rw [hrawSigma_ev]; split_ifs <;> simp [zero_le]
  let P : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| .app (.val (toCantorPoint hC hA)) (.app (.val rawSigma) .here)).compile
  have hP_app (n : M.natCarrier) :
      M.app P (M.ofNat n) = M.app (toCantorPoint hC hA) (M.app rawSigma (M.ofNat n)) := by
    simp only [P, compile_lam, eval_app, eval_val, eval_here]
  have hP_pt (n : M.natCarrier) : X.IsPoint (M.app P (M.ofNat n)) := by
    rw [hP_app]; exact isPoint_toCantorPoint hRCA _
  have hpad_one_eq : M.app padOp onePt =
      M.app (toCantorPoint hC hA) (M.app rawPad oSeq) := by
    rw [hpad_app]
    congr 2
    dsimp only [onePt, oSeq]
    rw [cantorOnePoint_def, cantorConstPoint_def]
    exact fromCantorPoint_toCantorPoint hRCA hoSeq_bin
  have hP_tend : X.TendstoMetric P (M.app padOp onePt) := by
    rw [X.tendstoMetric_iff]; intro m; refine ⟨m, fun n hmn ↦ ?_⟩
    rw [hP_app, hpad_one_eq, cantorCSMS_distLtPow2_toCantorPoint_iff hRCA (hrawSigma_bin n)
      (hrawPad_bin oSeq hoSeq_bin) m]
    intro i him
    have hi_lt : i < 2 * n + 1 := lt_of_lt_of_le him
      (le_trans hmn (le_trans (by rw [two_mul]; exact le_self_add) le_self_add))
    rw [hrawSigma_ev, hrawPad_ev]
    have hne : i ≠ 2 * n + 1 := ne_of_lt hi_lt
    by_cases hm0 : ExpArith.modM i 2 = 0
    · rw [ite_eq_left ⟨le_of_lt hi_lt, Or.inr hm0⟩, ite_eq_left hm0]
      simp only [oSeq, M.evalNat1_def, app_combK, M.toNat_ofNat]
    · rw [ite_eq_right (fun ⟨_, h⟩ ↦ h.elim hne hm0), ite_eq_right hm0]
  refine X.modelsExists2_of_not_isSeqCont hRCA hH_map fun hSeq ↦ ?_
  obtain ⟨N, hN⟩ := ((X.isSeqCont_iff X).mp hSeq).2.2 P (M.app padOp onePt) hP_pt
    (hpad_pt onePt) hP_tend 4
  have hH_PN : X.PointEq (M.app H (M.app P (M.ofNat N))) (M.app padOp (M.app P (M.ofNat N))) :=
    (hH_disj _ (hP_pt N)).resolve_right fun hg ↦
      hnot_pad (hrawSigma_bin N) N
        (by rw [hrawSigma_ev, ite_eq_left ⟨le_rfl, Or.inl rfl⟩]) _ (hP_app N ▸ hg)
  have hd_pad_one : X.DistLtPow2 (M.app padOp (M.app P (M.ofNat N))) onePt 2 := by
    have h31_4 : (3 : M.natCarrier) + 1 = 4 := by ring
    have hd3 : X.DistLtPow2 (M.app padOp (M.app P (M.ofNat N)))
        (M.app H (M.app padOp onePt)) 3 :=
      X.distLtPow2_triangle (hpad_pt (M.app P (M.ofNat N))) (hH_pt _ (hP_pt N))
        (hH_pt _ (hpad_pt onePt))
        (X.distLtPow2_symm (hH_pt _ (hP_pt N)) (hpad_pt (M.app P (M.ofNat N)))
          (h31_4.symm ▸ (X.pointEq_iff).mp hH_PN 4)) (h31_4.symm ▸ hN N le_rfl)
    have h21_3 : (2 : M.natCarrier) + 1 = 3 := by ring
    exact X.distLtPow2_triangle (hpad_pt (M.app P (M.ofNat N)))
      (hH_pt _ (hpad_pt onePt)) (isPoint_cantorOnePoint hRCA)
      (h21_3.symm ▸ hd3) (h21_3.symm ▸ (X.pointEq_iff).mp hH_lim 3)
  dsimp only [onePt] at hd_pad_one
  rw [hpad_app, cantorOnePoint_def, cantorConstPoint_def,
    cantorCSMS_distLtPow2_toCantorPoint_iff hRCA
      (hrawPad_bin _ (isBinSeq_fromCantorPoint hC hA hQF hI0 _)) hoSeq_bin 2] at hd_pad_one
  have h12 : (1 : M.natCarrier) < 2 := by
    rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  have hev1 := hd_pad_one 1 h12
  have hm1_ne : ExpArith.modM (1 : M.natCarrier) 2 ≠ 0 := by
    rw [(ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by ring) h12).2]
    exact one_ne_zero
  rw [hrawPad_ev, ite_eq_right hm1_ne] at hev1
  simp only [oSeq, M.evalNat1_def, app_combK, M.toNat_ofNat] at hev1
  exact zero_ne_one hev1

/-- **Theorem 6.8**: over $\mathsf{RCA}_0^\omega$, the following are
equivalent:
1. Kleene's $(\exists^2)$;
2. for every compact coded complete separable metric space $X$, $(\mathsf{B}_X)$;
3. $(\mathsf{B}_{[0,1]})$;
4. $(\mathsf{B}_{2^{\mathbb{N}}})$. -/
theorem modelsExists2_tfae_banachCompact {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∀ X : CodedCSMS M, X.IsCompact → ModelsBanachCompact X,
      ModelsBanachCompact (unitIntervalCSMS hRCA),
      ModelsBanachCompact (cantorCSMS hRCA)] := by
  tfae_have 1 → 2 := fun hEx X hCmp ↦ modelsBanachCompact_of_modelsExists2 hRCA hEx hCmp
  tfae_have 2 → 3 := fun hall ↦ hall (unitIntervalCSMS hRCA) (isCompact_unitIntervalCSMS hRCA)
  tfae_have 3 → 1 := modelsExists2_of_banachCompact_unitInterval hRCA
  tfae_have 2 → 4 := fun hall ↦ hall (cantorCSMS hRCA) (isCompact_cantorCSMS hRCA)
  tfae_have 4 → 1 := modelsExists2_of_banachCompact_cantor hRCA
  tfae_finish

/-- Concrete witness: the full model `TypeStructure.full` satisfies $(\mathsf{B}_X)$ on every
compact coded complete separable metric space $X$. -/
theorem modelsBanachCompact_full {X : CodedCSMS TypeStructure.full} (hCmp : X.IsCompact) :
    ModelsBanachCompact X :=
  modelsBanachCompact_of_modelsExists2 TypeStructure.isRCA0Omega_full
    TypeStructure.isACA0Omega_full.2.1 hCmp

/-- Concrete separation witness: the continuous model `TypeStructure.continuous` refutes
$(\mathsf{B}_{[0,1]})$. -/
theorem not_modelsBanachCompact_unitInterval_continuous :
    ¬ ModelsBanachCompact (unitIntervalCSMS TypeStructure.continuous_isRCA0Omega) :=
  fun hB ↦ TypeStructure.continuous_not_modelsExists2
    (modelsExists2_of_banachCompact_unitInterval TypeStructure.continuous_isRCA0Omega hB)

/-- Concrete separation witness: the continuous model `TypeStructure.continuous` refutes
$(\mathsf{B}_{2^{\mathbb{N}}})$. -/
theorem not_modelsBanachCompact_cantor_continuous :
    ¬ ModelsBanachCompact (cantorCSMS TypeStructure.continuous_isRCA0Omega) :=
  fun hB ↦ TypeStructure.continuous_not_modelsExists2
    (modelsExists2_of_banachCompact_cantor TypeStructure.continuous_isRCA0Omega hB)

end Papers.arxiv_2303_05355
