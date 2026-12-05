module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
public import Papers.arxiv_2303_00209.Badness
public import Papers.arxiv_2303_00209.BadnessLevels
public import Papers.arxiv_2303_00209.SupportProj
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Repaired Loewner Badness Decomposition (Replacing Literal Lemma 5.3)

As established by the counterexample `lemma_ipbound_counterexample` in `MainTheorem.lean`, the
literal statement of Lemma 5.3 (`lemma:ipbound`, `main.tex:868-871`) is false because the truncation
step (`eq:trunc`, `main.tex:837`) resets register `B` to `Diag P^{τ^{(t)}}_{B|w}` independently of
the quantum state `V`.

This module provides a clean, completely rigorous operator-level replacement: a family of PSD
matrices `R^{(t)}_{w, β} = loewnerBadness bp M ℓ r P t ht w β : Matrix V V ℂ` tracked in Loewner
order across every truncation and channel-evolution substep (`loewnerBadness_invariants`):

* **(I0)** `(R^{(t)}_{w, β}).PosSemidef`, and `R^{(t)}_{w, β} = 0` for `β > t`.
* **(I1)** `σ^{(t)}_{V|w} ≤ 2^{-n} · ∑_β 2^β · R^{(t)}_{w, β}`.
* **(I2)** `∑_w Tr[R^{(t)}_{w, β}] ≤ (1 + 2^{-r})^t · 2^{-k β} · C(t, β)`.
* **(I3)** `τ^{(t)}_{V|w} ≤ ∑_β R^{(t)}_{w, β} ≤ (1 - 2^{-r})^{-3t} · τ^{(t)}_{V|w}`.

These invariants yield the exact stated bound of Lemma 4.5 (`lemma:main`) and Theorem 4.1
(`thm:main`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section LoewnerDecomposition

variable {X A V W : Type*}

/-- Repaired **Loewner badness decomposition** `R^{(t)}_{w, β} : Matrix V V ℂ` replacing literal
Lemma 5.3 (`lemma:ipbound`). -/
noncomputable def loewnerBadness [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) (M : A → X → ℝ) (ℓ r : ℝ) (P : X → ℝ) :
    (t : ℕ) → t ≤ T → BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ
  | 0, _, w, β => if β.val = 0 then margVOfW (initialState X q m) w else 0
  | t + 1, ht, w, β =>
      let ht' := Nat.le_of_succ_le ht
      let τt := truncTau bp M ℓ r t ht'
      let τInf := truncTauInf bp M ℓ r t ht'
      let Rprev := loewnerBadness bp M ℓ r P t ht'
      let hτInf_cq := truncTauInf_isCQSystem bp M ℓ r t ht'
      let Rstar : BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
        fun w' β' =>
          let P1 := (chosenTruncationWitness (condXV τt w') (fun v => propG2 τt ℓ v w')).projV
          P1 * Rprev w' β' * P1
      let Rinf : BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
        fun w' β' =>
          let P2' := supportProj (posSemidef_margVOfW hτInf_cq.partialDensity.posSemidef w')
          P2' * Rstar w' β' * P2'
      let Ra : A → BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
        fun a w' β' =>
          let Pa := (chosenTruncationWitness (condXV τInf w')
            (fun v => propGa M τInf r a v w')).projV
          Pa * Rinf w' β' * Pa
      let Rab : A → BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
        fun a w' β' =>
          let c : ℂ := (((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ)
          @ite _ (IsBadEvent M (truncTauA bp M ℓ r t ht' a) P r w' a)
            (Classical.propDecidable _)
            (if β'.val = 0 then 0 else c • Ra a w' (unShiftBad T β'))
            (c • Ra a w' β')
      condVOfVW (((Fintype.card A : ℂ)⁻¹) •
        ∑ a : A,
          ((bp.step ⟨t, ht⟩ a true).toQuantumChannel (cqVWOfVBlocks (fun w' => Rab a w' β)) +
           (bp.step ⟨t, ht⟩ a false).toQuantumChannel (cqVWOfVBlocks (fun w' => Rab a w' β)))) w

/-- The imaginary part of a Hermitian quadratic form `⟨x, H x⟩` vanishes. -/
private theorem im_dotProduct_mulVec_self_of_isHermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    calc star (star x ⬝ᵥ (H *ᵥ x))
        = star (H *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star]
      _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = star x ⬝ᵥ (H *ᵥ x) := by rw [hH.eq, ← dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hconj)

/-- Helper: one-step `(I1)` propagation from `Ra` to `Rab` (both bad and non-bad cases). -/
private theorem loewner_step_ab_I1 [Fintype X] [DecidableEq X]
    [Fintype V] [Fintype W] [DecidableEq W] {T : ℕ}
    {M : A → X → ℝ} (hM_sign : IsSignMatrix M) {r : ℝ}
    {P : X → ℝ} (hP_dist : IsDistribution P)
    {τA : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτA : IsCQSystem τA)
    (a : A) (b : Bool) (w : W)
    {Ra : Fin (T + 1) → Matrix V V ℂ}
    (hRa_psd : ∀ β, (Ra β).PosSemidef)
    (hRa_T : Ra ⟨T, Nat.lt_succ_self T⟩ = 0)
    (hRa_I1 : margVOfW (sigmaOfTau τA P) w ≤
      (((2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) : ℝ) : ℂ) •
        ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β)
    (hRa_I3lo : margVOfW τA w ≤ ∑ β : Fin (T + 1), Ra β) :
    let c : ℂ := (((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ)
    let Rab : Fin (T + 1) → Matrix V V ℂ := fun β =>
      @ite _ (IsBadEvent M τA P r w a) (Classical.propDecidable _)
        (if β.val = 0 then 0 else c • Ra (unShiftBad T β))
        (c • Ra β)
    margVOfW (sigmaOfTau (tauABOf M τA a b) P) w ≤
      (((2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) : ℝ) : ℂ) •
        ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab β := by
  classical
  intro c Rab
  set n : ℝ := Real.logb 2 (Fintype.card X)
  have hP_nn : ∀ x, 0 ≤ P x := hP_dist.1
  have hP_le1 : ∀ x, P x ≤ 1 := fun x => by
    rw [← hP_dist.2]; exact Finset.single_le_sum (fun y _ => hP_nn y) (Finset.mem_univ x)
  have hc_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-r)) / 2 := by positivity
  have hAB_cq := tauABOf_isCQSystem M hτA a b
  have hsigAB_psd : (margVOfW (sigmaOfTau (tauABOf M τA a b) P) w).PosSemidef := by
    have h1 : margVOfW (sigmaOfTau (tauABOf M τA a b) P) w =
        partialTraceLeft (condXV (sigmaOfTau (tauABOf M τA a b) P) w) := by
      ext i j; simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply]
    rw [h1, condXV_sigmaOfTau]
    exact posSemidef_partialTraceLeft
      (sigmaBipOfTau_posSemidef (posSemidef_condXV hAB_cq.partialDensity.posSemidef w) P)
  have hsigAB_le_A : margVOfW (sigmaOfTau (tauABOf M τA a b) P) w ≤
      margVOfW (sigmaOfTau τA P) w := by
    rw [Matrix.le_iff]
    have hsub : margVOfW (sigmaOfTau τA P) w - margVOfW (sigmaOfTau (tauABOf M τA a b) P) w =
        ∑ x : X, if signToBool (M a x) = b then 0 else ((P x : ℝ) : ℂ) • condV τA x w := by
      ext i j
      simp only [Matrix.sub_apply, margVOfW_apply, sigmaOfTau_apply, Real.mul_self_sqrt (hP_nn _),
        ← Finset.sum_sub_distrib, Matrix.sum_apply, tauABOf_apply, and_self, ite_true]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [condV_apply]
    rw [hsub]
    refine posSemidef_sum _ fun x _ => ?_
    split_ifs
    · exact PosSemidef.zero
    · exact smul_ofReal_posSemidef (hP_nn x) (posSemidef_condV hτA.partialDensity.posSemidef x w)
  by_cases hbad : IsBadEvent M τA P r w a
  · refine hsigAB_le_A.trans (hRa_I1.trans ?_)
    have hsum_shift : ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β ≤
        ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab β := by
      have hL : ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β =
          ∑ β : Fin (T + 1),
            if β.val = 0 then (0 : Matrix V V ℂ)
            else (((2 : ℝ) ^ β.val * (1 / 2 : ℝ) : ℝ) : ℂ) • Ra (unShiftBad T β) := by
        let e : Fin (T + 1) ≃ Fin (T + 1) :=
          ⟨unShiftBad T, shiftBad T, shiftBad_unShiftBad T, unShiftBad_shiftBad T⟩
        rw [← Fintype.sum_equiv e
          (fun β => (((2 : ℝ) ^ (e β).val : ℝ) : ℂ) • Ra (e β))
          (fun β => (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) (fun _ => rfl)]
        refine Finset.sum_congr rfl fun β _ => ?_
        cases hβ : β.val with
        | zero =>
          have hβ0 : β = ⟨0, Nat.succ_pos T⟩ := Fin.ext hβ
          rw [hβ0]
          change (((2 : ℝ) ^ (unShiftBad T ⟨0, Nat.succ_pos T⟩).val : ℝ) : ℂ) •
            Ra (unShiftBad T ⟨0, Nat.succ_pos T⟩) = 0
          rw [unShiftBad_zero, hRa_T, smul_zero]
        | succ k =>
          have hβk : β = ⟨k + 1, by omega⟩ := Fin.ext hβ
          have hun : e β = ⟨k, by omega⟩ := by simp [e, hβk, unShiftBad_succ]
          have hun' : unShiftBad T β = ⟨k, by omega⟩ := hun
          simp only [Nat.succ_ne_zero, ite_false, hun, hun']
          congr 1; congr 1; rw [pow_succ]; ring
      rw [hL, Matrix.le_iff, ← Finset.sum_sub_distrib]
      refine posSemidef_sum _ fun β _ => ?_
      simp only [Rab, hbad, ite_true]
      by_cases h0 : β.val = 0
      · simp [h0, PosSemidef.zero]
      · simp only [h0, ite_false, smul_smul, ← sub_smul]
        have hcoeff : (((2 : ℝ) ^ β.val : ℝ) : ℂ) * c -
            (((2 : ℝ) ^ β.val * (1 / 2 : ℝ) : ℝ) : ℂ) =
            (((2 : ℝ) ^ β.val * ((2 : ℝ) ^ (-r) / 2) : ℝ) : ℂ) := by
          simp only [c]; push_cast; ring
        rw [hcoeff]
        exact smul_ofReal_posSemidef (by positivity) (hRa_psd _)
    rw [Matrix.le_iff, ← smul_sub]
    exact smul_ofReal_posSemidef (by positivity) (Matrix.le_iff.mp hsum_shift)
  · let RHS := (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
      ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab β
    have hRHS_eq : RHS = c • ((((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
        ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) := by
      simp only [RHS, Rab, hbad, ite_false]
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    have hRHS_psd : RHS.PosSemidef := by
      rw [hRHS_eq]
      exact smul_ofReal_posSemidef hc_pos.le (smul_ofReal_posSemidef (by positivity)
        (posSemidef_sum _ fun β _ => smul_ofReal_posSemidef (by positivity) (hRa_psd β)))
    have hH : (RHS - margVOfW (sigmaOfTau (tauABOf M τA a b) P) w).IsHermitian :=
      hRHS_psd.isHermitian.sub hsigAB_psd.isHermitian
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (im_dotProduct_mulVec_self_of_isHermitian hH x).symm⟩
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
    let v : EuclideanSpace ℂ V := WithLp.toLp 2 x
    have hI1_x : (star x ⬝ᵥ (margVOfW (sigmaOfTau τA P) w *ᵥ x)).re ≤
        (star x ⬝ᵥ (((((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
          ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) *ᵥ x)).re := by
      have h1 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hRa_I1).dotProduct_mulVec_nonneg x)).1
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h1; linarith
    have hRHS_x : (star x ⬝ᵥ (RHS *ᵥ x)).re = ((1 + (2 : ℝ) ^ (-r)) / 2) *
        (star x ⬝ᵥ (((((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
          ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) *ᵥ x)).re := by
      rw [hRHS_eq, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
      simp [c]
    by_cases hx0 : x = 0
    · simp [hx0]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hx0 (by
      funext i; exact congrArg (fun u : EuclideanSpace ℂ V => u.ofLp i) h)
    by_cases htrA : 0 < (condXOfVec τA v w).trace.re
    · let u : EuclideanSpace ℂ V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos)]
        exact inv_mul_cancel₀ hv_pos.ne'
      have hc_ne : (((‖v‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hv_pos.ne'
      have hdist_u : inducedDist τA u w = inducedDist τA v w := by
        rw [inducedDist_eq_inducedDistBip, inducedDist_eq_inducedDistBip]
        exact inducedDistBip_smul (condXV τA w) v hc_ne
      have hsig_u : inducedDist (sigmaOfTau τA P) u w = inducedDist (sigmaOfTau τA P) v w := by
        rw [inducedDist_eq_inducedDistBip, inducedDist_eq_inducedDistBip]
        exact inducedDistBip_smul (condXV (sigmaOfTau τA P) w) v hc_ne
      have hu_tr : 0 < (condXOfVec τA u w).trace.re := by
        have h1 : condXOfVec τA u w = (((‖v‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) • condXOfVec τA v w := by
          rw [show u = ((‖v‖⁻¹ : ℝ) : ℂ) • v from rfl, condXOfVec_smul]
          congr 1; simp [Complex.conj_ofReal, sq]
        rw [h1, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        positivity
      by_cases heven : |realInner (M a) (inducedDist (sigmaOfTau τA P) v w)| ≤ (2 : ℝ) ^ (-r)
      · have hsig_le_c :
            (star x ⬝ᵥ (margVOfW (sigmaOfTau (tauABOf M τA a b) P) w *ᵥ x)).re ≤
              ((1 + (2 : ℝ) ^ (-r)) / 2) *
                (star x ⬝ᵥ (margVOfW (sigmaOfTau τA P) w *ᵥ x)).re := by
          rw [← trace_condXOfVec_eq_quadForm (sigmaOfTau (tauABOf M τA a b) P) v w,
            ← trace_condXOfVec_eq_quadForm (sigmaOfTau τA P) v w]
          by_cases hsig_pos : 0 < (condXOfVec (sigmaOfTau τA P) v w).trace.re
          · have hsig_cq : IsCQSystem (sigmaOfTau τA P) := by
              refine ⟨⟨?_, ?_⟩, IsClassicalOnXW.of_forall ?_⟩
              · let D : Matrix (X × (V × W)) (X × (V × W)) ℂ :=
                  diagonal fun p => (Real.sqrt (P p.1) : ℂ)
                have heqD : sigmaOfTau τA P = D * τA * Dᴴ := by
                  ext p q'
                  simp only [sigmaOfTau_apply, D, Matrix.mul_apply, diagonal_apply,
                    conjTranspose_apply, Complex.star_def]
                  rw [Finset.sum_eq_single q']
                  · simp only [ite_true, Complex.conj_ofReal]
                    rw [Finset.sum_eq_single p]
                    · simp only [ite_true, Complex.ofReal_mul]; ring
                    · intro r' _ hr'; simp [Ne.symm hr']
                    · intro h; exact absurd (Finset.mem_univ p) h
                  · intro r' _ hr'; simp [Ne.symm hr']
                  · intro h; exact absurd (Finset.mem_univ q') h
                rw [heqD]; exact hτA.partialDensity.posSemidef.mul_mul_conjTranspose_same D
              · rw [trace_eq_sum_condXV, Complex.re_sum]
                calc ∑ w'' : W, (condXV (sigmaOfTau τA P) w'').trace.re
                    ≤ ∑ w'' : W, (condXV τA w'').trace.re := by
                      refine Finset.sum_le_sum fun w'' _ => ?_
                      simp only [Matrix.trace, diag_apply, Complex.re_sum, Fintype.sum_prod_type]
                      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => ?_
                      simp only [condXV_apply, sigmaOfTau_apply, Real.mul_self_sqrt (hP_nn y),
                        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                      have hnn := (Complex.nonneg_iff.mp
                        ((posSemidef_condV hτA.partialDensity.posSemidef y w'').diag_nonneg
                          (i := i))).1
                      simp only [condV_apply] at hnn
                      calc P y * (τA (y, i, w'') (y, i, w'')).re
                          ≤ 1 * (τA (y, i, w'') (y, i, w'')).re :=
                            mul_le_mul_of_nonneg_right (hP_le1 y) hnn
                        _ = (τA (y, i, w'') (y, i, w'')).re := one_mul _
                  _ = τA.trace.re := by rw [← Complex.re_sum, ← trace_eq_sum_condXV]
                  _ ≤ 1 := hτA.partialDensity.trace_le_one
              · intro x1 x2 v1 v2 w1 w2 hne
                rw [sigmaOfTau_apply, hτA.classicalXW.apply_eq_zero hne, mul_zero]
            have hsig_ab_eq : sigmaOfTau (tauABOf M τA a b) P =
                tauABOf M (sigmaOfTau τA P) a b := by
              apply Matrix.ext; rintro ⟨x1, v1, w1⟩ ⟨x2, v2, w2⟩
              simp only [sigmaOfTau_apply, tauABOf_apply]
              split_ifs with h1 h2
              · rcases h1 with ⟨rfl, rfl⟩
                simp only [condV_apply, sigmaOfTau_apply]
              · simp
              · simp
            rw [hsig_ab_eq]
            exact (trace_condXOfVec_tauABOf_bounds hM_sign hsig_cq a b v w hsig_pos
              (by rw [propGa_iff]; exact heven)).2
          · have hsig0 : (condXOfVec (sigmaOfTau τA P) v w).trace.re = 0 := by
              have htrA_bip : 0 < (condXOfVecBip (condXV τA w) v).trace.re := by
                rwa [← condXOfVec_eq_condXOfVecBip]
              have hnn : 0 ≤ (condXOfVec (sigmaOfTau τA P) v w).trace.re := by
                rw [condXOfVec_eq_condXOfVecBip, condXV_sigmaOfTau,
                  trace_condXOfVecBip_sigmaBipOfTau (condXV τA w) hP_nn v htrA_bip]
                refine mul_nonneg htrA_bip.le ?_
                rw [realInner_eq_sum]
                refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (hP_nn y)
                rw [inducedDistBip_apply]
                exact div_nonneg (condXOfVecBip_diag_nonneg
                  (posSemidef_condXV hτA.partialDensity.posSemidef w) v y) htrA_bip.le
              linarith
            have hsigAB0 : (condXOfVec (sigmaOfTau (tauABOf M τA a b) P) v w).trace.re = 0 := by
              have hle := (Complex.nonneg_iff.mp
                ((Matrix.le_iff.mp hsigAB_le_A).dotProduct_mulVec_nonneg x)).1
              rw [sub_mulVec, dotProduct_sub, Complex.sub_re,
                ← trace_condXOfVec_eq_quadForm _ v w, ← trace_condXOfVec_eq_quadForm _ v w] at hle
              have hnn : 0 ≤ (condXOfVec (sigmaOfTau (tauABOf M τA a b) P) v w).trace.re := by
                rw [trace_condXOfVec_eq_quadForm]
                exact (Complex.nonneg_iff.mp (hsigAB_psd.dotProduct_mulVec_nonneg x)).1
              linarith
            rw [hsig0, hsigAB0, mul_zero]
        have hcomb : ((1 + (2 : ℝ) ^ (-r)) / 2) *
              (star x ⬝ᵥ (margVOfW (sigmaOfTau τA P) w *ᵥ x)).re ≤ (star x ⬝ᵥ (RHS *ᵥ x)).re := by
          rw [hRHS_x]; exact mul_le_mul_of_nonneg_left hI1_x hc_pos.le
        linarith
      · have hip_lt : realInner (inducedDist τA v w) P < (1 / 2 : ℝ) * (2 : ℝ) ^ (-n) := by
          by_contra hge
          push Not at hge
          apply hbad
          rw [isBadEvent_iff]
          exact ⟨u, hu_norm, hu_tr, by rwa [hdist_u], by rw [hsig_u]; exact not_le.mp heven⟩
        have hsig_le_half : (star x ⬝ᵥ (margVOfW (sigmaOfTau (tauABOf M τA a b) P) w *ᵥ x)).re ≤
            ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) * (star x ⬝ᵥ (margVOfW τA w *ᵥ x)).re := by
          have hle1 : (star x ⬝ᵥ (margVOfW (sigmaOfTau (tauABOf M τA a b) P) w *ᵥ x)).re ≤
              (star x ⬝ᵥ (margVOfW (sigmaOfTau τA P) w *ᵥ x)).re := by
            have h1 := (Complex.nonneg_iff.mp
              ((Matrix.le_iff.mp hsigAB_le_A).dotProduct_mulVec_nonneg x)).1
            rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h1; linarith
          rw [← trace_condXOfVec_eq_quadForm (sigmaOfTau τA P) v w] at hle1
          rw [← trace_condXOfVec_eq_quadForm τA v w]
          rw [condXOfVec_eq_condXOfVecBip, condXV_sigmaOfTau,
            trace_condXOfVecBip_sigmaBipOfTau (condXV τA w) hP_nn v
              (by rwa [← condXOfVec_eq_condXOfVecBip]),
            ← condXOfVec_eq_condXOfVecBip, ← inducedDist_eq_inducedDistBip] at hle1
          calc (star x ⬝ᵥ (margVOfW (sigmaOfTau (tauABOf M τA a b) P) w *ᵥ x)).re
              ≤ (condXOfVec τA v w).trace.re * realInner (inducedDist τA v w) P := hle1
            _ ≤ (condXOfVec τA v w).trace.re * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) :=
                mul_le_mul_of_nonneg_left hip_lt.le htrA.le
            _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) * (condXOfVec τA v w).trace.re := by ring
        have hI3_x : (star x ⬝ᵥ (margVOfW τA w *ᵥ x)).re ≤
            (star x ⬝ᵥ ((∑ β : Fin (T + 1), Ra β) *ᵥ x)).re := by
          have h1 := (Complex.nonneg_iff.mp
            ((Matrix.le_iff.mp hRa_I3lo).dotProduct_mulVec_nonneg x)).1
          rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h1; linarith
        have hsum_le_2 : (star x ⬝ᵥ ((∑ β : Fin (T + 1), Ra β) *ᵥ x)).re ≤
            (star x ⬝ᵥ ((∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) *ᵥ x)).re := by
          have hle : ∑ β : Fin (T + 1), Ra β ≤
              ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β := by
            rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
            refine posSemidef_sum _ fun β _ => ?_
            have hsub : (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β - Ra β =
                (((2 : ℝ) ^ β.val - 1 : ℝ) : ℂ) • Ra β := by
              ext i j; simp; ring
            rw [hsub]
            exact smul_ofReal_posSemidef (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (hRa_psd β)
          have h1 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x)).1
          rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at h1; linarith
        have hscale_RHS : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) *
            (star x ⬝ᵥ ((∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) *ᵥ x)).re ≤
            (star x ⬝ᵥ (RHS *ᵥ x)).re := by
          rw [hRHS_x, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hnn : 0 ≤ (star x ⬝ᵥ ((∑ β : Fin (T + 1),
              (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β) *ᵥ x)).re := by
            have hpsd_sum : (∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Ra β).PosSemidef :=
              posSemidef_sum _ fun β _ => smul_ofReal_posSemidef (by positivity) (hRa_psd β)
            exact (Complex.nonneg_iff.mp (hpsd_sum.dotProduct_mulVec_nonneg x)).1
          have hhalf : (1 / 2 : ℝ) ≤ (1 + (2 : ℝ) ^ (-r)) / 2 := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (-r) := by positivity
            linarith
          calc ((1 / 2 : ℝ) * (2 : ℝ) ^ (-n)) * _
              = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-n) * _) := by ring
            _ ≤ ((1 + (2 : ℝ) ^ (-r)) / 2) * ((2 : ℝ) ^ (-n) * _) :=
                mul_le_mul_of_nonneg_right hhalf (mul_nonneg (by positivity) hnn)
        have hchain := hsig_le_half.trans ((mul_le_mul_of_nonneg_left (hI3_x.trans hsum_le_2)
          (by positivity)).trans hscale_RHS)
        linarith
    · have htrA0 : (star x ⬝ᵥ (margVOfW τA w *ᵥ x)).re = 0 := by
        rw [← trace_condXOfVec_eq_quadForm τA v w]
        have hnn : 0 ≤ (condXOfVec τA v w).trace.re := by
          rw [trace_condXOfVec_eq_quadForm]
          exact (Complex.nonneg_iff.mp
            ((posSemidef_margVOfW hτA.partialDensity.posSemidef w).dotProduct_mulVec_nonneg x)).1
        linarith
      have hsigA_le_A : margVOfW (sigmaOfTau τA P) w ≤ margVOfW τA w := by
        rw [Matrix.le_iff]
        have hsub : margVOfW τA w - margVOfW (sigmaOfTau τA P) w =
            ∑ y : X, ((1 - P y : ℝ) : ℂ) • condV τA y w := by
          ext i j
          simp only [Matrix.sub_apply, margVOfW_apply, sigmaOfTau_apply,
            Real.mul_self_sqrt (hP_nn _), ← Finset.sum_sub_distrib, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, condV_apply]
          refine Finset.sum_congr rfl fun y _ => by push_cast; ring
        rw [hsub]
        exact posSemidef_sum _ fun y _ =>
          smul_ofReal_posSemidef (sub_nonneg.mpr (hP_le1 y))
            (posSemidef_condV hτA.partialDensity.posSemidef y w)
      have hle := (Complex.nonneg_iff.mp
        ((Matrix.le_iff.mp (hsigAB_le_A.trans hsigA_le_A)).dotProduct_mulVec_nonneg x)).1
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, htrA0] at hle
      have hnn := (Complex.nonneg_iff.mp (hsigAB_psd.dotProduct_mulVec_nonneg x)).1
      have hRHS_nn := (Complex.nonneg_iff.mp (hRHS_psd.dotProduct_mulVec_nonneg x)).1
      linarith

/-- Helper: Loewner bounds on `tauABOf` and one-step `(I3)` propagation from `Ra` to `Rab`. -/
private theorem loewner_step_ab_I3 [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {T t : ℕ}
    {M : A → X → ℝ} (hM_sign : IsSignMatrix M) {r : ℝ} (h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r))
    {P : X → ℝ} {τInf : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτInf : IsCQSystem τInf)
    (a : A) (b : Bool) (w' : W)
    {Ra : Fin (T + 1) → Matrix V V ℂ}
    (hRa_T : Ra ⟨T, Nat.lt_succ_self T⟩ = 0)
    (hRa_I3lo : margVOfW (tauAOf M τInf r a) w' ≤ ∑ β', Ra β')
    (hRa_I3hi : ∑ β', Ra β' ≤
      (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) • margVOfW (tauAOf M τInf r a) w') :
    let τA := tauAOf M τInf r a
    let c : ℂ := (((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ)
    let Rab : Fin (T + 1) → Matrix V V ℂ := fun β' =>
      @ite _ (IsBadEvent M τA P r w' a) (Classical.propDecidable _)
        (if β'.val = 0 then 0 else c • Ra (unShiftBad T β'))
        (c • Ra β')
    margVOfW (tauABOf M τA a b) w' ≤ ∑ β', Rab β' ∧
    ∑ β', Rab β' ≤
      (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) : ℝ) : ℂ) •
        margVOfW (tauABOf M τA a b) w' := by
  classical
  intro τA c Rab
  have hc_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-r)) / 2 := by positivity
  have hτA_eq : τA = truncateCQ τInf (propGa M τInf r a) := tauAOf_eq M τInf r a
  have hτA : IsCQSystem τA := by rw [hτA_eq]; exact truncateCQ_isCQSystem hτInf _
  have hA_psd := posSemidef_margVOfW hτA.partialDensity.posSemidef w'
  have hAB_cq := tauABOf_isCQSystem M hτA a b
  have hAB_psd := posSemidef_margVOfW hAB_cq.partialDensity.posSemidef w'
  have hquad_bounds : ∀ x : V → ℂ,
      ((1 - (2 : ℝ) ^ (-r)) / 2) * (star x ⬝ᵥ (margVOfW τA w' *ᵥ x)).re ≤
        (star x ⬝ᵥ (margVOfW (tauABOf M τA a b) w' *ᵥ x)).re ∧
      (star x ⬝ᵥ (margVOfW (tauABOf M τA a b) w' *ᵥ x)).re ≤
        ((1 + (2 : ℝ) ^ (-r)) / 2) * (star x ⬝ᵥ (margVOfW τA w' *ᵥ x)).re := by
    intro x
    let v : EuclideanSpace ℂ V := WithLp.toLp 2 x
    rw [← trace_condXOfVec_eq_quadForm τA v w',
      ← trace_condXOfVec_eq_quadForm (tauABOf M τA a b) v w']
    by_cases hpos : 0 < (condXOfVec τA v w').trace.re
    · have hpred : (fun u w => |realInner (M a) (inducedDist τInf u w)| ≤ (2 : ℝ) ^ (-r)) =
          propGa M τInf r a := by
        funext u w; exact propext (propGa_iff M τInf r a u w).symm
      have hGa : propGa M τA r a v w' := by
        rw [propGa_iff, hτA_eq, ← hpred]
        exact lemma_id_dist_of_distProp τInf
          (fun q' _ => |realInner (M a) q'| ≤ (2 : ℝ) ^ (-r)) v w'
          (by rw [hpred, ← hτA_eq]; exact hpos)
      exact trace_condXOfVec_tauABOf_bounds hM_sign hτA a b v w' hpos hGa
    · have htrA0 : (condXOfVec τA v w').trace.re = 0 := by
        have hnn : 0 ≤ (condXOfVec τA v w').trace.re := by
          rw [trace_condXOfVec_eq_quadForm]
          exact (Complex.nonneg_iff.mp (hA_psd.dotProduct_mulVec_nonneg x)).1
        linarith
      have htrAB0 : (condXOfVec (tauABOf M τA a b) v w').trace.re = 0 := by
        have hle : (condXOfVec (tauABOf M τA a b) v w').trace.re ≤
            (condXOfVec τA v w').trace.re := by
          simp only [Matrix.trace, diag_apply, Complex.re_sum, condXOfVec_tauABOf_diag]
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · exact le_rfl
          · simp only [Complex.zero_re]
            exact condXOfVec_diag_nonneg hτA.partialDensity.posSemidef v w' y
        have hnn : 0 ≤ (condXOfVec (tauABOf M τA a b) v w').trace.re := by
          rw [trace_condXOfVec_eq_quadForm]
          exact (Complex.nonneg_iff.mp (hAB_psd.dotProduct_mulVec_nonneg x)).1
        linarith
      rw [htrA0, htrAB0]; simp
  have htauAB_loewner :
      (((1 - (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w' ≤
        margVOfW (tauABOf M τA a b) w' ∧
      margVOfW (tauABOf M τA a b) w' ≤
        (((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w' := by
    constructor
    · rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
      have hH : (margVOfW (tauABOf M τA a b) w' -
          (((1 - (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w').IsHermitian := by
        refine IsHermitian.sub hAB_psd.isHermitian ?_
        change ((((1 - (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w')ᴴ = _
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA_psd.isHermitian.eq]
      refine ⟨hH, fun x => ?_⟩
      rw [Complex.nonneg_iff]
      refine ⟨?_, (im_dotProduct_mulVec_self_of_isHermitian hH x).symm⟩
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [(hquad_bounds x).1]
    · rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
      have hH : ((((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w' -
          margVOfW (tauABOf M τA a b) w').IsHermitian := by
        refine IsHermitian.sub ?_ hAB_psd.isHermitian
        change ((((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ) • margVOfW τA w')ᴴ = _
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA_psd.isHermitian.eq]
      refine ⟨hH, fun x => ?_⟩
      rw [Complex.nonneg_iff]
      refine ⟨?_, (im_dotProduct_mulVec_self_of_isHermitian hH x).symm⟩
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [(hquad_bounds x).2]
  have hRab_sum : ∑ β' : Fin (T + 1), Rab β' = c • ∑ β' : Fin (T + 1), Ra β' := by
    by_cases hbad : IsBadEvent M τA P r w' a
    · simp only [Rab, hbad, ite_true]
      have h1 : ∑ β' : Fin (T + 1),
          (if β'.val = 0 then (0 : Matrix V V ℂ) else c • Ra (unShiftBad T β')) =
          ∑ β' : Fin (T + 1), c • Ra (unShiftBad T β') := by
        refine Finset.sum_congr rfl fun β' _ => ?_
        by_cases h0 : β'.val = 0
        · have hβ0 : β' = ⟨0, Nat.succ_pos T⟩ := Fin.ext h0
          rw [hβ0]
          change (0 : Matrix V V ℂ) = c • Ra (unShiftBad T ⟨0, Nat.succ_pos T⟩)
          rw [unShiftBad_zero, hRa_T, smul_zero]
        · simp [h0]
      rw [h1, ← Finset.smul_sum]
      congr 1
      let e : Fin (T + 1) ≃ Fin (T + 1) :=
        ⟨unShiftBad T, shiftBad T, shiftBad_unShiftBad T, unShiftBad_shiftBad T⟩
      exact Fintype.sum_equiv e (fun β' => Ra (e β')) (fun β' => Ra β') (fun _ => rfl)
    · simp only [Rab, hbad, ite_false, ← Finset.smul_sum]
  constructor
  · rw [hRab_sum]
    refine htauAB_loewner.2.trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact smul_ofReal_posSemidef hc_pos.le (Matrix.le_iff.mp hRa_I3lo)
  · rw [hRab_sum]
    have h1 : c • ∑ β' : Fin (T + 1), Ra β' ≤
        (((1 + (2 : ℝ) ^ (-r)) / 2 * (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) •
          margVOfW τA w' := by
      rw [Complex.ofReal_mul, mul_smul, Matrix.le_iff, ← smul_sub]
      exact smul_ofReal_posSemidef hc_pos.le (Matrix.le_iff.mp hRa_I3hi)
    have h2 : (((1 + (2 : ℝ) ^ (-r)) / 2 *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) • margVOfW τA w' ≤
        (((1 + (2 : ℝ) ^ (-r)) / (1 - (2 : ℝ) ^ (-r)) *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) •
          margVOfW (tauABOf M τA a b) w' := by
      have hfactor : ((1 + (2 : ℝ) ^ (-r)) / (1 - (2 : ℝ) ^ (-r)) *
            (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1))) * ((1 - (2 : ℝ) ^ (-r)) / 2) =
          (1 + (2 : ℝ) ^ (-r)) / 2 * (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) := by
        field_simp [h1mr_pos.ne']
      rw [← hfactor, Complex.ofReal_mul, mul_smul, Matrix.le_iff, ← smul_sub]
      exact smul_ofReal_posSemidef (by positivity) (Matrix.le_iff.mp htauAB_loewner.1)
    have h3 : (1 + (2 : ℝ) ^ (-r)) / (1 - (2 : ℝ) ^ (-r)) *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) ≤
        (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) := by
      have h1pr : 1 + (2 : ℝ) ^ (-r) ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ := by
        have hle1 : (1 + (2 : ℝ) ^ (-r)) * (1 - (2 : ℝ) ^ (-r)) ≤ 1 := by
          nlinarith [sq_nonneg ((2 : ℝ) ^ (-r))]
        rw [← one_div, le_div_iff₀ h1mr_pos]
        exact hle1
      have hpow : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) =
          (1 - (2 : ℝ) ^ (-r))⁻¹ * (1 - (2 : ℝ) ^ (-r))⁻¹ *
            (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) := by
        rw [Nat.cast_add, Nat.cast_one,
          show -(3 * ((t : ℝ) + 1)) = (-1) + (-1) + -(3 * (t : ℝ) + 1) by ring,
          Real.rpow_add h1mr_pos, Real.rpow_add h1mr_pos, Real.rpow_neg_one]
      rw [hpow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1pr (inv_nonneg.mpr h1mr_pos.le)) (by positivity)
    refine h1.trans (h2.trans ?_)
    rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    exact smul_ofReal_posSemidef (sub_nonneg.mpr h3) hAB_psd

/-- Main invariant theorem for the repaired **Loewner badness decomposition** `loewnerBadness`:
at every stage `0 ≤ t ≤ T`:
- (I0) each `R^{(t)}_{w, β}` is PSD and vanishes for `β > t`,
- (I1) `σ^{(t)}_{V|w} ≤ 2^{-n} · ∑_β 2^β · R^{(t)}_{w, β}`,
- (I2) `∑_w Tr[R^{(t)}_{w, β}] ≤ (1 + 2^{-r})^t · 2^{-k β} · C(t, β)`,
- (I3) `τ^{(t)}_{V|w} ≤ ∑_β R^{(t)}_{w, β} ≤ (1 - 2^{-r})^{-3t} · τ^{(t)}_{V|w}`. -/
theorem loewnerBadness_invariants [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [Nonempty A] {q m T : ℕ}
    (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' ℓ r : ℝ}
    (hM_sign : IsSignMatrix M)
    (hM : IsL2Extractor M k' ℓ' r')
    (hr7 : 7 ≤ r) (hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6) (hq : (q : ℝ) ≤ r - 7)
    (hℓ_eq : 5 * ℓ + 13 * r + 2 = ℓ')
    {P : X → ℝ} (hP_dist : IsDistribution P)
    (hP_l2 : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2))
    (t : ℕ) (ht : t ≤ T) :
    let R := loewnerBadness bp M ℓ r P t ht
    let τt := truncTau bp M ℓ r t ht
    (∀ w β, (R w β).PosSemidef) ∧
    (∀ w β, t < β.val → R w β = 0) ∧
    (∀ w, margVOfW (sigmaOfTau τt P) w ≤
      (((2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X))) : ℝ) : ℂ) •
        ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • R w β) ∧
    (∀ β, ∑ w : BitSpace m, (R w β).trace.re ≤
      (1 + (2 : ℝ) ^ (-r)) ^ t * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
        (Nat.choose t β.val : ℝ)) ∧
    (∀ w, margVOfW τt w ≤ ∑ β : Fin (T + 1), R w β) ∧
    (∀ w, ∑ β : Fin (T + 1), R w β ≤
      (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) : ℝ) : ℂ) • margVOfW τt w) := by
  classical
  set n : ℝ := Real.logb 2 (Fintype.card X)
  have h2n : (2 : ℝ) ^ (-n) = (Fintype.card X : ℝ)⁻¹ := two_rpow_neg_logb_card (X := X)
  have hP_nn : ∀ x, 0 ≤ P x := hP_dist.1
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    linarith
  have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  induction t with
  | zero =>
    dsimp only
    have hinit_cq := initialState_isCQSystem X q m
    have hsum_R0 : ∀ w, ∑ β : Fin (T + 1), loewnerBadness bp M ℓ r P 0 ht w β =
        margVOfW (initialState X q m) w := by
      intro w
      rw [Finset.sum_eq_single (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))]
      · simp [loewnerBadness]
      · intro β _ hne
        have hv : β.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [loewnerBadness, hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w β
      simp only [loewnerBadness]
      split_ifs
      · exact posSemidef_margVOfW hinit_cq.partialDensity.posSemidef w
      · exact PosSemidef.zero
    · intro w β hβ
      simp only [loewnerBadness]
      have hv : β.val ≠ 0 := Nat.ne_of_gt hβ
      simp [hv]
    · intro w
      rw [truncTau_zero]
      have hsig0 : margVOfW (sigmaOfTau (initialState X q m) P) w =
          (((2 : ℝ) ^ (-n) : ℝ) : ℂ) • margVOfW (initialState X q m) w := by
        apply Matrix.ext; intro i j
        simp only [margVOfW_apply, sigmaOfTau_apply, initialState_apply, Matrix.smul_apply,
          smul_eq_mul, h2n, Real.mul_self_sqrt (hP_nn _)]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, mul_one, ← Finset.sum_mul, ← Complex.ofReal_sum, hP_dist.2,
            Complex.ofReal_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          push_cast
          field_simp [hne]
        · have hne : ∀ x : X, (x, i, w) ≠ (x, j, w) :=
            fun x h => hij (Prod.mk.inj (Prod.mk.inj h).2).1
          simp [hne]
      have hrhs : ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) •
          loewnerBadness bp M ℓ r P 0 ht w β = margVOfW (initialState X q m) w := by
        rw [Finset.sum_eq_single (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))]
        · simp [loewnerBadness]
        · intro β _ hne
          have hv : β.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [loewnerBadness, hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsig0, hrhs]
    · intro β
      by_cases h0 : β.val = 0
      · simp only [loewnerBadness, h0, ite_true, pow_zero, Nat.cast_zero, mul_zero, Real.rpow_zero,
          Nat.choose_zero_right, Nat.cast_one, mul_one]
        have htr : ∑ w : BitSpace m, (margVOfW (initialState X q m) w).trace.re =
            (initialState X q m).trace.re := by
          simp_rw [trace_margVOfW_eq_trace_condXV]
          rw [← Complex.re_sum, ← trace_eq_sum_condXV]
        rw [htr]
        exact hinit_cq.partialDensity.trace_le_one
      · simp only [loewnerBadness, h0, ite_false, trace_zero, Complex.zero_re,
          Finset.sum_const_zero]
        positivity
    · intro w; rw [truncTau_zero, hsum_R0 w]
    · intro w; rw [truncTau_zero, hsum_R0 w]; simp
  | succ t ih =>
    dsimp only
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    obtain ⟨ih_psd, ih_zero, ih_I1, ih_I2, ih_I3lo, ih_I3hi⟩ := ih ht'
    let τt := truncTau bp M ℓ r t ht'
    let τStar := truncTauStar bp M ℓ r t ht'
    let τCirc := truncTauCirc bp M ℓ r t ht'
    let τInf := truncTauInf bp M ℓ r t ht'
    let τA : A → _ := fun a => truncTauA bp M ℓ r t ht' a
    let Rprev := loewnerBadness bp M ℓ r P t ht'
    have hτt : IsCQSystem τt := truncTau_isCQSystem bp M ℓ r t ht'
    have hτStar : IsCQSystem τStar := truncTauStar_isCQSystem bp M ℓ r t ht'
    have hτInf : IsCQSystem τInf := truncTauInf_isCQSystem bp M ℓ r t ht'
    have hτA : ∀ a, IsCQSystem (τA a) := fun a => truncTauA_isCQSystem bp M ℓ r t ht' a
    let P1 : BitSpace m → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun w' => (chosenTruncationWitness (condXV τt w') (fun v => propG2 τt ℓ v w')).projV
    have hP1 : ∀ w', IsOrthProj (P1 w') := fun w' => (chosenTruncationWitness _ _).isOrthProj_projV
    let P2' : BitSpace m → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun w' => supportProj (posSemidef_margVOfW hτInf.partialDensity.posSemidef w')
    have hP2' : ∀ w', IsOrthProj (P2' w') := fun w' => supportProj_isOrthProj _
    let Pa : A → BitSpace m → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun a w' => (chosenTruncationWitness (condXV τInf w')
        (fun v => propGa M τInf r a v w')).projV
    have hPa : ∀ a w', IsOrthProj (Pa a w') :=
      fun a w' => (chosenTruncationWitness _ _).isOrthProj_projV
    let Rstar : BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun w' β' => P1 w' * Rprev w' β' * P1 w'
    let Rinf : BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun w' β' => P2' w' * Rstar w' β' * P2' w'
    let Ra : A → BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun a w' β' => Pa a w' * Rinf w' β' * Pa a w'
    let c : ℂ := (((1 + (2 : ℝ) ^ (-r)) / 2 : ℝ) : ℂ)
    let Rab : A → BitSpace m → Fin (T + 1) → Matrix (QubitBasis q) (QubitBasis q) ℂ :=
      fun a w' β' =>
        if IsBadEvent M (τA a) P r w' a then
          if β'.val = 0 then 0 else c • Ra a w' (unShiftBad T β')
        else c • Ra a w' β'
    have hRnext : ∀ w β, loewnerBadness bp M ℓ r P (t + 1) ht w β =
        condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          ((bp.step ⟨t, ht⟩ a true).toQuantumChannel (cqVWOfVBlocks (fun w' => Rab a w' β)) +
           (bp.step ⟨t, ht⟩ a false).toQuantumChannel (cqVWOfVBlocks (fun w' => Rab a w' β)))) w :=
      fun _ _ => rfl
    have hRstar_psd : ∀ w' β', (Rstar w' β').PosSemidef := fun w' β' => by
      have h1 : Rstar w' β' = P1 w' * Rprev w' β' * (P1 w')ᴴ := by rw [(hP1 w').herm]
      rw [h1]; exact (ih_psd w' β').mul_mul_conjTranspose_same _
    have hRinf_psd : ∀ w' β', (Rinf w' β').PosSemidef := fun w' β' => by
      have h1 : Rinf w' β' = P2' w' * Rstar w' β' * (P2' w')ᴴ := by rw [(hP2' w').herm]
      rw [h1]; exact (hRstar_psd w' β').mul_mul_conjTranspose_same _
    have hRa_psd : ∀ a w' β', (Ra a w' β').PosSemidef := fun a w' β' => by
      have h1 : Ra a w' β' = Pa a w' * Rinf w' β' * (Pa a w')ᴴ := by rw [(hPa a w').herm]
      rw [h1]; exact (hRinf_psd w' β').mul_mul_conjTranspose_same _
    have hc_pos : (0 : ℝ) < (1 + (2 : ℝ) ^ (-r)) / 2 := by positivity
    have hRab_psd : ∀ a w' β', (Rab a w' β').PosSemidef := fun a w' β' => by
      simp only [Rab]
      split_ifs
      · exact PosSemidef.zero
      · exact smul_ofReal_posSemidef hc_pos.le (hRa_psd a w' _)
      · exact smul_ofReal_posSemidef hc_pos.le (hRa_psd a w' _)
    have hRa_zero : ∀ a w' β', t < β'.val → Ra a w' β' = 0 := fun a w' β' hβ => by
      have h0 : Rprev w' β' = 0 := ih_zero w' β' hβ
      simp [Ra, Rinf, Rstar, h0]
    have hRa_tr : ∀ a w' β', (Ra a w' β').trace.re ≤ (Rprev w' β').trace.re := fun a w' β' =>
      (orthProj_trace_le (hPa a w') (hRinf_psd w' β')).trans
        ((orthProj_trace_le (hP2' w') (hRstar_psd w' β')).trans
          (orthProj_trace_le (hP1 w') (ih_psd w' β')))
    have hτStar_eq : τStar = truncateCQ τt (propG2 τt ℓ) :=
      (truncTauStar_eq bp M ℓ r t ht').trans (tauStarOf_eq τt ℓ)
    have hτA_eq : ∀ a, τA a = truncateCQ τInf (propGa M τInf r a) := fun a =>
      (truncTauA_eq bp M ℓ r t ht' a).trans (tauAOf_eq M τInf r a)
    -- `τCirc ≤ τStar` and `σCirc ≤ σStar`.
    have hcirc_le_star : ∀ w', margVOfW τCirc w' ≤ margVOfW τStar w' := by
      intro w'
      rw [Matrix.le_iff]
      have hsub : margVOfW τStar w' - margVOfW τCirc w' =
          partialTraceLeft (condXV τStar w' - condXV τCirc w') := by
        ext i j; simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply, Finset.sum_sub_distrib]
      rw [hsub]
      have h1 := (cor_g_inf1 hτt ℓ r).1 w'
      exact posSemidef_partialTraceLeft
        (by simpa [τStar, τCirc, truncTauStar_eq, truncTauCirc_eq] using h1)
    have hsig_circ_le_star : ∀ w',
        margVOfW (sigmaOfTau τCirc P) w' ≤ margVOfW (sigmaOfTau τStar P) w' := by
      intro w'
      rw [Matrix.le_iff]
      have hsub : margVOfW (sigmaOfTau τStar P) w' - margVOfW (sigmaOfTau τCirc P) w' =
          ∑ x : X, if indicatorG τStar ℓ r x w' then 0
            else ((P x : ℝ) : ℂ) • condV τStar x w' := by
        ext i j
        simp only [Matrix.sub_apply, margVOfW_apply, sigmaOfTau_apply,
          Real.mul_self_sqrt (hP_nn _), ← Finset.sum_sub_distrib, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hc : τCirc (x, i, w') (x, j, w') =
            (if indicatorG τStar ℓ r x w' then condV τStar x w' else 0) i j := by
          have h1 := congrFun (congrFun (tauCircOf_condV τStar ℓ r x w') i) j
          simpa only [τCirc, truncTauCirc_eq, condV_apply] using h1
        rw [hc]
        split_ifs <;> simp [condV_apply]
      rw [hsub]
      refine posSemidef_sum _ fun x _ => ?_
      split_ifs
      · exact PosSemidef.zero
      · exact smul_ofReal_posSemidef (hP_nn x)
          (posSemidef_condV hτStar.partialDensity.posSemidef x w')
    -- Apply `loewner_step_inf` to get the `P2'` propagation identities and bound!
    have hP2'_inf : ∀ w',
        margVOfW τInf w' = P2' w' * margVOfW τCirc w' * P2' w' ∧
        margVOfW (sigmaOfTau τInf P) w' = P2' w' * margVOfW (sigmaOfTau τCirc P) w' * P2' w' ∧
        P2' w' * margVOfW τStar w' * P2' w' ≤
          (((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w' := by
      intro w'
      have hlem := loewner_step_inf (ℓ := ℓ) hτt (by linarith : 1 ≤ r) hP_dist w'
      have hS_eq : τStar = tauStarOf τt ℓ := truncTauStar_eq bp M ℓ r t ht'
      have hC_eq : τCirc = tauCircOf τStar ℓ r := truncTauCirc_eq bp M ℓ r t ht'
      have hI_eq : τInf = tauInfOf τStar τCirc ℓ r := truncTauInf_eq bp M ℓ r t ht'
      have hI_full : tauInfOf (tauStarOf τt ℓ) (tauCircOf (tauStarOf τt ℓ) ℓ r) ℓ r = τInf := by
        rw [← hS_eq, ← hC_eq, ← hI_eq]
      have hproj_congr : ∀ {A B : Matrix (QubitBasis q) (QubitBasis q) ℂ}
          (hA : A.PosSemidef) (hB : B.PosSemidef), A = B → supportProj hA = supportProj hB := by
        rintro A _ hA hB rfl; rfl
      have hproj_eq := hproj_congr
        (posSemidef_margVOfW (by rw [hI_full]; exact hτInf.partialDensity.posSemidef) w')
        (posSemidef_margVOfW hτInf.partialDensity.posSemidef w')
        (congrArg (fun S => margVOfW S w') hI_full)
      dsimp only at hlem
      rw [hproj_eq] at hlem
      simpa only [P2', ← hS_eq, ← hC_eq, ← hI_eq] using hlem
    -- Propagate (I1) and (I3) to `Ra`.
    have hRa_I1 : ∀ a w', margVOfW (sigmaOfTau (τA a) P) w' ≤
        (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
          ∑ β' : Fin (T + 1), (((2 : ℝ) ^ β'.val : ℝ) : ℂ) • Ra a w' β' := by
      intro a w'
      have h1 : margVOfW (sigmaOfTau τStar P) w' ≤
          (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
            ∑ β' : Fin (T + 1), (((2 : ℝ) ^ β'.val : ℝ) : ℂ) • Rstar w' β' := by
        have hs := margVOfW_sigmaOfTau_truncateCQ τt (propG2 τt ℓ) P w'
        have hstep := orthProj_loewner_mono (hP1 w') (ih_I1 w')
        rw [hτStar_eq, hs]
        refine hstep.trans_eq ?_
        rw [Matrix.mul_smul, smul_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun β' _ => by
          rw [Matrix.mul_smul, smul_mul]
      have h2 : margVOfW (sigmaOfTau τInf P) w' ≤
          (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
            ∑ β' : Fin (T + 1), (((2 : ℝ) ^ β'.val : ℝ) : ℂ) • Rinf w' β' := by
        rw [(hP2'_inf w').2.1]
        have hstep := orthProj_loewner_mono (hP2' w') ((hsig_circ_le_star w').trans h1)
        refine hstep.trans_eq ?_
        rw [Matrix.mul_smul, smul_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun β' _ => by
          rw [Matrix.mul_smul, smul_mul]
      have ha_eq := margVOfW_sigmaOfTau_truncateCQ τInf (propGa M τInf r a) P w'
      have hstep := orthProj_loewner_mono (hPa a w') h2
      rw [hτA_eq a, ha_eq]
      refine hstep.trans_eq ?_
      rw [Matrix.mul_smul, smul_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun β' _ => by
        rw [Matrix.mul_smul, smul_mul]
    have hRa_I3lo : ∀ a w', margVOfW (τA a) w' ≤ ∑ β' : Fin (T + 1), Ra a w' β' := by
      intro a w'
      have h1 : margVOfW τStar w' ≤ ∑ β' : Fin (T + 1), Rstar w' β' := by
        have hs := margVOfW_truncateCQ τt (propG2 τt ℓ) w'
        rw [hτStar_eq, hs]
        refine (orthProj_loewner_mono (hP1 w') (ih_I3lo w')).trans_eq ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      have h2 : margVOfW τInf w' ≤ ∑ β' : Fin (T + 1), Rinf w' β' := by
        rw [(hP2'_inf w').1]
        refine (orthProj_loewner_mono (hP2' w') ((hcirc_le_star w').trans h1)).trans_eq ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      have ha_eq := margVOfW_truncateCQ τInf (propGa M τInf r a) w'
      rw [hτA_eq a, ha_eq]
      refine (orthProj_loewner_mono (hPa a w') h2).trans_eq ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hRa_I3hi : ∀ a w', ∑ β' : Fin (T + 1), Ra a w' β' ≤
        (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) • margVOfW (τA a) w' := by
      intro a w'
      have h1 : ∑ β' : Fin (T + 1), Rstar w' β' ≤
          (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) : ℝ) : ℂ) • margVOfW τStar w' := by
        have hs := margVOfW_truncateCQ τt (propG2 τt ℓ) w'
        have hstep := orthProj_loewner_mono (hP1 w') (ih_I3hi w')
        rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul] at hstep
        rwa [hτStar_eq, hs]
      have h2 : ∑ β' : Fin (T + 1), Rinf w' β' ≤
          (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) • margVOfW τInf w' := by
        have hstep := orthProj_loewner_mono (hP2' w') h1
        rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul] at hstep
        have hsmul : (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) : ℝ) : ℂ) •
            (P2' w' * margVOfW τStar w' * P2' w') ≤
            (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) : ℝ) : ℂ) • margVOfW τInf w' := by
          have hpow : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ) + 1)) =
              (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) * (1 - (2 : ℝ) ^ (-r))⁻¹ := by
            rw [show -(3 * (t : ℝ) + 1) = -(3 * (t : ℝ)) + (-1) by ring,
              Real.rpow_add h1mr_pos, Real.rpow_neg_one]
          rw [hpow, Complex.ofReal_mul, mul_smul, Matrix.le_iff, ← smul_sub]
          exact smul_ofReal_posSemidef (by positivity) (Matrix.le_iff.mp (hP2'_inf w').2.2)
        exact hstep.trans hsmul
      have ha_eq := margVOfW_truncateCQ τInf (propGa M τInf r a) w'
      have hstep := orthProj_loewner_mono (hPa a w') h2
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul] at hstep
      rwa [hτA_eq a, ha_eq]
    -- Propagate (I1) and (I3) to `Rab`.
    have hRab_I1 : ∀ a b w', margVOfW (sigmaOfTau (tauABOf M (τA a) a b) P) w' ≤
        (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
          ∑ β' : Fin (T + 1), (((2 : ℝ) ^ β'.val : ℝ) : ℂ) • Rab a w' β' := fun a b w' =>
      loewner_step_ab_I1 hM_sign hP_dist (hτA a) a b w' (hRa_psd a w')
        (hRa_zero a w' _ (by simp; omega)) (hRa_I1 a w') (hRa_I3lo a w')
    have hRab_I3 : ∀ a b w',
        margVOfW (tauABOf M (τA a) a b) w' ≤ ∑ β' : Fin (T + 1), Rab a w' β' ∧
        ∑ β' : Fin (T + 1), Rab a w' β' ≤
          (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) : ℝ) : ℂ) •
            margVOfW (tauABOf M (τA a) a b) w' := fun a b w' => by
      have hlem := loewner_step_ab_I3 (P := P) hM_sign h1mr_pos hτInf a b w'
        (hRa_zero a w' _ (by simp; omega))
        (by simpa only [τA, truncTauA_eq] using hRa_I3lo a w')
        (by simpa only [τA, truncTauA_eq] using hRa_I3hi a w')
      simpa only [Rab, τA, truncTauA_eq] using hlem
    have hRab_I3lo : ∀ a b w', margVOfW (tauABOf M (τA a) a b) w' ≤
        ∑ β' : Fin (T + 1), Rab a w' β' := fun a b w' => (hRab_I3 a b w').1
    have hRab_I3hi : ∀ a b w', ∑ β' : Fin (T + 1), Rab a w' β' ≤
        (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) : ℝ) : ℂ) •
          margVOfW (tauABOf M (τA a) a b) w' := fun a b w' => (hRab_I3 a b w').2
    -- Evolution identities for `margVOfW` at stage `t + 1`.
    have hsplit_τ : truncTau bp M ℓ r (t + 1) ht =
        ((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel (tauABOf M (τA a) a true) +
           applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel (tauABOf M (τA a) a false)) := by
      rw [truncTau_succ]
      exact evolveStepFamily_eq_sum_applyOnVW M (bp.step ⟨t, ht⟩) hτA
    have hmarg_τ : ∀ w, margVOfW (truncTau bp M ℓ r (t + 1) ht) w =
        condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a true))) +
           (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a false))))) w := by
      intro w
      rw [hsplit_τ]
      apply Matrix.ext; intro i j
      simp only [margVOfW_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul,
        condVOfVW_apply]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib]
      have h1 := congrFun (congrFun (margVOfW_applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
        (tauABOf_isCQSystem M (hτA a) a true).classicalXW w) i) j
      have h2 := congrFun (congrFun (margVOfW_applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
        (tauABOf_isCQSystem M (hτA a) a false).classicalXW w) i) j
      simp only [margVOfW_apply, condVOfVW_apply] at h1 h2
      rw [h1, h2]
    have hmarg_σ : ∀ w, margVOfW (sigmaOfTau (truncTau bp M ℓ r (t + 1) ht) P) w =
        condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (cqVWOfVBlocks (margVOfW (sigmaOfTau (tauABOf M (τA a) a true) P))) +
           (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (cqVWOfVBlocks (margVOfW (sigmaOfTau (tauABOf M (τA a) a false) P))))) w := by
      intro w
      have hsig_eq : sigmaOfTau (truncTau bp M ℓ r (t + 1) ht) P =
          ((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
            (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (sigmaOfTau (tauABOf M (τA a) a true) P) +
             applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (sigmaOfTau (tauABOf M (τA a) a false) P)) := by
        have hdiag_ab : ∀ a b x1 x2 p1 q1, x1 ≠ x2 →
            tauABOf M (τA a) a b (x1, p1) (x2, q1) = 0 := fun a b _ _ _ _ hne =>
          (tauABOf_isCQSystem M (hτA a) a b).classicalXW.apply_eq_zero (Or.inl hne)
        have hdiag_sab : ∀ a b x1 x2 p1 q1, x1 ≠ x2 →
            sigmaOfTau (tauABOf M (τA a) a b) P (x1, p1) (x2, q1) = 0 := fun a b x1 x2 p1 q1 hne =>
          by rw [sigmaOfTau_apply, hdiag_ab a b x1 x2 p1 q1 hne, mul_zero]
        apply Matrix.ext; rintro ⟨x, p⟩ ⟨x', q'⟩
        rw [sigmaOfTau_apply, hsplit_τ, Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul, smul_eq_mul]
        have hpull : (((Real.sqrt (P x) * Real.sqrt (P x') : ℝ) : ℂ) *
            ((Fintype.card A : ℂ)⁻¹ * ∑ a : A,
              (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel (tauABOf M (τA a) a true) +
               applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel (tauABOf M (τA a) a false))
                (x, p) (x', q'))) =
            (Fintype.card A : ℂ)⁻¹ * ∑ a : A,
              ((Real.sqrt (P x) * Real.sqrt (P x') : ℝ) : ℂ) *
                (applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel (tauABOf M (τA a) a true) +
                 applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel (tauABOf M (τA a) a false))
                  (x, p) (x', q') := by
          rw [← mul_assoc, mul_comm (((Real.sqrt (P x) * Real.sqrt (P x') : ℝ) : ℂ)), mul_assoc,
            Finset.mul_sum]
        rw [hpull]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.add_apply, Matrix.add_apply, mul_add]
        have hlin_s : ∀ b, ((Real.sqrt (P x) * Real.sqrt (P x') : ℝ) : ℂ) *
            applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel
              (tauABOf M (τA a) a b) (x, p) (x', q') =
            applyOnVW (bp.step ⟨t, ht⟩ a b).toQuantumChannel
              (sigmaOfTau (tauABOf M (τA a) a b) P) (x, p) (x', q') := by
          intro b
          rw [applyOnVW_eq_cqOfVWBlocks _ (hdiag_ab a b),
            applyOnVW_eq_cqOfVWBlocks _ (hdiag_sab a b), cqOfVWBlocks_apply, cqOfVWBlocks_apply]
          by_cases hx : x = x'
          · subst hx
            simp only [ite_true]
            have hcond_sm : condVW (sigmaOfTau (tauABOf M (τA a) a b) P) x =
                ((Real.sqrt (P x) * Real.sqrt (P x) : ℝ) : ℂ) •
                  condVW (tauABOf M (τA a) a b) x := by
              ext u v; simp [condVW_apply, sigmaOfTau_apply]
            rw [hcond_sm]
            change _ = ((bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap _) p q'
            rw [map_smul]; rfl
          · simp [hx]
        rw [hlin_s true, hlin_s false]
      rw [hsig_eq]
      apply Matrix.ext; intro i j
      simp only [margVOfW_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul,
        condVOfVW_apply]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib]
      have hcl : ∀ b, IsClassicalOnXW (sigmaOfTau (tauABOf M (τA a) a b) P) := fun b =>
        IsClassicalOnXW.of_forall fun x1 x2 v1 v2 w1 w2 hne => by
          rw [sigmaOfTau_apply, (tauABOf_isCQSystem M (hτA a) a b).classicalXW.apply_eq_zero hne,
            mul_zero]
      have h1 := congrFun (congrFun (margVOfW_applyOnVW (bp.step ⟨t, ht⟩ a true).toQuantumChannel
        (hcl true) w) i) j
      have h2 := congrFun (congrFun (margVOfW_applyOnVW (bp.step ⟨t, ht⟩ a false).toQuantumChannel
        (hcl false) w) i) j
      simp only [margVOfW_apply, condVOfVW_apply] at h1 h2
      rw [h1, h2]
    have hcondV_mono : ∀ (A B : Matrix (QubitBasis q × BitSpace m) (QubitBasis q × BitSpace m) ℂ)
        (w : BitSpace m), A ≤ B → condVOfVW A w ≤ condVOfVW B w := by
      intro A B w hAB
      rw [Matrix.le_iff] at hAB ⊢
      have hsub : condVOfVW B w - condVOfVW A w = condVOfVW (B - A) w := by
        ext i j; simp [condVOfVW_apply]
      rw [hsub]; exact posSemidef_condVOfVW hAB w
    have hsum_Rnext : ∀ w, ∑ β : Fin (T + 1), loewnerBadness bp M ℓ r P (t + 1) ht w β =
        condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
          ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
              (cqVWOfVBlocks fun w' => ∑ β : Fin (T + 1), Rab a w' β) +
           (bp.step ⟨t, ht⟩ a false).toQuantumChannel
              (cqVWOfVBlocks fun w' => ∑ β : Fin (T + 1), Rab a w' β))) w := by
      intro w
      have hlin : ∀ a b,
          (bp.step ⟨t, ht⟩ a b).toQuantumChannel
              (cqVWOfVBlocks fun w' => ∑ β : Fin (T + 1), Rab a w' β) =
            ∑ β : Fin (T + 1),
              (bp.step ⟨t, ht⟩ a b).toQuantumChannel (cqVWOfVBlocks fun w' => Rab a w' β) := by
        intro a b
        have hcq : cqVWOfVBlocks (fun w' => ∑ β : Fin (T + 1), Rab a w' β) =
            ∑ β : Fin (T + 1), cqVWOfVBlocks (fun w' => Rab a w' β) := by
          ext ⟨i, w1⟩ ⟨j, w2⟩
          simp only [cqVWOfVBlocks_apply, Matrix.sum_apply]
          by_cases hw : w1 = w2 <;> simp [hw]
        rw [hcq]; exact map_sum (bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap _ _
      simp_rw [hlin]
      apply Matrix.ext; intro i j
      simp only [hRnext, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, condVOfVW_apply,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w β
      rw [hRnext w β]
      refine posSemidef_condVOfVW ?_ w
      have hinv_eq : ((Fintype.card A : ℂ)⁻¹) = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv_eq]
      refine smul_ofReal_posSemidef (inv_nonneg.mpr hcardA.le) (posSemidef_sum _ fun a _ => ?_)
      have hblk_psd : (cqVWOfVBlocks (fun w' => Rab a w' β)).PosSemidef := by
        have h0 : (0 : Matrix (QubitBasis q × BitSpace m) (QubitBasis q × BitSpace m) ℂ) =
            cqVWOfVBlocks (fun _ => 0) := by ext ⟨i, w1⟩ ⟨j, w2⟩; simp [cqVWOfVBlocks_apply]
        have hle := cqVWOfVBlocks_mono (B₁ := fun _ => 0) (B₂ := fun w' => Rab a w' β)
          (fun w' => by rw [Matrix.le_iff, sub_zero]; exact hRab_psd a w' β)
        rw [← h0, Matrix.le_iff, sub_zero] at hle; exact hle
      exact ((bp.step ⟨t, ht⟩ a true).toQuantumChannel.posSemidef hblk_psd).add
        ((bp.step ⟨t, ht⟩ a false).toQuantumChannel.posSemidef hblk_psd)
    · intro w β hβ
      rw [hRnext w β]
      have hzero_ab : ∀ a w', Rab a w' β = 0 := by
        intro a w'
        simp only [Rab]
        split_ifs
        · rfl
        · have hpos : 0 < β.val := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          have h1 : β = ⟨k + 1, by omega⟩ := Fin.ext hk
          have hun : (unShiftBad T β).val = k := by rw [h1, unShiftBad_succ]
          rw [hRa_zero a w' _ (by omega), smul_zero]
        · rw [hRa_zero a w' _ (by omega), smul_zero]
      have hblk0 : ∀ a, cqVWOfVBlocks (fun w' => Rab a w' β) = 0 := fun a => by
        ext ⟨i, w1⟩ ⟨j, w2⟩; simp [cqVWOfVBlocks_apply, hzero_ab a w1]
      have hmap0 : ∀ a b, (bp.step ⟨t, ht⟩ a b).toQuantumChannel 0 = 0 := fun a b =>
        map_zero (bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap
      simp_rw [hblk0, hmap0, add_zero, Finset.sum_const_zero, smul_zero]
      ext i j; simp [condVOfVW_apply]
    · intro w
      rw [hmarg_σ w]
      have hrhs_pull : (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
            ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) •
              loewnerBadness bp M ℓ r P (t + 1) ht w β =
          condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
            ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (cqVWOfVBlocks fun w' => (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
                  ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab a w' β) +
             (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (cqVWOfVBlocks fun w' => (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
                  ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab a w' β))) w := by
        have hlin : ∀ a b,
            (bp.step ⟨t, ht⟩ a b).toQuantumChannel
                (cqVWOfVBlocks fun w' => (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
                  ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab a w' β) =
              (((2 : ℝ) ^ (-n) : ℝ) : ℂ) • ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) •
                (bp.step ⟨t, ht⟩ a b).toQuantumChannel (cqVWOfVBlocks fun w' => Rab a w' β) := by
          intro a b
          have hcq : cqVWOfVBlocks (fun w' => (((2 : ℝ) ^ (-n) : ℝ) : ℂ) •
              ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) • Rab a w' β) =
              (((2 : ℝ) ^ (-n) : ℝ) : ℂ) • ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) •
                cqVWOfVBlocks (fun w' => Rab a w' β) := by
            ext ⟨i, w1⟩ ⟨j, w2⟩
            simp only [cqVWOfVBlocks_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            by_cases hw : w1 = w2 <;> simp [hw]
          rw [hcq]
          change (bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap _ = _
          rw [map_smul, map_sum]
          congr 1; exact Finset.sum_congr rfl fun β _ => map_smul _ _ _
        simp_rw [hlin]
        apply Matrix.ext; intro i j
        simp only [hRnext, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, condVOfVW_apply,
          smul_eq_mul]
        let f : A → Fin (T + 1) → ℂ := fun a β =>
          (bp.step ⟨t, ht⟩ a true).toQuantumChannel (cqVWOfVBlocks fun w' => Rab a w' β)
              (i, w) (j, w) +
          (bp.step ⟨t, ht⟩ a false).toQuantumChannel (cqVWOfVBlocks fun w' => Rab a w' β)
              (i, w) (j, w)
        have hpullL : (((2 : ℝ) ^ (-n) : ℝ) : ℂ) * ∑ β : Fin (T + 1),
            (((2 : ℝ) ^ β.val : ℝ) : ℂ) * ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, f a β) =
            (Fintype.card A : ℂ)⁻¹ * ∑ a : A, (((2 : ℝ) ^ (-n) : ℝ) : ℂ) *
              ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) * f a β := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ β : Fin (T + 1), (((2 : ℝ) ^ (-n) : ℝ) : ℂ) * ((((2 : ℝ) ^ β.val : ℝ) : ℂ) *
                ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, f a β))
              = ∑ β : Fin (T + 1), ∑ a : A, (Fintype.card A : ℂ)⁻¹ *
                  ((((2 : ℝ) ^ (-n) : ℝ) : ℂ) * ((((2 : ℝ) ^ β.val : ℝ) : ℂ) * f a β)) := by
                refine Finset.sum_congr rfl fun β _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ a : A, ∑ β : Fin (T + 1), (Fintype.card A : ℂ)⁻¹ *
                  ((((2 : ℝ) ^ (-n) : ℝ) : ℂ) * ((((2 : ℝ) ^ β.val : ℝ) : ℂ) * f a β)) :=
                Finset.sum_comm
            _ = ∑ a : A, (Fintype.card A : ℂ)⁻¹ * ((((2 : ℝ) ^ (-n) : ℝ) : ℂ) *
                  ∑ β : Fin (T + 1), (((2 : ℝ) ^ β.val : ℝ) : ℂ) * f a β) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
        change (((2 : ℝ) ^ (-n) : ℝ) : ℂ) * ∑ β : Fin (T + 1),
            (((2 : ℝ) ^ β.val : ℝ) : ℂ) * ((Fintype.card A : ℂ)⁻¹ * ∑ a : A, f a β) = _
        rw [hpullL]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun β _ => by simp only [f]; ring
      rw [hrhs_pull]
      refine hcondV_mono _ _ w ?_
      rw [Matrix.le_iff, ← smul_sub, ← Finset.sum_sub_distrib]
      have hinv_eq : ((Fintype.card A : ℂ)⁻¹) = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv_eq]
      refine smul_ofReal_posSemidef (inv_nonneg.mpr hcardA.le) (posSemidef_sum _ fun a _ => ?_)
      have h1 := (bp.step ⟨t, ht⟩ a true).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I1 a true w')
      have h2 := (bp.step ⟨t, ht⟩ a false).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I1 a false w')
      simpa only [add_sub_add_comm] using (Matrix.le_iff.mp h1).add (Matrix.le_iff.mp h2)
    · intro β
      have htr_sum : ∑ w : BitSpace m, (loewnerBadness bp M ℓ r P (t + 1) ht w β).trace.re =
          (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ w' : BitSpace m,
            (2 : ℝ) * (Rab a w' β).trace.re := by
        have h1 : ∑ w : BitSpace m, (loewnerBadness bp M ℓ r P (t + 1) ht w β).trace.re =
            (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
              ((bp.step ⟨t, ht⟩ a true).toQuantumChannel (cqVWOfVBlocks (fun w' => Rab a w' β)) +
               (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                 (cqVWOfVBlocks (fun w' => Rab a w' β)))).trace.re := by
          simp only [hRnext, Matrix.trace, diag_apply, condVOfVW_apply, Complex.re_sum,
            Fintype.sum_prod_type]
          exact Finset.sum_comm
        rw [h1]
        have hinv_eq : ((Fintype.card A : ℂ)⁻¹) = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by simp
        rw [hinv_eq, trace_smul, trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trace_add, (bp.step ⟨t, ht⟩ a true).toQuantumChannel.trace_eq,
          (bp.step ⟨t, ht⟩ a false).toQuantumChannel.trace_eq, Complex.add_re]
        have htr_blk : (cqVWOfVBlocks (fun w' => Rab a w' β)).trace.re =
            ∑ w' : BitSpace m, (Rab a w' β).trace.re := by
          simp only [Matrix.trace, diag_apply, cqVWOfVBlocks_apply, ite_true, Complex.re_sum,
            Fintype.sum_prod_type]
          exact Finset.sum_comm
        rw [htr_blk, ← two_mul, Finset.mul_sum]
      rw [htr_sum, Finset.sum_comm, Finset.mul_sum]
      cases hβ : β.val with
      | zero =>
        have hstep : ∀ w' : BitSpace m, (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
            (2 : ℝ) * (Rab a w' β).trace.re ≤ (1 + (2 : ℝ) ^ (-r)) * (Rprev w' β).trace.re := by
          intro w'
          have ha_le : ∀ a : A, (2 : ℝ) * (Rab a w' β).trace.re ≤
              (1 + (2 : ℝ) ^ (-r)) * (Rprev w' β).trace.re := by
            intro a
            simp only [Rab, hβ, ite_true]
            split_ifs
            · simp only [trace_zero, Complex.zero_re, mul_zero]
              exact mul_nonneg (by positivity)
                (Complex.nonneg_iff.mp (ih_psd w' β).trace_nonneg).1
            · rw [trace_smul, smul_eq_mul, Complex.mul_re]
              simp only [c, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              have h1 := hRa_tr a w' β
              have h2 : 2 * ((1 + (2 : ℝ) ^ (-r)) / 2 * (Ra a w' β).trace.re) =
                  (1 + (2 : ℝ) ^ (-r)) * (Ra a w' β).trace.re := by ring
              rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
          calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (2 : ℝ) * (Rab a w' β).trace.re
              ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _a : A,
                  (1 + (2 : ℝ) ^ (-r)) * (Rprev w' β).trace.re :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_le a)
                  (inv_nonneg.mpr hcardA.le)
            _ = (1 + (2 : ℝ) ^ (-r)) * (Rprev w' β).trace.re := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hcardA.ne', one_mul]
        calc ∑ w' : BitSpace m, (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (2 : ℝ) * (Rab a w' β).trace.re
            ≤ ∑ w' : BitSpace m, (1 + (2 : ℝ) ^ (-r)) * (Rprev w' β).trace.re :=
              Finset.sum_le_sum fun w' _ => hstep w'
          _ = (1 + (2 : ℝ) ^ (-r)) * ∑ w' : BitSpace m, (Rprev w' β).trace.re :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1 + (2 : ℝ) ^ (-r)) * ((1 + (2 : ℝ) ^ (-r)) ^ t *
                (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih_I2 β) (by positivity)
          _ = (1 + (2 : ℝ) ^ (-r)) ^ (t + 1) * (2 : ℝ) ^ (-(k' - 1) * ((0 : ℕ) : ℝ)) *
                (Nat.choose (t + 1) 0 : ℝ) := by
              simp [hβ, pow_succ]; ring
      | succ k =>
        let βpred : Fin (T + 1) := ⟨k, by omega⟩
        have hun_eq : unShiftBad T β = βpred := by
          have h1 : β = ⟨k + 1, by omega⟩ := Fin.ext hβ
          rw [h1, unShiftBad_succ]
        have hbad_prob : ∀ w' : BitSpace m,
            ((Finset.univ.filter fun a : A => IsBadEvent M (τA a) P r w' a).card : ℝ) /
              (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (-(k' - 1)) := by
          intro w'
          have hVcard : Fintype.card (QubitBasis q) ≤ 2 ^ q := by rw [card_qubitBasis]
          have hlem := lemma_badness hM_sign hM hVcard hr7 hqr hq hℓ_eq hτt hP_nn hP_l2 w'
          simpa only [τA, truncTauA_eq, truncTauInf_eq, truncTauCirc_eq, truncTauStar_eq] using hlem
        have hstep : ∀ w' : BitSpace m, (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
              (2 : ℝ) * (Rab a w' β).trace.re ≤
            (1 + (2 : ℝ) ^ (-r)) * ((Rprev w' β).trace.re +
              (2 : ℝ) ^ (-(k' - 1)) * (Rprev w' βpred).trace.re) := by
          intro w'
          let Sw := Finset.univ.filter fun a : A => IsBadEvent M (τA a) P r w' a
          have ha_le : ∀ a : A, (2 : ℝ) * (Rab a w' β).trace.re ≤
              (1 + (2 : ℝ) ^ (-r)) * ((Rprev w' β).trace.re +
                if a ∈ Sw then (Rprev w' βpred).trace.re else 0) := by
            intro a
            have hnn1 := (Complex.nonneg_iff.mp (ih_psd w' β).trace_nonneg).1
            by_cases hbad : IsBadEvent M (τA a) P r w' a
            · have hmem : a ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbad⟩
              simp only [Rab, hbad, ite_true, hβ, Nat.succ_ne_zero, ite_false, hun_eq, hmem,
                trace_smul, smul_eq_mul, Complex.mul_re, c, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero]
              have h1 := hRa_tr a w' βpred
              have h2 : 2 * ((1 + (2 : ℝ) ^ (-r)) / 2 * (Ra a w' βpred).trace.re) =
                  (1 + (2 : ℝ) ^ (-r)) * (Ra a w' βpred).trace.re := by ring
              rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            · have hnmem : a ∉ Sw := by simp [Sw, hbad]
              simp only [Rab, hbad, ite_false, hnmem, add_zero, trace_smul, smul_eq_mul,
                Complex.mul_re, c, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              have h1 := hRa_tr a w' β
              have h2 : 2 * ((1 + (2 : ℝ) ^ (-r)) / 2 * (Ra a w' β).trace.re) =
                  (1 + (2 : ℝ) ^ (-r)) * (Ra a w' β).trace.re := by ring
              rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
          calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (2 : ℝ) * (Rab a w' β).trace.re
              ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (1 + (2 : ℝ) ^ (-r)) *
                  ((Rprev w' β).trace.re + if a ∈ Sw then (Rprev w' βpred).trace.re else 0) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_le a)
                  (inv_nonneg.mpr hcardA.le)
            _ = (1 + (2 : ℝ) ^ (-r)) * ((Rprev w' β).trace.re +
                  ((Sw.card : ℝ) / (Fintype.card A : ℝ)) * (Rprev w' βpred).trace.re) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                  nsmul_eq_mul, div_eq_inv_mul]
                field_simp [hcardA.ne']
            _ ≤ (1 + (2 : ℝ) ^ (-r)) * ((Rprev w' β).trace.re +
                  (2 : ℝ) ^ (-(k' - 1)) * (Rprev w' βpred).trace.re) := by
                refine mul_le_mul_of_nonneg_left (add_le_add_right
                  (mul_le_mul_of_nonneg_right (hbad_prob w')
                    (Complex.nonneg_iff.mp (ih_psd w' βpred).trace_nonneg).1) _) (by positivity)
        calc ∑ w' : BitSpace m, (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (2 : ℝ) * (Rab a w' β).trace.re
            ≤ ∑ w' : BitSpace m, (1 + (2 : ℝ) ^ (-r)) * ((Rprev w' β).trace.re +
                (2 : ℝ) ^ (-(k' - 1)) * (Rprev w' βpred).trace.re) :=
              Finset.sum_le_sum fun w' _ => hstep w'
          _ = (1 + (2 : ℝ) ^ (-r)) * ((∑ w' : BitSpace m, (Rprev w' β).trace.re) +
                (2 : ℝ) ^ (-(k' - 1)) * ∑ w' : BitSpace m, (Rprev w' βpred).trace.re) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (1 + (2 : ℝ) ^ (-r)) *
                ((1 + (2 : ℝ) ^ (-r)) ^ t * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
                  (Nat.choose t β.val : ℝ) +
                 (2 : ℝ) ^ (-(k' - 1)) * ((1 + (2 : ℝ) ^ (-r)) ^ t *
                   (2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ)) * (Nat.choose t βpred.val : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (ih_I2 β) (mul_le_mul_of_nonneg_left (ih_I2 βpred) (by positivity)))
                (by positivity)
          _ = (1 + (2 : ℝ) ^ (-r)) ^ (t + 1) * (2 : ℝ) ^ (-(k' - 1) * ((k + 1 : ℕ) : ℝ)) *
                (Nat.choose (t + 1) (k + 1) : ℝ) := by
              have hpow : (2 : ℝ) ^ (-(k' - 1)) * (2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ)) =
                  (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; simp only [βpred, hβ, Nat.cast_add, Nat.cast_one]; ring
              have hch : (Nat.choose (t + 1) (k + 1) : ℝ) =
                  (Nat.choose t β.val : ℝ) + (Nat.choose t βpred.val : ℝ) := by
                simp only [βpred, hβ, Nat.choose_succ_succ, Nat.cast_add]; ring
              rw [pow_succ, hch, ← hβ]
              calc (1 + (2 : ℝ) ^ (-r)) *
                    ((1 + (2 : ℝ) ^ (-r)) ^ t * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
                      (Nat.choose t β.val : ℝ) +
                     (2 : ℝ) ^ (-(k' - 1)) * ((1 + (2 : ℝ) ^ (-r)) ^ t *
                       (2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ)) * (Nat.choose t βpred.val : ℝ)))
                  = (1 + (2 : ℝ) ^ (-r)) * (1 + (2 : ℝ) ^ (-r)) ^ t *
                      ((2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ) +
                       ((2 : ℝ) ^ (-(k' - 1)) * (2 : ℝ) ^ (-(k' - 1) * (βpred.val : ℝ))) *
                         (Nat.choose t βpred.val : ℝ)) := by ring
                _ = (1 + (2 : ℝ) ^ (-r)) ^ t * (1 + (2 : ℝ) ^ (-r)) *
                      (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
                      ((Nat.choose t β.val : ℝ) + (Nat.choose t βpred.val : ℝ)) := by
                  rw [hpow]; ring
    · intro w
      rw [hmarg_τ w, hsum_Rnext w]
      refine hcondV_mono _ _ w ?_
      rw [Matrix.le_iff, ← smul_sub, ← Finset.sum_sub_distrib]
      have hinv_eq : ((Fintype.card A : ℂ)⁻¹) = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv_eq]
      refine smul_ofReal_posSemidef (inv_nonneg.mpr hcardA.le) (posSemidef_sum _ fun a _ => ?_)
      have h1 := (bp.step ⟨t, ht⟩ a true).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I3lo a true w')
      have h2 := (bp.step ⟨t, ht⟩ a false).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I3lo a false w')
      simpa only [add_sub_add_comm] using (Matrix.le_iff.mp h1).add (Matrix.le_iff.mp h2)
    · intro w
      rw [hmarg_τ w, hsum_Rnext w]
      set Cnext : ℂ := (((1 - (2 : ℝ) ^ (-r)) ^ (-(3 * ((t + 1 : ℕ) : ℝ))) : ℝ) : ℂ)
      have hrhs_pull : Cnext • condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
            ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a true))) +
             (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a false))))) w =
          condVOfVW (((Fintype.card A : ℂ)⁻¹) • ∑ a : A,
            ((bp.step ⟨t, ht⟩ a true).toQuantumChannel
                (cqVWOfVBlocks fun w' => Cnext • margVOfW (tauABOf M (τA a) a true) w') +
             (bp.step ⟨t, ht⟩ a false).toQuantumChannel
                (cqVWOfVBlocks fun w' => Cnext • margVOfW (tauABOf M (τA a) a false) w'))) w := by
        have hlin : ∀ a b,
            (bp.step ⟨t, ht⟩ a b).toQuantumChannel
                (cqVWOfVBlocks fun w' => Cnext • margVOfW (tauABOf M (τA a) a b) w') =
              Cnext • (bp.step ⟨t, ht⟩ a b).toQuantumChannel
                (cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a b))) := by
          intro a b
          have hcq : cqVWOfVBlocks (fun w' => Cnext • margVOfW (tauABOf M (τA a) a b) w') =
              Cnext • cqVWOfVBlocks (margVOfW (tauABOf M (τA a) a b)) := by
            ext ⟨i, w1⟩ ⟨j, w2⟩
            simp only [cqVWOfVBlocks_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases hw : w1 = w2 <;> simp [hw]
          rw [hcq]; exact map_smul (bp.step ⟨t, ht⟩ a b).toQuantumChannel.toLinearMap Cnext _
        simp_rw [hlin]
        apply Matrix.ext; intro i j
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, condVOfVW_apply,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hrhs_pull]
      refine hcondV_mono _ _ w ?_
      rw [Matrix.le_iff, ← smul_sub, ← Finset.sum_sub_distrib]
      have hinv_eq : ((Fintype.card A : ℂ)⁻¹) = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      rw [hinv_eq]
      refine smul_ofReal_posSemidef (inv_nonneg.mpr hcardA.le) (posSemidef_sum _ fun a _ => ?_)
      have h1 := (bp.step ⟨t, ht⟩ a true).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I3hi a true w')
      have h2 := (bp.step ⟨t, ht⟩ a false).toQuantumChannel.mono
        (cqVWOfVBlocks_mono fun w' => hRab_I3hi a false w')
      simpa only [add_sub_add_comm] using (Matrix.le_iff.mp h1).add (Matrix.le_iff.mp h2)

end LoewnerDecomposition

end Papers.arxiv_2303_00209
