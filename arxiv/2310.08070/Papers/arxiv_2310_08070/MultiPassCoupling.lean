module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.MultiPassSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass `TruncatedPass` and `CoupledPasses` Instantiations (`arXiv:2310.08070`)

This module characterizes `mpReachPassCore` via the recursive edge-admissibility predicate
`mpEdgeOK` and instantiates both `TruncatedPass` (`SignificantState`) and `CoupledPasses`
(`Potential`) for every pass of a multi-pass `BridgedBP`.

## Main definitions

- `mpEdgeOK`, `mpPotEdgeOK`: recursive edge-admissibility predicates for `mpReachPassCore`.
- `mpTruncatedPass`: instantiates `TruncatedPass` for pass `j` starting at a layer-`0` state `u₀`.
- `mpCoupledPasses`: instantiates `CoupledPasses` pairing pass `j` and pass `j + 1`.

## Main results

- `mpReachPassCore_succ_iff_edgeOK`: exact edge-level characterization of `mpReachPassCore`.
-/

namespace Papers.arxiv_2310_08070

public section

private theorem mp_massOf_pos_of_reach_and_label {X Ω : Type*} [Fintype X] [Fintype Ω]
    {R : X × Ω → Prop} {M_a : X → ℤˣ} {b : ℤˣ} {p : X × Ω}
    (hR : R p) (hM : M_a p.1 = b) :
    0 < massOf (fun x => M_a x = b) (condDistX R) := by
  classical
  have hR_pos : 0 < unifProb R := (unifProb_pos_iff R).mpr ⟨p, hR⟩
  have hnum_pos : 0 < unifProb (fun q : X × Ω => q.1 = p.1 ∧ R q) :=
    (unifProb_pos_iff _).mpr ⟨p, rfl, hR⟩
  have hpx_pos : 0 < condDistX R p.1 := by
    rw [condDistX_eq_div_unifProb]
    exact div_pos hnum_pos hR_pos
  rw [massOf_eq_sum]
  have hle : (if M_a p.1 = b then condDistX R p.1 else 0) ≤
      ∑ x : X, if M_a x = b then condDistX R x else 0 :=
    Finset.single_le_sum (f := fun x => if M_a x = b then condDistX R x else 0)
      (fun x _ => by split_ifs <;> [exact condDistX_nonneg _ _; exact le_rfl])
      (Finset.mem_univ p.1)
  simp only [hM, ↓reduceIte] at hle
  exact lt_of_lt_of_le hpx_pos hle

/-! ### Edge-Level Characterization of `mpReachPassCore` -/

section EdgeChar

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
variable (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
variable (k_ext r_ext ell ell_sigv : ℝ)

/-- Recursive edge-admissibility predicate for `mpReachPassCore` at pass `j < q`, layer `k < T`:
collects all non-`SigV` stopping checks at passes `0..j`, plus `0 < massOf (M a · = b) Pu`. -/
@[expose] noncomputable def mpEdgeOK :
    (j : ℕ) → j < q → (k : ℕ) → k < T →
      MPState V (mpChCap ell) (mpCbCap ell) j → A → ℤˣ → Prop
  | 0, hj, k, hk, u, a, b =>
    let Pu := condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k (Nat.le_of_lt hk) u)
    l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    0 < massOf (fun x => M a x = b) Pu
  | j + 1, hj, k, hk, u, a, b =>
    let Pu := condDistX
      (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u)
    let isHigh := mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
    let isBad : Prop :=
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M a x)) Pu|
    let Δ := biasDelta (massOf (fun x => M a x = b) Pu)
    let chNext : ℕ :=
      by classical exact if isHigh then (u.curCh (Fin.last (j + 1))).val + 1
        else (u.curCh (Fin.last (j + 1))).val
    let cbNext : ℕ :=
      by classical exact if isHigh then (u.curCb (Fin.last (j + 1))).val + Δ
        else (u.curCb (Fin.last (j + 1))).val
    mpEdgeOK j (by omega) k hk u.prevCur a b ∧
    l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
    ¬ (isBad ∧ ¬ isHigh) ∧
    chNext ≤ mpChCap ell (j + 1) ∧
    cbNext ≤ mpCbCap ell (j + 1) ∧
    0 < massOf (fun x => M a x = b) Pu

/-- Pre-`cb`-overflow edge-admissibility predicate for `CoupledPasses` at pass `j + 1 < q`. -/
@[expose] noncomputable def mpPotEdgeOK (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) (b : ℤˣ) : Prop :=
  let Pu := condDistX
    (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u)
  let isHigh := mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
  let isBad : Prop :=
    2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
      |innerX (fun x => signReal (M a x)) Pu|
  let chNext : ℕ :=
    by classical exact if isHigh then (u.curCh (Fin.last (j + 1))).val + 1
      else (u.curCh (Fin.last (j + 1))).val
  mpEdgeOK step M k_ext r_ext ell ell_sigv j (by omega) k hk u.prevCur a b ∧
  l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
  ¬ (isBad ∧ ¬ isHigh) ∧
  chNext ≤ mpChCap ell (j + 1)

theorem mpEdgeOK_l2 :
    ∀ (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < T)
      (u : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) (b : ℤˣ),
      mpEdgeOK step M k_ext r_ext ell ell_sigv j hj k hk u a b →
      ∀ t : Fin (j + 1),
        l2Norm (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
          k (Nat.le_of_lt hk) (u.projCur t.val (Nat.le_of_lt_succ t.isLt)))) <
          (2 : ℝ) ^ (mpEllS ell t.val) * (Fintype.card X : ℝ)⁻¹ := by
  intro j
  induction j with
  | zero =>
    intro hj k hk u a b h t
    rw [Fin.eq_zero t]
    simpa only [Fin.val_zero, MPState.projCur_self] using h.1
  | succ j ih =>
    intro hj k hk u a b h t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simpa only [Fin.val_last, MPState.projCur_self] using h.2.1
    · have hle : t'.val ≤ j := Nat.le_of_lt_succ t'.isLt
      have hproj : u.projCur t'.val (Nat.le_succ_of_le hle) = u.prevCur.projCur t'.val hle :=
        MPState.projCur_le u t'.val hle
      simpa only [Fin.val_castSucc, hproj] using ih (by omega) k hk u.prevCur a b h.1 t'

/-- Exact edge-level characterization of `mpReachPassCore` at step `k + 1`. -/
theorem mpReachPassCore_succ_iff_edgeOK :
    ∀ (j : ℕ) (hj : j < q) (k : ℕ) (hk : k + 1 ≤ T)
      (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj (k + 1) hk v p ↔
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) j,
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k (Nat.le_of_succ_le hk) u p ∧
          (∀ t : Fin (j + 1),
            condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
              k (Nat.le_of_succ_le hk) (u.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
          mpEdgeOK step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) ∧
          mpStepCore step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v := by
  intro j
  induction j with
  | zero =>
    intro hj k hk v p
    rw [mpReachPassCore_zero_succ_iff]
    constructor
    · rintro ⟨u, hru, hl2, hval, hbad, rfl⟩
      refine ⟨u, hru, fun t => ?_, ⟨hl2, hbad, mp_massOf_pos_of_reach_and_label hru rfl⟩,
        mpStepCore_zero_eq step M k_ext r_ext ell ell_sigv hj k hk u _ _⟩
      rw [Fin.eq_zero t]
      simpa only [Fin.val_zero, MPState.projCur_self] using hval
    · rintro ⟨u, hru, hval, ⟨hl2, hbad, _⟩, rfl⟩
      have hv0 := hval 0
      simp only [Fin.val_zero, MPState.projCur_self] at hv0
      exact ⟨u, hru, hl2, hv0, hbad,
        mpStepCore_zero_eq step M k_ext r_ext ell ell_sigv hj k hk u _ _⟩
  | succ j ih =>
    intro hj k hk v p
    constructor
    · intro hr
      have hst_all :=
        (mpReachPassCore_struct step M k_ext r_ext ell ell_sigv (j + 1) hj).2.1 k hk v p hr
      rw [mpReachPassCore_succ_succ_iff] at hr
      rcases hr with ⟨u, hru, hpc, hpn, hl2, hval, hbad, hch, hcb, hs, he, hech, hecb, _, _, _⟩
      rcases hst_all with ⟨u₂, hru₂, hsh₂, hstep₂⟩
      have hshu : MPState.SameHistory u u₂ :=
        ⟨hs.symm.trans hsh₂.1.symm, he.symm.trans hsh₂.2.1.symm,
         hech.symm.trans hsh₂.2.2.1.symm, hecb.symm.trans hsh₂.2.2.2.symm⟩
      have hu_eq : u = u₂ :=
        mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv (j + 1) hj k
          (Nat.le_of_succ_le hk) u u₂ p hshu hru hru₂
      subst hu_eq
      rcases (ih (by omega) k hk v.prevCur p).mp hpn with ⟨u', hru', hval', hedge', hstep'⟩
      have hsh_prev : MPState.SameHistory u' u.prevCur := by
        have h1 := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j (by omega) k hk u'
          (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
        rw [hstep'] at h1
        exact ⟨h1.1.trans (congrArg (· ∘ Fin.castSucc) hs),
          h1.2.1.trans (congrArg (· ∘ Fin.castSucc) he),
          h1.2.2.1.trans (by funext t; exact congrFun hech t.castSucc),
          h1.2.2.2.trans (by funext t; exact congrFun hecb t.castSucc)⟩
      have hu'_eq : u' = u.prevCur :=
        mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv j (by omega) k
          (Nat.le_of_succ_le hk) u' u.prevCur p hsh_prev hru' hpc
      subst hu'_eq
      have hh_iff := mpHighCore_succ_iff step M k_ext r_ext ell ell_sigv j hj k hk u (p.2 ⟨k, hk⟩)
      refine ⟨u, hru, fun t => ?_, ?_, hstep₂⟩
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · simpa only [Fin.val_last, MPState.projCur_self] using hval
        · have hle : t'.val ≤ j := Nat.le_of_lt_succ t'.isLt
          have hproj : u.projCur t'.val (Nat.le_succ_of_le hle) = u.prevCur.projCur t'.val hle :=
            MPState.projCur_le u t'.val hle
          simpa only [Fin.val_castSucc, hproj] using hval' t'
      · refine ⟨hedge', hl2, fun ⟨hb, hnh⟩ => hbad ⟨hb, fun h => hnh (hh_iff.mpr h)⟩, ?_, ?_,
          mp_massOf_pos_of_reach_and_label hru rfl⟩
        · classical
          by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
          · have h1 : (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u) := hh_iff.mp hh
            simpa only [hh, h1, ↓reduceIte] using hch
          · have h1 : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
            simpa only [hh, h1, ↓reduceIte] using hch
        · classical
          by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
          · have h1 : (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u) := hh_iff.mp hh
            simpa only [hh, h1, ↓reduceIte] using hcb
          · have h1 : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
            simpa only [hh, h1, ↓reduceIte] using hcb
    · rintro ⟨u, hru, hval, ⟨hedge_prev, hl2, hbad, hch, hcb, _⟩, rfl⟩
      classical
      have hpc := mpReachPassCore_implies_prevCur step M k_ext r_ext ell ell_sigv j hj k
        (Nat.le_of_succ_le hk) u p hru
      have hpn : mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) (k + 1) hk
          (mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)).prevCur p := by
        rw [mpStepCore_prevCur, ih (by omega) k hk]
        refine ⟨u.prevCur, hpc, fun t => ?_, hedge_prev, rfl⟩
        have hle : t.val ≤ j := Nat.le_of_lt_succ t.isLt
        have hproj : u.projCur t.val (Nat.le_succ_of_le hle) = u.prevCur.projCur t.val hle :=
          MPState.projCur_le u t.val hle
        have ht := hval t.castSucc
        simpa only [Fin.val_castSucc, hproj] using ht
      have hvlast := hval (Fin.last (j + 1))
      simp only [Fin.val_last, MPState.projCur_self] at hvlast
      have hh_iff := mpHighCore_succ_iff step M k_ext r_ext ell ell_sigv j hj k hk u (p.2 ⟨k, hk⟩)
      have hsh := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
        (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)
      have hch_raw : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
            condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
              (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                (Nat.le_of_succ_le hk) u)
          then (u.curCh (Fin.last (j + 1))).val + 1
          else (u.curCh (Fin.last (j + 1))).val) ≤ mpChCap ell (j + 1) := by
        by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
        · simpa only [hh, hh_iff.mp hh, ↓reduceIte] using hch
        · have h1 : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
          simpa only [hh, h1, ↓reduceIte] using hch
      have hcb_raw : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
            condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
              (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                (Nat.le_of_succ_le hk) u)
          then (u.curCb (Fin.last (j + 1))).val +
            biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
              (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                (Nat.le_of_succ_le hk) u)))
          else (u.curCb (Fin.last (j + 1))).val) ≤ mpCbCap ell (j + 1) := by
        by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
        · simpa only [hh, hh_iff.mp hh, ↓reduceIte] using hcb
        · have h1 : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
          simpa only [hh, h1, ↓reduceIte] using hcb
      rw [mpReachPassCore_succ_succ_iff]
      refine ⟨u, hru, hpc, hpn, hl2, hvlast, fun ⟨hb, hnh⟩ => hbad ⟨hb, fun h => hnh (hh_iff.mp h)⟩,
        hch_raw, hcb_raw, hsh.1.symm, hsh.2.1.symm, hsh.2.2.1.symm, hsh.2.2.2.symm,
        mpStepCore_curV_last step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u _ _, ?_, ?_⟩
      · ext
        by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
        · have hch' : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
            simpa only [hh, ↓reduceIte] using hch
          have hcb' : (u.curCb (Fin.last (j + 1))).val +
              biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u))) ≤ mpCbCap ell (j + 1) := by
            simpa only [hh, ↓reduceIte] using hcb
          have hc := (mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').1
          simpa only [hh_iff.mp hh, ↓reduceIte] using hc
        · have hnh' : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
          have hc := (mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).1
          simpa only [hnh', ↓reduceIte] using hc
      · ext
        by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u (p.2 ⟨k, hk⟩)
        · have hch' : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
            simpa only [hh, ↓reduceIte] using hch
          have hcb' : (u.curCb (Fin.last (j + 1))).val +
              biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u))) ≤ mpCbCap ell (j + 1) := by
            simpa only [hh, ↓reduceIte] using hcb
          have hc := (mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').2
          simpa only [hh_iff.mp hh, ↓reduceIte] using hc
        · have hnh' : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_iff.mpr h)
          have hc := (mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).2
          simpa only [hnh', ↓reduceIte] using hc

end EdgeChar

/-! ### `TruncatedPass` and `CoupledPasses` Instantiations for Pass `j` -/

section Instantiations

variable {q T : ℕ} {V A X : Type*} [Fintype V] [Fintype A] [Fintype X]

theorem mpSameHistory_symm {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    {u₁ u₂ : MPState V chCap cbCap j} (h : MPState.SameHistory u₁ u₂) :
    MPState.SameHistory u₂ u₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem mpSameHistory_trans {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    {u₁ u₂ u₃ : MPState V chCap cbCap j}
    (h12 : MPState.SameHistory u₁ u₂) (h23 : MPState.SameHistory u₂ u₃) :
    MPState.SameHistory u₁ u₃ :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

private theorem eq_of_sameHistory_isLayerZero {V : Type*} {chCap cbCap : ℕ → ℕ} {j : ℕ}
    {u₁ u₂ : MPState V chCap cbCap j} (hsh : MPState.SameHistory u₁ u₂)
    (h1 : u₁.IsLayerZero) (h2 : u₂.IsLayerZero) : u₁ = u₂ := by
  ext t
  · exact congrFun hsh.1 t
  · exact congrFun hsh.2.1 t
  · exact congrArg Fin.val (congrFun hsh.2.2.1 t)
  · exact congrArg Fin.val (congrFun hsh.2.2.2 t)
  · rw [h1.1, h2.1]; exact congrFun hsh.1 t
  · exact (h1.2.1 t).trans (h2.2.1 t).symm
  · exact (h1.2.2 t).trans (h2.2.2 t).symm

/-- Instantiate `TruncatedPass` for pass `j < q` starting from a layer-`0` state `u₀`. -/
noncomputable def mpTruncatedPass [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j < q)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (hu₀ : u₀.IsLayerZero) :
    TruncatedPass T (MPState V (mpChCap ell) (mpCbCap ell) j) A X M k_ext r_ext
      (mpEllS ell j) ell_sigv (if j = 0 then (0 : ℝ) else ell) (mpEllBias ell j) where
  start := u₀
  step i u a b := mpStepCore step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b
  ch _ u := (u.curCh (Fin.last j)).val
  cb _ u := (u.curCb (Fin.last j)).val
  j := j + 1
  hj := Nat.succ_pos j
  reach i u p :=
    MPState.SameHistory u₀ u ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt_succ i.isLt) u p
  high i u a := mpHighCore step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a
  sigValAll i u x :=
    ∃ t : Fin (j + 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
      condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
        i.val (Nat.le_of_lt i.isLt) (u.projCur t.val (Nat.le_of_lt_succ t.isLt))) x
  canTraverse i u a b := mpEdgeOK step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b
  edgeReach i u a b p :=
    MPState.SameHistory u₀ u ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p ∧
    (¬ ∃ t : Fin (j + 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
      condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
        i.val (Nat.le_of_lt i.isLt) (u.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1) ∧
    p.2 i = a ∧ M a p.1 = b ∧
    mpEdgeOK step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b
  ch_zero := hu₀.2.1 (Fin.last j)
  cb_zero := hu₀.2.2 (Fin.last j)
  reach_zero v p := by
    change u₀.SameHistory v ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj 0 (Nat.zero_le T) v p ↔ v = u₀
    rw [mpReachPassCore_zero]
    constructor
    · rintro ⟨hsh, hv0⟩; exact (eq_of_sameHistory_isLayerZero hsh hu₀ hv0).symm
    · rintro rfl; exact ⟨⟨rfl, rfl, rfl, rfl⟩, hu₀⟩
  reach_disjoint i u₁ u₂ p h1 h2 :=
    mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt_succ i.isLt)
      u₁ u₂ p (mpSameHistory_trans (mpSameHistory_symm h1.1) h2.1) h1.2 h2.2
  reach_prefix i u x a₁ a₂ h :=
    and_congr_right fun _ =>
      mpReachPassCore_prefix step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u x
        a₁ a₂ h
  edgeReach_iff _ _ _ _ _ := by
    constructor
    · rintro ⟨hsh, hr, hns, ha, hM, hcan⟩; exact ⟨⟨hsh, hr⟩, hns, ha, hM, hcan⟩
    · rintro ⟨⟨hsh, hr⟩, hns, ha, hM, hcan⟩; exact ⟨hsh, hr, hns, ha, hM, hcan⟩
  reach_succ i v p := by
    dsimp only [Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨hshv, hr⟩
      rw [mpReachPassCore_succ_iff_edgeOK] at hr
      rcases hr with ⟨u, hru, hval, hedge, hst⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u
        (p.2 i) (M (p.2 i) p.1)
      rw [hst] at hsh_uv
      refine ⟨u, p.2 i, M (p.2 i) p.1,
        ⟨mpSameHistory_trans hshv (mpSameHistory_symm hsh_uv), hru, ?_, rfl, rfl, hedge⟩, hst⟩
      rintro ⟨t, ht⟩
      exact not_lt.mpr ht (hval t)
    · rintro ⟨u, a, b, ⟨hshu, hru, hns, rfl, rfl, hedge⟩, rfl⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u
        (p.2 i) (M (p.2 i) p.1)
      refine ⟨mpSameHistory_trans hshu hsh_uv, ?_⟩
      rw [mpReachPassCore_succ_iff_edgeOK]
      exact ⟨u, hru, fun t => not_le.mp fun h => hns ⟨t, h⟩, hedge, rfl⟩
  not_sig_of_canTraverse i u a b hcan hu := by
    dsimp only [Fin.val_castSucc] at hu ⊢
    rcases (unifProb_pos_iff _).mp hu with ⟨_, hsh, _⟩
    have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p) =
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
          (Nat.le_of_lt i.isLt) u) :=
      condDistX_congr fun _ => and_iff_right hsh
    rw [hcd]
    have hl2 := mpEdgeOK_l2 step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b hcan
      (Fin.last j)
    simp only [Fin.val_last, MPState.projCur_self] at hl2
    exact le_of_lt hl2
  not_sigValAll_le i u _ _ _ x hns := by
    dsimp only [Fin.val_castSucc]
    by_cases hsh : MPState.SameHistory u₀ u
    · have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
            mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p) =
          condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
            (Nat.le_of_lt i.isLt) u) :=
        condDistX_congr fun _ => and_iff_right hsh
      rw [hcd]
      exact le_of_lt (not_le.mp fun h => hns ⟨Fin.last j, by simpa [MPState.projCur_self] using h⟩)
    · have h0 : unifProb (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p) =
          0 := by
        rw [unifProb_eq_zero_iff]; intro _ h; exact hsh h.1
      rw [condDistX_eq_div_unifProb, h0, div_zero]
      positivity
  sigValAll_tail i u a b hcan hu := by
    dsimp only [Fin.val_castSucc] at hu ⊢
    rcases (unifProb_pos_iff _).mp hu with ⟨_, hsh, _⟩
    have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p) =
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
          (Nat.le_of_lt i.isLt) u) :=
      condDistX_congr fun _ => and_iff_right hsh
    rw [hcd]
    have hl2_all := mpEdgeOK_l2 step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b hcan
    have hlast : l2Norm (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
        (Nat.le_of_lt i.isLt) u)) ≤ (2 : ℝ) ^ (mpEllS ell j) * (Fintype.card X : ℝ)⁻¹ := by
      have h := hl2_all (Fin.last j)
      simp only [Fin.val_last, MPState.projCur_self] at h
      exact le_of_lt h
    let Q : Fin ((j + 1) - 1) → X → ℝ := fun t =>
      condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
        i.val (Nat.le_of_lt i.isLt) (u.projCur t.val (by omega)))
    have hQ_l2 : ∀ t : Fin ((j + 1) - 1),
        l2Norm (Q t) ≤ (2 : ℝ) ^ (mpEllS ell j) * (Fintype.card X : ℝ)⁻¹ := by
      intro t
      have ht := hl2_all ⟨t.val, by omega⟩
      refine (le_of_lt ht).trans
        (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _)))
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mpEllS_mono hell (by omega))
    have h := claim_v1_sig_value_stop (X := X) (j := j + 1) (ell_s := mpEllS ell j)
      (ell_sigv := ell_sigv) (Nat.succ_pos j) (condDistX_nonneg _) Q
      (fun t => condDistX_nonneg _) hlast hQ_l2
    have hcongr : massOf (fun x : X =>
          ∃ t : Fin (j + 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
              i.val (Nat.le_of_lt i.isLt) (u.projCur t.val (Nat.le_of_lt_succ t.isLt))) x)
          (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
            (Nat.le_of_lt i.isLt) u)) =
        massOf (fun x : X =>
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
            condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
              (Nat.le_of_lt i.isLt) u) x ∨
          ∃ t : Fin ((j + 1) - 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Q t x)
          (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
            (Nat.le_of_lt i.isLt) u)) := by
      refine massOf_congr (fun x => ?_) _
      constructor
      · rintro ⟨t, ht⟩
        refine Fin.lastCases ?_ (fun t' => ?_) t ht
        · intro h; left; simpa only [Fin.val_last, MPState.projCur_self] using h
        · intro h; right; exact ⟨⟨t'.val, by omega⟩, h⟩
      · rintro (h | ⟨t, ht⟩)
        · exact ⟨Fin.last j, by simpa only [Fin.val_last, MPState.projCur_self] using h⟩
        · exact ⟨⟨t.val, by omega⟩, ht⟩
    rw [hcongr]; exact h
  high_card i u := mpHighCore_unifProb_le step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u
  nonHigh_unbiased i u a b hcan hnh hu := by
    dsimp only [Fin.val_castSucc] at hu ⊢
    rcases (unifProb_pos_iff _).mp hu with ⟨_, hsh, _⟩
    have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt i.isLt) u p) =
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
          (Nat.le_of_lt i.isLt) u) :=
      condDistX_congr fun _ => and_iff_right hsh
    rw [hcd]
    have hnbad : |innerX (fun x => signReal (M a x))
        (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
          (Nat.le_of_lt i.isLt) u))| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
      cases j with
      | zero => exact hcan.2.1
      | succ j' =>
        by_contra hge
        push Not at hge
        exact hcan.2.2.1 ⟨hge, hnh⟩
    have hu' : 0 < unifProb (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val
        (Nat.le_of_lt i.isLt) u) := lt_of_lt_of_le hu (unifProb_mono fun _ h => h.2)
    exact (innerX_sign_to_massOf_bounds (sum_condDistX hu') b hnbad).1
  nonHigh_counters i u a b _ hnh := by
    cases j with
    | zero =>
      have hch0 : (u.curCh (Fin.last 0)).val = 0 := by
        have := (u.curCh (Fin.last 0)).isLt
        simp only [Fin.val_last, mpChCap_zero] at this
        omega
      have hcb0 : (u.curCb (Fin.last 0)).val = 0 := by
        have := (u.curCb (Fin.last 0)).isLt
        simp only [Fin.val_last, mpCbCap_zero] at this
        omega
      rw [mpStepCore_zero_eq]
      exact ⟨by rw [hch0], by rw [hcb0]⟩
    | succ j' =>
      exact mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j' hj i.val i.isLt u a b hnh
  high_counters i u a b hcan hh hu := by
    cases j with
    | zero =>
      exact False.elim ((mpHighCore_zero_iff step M k_ext r_ext ell ell_sigv hj i.val i.isLt u a).mp
        hh)
    | succ j' =>
      classical
      dsimp only [Fin.val_castSucc] at hu ⊢
      rcases (unifProb_pos_iff _).mp hu with ⟨_, hsh, _⟩
      have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
            mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
              (Nat.le_of_lt i.isLt) u p) =
          condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
            (Nat.le_of_lt i.isLt) u) :=
        condDistX_congr fun _ => and_iff_right hsh
      rw [hcd]
      have hch_ok : (u.curCh (Fin.last (j' + 1))).val + 1 ≤ mpChCap ell (j' + 1) := by
        have h := hcan.2.2.2.1; simpa only [hh, ↓reduceIte] using h
      have hcb_ok : (u.curCb (Fin.last (j' + 1))).val +
          biasDelta (massOf (fun x => M a x = b)
            (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
              (Nat.le_of_lt i.isLt) u))) ≤ mpCbCap ell (j' + 1) := by
        have h := hcan.2.2.2.2.1; simpa only [hh, ↓reduceIte] using h
      have hp : 0 < massOf (fun x => M a x = b)
          (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
            (Nat.le_of_lt i.isLt) u)) := hcan.2.2.2.2.2
      rcases mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j' hj i.val i.isLt u a b
          hh hch_ok hcb_ok with ⟨hch_eq, hcb_eq⟩
      refine ⟨hch_eq, ?_, ?_, ?_⟩
      · rw [hcb_eq]; omega
      · have h1 : ((u.curCb (Fin.last (j' + 1))).val +
            biasDelta (massOf (fun x => M a x = b)
              (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
                (Nat.le_of_lt i.isLt) u))) : ℝ) ≤ (mpCbCap ell (j' + 1) : ℝ) := by
          exact_mod_cast hcb_ok
        have hcap := mpCbCap_le hell (j' + 1)
        have h2 : (0 : ℝ) ≤ ((u.curCb (Fin.last (j' + 1))).val : ℝ) := Nat.cast_nonneg _
        rw [hcb_eq]; push_cast; linarith
      · have hu' : 0 < unifProb (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
            (Nat.le_of_lt i.isLt) u) := lt_of_lt_of_le hu (unifProb_mono fun _ h => h.2)
        have hp1 : massOf (fun x => M a x = b)
            (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
              (Nat.le_of_lt i.isLt) u)) ≤ 1 :=
          (massOf_le_sum _ (condDistX_nonneg _)).trans (le_of_eq (sum_condDistX hu'))
        have hdiff : ((mpStepCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val i.isLt u a b
            |>.curCb (Fin.last (j' + 1))).val : ℝ) - ((u.curCb (Fin.last (j' + 1))).val : ℝ) =
          (biasDelta (massOf (fun x => M a x = b)
            (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
              (Nat.le_of_lt i.isLt) u))) : ℝ) := by
          rw [hcb_eq]; push_cast; ring
        rw [hdiff]
        have hlt := two_rpow_neg_biasDelta_sub_one_lt hp hp1
        rw [show -(biasDelta (massOf (fun x => M a x = b)
            (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
              (Nat.le_of_lt i.isLt) u))) : ℝ) - 1 =
            -((biasDelta (massOf (fun x => M a x = b)
              (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j' + 1) hj i.val
                (Nat.le_of_lt i.isLt) u))) : ℝ) + 1) by ring]
        exact le_of_lt hlt
  ch_le _ u _ := by
    cases j with
    | zero =>
      have h0 : (u.curCh (Fin.last 0)).val = 0 := by
        have := (u.curCh (Fin.last 0)).isLt
        simp only [Fin.val_last, mpChCap_zero] at this
        omega
      simp only [h0, Nat.cast_zero, ↓reduceIte, le_rfl]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (u.curCh (Fin.last (j' + 1))).isLt)).trans
        (mpChCap_le hell (j' + 1))
  cb_le _ u _ :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (u.curCb (Fin.last j)).isLt)).trans (mpCbCap_le hell j)

theorem mpTruncatedPass_j [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j < q)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (hu₀ : u₀.IsLayerZero) :
    (mpTruncatedPass step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
      hell j hj u₀ hu₀).j = j + 1 := by
  rfl

theorem mpTruncatedPass_reach [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j < q)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    (mpTruncatedPass step M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
      hell j hj u₀ hu₀).reach i u p ↔
      MPState.SameHistory u₀ u ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj i.val (Nat.le_of_lt_succ i.isLt) u p :=
  Iff.rfl

/-- Instantiate `CoupledPasses` pairing pass `j` and pass `j + 1` (`j + 1 < q`) for a fixed
layer-`0` state `u₀` of pass `j + 1`. -/
noncomputable def mpCoupledPasses [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero) :
    CoupledPasses T (MPState V (mpChCap ell) (mpCbCap ell) j)
      (MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) A X M r_ext η₁ ell
      (mpEllBias ell (j + 1)) where
  start₁ := u₀.prevCur
  start₂ := u₀
  step₁ i u' a b := mpStepCore step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a b
  step₂ i u a b := mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a b
  proj _ u := u.prevCur
  proj_start := rfl
  proj_step i u a b := mpStepCore_prevCur step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b
  cb₁ _ u' := (u'.curCb (Fin.last j)).val
  cb₁_zero := hu₀.2.2 (Fin.last j).castSucc
  ch₂ _ u := (u.curCh (Fin.last (j + 1))).val
  cb₂ _ u := (u.curCb (Fin.last (j + 1))).val
  ch₂_zero := hu₀.2.1 (Fin.last (j + 1))
  cb₂_zero := hu₀.2.2 (Fin.last (j + 1))
  reach₁ i u' p :=
    MPState.SameHistory u₀.prevCur u' ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) i.val
      (Nat.le_of_lt_succ i.isLt) u' p
  reach₂ i u p :=
    MPState.SameHistory u₀ u ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
      (Nat.le_of_lt_succ i.isLt) u p
  edgeReach₁ i u' a b p :=
    MPState.SameHistory u₀.prevCur u' ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) i.val (Nat.le_of_lt i.isLt) u' p ∧
    (∀ t : Fin (j + 1),
      condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
        i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
    mpEdgeOK step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a b ∧
    p.2 i = a ∧ M a p.1 = b
  edgeReach₂ i u a b p :=
    MPState.SameHistory u₀ u ∧
    mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt) u p ∧
    (∀ t : Fin (j + 2),
      condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
        i.val (Nat.le_of_lt i.isLt) (u.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
    mpEdgeOK step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a b ∧
    p.2 i = a ∧ M a p.1 = b
  high₂ i u a := mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a
  potEdgeOK i u a b := mpPotEdgeOK step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b
  reach₁_zero u' p := by
    change u₀.prevCur.SameHistory u' ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) 0 (Nat.zero_le T) u' p ↔
        u' = u₀.prevCur
    rw [mpReachPassCore_zero]
    constructor
    · rintro ⟨hsh, hv0⟩
      exact (eq_of_sameHistory_isLayerZero hsh (MPState.isLayerZero_prevCur hu₀) hv0).symm
    · rintro rfl; exact ⟨⟨rfl, rfl, rfl, rfl⟩, MPState.isLayerZero_prevCur hu₀⟩
  reach₂_zero u p := by
    change u₀.SameHistory u ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj 0 (Nat.zero_le T) u p ↔ u = u₀
    rw [mpReachPassCore_zero]
    constructor
    · rintro ⟨hsh, hv0⟩; exact (eq_of_sameHistory_isLayerZero hsh hu₀ hv0).symm
    · rintro rfl; exact ⟨⟨rfl, rfl, rfl, rfl⟩, hu₀⟩
  reach₁_disjoint i u₁ u₂ p h1 h2 :=
    mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv j (by omega) i.val
      (Nat.le_of_lt_succ i.isLt) u₁ u₂ p (mpSameHistory_trans (mpSameHistory_symm h1.1) h2.1)
      h1.2 h2.2
  reach₂_disjoint i u₁ u₂ p h1 h2 :=
    mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
      (Nat.le_of_lt_succ i.isLt) u₁ u₂ p (mpSameHistory_trans (mpSameHistory_symm h1.1) h2.1)
      h1.2 h2.2
  reach₂_prefix i u x a₁ a₂ h :=
    and_congr_right fun _ =>
      mpReachPassCore_prefix step M k_ext r_ext ell ell_sigv (j + 1) hj i.val (Nat.le_of_lt i.isLt)
        u x a₁ a₂ h
  reach₂_implies_reach₁ i u p h :=
    ⟨⟨congrArg (· ∘ Fin.castSucc) h.1.1, congrArg (· ∘ Fin.castSucc) h.1.2.1,
      by funext t; exact congrFun h.1.2.2.1 t.castSucc,
      by funext t; exact congrFun h.1.2.2.2 t.castSucc⟩,
     mpReachPassCore_implies_prevCur step M k_ext r_ext ell ell_sigv j hj i.val
       (Nat.le_of_lt_succ i.isLt) u p h.2⟩
  edgeReach₁_disjoint i e₁ e₂ hne p := by
    rintro ⟨⟨hs1, hr1, _, _, ha1, hM1⟩, ⟨hs2, hr2, _, _, ha2, hM2⟩⟩
    apply hne
    have hu : e₁.1 = e₂.1 := mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv j (by omega)
      i.val (Nat.le_of_lt i.isLt) e₁.1 e₂.1 p (mpSameHistory_trans (mpSameHistory_symm hs1) hs2)
      hr1 hr2
    have ha : e₁.2.1 = e₂.2.1 := ha1.symm.trans ha2
    have hb : e₁.2.2 = e₂.2.2 := by rw [← hM1, ha, hM2]
    exact Prod.ext hu (Prod.ext ha hb)
  reach₁_succ i v' p := by
    dsimp only [Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨hshv, hr⟩
      rw [mpReachPassCore_succ_iff_edgeOK] at hr
      rcases hr with ⟨u', hru', hval, hedge, hst⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j (by omega) i.val
        i.isLt u' (p.2 i) (M (p.2 i) p.1)
      rw [hst] at hsh_uv
      exact ⟨u', p.2 i, M (p.2 i) p.1,
        ⟨mpSameHistory_trans hshv (mpSameHistory_symm hsh_uv), hru', hval, hedge, rfl, rfl⟩, hst⟩
    · rintro ⟨u', a, b, ⟨hshu, hru', hval, hedge, rfl, rfl⟩, rfl⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j (by omega) i.val
        i.isLt u' (p.2 i) (M (p.2 i) p.1)
      refine ⟨mpSameHistory_trans hshu hsh_uv, ?_⟩
      rw [mpReachPassCore_succ_iff_edgeOK]
      exact ⟨u', hru', hval, hedge, rfl⟩
  edgeReach₂_disjoint i e₁ e₂ hne p := by
    rintro ⟨⟨hs1, hr1, _, _, ha1, hM1⟩, ⟨hs2, hr2, _, _, ha2, hM2⟩⟩
    apply hne
    have hu : e₁.1 = e₂.1 := mpReachPassCore_disjoint step M k_ext r_ext ell ell_sigv (j + 1) hj
      i.val (Nat.le_of_lt i.isLt) e₁.1 e₂.1 p (mpSameHistory_trans (mpSameHistory_symm hs1) hs2)
      hr1 hr2
    have ha : e₁.2.1 = e₂.2.1 := ha1.symm.trans ha2
    have hb : e₁.2.2 = e₂.2.2 := by rw [← hM1, ha, hM2]
    exact Prod.ext hu (Prod.ext ha hb)
  reach₂_succ i v p := by
    dsimp only [Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨hshv, hr⟩
      rw [mpReachPassCore_succ_iff_edgeOK] at hr
      rcases hr with ⟨u, hru, hval, hedge, hst⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        i.isLt u (p.2 i) (M (p.2 i) p.1)
      rw [hst] at hsh_uv
      exact ⟨u, p.2 i, M (p.2 i) p.1,
        ⟨mpSameHistory_trans hshv (mpSameHistory_symm hsh_uv), hru, hval, hedge, rfl, rfl⟩, hst⟩
    · rintro ⟨u, a, b, ⟨hshu, hru, hval, hedge, rfl, rfl⟩, rfl⟩
      have hsh_uv := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        i.isLt u (p.2 i) (M (p.2 i) p.1)
      refine ⟨mpSameHistory_trans hshu hsh_uv, ?_⟩
      rw [mpReachPassCore_succ_iff_edgeOK]
      exact ⟨u, hru, hval, hedge, rfl⟩
  edgeReach₂_spec i u a b p he := by
    rcases he with ⟨hshu, hru, hval, ⟨hedge_prev, hl2, hbad, hch, _, _⟩, ha, hM⟩
    refine ⟨⟨hshu, hru⟩, ha, hM, ⟨hedge_prev, hl2, hbad, hch⟩, ?_⟩
    refine ⟨⟨congrArg (· ∘ Fin.castSucc) hshu.1, congrArg (· ∘ Fin.castSucc) hshu.2.1,
        by funext t; exact congrFun hshu.2.2.1 t.castSucc,
        by funext t; exact congrFun hshu.2.2.2 t.castSucc⟩,
      mpReachPassCore_implies_prevCur step M k_ext r_ext ell ell_sigv j hj i.val
        (Nat.le_of_lt i.isLt) u p hru, fun t => ?_, hedge_prev, ha, hM⟩
    have hle : t.val ≤ j := Nat.le_of_lt_succ t.isLt
    have hproj : u.projCur t.val (Nat.le_succ_of_le hle) = u.prevCur.projCur t.val hle :=
      MPState.projCur_le u t.val hle
    have ht := hval t.castSucc
    simpa only [Fin.val_castSucc, hproj] using ht
  edgeReach₁_lower i u' a' b' hepos := by
    classical
    dsimp only [Fin.val_castSucc]
    rcases (unifProb_pos_iff _).mp hepos with ⟨p₀, hshu', hru₀, _, hedge', _, _⟩
    set R₁ := mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) i.val
      (Nat.le_of_lt i.isLt) u'
    have hu' : 0 < unifProb R₁ := (unifProb_pos_iff _).mpr ⟨p₀, hru₀⟩
    set P₁ := condDistX R₁
    let goodX : X → Prop := fun x =>
      (∀ t : Fin (j + 1),
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
          i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) x <
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧ M a' x = b'
    let badX : X → Prop := fun x =>
      ∃ t : Fin (j + 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
          i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) x
    have hr1_eq : unifProb (fun p => MPState.SameHistory u₀.prevCur u' ∧ R₁ p) = unifProb R₁ :=
      unifProb_congr fun _ => and_iff_right hshu'
    have hprob_eq : unifProb (fun p =>
          MPState.SameHistory u₀.prevCur u' ∧ R₁ p ∧
          (∀ t : Fin (j + 1),
            condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
              i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
              (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
          mpEdgeOK step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a' b' ∧
          p.2 i = a' ∧ M a' p.1 = b') =
        (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * massOf goodX P₁ := by
      have hc : unifProb (fun p =>
            MPState.SameHistory u₀.prevCur u' ∧ R₁ p ∧
            (∀ t : Fin (j + 1),
              condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
                i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
                (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
            mpEdgeOK step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a' b' ∧
            p.2 i = a' ∧ M a' p.1 = b') =
          unifProb (fun p => R₁ p ∧ goodX p.1 ∧ p.2 i = a') :=
        unifProb_congr fun _ => by simp only [hshu', hedge', goodX, true_and]; tauto
      rw [hc, unifProb_prefix_and_coord i R₁
        (mpReachPassCore_prefix step M k_ext r_ext ell ell_sigv j (by omega) i.val
          (Nat.le_of_lt i.isLt) u') goodX a',
        unifProb_and_of_X_pred_massOf R₁ goodX, mul_assoc]
    have hsplit : massOf (fun x => M a' x = b') P₁ - massOf badX P₁ ≤ massOf goodX P₁ := by
      rw [massOf_eq_sum, massOf_eq_sum, massOf_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn := condDistX_nonneg R₁ x
      by_cases h1 : M a' x = b' <;> by_cases h2 : badX x
      · have hng : ¬ goodX x := fun ⟨hg, _⟩ => by rcases h2 with ⟨t, ht⟩; exact not_lt.mpr ht (hg t)
        simp only [h1, h2, hng, ↓reduceIte, sub_self, le_rfl]
      · have hg : goodX x := ⟨fun t => not_le.mp fun h => h2 ⟨t, h⟩, h1⟩
        simp only [h1, h2, hg, ↓reduceIte, sub_zero, le_rfl]
      · have hng : ¬ goodX x := fun ⟨_, hm⟩ => h1 hm
        simp only [h1, h2, hng, ↓reduceIte, zero_sub]; linarith
      · have hng : ¬ goodX x := fun ⟨_, hm⟩ => h1 hm
        simp only [h1, h2, hng, ↓reduceIte, sub_self, le_rfl]
    have hbad_le : massOf badX P₁ ≤
        ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) := by
      have hl2_all := mpEdgeOK_l2 step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u'
        a' b' hedge'
      have hlast : l2Norm P₁ ≤ (2 : ℝ) ^ (mpEllS ell j) * (Fintype.card X : ℝ)⁻¹ := by
        have h := hl2_all (Fin.last j)
        simp only [Fin.val_last, MPState.projCur_self] at h
        exact le_of_lt h
      let Q : Fin ((j + 1) - 1) → X → ℝ := fun t =>
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
          i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (by omega)))
      have hQ_l2 : ∀ t : Fin ((j + 1) - 1),
          l2Norm (Q t) ≤ (2 : ℝ) ^ (mpEllS ell j) * (Fintype.card X : ℝ)⁻¹ := by
        intro t
        have ht := hl2_all ⟨t.val, by omega⟩
        refine (le_of_lt ht).trans
          (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _)))
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mpEllS_mono hell (by omega))
      have h := claim_v1_sig_value_stop (X := X) (j := j + 1) (ell_s := mpEllS ell j)
        (ell_sigv := ell_sigv) (Nat.succ_pos j) (condDistX_nonneg _) Q
        (fun t => condDistX_nonneg _) hlast hQ_l2
      refine (massOf_mono (fun x hx => ?_) (condDistX_nonneg _)).trans h
      rcases hx with ⟨t, ht⟩
      refine Fin.lastCases ?_ (fun t' => ?_) t ht
      · intro h; left; simpa only [Fin.val_last, MPState.projCur_self] using h
      · intro h; right; exact ⟨⟨t'.val, by omega⟩, h⟩
    rw [hr1_eq, hprob_eq]
    cases j with
    | zero =>
      have hlow : (1 / 2 : ℝ) - (2 : ℝ) ^ (-r_ext) ≤ massOf (fun x => M a' x = b') P₁ :=
        (innerX_sign_to_massOf_bounds (sum_condDistX hu') b' hedge'.2.1).1
      have hcb_eq : (u'.curCb (Fin.last 0)).val =
          ((mpStepCore step M k_ext r_ext ell ell_sigv 0 (by omega) i.val i.isLt u' a' b').curCb
            (Fin.last 0)).val := by
        have h1 : (u'.curCb (Fin.last 0)).val = 0 := by
          have := (u'.curCb (Fin.last 0)).isLt
          simp only [Fin.val_last, mpCbCap_zero] at this
          omega
        rw [h1, mpStepCore_zero_eq]
      rw [hcb_eq]
      have hfac : (1 / 2 : ℝ) - η₁ ≤ massOf goodX P₁ := by linarith
      calc (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) * unifProb R₁ *
              (2 : ℝ) ^ (((mpStepCore step M k_ext r_ext ell ell_sigv 0 (by omega) i.val i.isLt u'
                a' b').curCb (Fin.last 0)).val : ℝ)
          = (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * ((1 / 2 : ℝ) - η₁) *
              (2 : ℝ) ^ (((mpStepCore step M k_ext r_ext ell ell_sigv 0 (by omega) i.val i.isLt u'
                a' b').curCb (Fin.last 0)).val : ℝ) := by ring
        _ ≤ (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * massOf goodX P₁ *
              (2 : ℝ) ^ (((mpStepCore step M k_ext r_ext ell ell_sigv 0 (by omega) i.val i.isLt u'
                a' b').curCb (Fin.last 0)).val : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (le_of_lt hu'))) (Real.rpow_nonneg (by norm_num) _)
    | succ j' =>
      by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j' + 1) (by omega) i.val i.isLt
          u' a'
      · have hch_ok : (u'.curCh (Fin.last (j' + 1))).val + 1 ≤ mpChCap ell (j' + 1) := by
          have h := hedge'.2.2.2.1; simpa only [hh, ↓reduceIte] using h
        have hcb_ok : (u'.curCb (Fin.last (j' + 1))).val +
            biasDelta (massOf (fun x => M a' x = b') P₁) ≤ mpCbCap ell (j' + 1) := by
          have h := hedge'.2.2.2.2.1; simpa only [hh, ↓reduceIte] using h
        have hp : 0 < massOf (fun x => M a' x = b') P₁ := hedge'.2.2.2.2.2
        have hp1 : massOf (fun x => M a' x = b') P₁ ≤ 1 :=
          (massOf_le_sum _ (condDistX_nonneg _)).trans (le_of_eq (sum_condDistX hu'))
        have hcb_eq := (mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j' (by omega)
          i.val i.isLt u' a' b' hh hch_ok hcb_ok).2
        set Δ : ℕ := biasDelta (massOf (fun x => M a' x = b') P₁)
        have hΔ_le : (Δ : ℝ) ≤ mpEllBias ell (j' + 1) := by
          have h1 : Δ ≤ mpCbCap ell (j' + 1) := le_trans (Nat.le_add_left _ _) hcb_ok
          exact (Nat.cast_le.mpr h1).trans (mpCbCap_le hell (j' + 1))
        have hlow : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) ≤ massOf (fun x => M a' x = b') P₁ := by
          have hlt := two_rpow_neg_biasDelta_sub_one_lt hp hp1
          have heq : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) = (2 : ℝ) ^ (-((Δ : ℝ) + 1)) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [heq]; exact le_of_lt hlt
        have hmul_good : (1 / 2 : ℝ) - η₁ ≤ massOf goodX P₁ * (2 : ℝ) ^ (Δ : ℝ) := by
          have h1 : (1 / 2 : ℝ) - ((j' + 1 + 1 : ℕ) : ℝ) *
                (2 : ℝ) ^ ((Δ : ℝ) + 2 * mpEllS ell (j' + 1) - ell_sigv) ≤
              massOf goodX P₁ * (2 : ℝ) ^ (Δ : ℝ) := by
            have hstep := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) -
                  ((j' + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell (j' + 1) - ell_sigv) ≤
                massOf goodX P₁ by linarith) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Δ : ℝ))
            have hlhs : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) -
                  ((j' + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell (j' + 1) - ell_sigv)) *
                (2 : ℝ) ^ (Δ : ℝ) =
                (1 / 2 : ℝ) - ((j' + 1 + 1 : ℕ) : ℝ) *
                  (2 : ℝ) ^ ((Δ : ℝ) + 2 * mpEllS ell (j' + 1) - ell_sigv) := by
              rw [sub_mul, mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
                mul_one, mul_assoc, ← Real.rpow_add (by norm_num)]
              congr 3; ring
            linarith
          have h2 : ((j' + 1 + 1 : ℕ) : ℝ) *
                (2 : ℝ) ^ ((Δ : ℝ) + 2 * mpEllS ell (j' + 1) - ell_sigv) ≤ η₁ := by
            refine (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Nat.cast_nonneg _)).trans hη_high
          linarith
        rw [hcb_eq, Nat.cast_add, Real.rpow_add (by norm_num)]
        calc (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) * unifProb R₁ *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ)
            = (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * ((1 / 2 : ℝ) - η₁) *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ) := by ring
          _ ≤ (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * (massOf goodX P₁ * (2 : ℝ) ^ (Δ : ℝ)) *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmul_good
                  (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_lt hu')))
                (Real.rpow_nonneg (by norm_num) _)
          _ = (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * massOf goodX P₁ *
                ((2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ) * (2 : ℝ) ^ (Δ : ℝ)) := by
              ring
      · have hnbad : |innerX (fun x => signReal (M a' x)) P₁| <
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
          by_contra hge; push Not at hge; exact hedge'.2.2.1 ⟨hge, hh⟩
        have hlow : (1 / 2 : ℝ) - (2 : ℝ) ^ (-r_ext) ≤ massOf (fun x => M a' x = b') P₁ :=
          (innerX_sign_to_massOf_bounds (sum_condDistX hu') b' hnbad).1
        have hcb_eq := (mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j' (by omega)
          i.val i.isLt u' a' b' hh).2
        rw [hcb_eq]
        have hfac : (1 / 2 : ℝ) - η₁ ≤ massOf goodX P₁ := by linarith
        calc (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) * unifProb R₁ *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ)
            = (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * ((1 / 2 : ℝ) - η₁) *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ) := by ring
          _ ≤ (Fintype.card A : ℝ)⁻¹ * unifProb R₁ * massOf goodX P₁ *
                (2 : ℝ) ^ ((u'.curCb (Fin.last (j' + 1))).val : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac
                  (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_of_lt hu')))
                (Real.rpow_nonneg (by norm_num) _)
  nonHigh₂_upper i u a b hpot hnh hu := by
    dsimp only [Fin.val_castSucc] at hu ⊢
    rcases (unifProb_pos_iff _).mp hu with ⟨_, hsh, _⟩
    have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt i.isLt) u p) =
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt i.isLt) u) :=
      condDistX_congr fun _ => and_iff_right hsh
    rw [hcd]
    have hnbad : |innerX (fun x => signReal (M a x))
        (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt i.isLt) u))| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
      by_contra hge; push Not at hge; exact hpot.2.2.1 ⟨hge, hnh⟩
    have hu' : 0 < unifProb (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        (Nat.le_of_lt i.isLt) u) := lt_of_lt_of_le hu (unifProb_mono fun _ h => h.2)
    exact (innerX_sign_to_massOf_bounds (sum_condDistX hu') b hnbad).2
  nonHigh₂_counters i u a b _ hnh _ :=
    mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b hnh
  high₂_counters i u a b _ hh he := by
    classical
    dsimp only [Fin.val_castSucc] at he ⊢
    rcases (unifProb_pos_iff _).mp he with ⟨_, hsh, _, _, hedge, _, _⟩
    have hcd : condDistX (fun p => MPState.SameHistory u₀ u ∧
          mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt i.isLt) u p) =
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
          (Nat.le_of_lt i.isLt) u) :=
      condDistX_congr fun _ => and_iff_right hsh
    rw [hcd]
    have hch_ok : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
      have h := hedge.2.2.2.1; simpa only [hh, ↓reduceIte] using h
    have hcb_ok : (u.curCb (Fin.last (j + 1))).val +
        biasDelta (massOf (fun x => M a x = b)
          (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
            (Nat.le_of_lt i.isLt) u))) ≤ mpCbCap ell (j + 1) := by
      have h := hedge.2.2.2.2.1; simpa only [hh, ↓reduceIte] using h
    exact mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b hh
      hch_ok hcb_ok
  ch₂_le _ u _ :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (u.curCh (Fin.last (j + 1))).isLt)).trans
      (mpChCap_le hell (j + 1))

theorem mpCoupledPasses_reach₁_iff [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u' : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).reach₁ i u' p ↔
      MPState.SameHistory u₀.prevCur u' ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) i.val
        (Nat.le_of_lt_succ i.isLt) u' p :=
  Iff.rfl

theorem mpCoupledPasses_reach₂_iff [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A)) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).reach₂ i u p ↔
      MPState.SameHistory u₀ u ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val
        (Nat.le_of_lt_succ i.isLt) u p :=
  Iff.rfl

theorem mpCoupledPasses_cb₁_eq [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u' : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).cb₁ i u' = (u'.curCb (Fin.last j)).val := by
  rfl

theorem mpCoupledPasses_cb₂_eq [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).cb₂ i u = (u.curCb (Fin.last (j + 1))).val := by
  rfl

theorem mpCoupledPasses_proj_eq [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin (T + 1)) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).proj i u = u.prevCur := by
  rfl

theorem mpCoupledPasses_step₁_eq [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin T) (u' : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) (b : ℤˣ) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).step₁ i u' a b =
      mpStepCore step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a b := by
  rfl

theorem mpCoupledPasses_high₂_iff [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin T) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).high₂ i u a ↔
      mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj i.val i.isLt u a :=
  Iff.rfl

theorem mpCoupledPasses_potEdgeOK_iff [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin T) (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) (b : ℤˣ) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).potEdgeOK i u a b ↔
      mpPotEdgeOK step M k_ext r_ext ell ell_sigv j hj i.val i.isLt u a b :=
  Iff.rfl

theorem mpCoupledPasses_edgeReach₁_iff [Nonempty A] [Nonempty X]
    (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
    {k_ext r_ext ell ell_sigv η₁ : ℝ} (hell : 0 ≤ ell) (j : ℕ) (hj : j + 1 < q)
    (hη_nonHigh : (2 : ℝ) ^ (-r_ext) +
      ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (hη_high : ((j + 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (mpEllBias ell j + 2 * mpEllS ell j - ell_sigv) ≤ η₁)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (hu₀ : u₀.IsLayerZero)
    (i : Fin T) (u' : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) (b : ℤˣ)
    (p : X × (Fin T → A)) :
    (mpCoupledPasses step M (k_ext := k_ext) (ell_sigv := ell_sigv) hell j hj hη_nonHigh hη_high
      u₀ hu₀).edgeReach₁ i u' a b p ↔
      MPState.SameHistory u₀.prevCur u' ∧
      mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) i.val (Nat.le_of_lt i.isLt)
        u' p ∧
      (∀ t : Fin (j + 1),
        condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv t.val (by omega)
          i.val (Nat.le_of_lt i.isLt) (u'.projCur t.val (Nat.le_of_lt_succ t.isLt))) p.1 <
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) ∧
      mpEdgeOK step M k_ext r_ext ell ell_sigv j (by omega) i.val i.isLt u' a b ∧
      p.2 i = a ∧ M a p.1 = b :=
  Iff.rfl

end Instantiations

end

end Papers.arxiv_2310_08070
