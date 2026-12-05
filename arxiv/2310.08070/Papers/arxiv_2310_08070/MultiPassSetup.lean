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

public import Papers.arxiv_2310_08070.MultiPassParams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Step-Only Core Reachability and Reflection Trick (`arXiv:2310.08070`)

This module defines the step-only truncated multi-pass reachability `mpReachPassCore`,
`mpReachFullCore`, `mpHighCore`, and `mpStepCore` (manifestly independent of `start` and `bridge`,
yielding the fixing-internal-randomness property of `missing-multi-pass.tex:1-55`), together with
untruncated modified slices and the hybrid-input reflection identity (`equ:reflection-trick`,
`multi-pass-transfer.tex:642-656`).
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### Step-Only Core Truncated Reachability & Bridge-Invariance (`missing-multi-pass.tex:1-55`) -/

section CoreReach

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
variable (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
variable (k_ext r_ext ell ell_sigv : ℝ)

/-- Mutual definition of step-only truncated reachability `mpReachPassCore` (`v'_j → u`) and
`mpReachFullCore` (`v₀ → u`, conditioned on `u`'s remembered transcript history, independent of
`start` and `bridge`!). Returned as a pair `(passReach, fullReach)` for pass `j < q` and layer
`k ≤ T`. -/
noncomputable def mpReachPair :
    (j : ℕ) → j < q → (k : ℕ) → k ≤ T →
      (MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin T → A) → Prop) ×
      (MPState V (mpChCap ell) (mpCbCap ell) j → X × (Fin T → A) → Prop)
  | 0, hj, 0, _ =>
    let R0 : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin T → A) → Prop :=
      fun u _ => u.IsLayerZero
    (R0, R0)
  | 0, hj, k + 1, hk =>
    let prev := mpReachPair 0 hj k (Nat.le_of_succ_le hk)
    let Rk : MPState V (mpChCap ell) (mpCbCap ell) 0 → X × (Fin T → A) → Prop := fun v p =>
      ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        let Ru := prev.1 u
        let Pu := condDistX Ru
        let a := p.2 ⟨k, hk⟩
        let b := M a p.1
        Ru p ∧
        l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        |innerX (fun x => signReal (M a x)) Pu| <
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
        v = ⟨u.starts, u.ends, u.endCh, u.endCb,
             fun _ => step ⟨0, hj⟩ ⟨k, hk⟩ (u.curV ⟨0, Nat.zero_lt_one⟩) a b,
             fun _ => ⟨0, Nat.zero_lt_succ _⟩,
             fun _ => ⟨0, Nat.zero_lt_succ _⟩⟩
    (Rk, Rk)
  | j + 1, hj, 0, _ =>
    let prevPassEnd := (mpReachPair j (by omega) T le_rfl).2
    let Rpass : MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → X × (Fin T → A) → Prop :=
      fun u _ => u.IsLayerZero
    let Rfull : MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → X × (Fin T → A) → Prop :=
      fun u p => prevPassEnd u.prevFinal p ∧ u.IsLayerZero
    (Rpass, Rfull)
  | j + 1, hj, k + 1, hk =>
    let prevLayer := mpReachPair (j + 1) hj k (Nat.le_of_succ_le hk)
    let prevPassEnd := (mpReachPair j (by omega) T le_rfl).2
    let prevPassCur := (mpReachPair j (by omega) k (Nat.le_of_succ_le hk)).1
    let prevPassNext := (mpReachPair j (by omega) (k + 1) hk).1
    let Rpass : MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → X × (Fin T → A) → Prop :=
      fun v p =>
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          let Ru := prevLayer.1 u
          let Pu := condDistX Ru
          let a := p.2 ⟨k, hk⟩
          let b := M a p.1
          let isHigh : Prop :=
            (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = a) (prevLayer.2 u)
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
          Ru p ∧
          prevPassCur u.prevCur p ∧
          prevPassNext v.prevCur p ∧
          l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
          Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
          ¬ (isBad ∧ ¬ isHigh) ∧
          ∃ (hch : chNext ≤ mpChCap ell (j + 1)) (hcb : cbNext ≤ mpCbCap ell (j + 1)),
            v.starts = u.starts ∧ v.ends = u.ends ∧ v.endCh = u.endCh ∧ v.endCb = u.endCb ∧
            v.curV (Fin.last (j + 1)) = step ⟨j + 1, hj⟩ ⟨k, hk⟩ (u.curV (Fin.last (j + 1))) a b ∧
            v.curCh (Fin.last (j + 1)) = ⟨chNext, Nat.lt_succ_of_le hch⟩ ∧
            v.curCb (Fin.last (j + 1)) = ⟨cbNext, Nat.lt_succ_of_le hcb⟩
    let Rfull : MPState V (mpChCap ell) (mpCbCap ell) (j + 1) → X × (Fin T → A) → Prop :=
      fun v p => prevPassEnd v.prevFinal p ∧ Rpass v p
    (Rpass, Rfull)

/-- Step-only pass-`j` truncated reachability `v'_j → u` at layer `k ≤ T`. -/
noncomputable def mpReachPassCore (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) : Prop :=
  (mpReachPair step M k_ext r_ext ell ell_sigv j hj k hk).1 u p

/-- Step-only full truncated reachability `v₀ → u` (for fixed history in `u`), completely
independent of `start` and `bridge`! -/
noncomputable def mpReachFullCore (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) : Prop :=
  (mpReachPair step M k_ext r_ext ell ell_sigv j hj k hk).2 u p

/-- Step-only high-probability edge predicate `a ∈ High(u)` for pass `j` (`j ≥ 1`) at step `k < T`.
Defined via `mpReachFullCore`, hence independent of `start` and `bridge`! -/
def mpHighCore (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) : Prop :=
  if j = 0 then False
  else
    (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
      condProb (fun p : X × (Fin T → A) => p.2 ⟨k, hk⟩ = a)
        (mpReachFullCore step M k_ext r_ext ell ell_sigv j hj k (Nat.le_of_lt hk) u)

/-- Step-only next-layer modified transition function (defined recursively across passes `0..j`,
preserving `prevCur` identically). -/
noncomputable def mpStepCore :
    (j : ℕ) → j < q → (k : ℕ) → k < T →
      MPState V (mpChCap ell) (mpCbCap ell) j → A → ℤˣ →
      MPState V (mpChCap ell) (mpCbCap ell) j
  | 0, hj, k, hk, u, a, b =>
    ⟨u.starts, u.ends, u.endCh, u.endCb,
     fun _ => step ⟨0, hj⟩ ⟨k, hk⟩ (u.curV ⟨0, Nat.zero_lt_one⟩) a b,
     fun _ => ⟨0, Nat.zero_lt_succ _⟩,
     fun _ => ⟨0, Nat.zero_lt_succ _⟩⟩
  | j + 1, hj, k, hk, u, a, b => by
    classical
    let prevNext := mpStepCore j (by omega) k hk u.prevCur a b
    let Pu := condDistX
      (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u)
    let isHigh := mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a
    let Δ := biasDelta (massOf (fun x => M a x = b) Pu)
    let chNext := if isHigh then (u.curCh (Fin.last (j + 1))).val + 1
      else (u.curCh (Fin.last (j + 1))).val
    let cbNext := if isHigh then (u.curCb (Fin.last (j + 1))).val + Δ
      else (u.curCb (Fin.last (j + 1))).val
    let chFin : Fin (mpChCap ell (j + 1) + 1) :=
      if h : chNext ≤ mpChCap ell (j + 1) then ⟨chNext, Nat.lt_succ_of_le h⟩
      else u.curCh (Fin.last (j + 1))
    let cbFin : Fin (mpCbCap ell (j + 1) + 1) :=
      if h : cbNext ≤ mpCbCap ell (j + 1) then ⟨cbNext, Nat.lt_succ_of_le h⟩
      else u.curCb (Fin.last (j + 1))
    exact ⟨u.starts, u.ends, u.endCh, u.endCb,
      Fin.snoc prevNext.curV (step ⟨j + 1, hj⟩ ⟨k, hk⟩ (u.curV (Fin.last (j + 1))) a b),
      Fin.snoc prevNext.curCh chFin,
      Fin.snoc prevNext.curCb cbFin⟩

theorem mpStepCore_zero_eq (hj : 0 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) 0) (a : A) (b : ℤˣ) :
    mpStepCore step M k_ext r_ext ell ell_sigv 0 hj k hk u a b =
      ⟨u.starts, u.ends, u.endCh, u.endCb,
       fun _ => step ⟨0, hj⟩ ⟨k, hk⟩ (u.curV ⟨0, Nat.zero_lt_one⟩) a b,
       fun _ => ⟨0, Nat.zero_lt_succ _⟩,
       fun _ => ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  rfl

theorem mpStepCore_sameHistory (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) (b : ℤˣ) :
    MPState.SameHistory u (mpStepCore step M k_ext r_ext ell ell_sigv j hj k hk u a b) := by
  cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mpStepCore_prevCur (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) (b : ℤˣ) :
    (mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b).prevCur =
      mpStepCore step M k_ext r_ext ell ell_sigv j (by omega) k hk u.prevCur a b := by
  have hsh := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j (by omega) k hk u.prevCur
    a b
  ext t
  · exact congrFun hsh.1 t
  · exact congrFun hsh.2.1 t
  · exact congrArg Fin.val (congrFun hsh.2.2.1 t)
  · exact congrArg Fin.val (congrFun hsh.2.2.2 t)
  · simp only [MPState.prevCur_curV, mpStepCore, Fin.snoc_castSucc]
  · simp only [MPState.prevCur_curCh, mpStepCore, Fin.snoc_castSucc]
  · simp only [MPState.prevCur_curCb, mpStepCore, Fin.snoc_castSucc]

theorem mpStepCore_curV_last (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (a : A) (b : ℤˣ) :
    (mpStepCore step M k_ext r_ext ell ell_sigv j hj k hk u a b).curV (Fin.last j) =
      step ⟨j, hj⟩ ⟨k, hk⟩ (u.curV (Fin.last j)) a b := by
  cases j
  · rfl
  · simp [mpStepCore]

theorem mpStepCore_counters_nonHigh (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) (b : ℤˣ)
    (hnh : ¬ mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a) :
    ((mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b).curCh
      (Fin.last (j + 1))).val = (u.curCh (Fin.last (j + 1))).val ∧
    ((mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b).curCb
      (Fin.last (j + 1))).val = (u.curCb (Fin.last (j + 1))).val := by
  classical
  have hch : (u.curCh (Fin.last (j + 1))).val ≤ mpChCap ell (j + 1) :=
    Nat.le_of_lt_succ (u.curCh (Fin.last (j + 1))).isLt
  have hcb : (u.curCb (Fin.last (j + 1))).val ≤ mpCbCap ell (j + 1) :=
    Nat.le_of_lt_succ (u.curCb (Fin.last (j + 1))).isLt
  simp [mpStepCore, hnh, hch, hcb]

theorem mpStepCore_counters_high (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) (b : ℤˣ)
    (hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a)
    (hch : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1))
    (hcb : (u.curCb (Fin.last (j + 1))).val +
      biasDelta (massOf (fun x => M a x = b) (condDistX
        (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u))) ≤
      mpCbCap ell (j + 1)) :
    ((mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b).curCh
      (Fin.last (j + 1))).val = (u.curCh (Fin.last (j + 1))).val + 1 ∧
    ((mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a b).curCb
      (Fin.last (j + 1))).val = (u.curCb (Fin.last (j + 1))).val +
      biasDelta (massOf (fun x => M a x = b) (condDistX
        (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u))) := by
  classical
  simp [mpStepCore, hh, hch, hcb]

theorem mpReachPassCore_zero (j : ℕ) (hj : j < q) (h0 : 0 ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    mpReachPassCore step M k_ext r_ext ell ell_sigv j hj 0 h0 u p ↔ u.IsLayerZero := by
  unfold mpReachPassCore
  cases j <;> simp only [mpReachPair]

theorem mpReachPassCore_zero_succ_iff (hj : 0 < q) (k : ℕ) (hk : k + 1 ≤ T)
    (v : MPState V (mpChCap ell) (mpCbCap ell) 0) (p : X × (Fin T → A)) :
    mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj (k + 1) hk v p ↔
      ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
        let Ru := mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k (Nat.le_of_succ_le hk) u
        let Pu := condDistX Ru
        let a := p.2 ⟨k, hk⟩
        let b := M a p.1
        Ru p ∧
        l2Norm Pu < (2 : ℝ) ^ (mpEllS ell 0) * (Fintype.card X : ℝ)⁻¹ ∧
        Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        |innerX (fun x => signReal (M a x)) Pu| <
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
        v = ⟨u.starts, u.ends, u.endCh, u.endCb,
             fun _ => step ⟨0, hj⟩ ⟨k, hk⟩ (u.curV ⟨0, Nat.zero_lt_one⟩) a b,
             fun _ => ⟨0, Nat.zero_lt_succ _⟩,
             fun _ => ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  unfold mpReachPassCore
  simp only [mpReachPair]

theorem mpReachPassCore_succ_succ_iff (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k + 1 ≤ T)
    (v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A)) :
    mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj (k + 1) hk v p ↔
      ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
        let Ru := mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
          (Nat.le_of_succ_le hk) u
        let Pu := condDistX Ru
        let a := p.2 ⟨k, hk⟩
        let b := M a p.1
        let isHigh : Prop :=
          (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
            condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = a)
              (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                (Nat.le_of_succ_le hk) u)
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
        Ru p ∧
        mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) k
          (Nat.le_of_succ_le hk) u.prevCur p ∧
        mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) (k + 1) hk v.prevCur p ∧
        l2Norm Pu < (2 : ℝ) ^ (mpEllS ell (j + 1)) * (Fintype.card X : ℝ)⁻¹ ∧
        Pu p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
        ¬ (isBad ∧ ¬ isHigh) ∧
        ∃ (hch : chNext ≤ mpChCap ell (j + 1)) (hcb : cbNext ≤ mpCbCap ell (j + 1)),
          v.starts = u.starts ∧ v.ends = u.ends ∧ v.endCh = u.endCh ∧ v.endCb = u.endCb ∧
          v.curV (Fin.last (j + 1)) = step ⟨j + 1, hj⟩ ⟨k, hk⟩ (u.curV (Fin.last (j + 1))) a b ∧
          v.curCh (Fin.last (j + 1)) = ⟨chNext, Nat.lt_succ_of_le hch⟩ ∧
          v.curCb (Fin.last (j + 1)) = ⟨cbNext, Nat.lt_succ_of_le hcb⟩ := by
  unfold mpReachPassCore mpReachFullCore
  simp only [mpReachPair]

theorem mpReachFullCore_zero_pass (k : ℕ) (hk : k ≤ T) (h0 : 0 < q)
    (u : MPState V (mpChCap ell) (mpCbCap ell) 0) (p : X × (Fin T → A)) :
    mpReachFullCore step M k_ext r_ext ell ell_sigv 0 h0 k hk u p ↔
      mpReachPassCore step M k_ext r_ext ell ell_sigv 0 h0 k hk u p := by
  unfold mpReachFullCore mpReachPassCore
  cases k <;> simp only [mpReachPair]

theorem mpReachFullCore_succ_pass (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A)) :
    mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u p ↔
      mpReachFullCore step M k_ext r_ext ell ell_sigv j (by omega) T le_rfl u.prevFinal p ∧
        mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u p := by
  unfold mpReachFullCore mpReachPassCore
  cases k <;> simp only [mpReachPair]

theorem mpReachPassCore_implies_prevCur (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k ≤ T)
    (v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (p : X × (Fin T → A))
    (hr : mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v p) :
    mpReachPassCore step M k_ext r_ext ell ell_sigv j (by omega) k hk v.prevCur p := by
  cases k with
  | zero =>
    rw [mpReachPassCore_zero] at hr ⊢
    exact MPState.isLayerZero_prevCur hr
  | succ k =>
    rw [mpReachPassCore_succ_succ_iff] at hr
    rcases hr with ⟨_, _, _, hnext, _⟩
    exact hnext

theorem mpReachPassCore_implies_projCur :
    ∀ (j : ℕ) (hj : j < q) (t : ℕ) (ht : t ≤ j) (k : ℕ) (hk : k ≤ T)
      (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v p →
      mpReachPassCore step M k_ext r_ext ell ell_sigv t (by omega) k hk (v.projCur t ht) p := by
  intro j
  induction j with
  | zero =>
    intro hj t ht k hk v p hr
    obtain rfl : t = 0 := by omega
    simpa [MPState.projCur_self] using hr
  | succ j ih =>
    intro hj t ht k hk v p hr
    by_cases htj : t = j + 1
    · subst htj
      simpa [MPState.projCur_self] using hr
    · have hle : t ≤ j := by omega
      rw [MPState.projCur_le v t hle]
      exact ih (by omega) t hle k hk v.prevCur p
        (mpReachPassCore_implies_prevCur step M k_ext r_ext ell ell_sigv j hj k hk v p hr)

theorem mpReachPassCore_sameHistory :
    ∀ (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
      (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v p →
      ∃ u₀ : MPState V (mpChCap ell) (mpCbCap ell) j,
        u₀.IsLayerZero ∧ MPState.SameHistory u₀ v := by
  intro j hj k
  induction k with
  | zero =>
    intro hk v p hr
    rw [mpReachPassCore_zero] at hr
    exact ⟨v, hr, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro hk v p hr
    cases j with
    | zero =>
      rw [mpReachPassCore_zero_succ_iff] at hr
      rcases hr with ⟨u, hru, _, _, _, rfl⟩
      rcases ih (Nat.le_of_succ_le hk) u p hru with ⟨u₀, h0, h1, h2, h3, h4⟩
      exact ⟨u₀, h0, h1, h2, h3, h4⟩
    | succ j =>
      rw [mpReachPassCore_succ_succ_iff] at hr
      rcases hr with ⟨u, hru, _, _, _, _, _, _, _, hs, he, hech, hecb, _, _, _⟩
      rcases ih (Nat.le_of_succ_le hk) u p hru with ⟨u₀, h0, h1, h2, h3, h4⟩
      exact ⟨u₀, h0, h1.trans hs.symm, h2.trans he.symm, h3.trans hech.symm, h4.trans hecb.symm⟩

/-- Joint structural theorem on `mpReachPassCore`:
(1) prefix dependence on `a_{< k}`,
(2) step uniqueness (`v = mpStepCore ... u a b`), and
(3) disjointness among states sharing the same history `(starts, ends, endCh, endCb)`. -/
theorem mpReachPassCore_struct :
    ∀ (j : ℕ) (hj : j < q),
      (∀ (k : ℕ) (hk : k ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) j)
        (x : X) (a₁ a₂ : Fin T → A),
        (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
        (mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v (x, a₁) ↔
         mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v (x, a₂))) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) j)
        (p : X × (Fin T → A)),
        mpReachPassCore step M k_ext r_ext ell ell_sigv j hj (k + 1) hk v p →
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) j,
          mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k (Nat.le_of_succ_le hk) u p ∧
          MPState.SameHistory u v ∧
          mpStepCore step M k_ext r_ext ell ell_sigv j hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v) ∧
      (∀ (k : ℕ) (hk : k ≤ T) (v₁ v₂ : MPState V (mpChCap ell) (mpCbCap ell) j)
        (p : X × (Fin T → A)),
        MPState.SameHistory v₁ v₂ →
        mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v₁ p →
        mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v₂ p →
        v₁ = v₂) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hpref : ∀ (k : ℕ) (hk : k ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) 0)
        (x : X) (a₁ a₂ : Fin T → A),
        (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
        (mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k hk v (x, a₁) ↔
         mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k hk v (x, a₂)) := by
      intro k
      induction k with
      | zero =>
        intro hk v x a₁ a₂ _
        rw [mpReachPassCore_zero, mpReachPassCore_zero]
      | succ k ihk =>
        intro hk v x a₁ a₂ h
        have hak : a₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hprev : ∀ t : Fin T, t.val < k → a₁ t = a₂ t :=
          fun t ht => h t (Nat.lt_succ_of_lt ht)
        rw [mpReachPassCore_zero_succ_iff, mpReachPassCore_zero_succ_iff]
        refine exists_congr fun u => ?_
        have hru := ihk (Nat.le_of_succ_le hk) u x a₁ a₂ hprev
        simp only [hru, hak]
    have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) 0)
        (p : X × (Fin T → A)),
        mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj (k + 1) hk v p →
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) 0,
          mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k (Nat.le_of_succ_le hk) u p ∧
          MPState.SameHistory u v ∧
          mpStepCore step M k_ext r_ext ell ell_sigv 0 hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v := by
      intro k hk v p hr
      rw [mpReachPassCore_zero_succ_iff] at hr
      rcases hr with ⟨u, hru, _, _, _, rfl⟩
      exact ⟨u, hru, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    have hdisj : ∀ (k : ℕ) (hk : k ≤ T) (v₁ v₂ : MPState V (mpChCap ell) (mpCbCap ell) 0)
        (p : X × (Fin T → A)),
        MPState.SameHistory v₁ v₂ →
        mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k hk v₁ p →
        mpReachPassCore step M k_ext r_ext ell ell_sigv 0 hj k hk v₂ p →
        v₁ = v₂ := by
      intro k
      induction k with
      | zero =>
        intro hk v₁ v₂ p ⟨hs, he, hech, hecb⟩ h1 h2
        rw [mpReachPassCore_zero] at h1 h2
        ext t
        · exact congrFun hs t
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · rw [h1.1, h2.1]; exact congrFun hs t
        · exact (h1.2.1 t).trans (h2.2.1 t).symm
        · exact (h1.2.2 t).trans (h2.2.2 t).symm
      | succ k ihk =>
        intro hk v₁ v₂ p hsh h1 h2
        rcases hstep k hk v₁ p h1 with ⟨u₁, hu₁, hsh1, heq1⟩
        rcases hstep k hk v₂ p h2 with ⟨u₂, hu₂, hsh2, heq2⟩
        have hshu : MPState.SameHistory u₁ u₂ :=
          ⟨hsh1.1.trans (hsh.1.trans hsh2.1.symm), hsh1.2.1.trans (hsh.2.1.trans hsh2.2.1.symm),
           hsh1.2.2.1.trans (hsh.2.2.1.trans hsh2.2.2.1.symm),
           hsh1.2.2.2.trans (hsh.2.2.2.trans hsh2.2.2.2.symm)⟩
        have hu : u₁ = u₂ := ihk (Nat.le_of_succ_le hk) u₁ u₂ p hshu hu₁ hu₂
        rw [← heq1, ← heq2, hu]
    exact ⟨hpref, hstep, hdisj⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨ih_pref, ih_step, ih_disj⟩
    have hpref : ∀ (k : ℕ) (hk : k ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1))
        (x : X) (a₁ a₂ : Fin T → A),
        (∀ t : Fin T, t.val < k → a₁ t = a₂ t) →
        (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v (x, a₁) ↔
         mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v (x, a₂)) := by
      intro k
      induction k with
      | zero =>
        intro hk v x a₁ a₂ _
        rw [mpReachPassCore_zero, mpReachPassCore_zero]
      | succ k ihk =>
        intro hk v x a₁ a₂ h
        have hak : a₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ := h ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hprev : ∀ t : Fin T, t.val < k → a₁ t = a₂ t :=
          fun t ht => h t (Nat.lt_succ_of_lt ht)
        rw [mpReachPassCore_succ_succ_iff, mpReachPassCore_succ_succ_iff]
        refine exists_congr fun u => ?_
        have hru := ihk (Nat.le_of_succ_le hk) u x a₁ a₂ hprev
        have hpc := ih_pref k (Nat.le_of_succ_le hk) u.prevCur x a₁ a₂ hprev
        have hpn := ih_pref (k + 1) hk v.prevCur x a₁ a₂ h
        simp only [hru, hpc, hpn, hak]
    have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) (j + 1))
        (p : X × (Fin T → A)),
        mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj (k + 1) hk v p →
        ∃ u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1),
          mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_succ_le hk) u p ∧
          MPState.SameHistory u v ∧
          mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
            (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) = v := by
      intro k hk v p hr
      classical
      rw [mpReachPassCore_succ_succ_iff] at hr
      rcases hr with ⟨u, hru, hpc, hpn, _, _, _, hch, hcb, hs, he, hech, hecb, hvlast, hchlast,
        hcblast⟩
      rcases ih_step k hk v.prevCur p hpn with ⟨u', hu', hsh', hstep'⟩
      have hsh_prev : MPState.SameHistory u' u.prevCur :=
        ⟨hsh'.1.trans (congrArg (· ∘ Fin.castSucc) hs),
         hsh'.2.1.trans (congrArg (· ∘ Fin.castSucc) he),
         hsh'.2.2.1.trans (by funext t; exact congrFun hech t.castSucc),
         hsh'.2.2.2.trans (by funext t; exact congrFun hecb t.castSucc)⟩
      have hu'_eq : u' = u.prevCur := ih_disj k (Nat.le_of_succ_le hk) u' u.prevCur p hsh_prev
        hu' hpc
      rw [hu'_eq] at hstep'
      refine ⟨u, hru, ⟨hs.symm, he.symm, hech.symm, hecb.symm⟩, ?_⟩
      ext t
      · exact hs.symm ▸ rfl
      · exact he.symm ▸ rfl
      · exact hech.symm ▸ rfl
      · exact hecb.symm ▸ rfl
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · rw [mpStepCore_curV_last]; exact hvlast.symm
        · have hpcv : (mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)).prevCur = v.prevCur := by
            rw [mpStepCore_prevCur]; exact hstep'
          exact congrArg (fun s => s.curV t') hpcv
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · have hh_eq : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩) ↔
            (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u) := by
            simp [mpHighCore]
          rw [hchlast]
          by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩)
          · have hch' : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
              have h1 : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                  condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                    (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)
                then (u.curCh (Fin.last (j + 1))).val + 1
                else (u.curCh (Fin.last (j + 1))).val) ≤ mpChCap ell (j + 1) := hch
              simpa [hh_eq.mp hh] using h1
            have hcb' : (u.curCb (Fin.last (j + 1))).val +
                biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                  (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u))) ≤ mpCbCap ell (j + 1) := by
              have h1 : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                  condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                    (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)
                then (u.curCb (Fin.last (j + 1))).val +
                  biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                    (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)))
                else (u.curCb (Fin.last (j + 1))).val) ≤ mpCbCap ell (j + 1) := hcb
              simpa [hh_eq.mp hh] using h1
            have hc := (mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').1
            simpa [hh_eq.mp hh] using hc
          · have hc := (mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).1
            have hnh' : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_eq.mpr h)
            simpa [hnh'] using hc
        · have hpcv : (mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)).prevCur = v.prevCur := by
            rw [mpStepCore_prevCur]; exact hstep'
          exact congrArg Fin.val (congrArg (fun s => s.curCh t') hpcv)
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · have hh_eq : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩) ↔
            (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
              condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                  (Nat.le_of_succ_le hk) u) := by
            simp [mpHighCore]
          rw [hcblast]
          by_cases hh : mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩)
          · have hch' : (u.curCh (Fin.last (j + 1))).val + 1 ≤ mpChCap ell (j + 1) := by
              have h1 : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                  condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                    (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)
                then (u.curCh (Fin.last (j + 1))).val + 1
                else (u.curCh (Fin.last (j + 1))).val) ≤ mpChCap ell (j + 1) := hch
              simpa [hh_eq.mp hh] using h1
            have hcb' : (u.curCb (Fin.last (j + 1))).val +
                biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                  (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u))) ≤ mpCbCap ell (j + 1) := by
              have h1 : (if (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                  condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                    (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)
                then (u.curCb (Fin.last (j + 1))).val +
                  biasDelta (massOf (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
                    (condDistX (mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                      (Nat.le_of_succ_le hk) u)))
                else (u.curCb (Fin.last (j + 1))).val) ≤ mpCbCap ell (j + 1) := hcb
              simpa [hh_eq.mp hh] using h1
            have hc := (mpStepCore_counters_high step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').2
            simpa [hh_eq.mp hh] using hc
          · have hc := (mpStepCore_counters_nonHigh step M k_ext r_ext ell ell_sigv j hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).2
            have hnh' : ¬ ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
                condProb (fun q : X × (Fin T → A) => q.2 ⟨k, hk⟩ = p.2 ⟨k, hk⟩)
                  (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k
                    (Nat.le_of_succ_le hk) u)) := fun h => hh (hh_eq.mpr h)
            simpa [hnh'] using hc
        · have hpcv : (mpStepCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u
              (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1)).prevCur = v.prevCur := by
            rw [mpStepCore_prevCur]; exact hstep'
          exact congrArg Fin.val (congrArg (fun s => s.curCb t') hpcv)
    have hdisj : ∀ (k : ℕ) (hk : k ≤ T) (v₁ v₂ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1))
        (p : X × (Fin T → A)),
        MPState.SameHistory v₁ v₂ →
        mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v₁ p →
        mpReachPassCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v₂ p →
        v₁ = v₂ := by
      intro k
      induction k with
      | zero =>
        intro hk v₁ v₂ p ⟨hs, he, hech, hecb⟩ h1 h2
        rw [mpReachPassCore_zero] at h1 h2
        ext t
        · exact congrFun hs t
        · exact congrFun he t
        · exact congrArg Fin.val (congrFun hech t)
        · exact congrArg Fin.val (congrFun hecb t)
        · rw [h1.1, h2.1]; exact congrFun hs t
        · exact (h1.2.1 t).trans (h2.2.1 t).symm
        · exact (h1.2.2 t).trans (h2.2.2 t).symm
      | succ k ihk =>
        intro hk v₁ v₂ p hsh h1 h2
        rcases hstep k hk v₁ p h1 with ⟨u₁, hu₁, hsh1, heq1⟩
        rcases hstep k hk v₂ p h2 with ⟨u₂, hu₂, hsh2, heq2⟩
        have hshu : MPState.SameHistory u₁ u₂ :=
          ⟨hsh1.1.trans (hsh.1.trans hsh2.1.symm), hsh1.2.1.trans (hsh.2.1.trans hsh2.2.1.symm),
           hsh1.2.2.1.trans (hsh.2.2.1.trans hsh2.2.2.1.symm),
           hsh1.2.2.2.trans (hsh.2.2.2.trans hsh2.2.2.2.symm)⟩
        have hu : u₁ = u₂ := ihk (Nat.le_of_succ_le hk) u₁ u₂ p hshu hu₁ hu₂
        rw [← heq1, ← heq2, hu]
    exact ⟨hpref, hstep, hdisj⟩

theorem mpReachPassCore_prefix (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (v : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a₁ a₂ : Fin T → A)
    (h : ∀ t : Fin T, t.val < k → a₁ t = a₂ t) :
    mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v (x, a₁) ↔
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v (x, a₂) :=
  (mpReachPassCore_struct step M k_ext r_ext ell ell_sigv j hj).1 k hk v x a₁ a₂ h

theorem mpReachPassCore_disjoint (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (v₁ v₂ : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A))
    (hsh : MPState.SameHistory v₁ v₂)
    (h1 : mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v₁ p)
    (h2 : mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v₂ p) : v₁ = v₂ :=
  (mpReachPassCore_struct step M k_ext r_ext ell ell_sigv j hj).2.2 k hk v₁ v₂ p hsh h1 h2

/-- At the final layer `T`, `mpReachPassCore` on a final-consistent state implies
`mpReachFullCore` (`multi-pass-analysis.tex:120`: `v_{j-1} → v` is equivalent to `v₀ → v`). -/
theorem mpReachPassCore_final_iff_fullCore :
    ∀ (j : ℕ) (hj : j < q) (v : MPState V (mpChCap ell) (mpCbCap ell) j),
      v.IsFinalConsistent → ∀ (p : X × (Fin T → A)),
      mpReachFullCore step M k_ext r_ext ell ell_sigv j hj T le_rfl v p ↔
        mpReachPassCore step M k_ext r_ext ell ell_sigv j hj T le_rfl v p := by
  intro j
  induction j with
  | zero =>
    intro hj v _ p
    exact mpReachFullCore_zero_pass step M k_ext r_ext ell ell_sigv T le_rfl hj v p
  | succ j ih =>
    intro hj v hc p
    rw [mpReachFullCore_succ_pass]
    constructor
    · exact fun h => h.2
    · intro hpass
      refine ⟨?_, hpass⟩
      have hpc := mpReachPassCore_implies_prevCur step M k_ext r_ext ell ell_sigv j hj T le_rfl v p
        hpass
      have hpeq : v.prevCur = v.prevFinal := MPState.prevCur_eq_prevFinal_of_isFinalConsistent hc
      rw [hpeq] at hpc
      have hc_prev : v.prevFinal.IsFinalConsistent :=
        ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      exact (ih (by omega) v.prevFinal hc_prev p).mpr hpc

theorem mpHighCore_zero_iff (hj : 0 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) 0) (a : A) :
    mpHighCore step M k_ext r_ext ell ell_sigv 0 hj k hk u a ↔ False := by
  unfold mpHighCore
  simp only [↓reduceIte]

theorem mpHighCore_succ_iff (j : ℕ) (hj : j + 1 < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (a : A) :
    mpHighCore step M k_ext r_ext ell ell_sigv (j + 1) hj k hk u a ↔
      (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
        condProb (fun p : X × (Fin T → A) => p.2 ⟨k, hk⟩ = a)
          (mpReachFullCore step M k_ext r_ext ell ell_sigv (j + 1) hj k (Nat.le_of_lt hk) u) := by
  unfold mpHighCore
  simp only [Nat.succ_ne_zero, ↓reduceIte]

theorem mpHighCore_unifProb_le [Nonempty A] (j : ℕ) (hj : j < q) (k : ℕ) (hk : k < T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    unifProb (mpHighCore step M k_ext r_ext ell ell_sigv j hj k hk u) ≤
      (2 : ℝ) ^ (-(k_ext / 2)) := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [unifProb_congr (E₂ := fun _ => False)
      (fun a => by unfold mpHighCore; simp only [↓reduceIte])]
    rw [unifProb_false]
    positivity
  · rw [unifProb_congr (E₂ := fun a =>
        (2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹ ≤
          condProb (fun p : X × (Fin T → A) => p.2 ⟨k, hk⟩ = a)
            (mpReachFullCore step M k_ext r_ext ell ell_sigv j hj k (Nat.le_of_lt hk) u))
      (fun a => by unfold mpHighCore; simp only [hj0, ↓reduceIte])]
    exact fact_small_high_prob_set _ ⟨k, hk⟩ k_ext

end CoreReach

section BridgedReach

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]

/-- Full truncated reachability for a concrete `BridgedBP q T V A X`:
`BridgeCompat B hj u ∧ mpReachFullCore B.step ... j hj k hk u p`.
Manifestly separates bridge-compatibility from the step-only core event! -/
@[expose] def mpReachFull (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) : Prop :=
  MPState.BridgeCompat B hj u ∧ mpReachFullCore B.step M k_ext r_ext ell ell_sigv j hj k hk u p

theorem mpReachFull_iff (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    mpReachFull B M k_ext r_ext ell ell_sigv j hj k hk u p ↔
      MPState.BridgeCompat B hj u ∧
        mpReachFullCore B.step M k_ext r_ext ell ell_sigv j hj k hk u p :=
  Iff.rfl

/-- **Fixing Internal Randomness (`missing-multi-pass.tex:1-55`)**: for any bridge-compatible state
`u`, conditioning on `mpReachFull B ... u` equals conditioning on the bridge- and start-independent
core event `mpReachFullCore B.step ... u`. -/
theorem mpReachFull_condProb_eq_core (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
    (u : MPState V (mpChCap ell) (mpCbCap ell) j) (hb : MPState.BridgeCompat B hj u)
    (E : X × (Fin T → A) → Prop) :
    condProb E (mpReachFull B M k_ext r_ext ell ell_sigv j hj k hk u) =
      condProb E (mpReachFullCore B.step M k_ext r_ext ell ell_sigv j hj k hk u) := by
  rw [condProb_eq_div, condProb_eq_div]
  congr 1
  · exact unifProb_congr fun p =>
      and_congr_right fun _ => by simp only [mpReachFull, hb, true_and]
  · exact unifProb_congr fun p => by simp only [mpReachFull, hb, true_and]

/-- Disjointness of `mpReachFull B` across all vertices at pass `j`, layer `k`. -/
theorem mpReachFull_disjoint (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) :
    ∀ (j : ℕ) (hj : j < q) (k : ℕ) (hk : k ≤ T)
      (v₁ v₂ : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachFull B M k_ext r_ext ell ell_sigv j hj k hk v₁ p →
      mpReachFull B M k_ext r_ext ell ell_sigv j hj k hk v₂ p →
      v₁ = v₂ := by
  intro j
  induction j with
  | zero =>
    intro hj k hk v₁ v₂ p ⟨hb1, hf1⟩ ⟨hb2, hf2⟩
    rw [mpReachFullCore_zero_pass] at hf1 hf2
    have hsh : MPState.SameHistory v₁ v₂ := by
      refine ⟨funext fun t => ?_, funext fun t => Fin.elim0 t,
        funext fun t => Fin.elim0 t, funext fun t => Fin.elim0 t⟩
      rw [Fin.eq_zero t]; exact hb1.1.trans hb2.1.symm
    exact mpReachPassCore_disjoint B.step M k_ext r_ext ell ell_sigv 0 hj k hk v₁ v₂ p hsh hf1 hf2
  | succ j ih =>
    intro hj k hk v₁ v₂ p ⟨hb1, hf1⟩ ⟨hb2, hf2⟩
    rw [mpReachFullCore_succ_pass] at hf1 hf2
    have hpf : v₁.prevFinal = v₂.prevFinal :=
      ih (by omega) T le_rfl v₁.prevFinal v₂.prevFinal p ⟨hb1.prevFinal, hf1.1⟩
        ⟨hb2.prevFinal, hf2.1⟩
    have he : v₁.ends = v₂.ends := congrArg (·.curV) hpf
    have hech : v₁.endCh = v₂.endCh := congrArg (·.curCh) hpf
    have hecb : v₁.endCb = v₂.endCb := congrArg (·.curCb) hpf
    have hs : v₁.starts = v₂.starts := by
      funext t
      refine Fin.cases ?_ (fun t' => ?_) t
      · exact hb1.1.trans hb2.1.symm
      · rw [hb1.2 t', hb2.2 t', he]
    exact mpReachPassCore_disjoint B.step M k_ext r_ext ell ell_sigv (j + 1) hj k hk v₁ v₂ p
      ⟨hs, he, hech, hecb⟩ hf1.2 hf2.2

/-- Every `mpReachPassCore`-reachable vertex has `curV (Fin.last j)` equal to the untruncated
`BridgedBP.runPassPrefix` from `u.starts (Fin.last j)`. -/
theorem mpReachPassCore_curV_eq (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (j : ℕ) (hj : j < q) :
    ∀ (k : ℕ) (hk : k ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore B.step M k_ext r_ext ell ell_sigv j hj k hk v p →
      B.runPassPrefix M p.1 p.2 ⟨j, hj⟩ (v.starts (Fin.last j)) k hk = v.curV (Fin.last j) := by
  intro k
  induction k with
  | zero =>
    intro hk v p hr
    rw [mpReachPassCore_zero] at hr
    rw [BridgedBP.runPassPrefix_zero, hr.1]
  | succ k ih =>
    intro hk v p hr
    rcases (mpReachPassCore_struct B.step M k_ext r_ext ell ell_sigv j hj).2.1 k hk v p hr with
      ⟨u, hru, hsh, hst⟩
    rw [BridgedBP.runPassPrefix_succ, ← hsh.1, ih (Nat.le_of_succ_le hk) u p hru,
      ← hst, mpStepCore_curV_last]

/-- Every `mpReachFull`-reachable layer-`T` vertex of pass `j` has `curV (Fin.last j)` equal to
`B.runPasses M p.1 p.2 (j + 1) _`. -/
theorem mpReachFull_runPasses_eq (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) :
    ∀ (j : ℕ) (hj : j < q) (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachFull B M k_ext r_ext ell ell_sigv j hj T le_rfl v p →
      B.runPasses M p.1 p.2 (j + 1) hj = v.curV (Fin.last j) := by
  intro j
  induction j with
  | zero =>
    intro hj v p ⟨hb, hf⟩
    rw [mpReachFullCore_zero_pass] at hf
    rw [BridgedBP.runPasses_succ, BridgedBP.runPasses_zero, BridgedBP.runPass_eq_runPassPrefix,
      ← hb.1]
    exact mpReachPassCore_curV_eq B M k_ext r_ext ell ell_sigv 0 hj T le_rfl v p hf
  | succ j ih =>
    intro hj v p ⟨hb, hf⟩
    rw [mpReachFullCore_succ_pass] at hf
    have hprev := ih (by omega) v.prevFinal p ⟨hb.prevFinal, hf.1⟩
    rw [BridgedBP.runPasses_succ, BridgedBP.runPass_eq_runPassPrefix, hprev]
    have hst : B.bridge ⟨j + 1, hj⟩ (v.prevFinal.curV (Fin.last j)) = v.starts (Fin.last (j + 1)) :=
      (hb.2 (Fin.last j)).symm
    rw [hst]
    exact mpReachPassCore_curV_eq B M k_ext r_ext ell ell_sigv (j + 1) hj T le_rfl v p hf.2

end BridgedReach

section SliceAndReflection

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]
variable (step : Fin q → Fin T → V → A → ℤˣ → V) (M : A → X → ℤˣ)
variable (k_ext r_ext ell ell_sigv : ℝ)

/-! ### Untruncated Modified Slices and Reflection Trick (`equ:reflection-trick`) -/

/-- Run `d` untruncated modified steps starting at layer `s` (`s + d ≤ T`) of pass `j` using
`mpStepCore`. -/
noncomputable def runModSlice (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A) :
    (d : ℕ) → s + d ≤ T → MPState V (mpChCap ell) (mpCbCap ell) j
  | 0, _ => u₀
  | d + 1, hd =>
    let cur := runModSlice j hj s u₀ x a d (by omega)
    mpStepCore step M k_ext r_ext ell ell_sigv j hj (s + d) (by omega) cur
      (a ⟨s + d, by omega⟩) (M (a ⟨s + d, by omega⟩) x)

theorem runModSlice_zero (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A) (hs : s + 0 ≤ T) :
    runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a 0 hs = u₀ := by
  rfl

theorem runModSlice_succ (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A) (d : ℕ)
    (hd : s + (d + 1) ≤ T) :
    runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a (d + 1) hd =
      mpStepCore step M k_ext r_ext ell ell_sigv j hj (s + d) (by omega)
        (runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d (by omega))
        (a ⟨s + d, by omega⟩) (M (a ⟨s + d, by omega⟩) x) := by
  rfl

theorem runModSlice_sameHistory (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a : Fin T → A) :
    ∀ (d : ℕ) (hd : s + d ≤ T),
      MPState.SameHistory u₀ (runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d hd) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := mpStepCore_sameHistory step M k_ext r_ext ell ell_sigv j hj (s + d) (by omega)
      (runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a d (by omega))
      (a ⟨s + d, by omega⟩) (M (a ⟨s + d, by omega⟩) x)
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem runModSlice_prevCur (j : ℕ) (hj : j + 1 < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) (x : X) (a : Fin T → A) :
    ∀ (d : ℕ) (hd : s + d ≤ T),
      (runModSlice step M k_ext r_ext ell ell_sigv (j + 1) hj s u₀ x a d hd).prevCur =
        runModSlice step M k_ext r_ext ell ell_sigv j (by omega) s u₀.prevCur x a d hd := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [runModSlice_succ, runModSlice_succ, mpStepCore_prevCur, ih (by omega)]

theorem runModSlice_congr_a (j : ℕ) (hj : j < q) (s : ℕ)
    (u₀ : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a₁ a₂ : Fin T → A) :
    ∀ (d : ℕ) (hd : s + d ≤ T),
      (∀ t : Fin T, s ≤ t.val → t.val < s + d → a₁ t = a₂ t) →
      runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a₁ d hd =
        runModSlice step M k_ext r_ext ell ell_sigv j hj s u₀ x a₂ d hd := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd ha
    rw [runModSlice_succ, runModSlice_succ,
      ih (by omega) (fun t hs ht => ha t hs (by omega)),
      ha ⟨s + d, by omega⟩ (Nat.le_add_right s d) (Nat.lt_succ_self (s + d))]

/-- The layer-`0` starting state of pass `j` having the same history `(starts, ends, endCh, endCb)`
as a given state `u`. -/
@[expose] def layerZeroOf {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    MPState V (mpChCap ell) (mpCbCap ell) j where
  starts := u.starts
  ends := u.ends
  endCh := u.endCh
  endCb := u.endCb
  curV := u.starts
  curCh _ := ⟨0, Nat.zero_lt_succ _⟩
  curCb _ := ⟨0, Nat.zero_lt_succ _⟩

theorem layerZeroOf_isLayerZero {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).IsLayerZero :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem layerZeroOf_starts {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).starts = u.starts := rfl

theorem layerZeroOf_ends {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).ends = u.ends := rfl

theorem layerZeroOf_endCh {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).endCh = u.endCh := rfl

theorem layerZeroOf_endCb {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).endCb = u.endCb := rfl

theorem layerZeroOf_curV {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j) :
    (layerZeroOf ell u).curV = u.starts := rfl

theorem layerZeroOf_curCh {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j)
    (t : Fin (j + 1)) : (layerZeroOf ell u).curCh t = ⟨0, Nat.zero_lt_succ _⟩ := rfl

theorem layerZeroOf_curCb {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) j)
    (t : Fin (j + 1)) : (layerZeroOf ell u).curCb t = ⟨0, Nat.zero_lt_succ _⟩ := rfl

theorem layerZeroOf_prevCur {j : ℕ} (u : MPState V (mpChCap ell) (mpCbCap ell) (j + 1)) :
    (layerZeroOf ell u).prevCur = layerZeroOf ell u.prevCur := by
  rfl

/-- Untruncated modified prefix reachability `v_{j-1} ⇝ w'` at layer `i ≤ T` of pass `j`. -/
@[expose] def mpUntruncPrefix (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) : Prop :=
  runModSlice step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w') p.1 p.2 i
    (by omega) = w'

theorem mpUntruncPrefix_iff (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    mpUntruncPrefix step M k_ext r_ext ell ell_sigv j hj i hi w' p ↔
      runModSlice step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w') p.1 p.2 i
        (by omega) = w' :=
  Iff.rfl

/-- Untruncated modified suffix reachability `w' ⇝ w` from layer `i` to layer `T` of pass `j`. -/
@[expose] def mpUntruncSuffix (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' w : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) : Prop :=
  runModSlice step M k_ext r_ext ell ell_sigv j hj i w' p.1 p.2 (T - i) (by omega) = w

theorem mpUntruncSuffix_iff (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' w : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)) :
    mpUntruncSuffix step M k_ext r_ext ell ell_sigv j hj i hi w' w p ↔
      runModSlice step M k_ext r_ext ell ell_sigv j hj i w' p.1 p.2 (T - i) (by omega) = w :=
  Iff.rfl

theorem mpReachPassCore_implies_untruncPrefix (j : ℕ) (hj : j < q) :
    ∀ (k : ℕ) (hk : k ≤ T) (v : MPState V (mpChCap ell) (mpCbCap ell) j) (p : X × (Fin T → A)),
      mpReachPassCore step M k_ext r_ext ell ell_sigv j hj k hk v p →
      mpUntruncPrefix step M k_ext r_ext ell ell_sigv j hj k hk v p := by
  intro k
  induction k with
  | zero =>
    intro hk v p hr
    rw [mpReachPassCore_zero] at hr
    unfold mpUntruncPrefix
    rw [runModSlice_zero]
    ext t
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrFun hr.1.symm t
    · exact (hr.2.1 t).symm
    · exact (hr.2.2 t).symm
  | succ k ih =>
    intro hk v p hr
    rcases (mpReachPassCore_struct step M k_ext r_ext ell ell_sigv j hj).2.1 k hk v p hr with
      ⟨u, hru, hsh, hst⟩
    have hlz : layerZeroOf ell v = layerZeroOf ell u := by
      ext t
      · exact congrFun hsh.1.symm t
      · exact congrFun hsh.2.1.symm t
      · exact congrArg Fin.val (congrFun hsh.2.2.1.symm t)
      · exact congrArg Fin.val (congrFun hsh.2.2.2.symm t)
      · exact congrFun hsh.1.symm t
      · rfl
      · rfl
    unfold mpUntruncPrefix
    rw [hlz, runModSlice_succ]
    have hprev := ih (Nat.le_of_succ_le hk) u p hru
    unfold mpUntruncPrefix at hprev
    simpa only [Nat.zero_add, hprev] using hst

theorem mpUntruncPrefix_prefix (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a₁ a₂ : Fin T → A)
    (h : ∀ t : Fin T, t.val < i → a₁ t = a₂ t) :
    mpUntruncPrefix step M k_ext r_ext ell ell_sigv j hj i hi w' (x, a₁) ↔
      mpUntruncPrefix step M k_ext r_ext ell ell_sigv j hj i hi w' (x, a₂) := by
  unfold mpUntruncPrefix
  rw [runModSlice_congr_a step M k_ext r_ext ell ell_sigv j hj 0 (layerZeroOf ell w') x a₁ a₂ i
    (by omega) (fun t _ ht => h t (by omega))]

theorem mpUntruncSuffix_suffix (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T)
    (w' w : MPState V (mpChCap ell) (mpCbCap ell) j) (x : X) (a₁ a₂ : Fin T → A)
    (h : ∀ t : Fin T, i ≤ t.val → a₁ t = a₂ t) :
    mpUntruncSuffix step M k_ext r_ext ell ell_sigv j hj i hi w' w (x, a₁) ↔
      mpUntruncSuffix step M k_ext r_ext ell ell_sigv j hj i hi w' w (x, a₂) := by
  unfold mpUntruncSuffix
  rw [runModSlice_congr_a step M k_ext r_ext ell ell_sigv j hj i w' x a₁ a₂ (T - i)
    (by omega) (fun t hs _ => h t hs)]

end SliceAndReflection

section HybridAndReflection

variable {q T : ℕ} {V A X : Type*} [Fintype A] [Fintype X]

/-- Hybrid-input execution (`multi-pass-transfer.tex:648-655`): runs passes `0..j` of the modified
program using `(xTilde, a_{< i})` on layers `0..i` and `(x, a_{≥ i})` on layers `i..T`, returning
the unique pair `(v'_j, v_j)` at layers `i` and `T` of pass `j`. -/
noncomputable def runModHybrid (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (i : ℕ) (hi : i ≤ T) (xTilde x : X) (a : Fin T → A) :
    (j : ℕ) → j < q →
      MPState V (mpChCap ell) (mpCbCap ell) j × MPState V (mpChCap ell) (mpCbCap ell) j
  | 0, hj =>
    let u₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 :=
      MPState.startZero (B.bridge ⟨0, hj⟩ B.start)
    let v' := runModSlice B.step M k_ext r_ext ell ell_sigv 0 hj 0 u₀ xTilde a i (by omega)
    let v := runModSlice B.step M k_ext r_ext ell ell_sigv 0 hj i v' x a (T - i) (by omega)
    (v', v)
  | j + 1, hj =>
    let prev := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j (by omega)
    let u₀ := MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j)))
    let v' := runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega)
    let v := runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i v' x a (T - i) (by omega)
    (v', v)

theorem runModHybrid_zero_eq (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (i : ℕ) (hi : i ≤ T) (xTilde x : X) (a : Fin T → A)
    (hj : 0 < q) :
    let u₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 :=
      MPState.startZero (B.bridge ⟨0, hj⟩ B.start)
    let v' := runModSlice B.step M k_ext r_ext ell ell_sigv 0 hj 0 u₀ xTilde a i (by omega)
    let v := runModSlice B.step M k_ext r_ext ell ell_sigv 0 hj i v' x a (T - i) (by omega)
    runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a 0 hj = (v', v) := by
  rfl

theorem runModHybrid_succ_eq (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (i : ℕ) (hi : i ≤ T) (xTilde x : X) (a : Fin T → A)
    (j : ℕ) (hj : j + 1 < q) :
    let prev := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j (by omega)
    let u₀ := MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j)))
    let v' := runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega)
    let v := runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i v' x a (T - i) (by omega)
    runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a (j + 1) hj = (v', v) := by
  rfl

/-- Uniqueness characterization of `runModHybrid` (`multi-pass-transfer.tex:648-656`): a consistent
pair `(w', w)` satisfies `mpUntruncPrefix w' (xTilde, a) ∧ mpUntruncSuffix w' w (x, a)` if and only
if `(w', w) = runModHybrid ...`. -/
theorem mpUntrunc_iff_runModHybrid (B : BridgedBP q T V A X) (M : A → X → ℤˣ)
    (k_ext r_ext ell ell_sigv : ℝ) (i : ℕ) (hi : i ≤ T)
    (xTilde x : X) (a : Fin T → A) :
    ∀ (j : ℕ) (hj : j < q) (w' w : MPState V (mpChCap ell) (mpCbCap ell) j),
      (MPState.BridgeCompat B hj w' ∧ w.IsFinalConsistent ∧
        mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w' (xTilde, a) ∧
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w (x, a)) ↔
      (w', w) = runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j hj := by
  intro j
  induction j with
  | zero =>
    intro hj w' w
    constructor
    · rintro ⟨hb, _, hpre, hsuf⟩
      have hlz : layerZeroOf ell w' = MPState.startZero (B.bridge ⟨0, hj⟩ B.start) := by
        ext t
        · rw [Fin.eq_zero t]; exact hb.1
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · rw [Fin.eq_zero t]; exact hb.1
        · rfl
        · rfl
      unfold mpUntruncPrefix at hpre
      unfold mpUntruncSuffix at hsuf
      rw [hlz] at hpre
      have hw' : w' = (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a 0 hj).1 :=
        hpre.symm
      rw [hw'] at hsuf
      exact Prod.ext hw' hsuf.symm
    · intro heq
      rcases Prod.mk.inj heq with ⟨hw', hw⟩
      subst hw'; subst hw
      set u₀ : MPState V (mpChCap ell) (mpCbCap ell) 0 :=
        MPState.startZero (B.bridge ⟨0, hj⟩ B.start)
      have hsh1 := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv 0 hj 0 u₀ xTilde a i
        (by omega)
      have hlz : layerZeroOf ell
          (runModSlice B.step M k_ext r_ext ell ell_sigv 0 hj 0 u₀ xTilde a i (by omega)) = u₀ := by
        ext t
        · exact congrFun hsh1.1.symm t
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact Fin.elim0 t
        · exact congrFun hsh1.1.symm t
        · rfl
        · rfl
      refine ⟨⟨by rw [← hsh1.1]; rfl, fun t => Fin.elim0 t⟩,
        ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩, ?_, rfl⟩
      unfold mpUntruncPrefix
      dsimp only [runModHybrid]
      rw [hlz]
  | succ j ih =>
    intro hj w' w
    constructor
    · rintro ⟨hb, hc, hpre, hsuf⟩
      have hsh_w : MPState.SameHistory w' w := by
        have h := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj i w' x a
          (T - i) (by omega)
        rwa [hsuf] at h
      have hpre_prev : mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
          w'.prevCur (xTilde, a) := by
        unfold mpUntruncPrefix at hpre ⊢
        rw [← layerZeroOf_prevCur, ← runModSlice_prevCur (hj := hj), hpre]
      have hsuf_prev : mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j (by omega) i hi
          w'.prevCur w.prevCur (x, a) := by
        unfold mpUntruncSuffix at hsuf ⊢
        rw [← runModSlice_prevCur (hj := hj), hsuf]
      have hpf_eq : w.prevCur = w'.prevFinal := by
        rw [MPState.prevCur_eq_prevFinal_of_isFinalConsistent hc]
        ext t
        · exact congrFun hsh_w.1.symm t.castSucc
        · exact congrFun hsh_w.2.1.symm t.castSucc
        · exact congrArg Fin.val (congrFun hsh_w.2.2.1.symm t.castSucc)
        · exact congrArg Fin.val (congrFun hsh_w.2.2.2.symm t.castSucc)
        · exact congrFun hsh_w.2.1.symm t
        · exact congrArg Fin.val (congrFun hsh_w.2.2.1.symm t)
        · exact congrArg Fin.val (congrFun hsh_w.2.2.2.symm t)
      have hc_prev : w.prevCur.IsFinalConsistent := by
        rw [hpf_eq]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      have hpair := (ih (by omega) w'.prevCur w.prevCur).mp
        ⟨hb.prevCur, hc_prev, hpre_prev, hsuf_prev⟩
      have hprev_end : w'.prevFinal =
          (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j (by omega)).2 := by
        rw [← hpf_eq]; exact congrArg Prod.snd hpair
      have hlz : layerZeroOf ell w' =
          MPState.liftStart
            (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j (by omega)).2
            (B.bridge ⟨j + 1, hj⟩ ((runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j
              (by omega)).2.curV (Fin.last j))) := by
        rw [← hprev_end]
        ext t
        · refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [layerZeroOf_starts, MPState.liftStart_starts, Fin.snoc_last,
              MPState.prevFinal_curV]
            exact hb.2 (Fin.last j)
          · simp only [layerZeroOf_starts, MPState.liftStart_starts, Fin.snoc_castSucc,
              MPState.prevFinal_starts]
        · rfl
        · rfl
        · rfl
        · refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [layerZeroOf_curV, MPState.liftStart_curV, Fin.snoc_last,
              MPState.prevFinal_curV]
            exact hb.2 (Fin.last j)
          · simp only [layerZeroOf_curV, MPState.liftStart_curV, Fin.snoc_castSucc,
              MPState.prevFinal_starts]
        · rfl
        · rfl
      unfold mpUntruncPrefix at hpre
      unfold mpUntruncSuffix at hsuf
      rw [hlz] at hpre
      have hw' : w' = (runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a (j + 1) hj).1 :=
        hpre.symm
      rw [hw'] at hsuf
      exact Prod.ext hw' hsuf.symm
    · intro heq
      rcases Prod.mk.inj heq with ⟨hw', hw⟩
      subst hw'; subst hw
      set prev := runModHybrid B M k_ext r_ext ell ell_sigv i hi xTilde x a j (by omega)
      have hih_prev := (ih (by omega) prev.1 prev.2).mpr rfl
      rcases hih_prev with ⟨hb_p, hc_p, hpre_p, hsuf_p⟩
      have hsh_p : MPState.SameHistory prev.1 prev.2 := by
        have h := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv j (by omega) i prev.1
          x a (T - i) (by omega)
        rwa [hsuf_p] at h
      set u₀ := MPState.liftStart prev.2 (B.bridge ⟨j + 1, hj⟩ (prev.2.curV (Fin.last j)))
      have hsh1 := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀
        xTilde a i (by omega)
      have hsh2 := runModSlice_sameHistory B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
        (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega)) x a
        (T - i) (by omega)
      have hhb_u0 : MPState.BridgeCompat B hj u₀ := by
        refine ⟨?_, fun t => ?_⟩
        · simp only [u₀, MPState.liftStart_starts]
          have : (⟨0, Nat.zero_lt_succ (j + 1)⟩ : Fin (j + 2)) =
              (⟨0, Nat.zero_lt_succ j⟩ : Fin (j + 1)).castSucc := rfl
          rw [this, Fin.snoc_castSucc, ← hsh_p.1]
          exact hb_p.1
        · refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [u₀, MPState.liftStart_starts, MPState.liftStart_ends, Fin.succ_last,
              Fin.snoc_last, Fin.val_last]
          · simp only [u₀, MPState.liftStart_starts, MPState.liftStart_ends]
            have h1 : t'.castSucc.succ = t'.succ.castSucc := rfl
            rw [h1, Fin.snoc_castSucc, ← hsh_p.1, hb_p.2 t', hsh_p.2.1, ← hc_p.1 t']
            rfl
      have hu0_prev : u₀.prevCur = layerZeroOf ell prev.1 := by
        ext t
        · simp only [u₀, MPState.prevCur_starts, MPState.liftStart_starts, layerZeroOf_starts,
            Fin.snoc_castSucc]
          exact congrFun hsh_p.1.symm t
        · simp only [u₀, MPState.prevCur_ends, MPState.liftStart_ends, layerZeroOf_ends]
          rw [hc_p.1 t, ← hsh_p.2.1]
        · simp only [u₀, MPState.prevCur_endCh, MPState.liftStart_endCh, layerZeroOf_endCh]
          rw [hc_p.2.1 t, ← hsh_p.2.2.1]
        · simp only [u₀, MPState.prevCur_endCb, MPState.liftStart_endCb, layerZeroOf_endCb]
          rw [hc_p.2.2 t, ← hsh_p.2.2.2]
        · simp only [u₀, MPState.prevCur_curV, MPState.liftStart_curV, layerZeroOf_curV,
            Fin.snoc_castSucc]
          exact congrFun hsh_p.1.symm t
        · rfl
        · rfl
      have hcur_p1 : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i
          (by omega)).prevCur = prev.1 := by
        rw [runModSlice_prevCur, hu0_prev]; exact hpre_p
      have hcur_p2 : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
          (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega))
          x a (T - i) (by omega)).prevCur = prev.2 := by
        rw [runModSlice_prevCur, hcur_p1]; exact hsuf_p
      have hc_w : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
          (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega))
          x a (T - i) (by omega)).IsFinalConsistent := by
        have hends : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
            (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega))
            x a (T - i) (by omega)).ends = prev.2.curV := by
          rw [← hsh2.2.1, ← hsh1.2.1]; rfl
        have hendCh : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
            (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega))
            x a (T - i) (by omega)).endCh = prev.2.curCh := by
          rw [← hsh2.2.2.1, ← hsh1.2.2.1]; rfl
        have hendCb : (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj i
            (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega))
            x a (T - i) (by omega)).endCb = prev.2.curCb := by
          rw [← hsh2.2.2.2, ← hsh1.2.2.2]; rfl
        refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
        · rw [hends]; exact congrArg (fun s => s.curV t) hcur_p2
        · rw [hendCh]; exact congrArg (fun s => s.curCh t) hcur_p2
        · rw [hendCb]; exact congrArg (fun s => s.curCb t) hcur_p2
      have hlz : layerZeroOf ell
          (runModSlice B.step M k_ext r_ext ell ell_sigv (j + 1) hj 0 u₀ xTilde a i (by omega)) =
          u₀ := by
        ext t
        · exact congrFun hsh1.1.symm t
        · exact congrFun hsh1.2.1.symm t
        · exact congrArg Fin.val (congrFun hsh1.2.2.1.symm t)
        · exact congrArg Fin.val (congrFun hsh1.2.2.2.symm t)
        · exact congrFun hsh1.1.symm t
        · rfl
        · rfl
      refine ⟨hhb_u0.of_sameHistory hsh1, hc_w, ?_, rfl⟩
      unfold mpUntruncPrefix
      dsimp only [runModHybrid]
      rw [hlz]

/-- **Reflection Trick (`equ:reflection-trick`, `multi-pass-transfer.tex:642-656`)**:
Summing `Pr[v_{j-2} ⇝ w'] · Pr[w' ⇝ w]` over all bridge-compatible, final-consistent pairs
`(w', w)` of pass `j` equals `1`. -/
theorem mpReflection_sum_eq_one [Fintype V] [Nonempty A] [Nonempty X]
    (B : BridgedBP q T V A X) (M : A → X → ℤˣ) (k_ext r_ext ell ell_sigv : ℝ)
    (j : ℕ) (hj : j < q) (i : ℕ) (hi : i ≤ T) :
    ∑ w' ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
        (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ,
      ∑ w ∈ @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
          (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ,
        unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
          unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) = 1 := by
  classical
  -- Express each product as a joint probability on
  -- `(X × (Fin i → A)) × (X × (Fin (T - i) → A))`.
  let eSplit := streamSplitEquiv hi A
  let toStream : (Fin i → A) × (Fin (T - i) → A) → (Fin T → A) := fun p => eSplit.symm p
  have hprod_eq : ∀ w' w : MPState V (mpChCap ell) (mpCbCap ell) j,
      unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') *
        unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) =
      unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
        mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w'
          (q.1.1, toStream (q.1.2, q.2.2)) ∧
        mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w
          (q.2.1, toStream (q.1.2, q.2.2))) := by
    intro w' w
    let P₁ : X × (Fin i → A) → Prop := fun p₁ =>
      mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w'
        (p₁.1, toStream (p₁.2, fun _ => Classical.arbitrary A))
    let P₂ : X × (Fin (T - i) → A) → Prop := fun p₂ =>
      mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w
        (p₂.1, toStream (fun _ => Classical.arbitrary A, p₂.2))
    have h1 : unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') =
        unifProb P₁ := by
      have heq1 : unifProb (mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w') =
          unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) =>
            mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w'
              (q.1.1, toStream (q.1.2, q.2))) := by
        let e : (X × (Fin i → A)) × (Fin (T - i) → A) ≃ X × (Fin T → A) :=
          (Equiv.prodAssoc X (Fin i → A) (Fin (T - i) → A)).trans
            (Equiv.prodCongrRight fun _ => eSplit.symm)
        symm
        exact unifProb_equiv e _
      rw [heq1]
      have hcongr : unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) =>
            mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi w'
              (q.1.1, toStream (q.1.2, q.2))) =
          unifProb (fun q : (X × (Fin i → A)) × (Fin (T - i) → A) => P₁ q.1) := by
        refine unifProb_congr fun q => ?_
        exact mpUntruncPrefix_prefix B.step M k_ext r_ext ell ell_sigv j hj i hi w' q.1.1 _ _
          (fun t ht => by
            dsimp only [toStream, eSplit]
            rw [streamSplitEquiv_symm_lt hi A _ _ t ht, streamSplitEquiv_symm_lt hi A _ _ t ht])
      rw [hcongr, unifProb_fst (E₁ := P₁)]
    have h2 : unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) =
        unifProb P₂ := by
      have heq2 : unifProb (mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w) =
          unifProb (fun q : (Fin i → A) × (X × (Fin (T - i) → A)) =>
            mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w
              (q.2.1, toStream (q.1, q.2.2))) := by
        let e : (Fin i → A) × (X × (Fin (T - i) → A)) ≃ X × (Fin T → A) :=
          ((Equiv.prodComm _ _).trans (Equiv.prodAssoc X (Fin (T - i) → A) (Fin i → A))).trans
            (Equiv.prodCongrRight fun _ => (Equiv.prodComm _ _).trans eSplit.symm)
        symm
        exact unifProb_equiv e _
      rw [heq2]
      have hcongr : unifProb (fun q : (Fin i → A) × (X × (Fin (T - i) → A)) =>
            mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w
              (q.2.1, toStream (q.1, q.2.2))) =
          unifProb (fun q : (Fin i → A) × (X × (Fin (T - i) → A)) => P₂ q.2) := by
        refine unifProb_congr fun q => ?_
        exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w q.2.1 _ _
          (fun t ht => by
            dsimp only [toStream, eSplit]
            rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
      rw [hcongr, unifProb_snd (E₂ := P₂)]
    rw [h1, h2, ← unifProb_prod_and P₁ P₂]
    refine unifProb_congr fun q => and_congr ?_ ?_
    · exact mpUntruncPrefix_prefix B.step M k_ext r_ext ell ell_sigv j hj i hi w' q.1.1 _ _
        (fun t ht => by
          dsimp only [toStream, eSplit]
          rw [streamSplitEquiv_symm_lt hi A _ _ t ht, streamSplitEquiv_symm_lt hi A _ _ t ht])
    · exact mpUntruncSuffix_suffix B.step M k_ext r_ext ell ell_sigv j hj i hi w' w q.2.1 _ _
        (fun t ht => by
          dsimp only [toStream, eSplit]
          rw [streamSplitEquiv_symm_ge hi A _ _ t ht, streamSplitEquiv_symm_ge hi A _ _ t ht])
  simp_rw [hprod_eq]
  set S₁ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
    (fun w' => MPState.BridgeCompat B hj w') (Classical.decPred _) Finset.univ
  set S₂ := @Finset.filter (MPState V (mpChCap ell) (mpCbCap ell) j)
    (fun w => w.IsFinalConsistent) (Classical.decPred _) Finset.univ
  rw [← Finset.sum_product']
  rw [← unifProb_sum_disjoint (S₁ ×ˢ S₂)]
  · have hall : unifProb (fun q : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) =>
        ∃ p ∈ S₁ ×ˢ S₂,
          mpUntruncPrefix B.step M k_ext r_ext ell ell_sigv j hj i hi p.1
            (q.1.1, toStream (q.1.2, q.2.2)) ∧
          mpUntruncSuffix B.step M k_ext r_ext ell ell_sigv j hj i hi p.1 p.2
            (q.2.1, toStream (q.1.2, q.2.2))) =
        unifProb (fun _ : (X × (Fin i → A)) × (X × (Fin (T - i) → A)) => True) := by
      refine unifProb_congr fun q => iff_true_intro ?_
      set res := runModHybrid B M k_ext r_ext ell ell_sigv i hi q.1.1 q.2.1
        (toStream (q.1.2, q.2.2)) j hj
      have hres := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi q.1.1 q.2.1
        (toStream (q.1.2, q.2.2)) j hj res.1 res.2).mpr rfl
      exact ⟨res, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres.2.1⟩⟩,
        hres.2.2.1, hres.2.2.2⟩
    rw [hall, unifProb_true]
  · intro p₁ hp₁ p₂ hp₂ hne q ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    apply hne
    have h1 := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi q.1.1 q.2.1
      (toStream (q.1.2, q.2.2)) j hj p₁.1 p₁.2).mp
      ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2,
       (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2, h1a, h1b⟩
    have h2 := (mpUntrunc_iff_runModHybrid B M k_ext r_ext ell ell_sigv i hi q.1.1 q.2.1
      (toStream (q.1.2, q.2.2)) j hj p₂.1 p₂.2).mp
      ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2,
       (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2, h2a, h2b⟩
    exact Prod.ext (congrArg Prod.fst (h1.trans h2.symm)) (congrArg Prod.snd (h1.trans h2.symm))

end HybridAndReflection

end

end Papers.arxiv_2310_08070
