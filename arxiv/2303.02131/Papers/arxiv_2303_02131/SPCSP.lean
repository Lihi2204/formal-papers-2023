module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.SPCSP.CSPApprox
public import Papers.arxiv_2303_02131.DiscreteSynthesis
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `SP + CSP` Quantum State Preparation (Section 3.3, Table 2, Appendices A.7 & C)

This module composes the unconditional prefix state preparation `SP = CSP(0, m)` with conditional
suffix state preparation `CSP(m, r)` to prepare arbitrary complex unit `n`-qubit states
(`n = m + r`):
1. `sp_csp_exact_U2CNOT`: exact complex state preparation over `{U(2), CNOT}` in depth `O(n)` and
   spacetime allocation `O(2^n)` (under Eq. 15: `m ≤ 2^r` and `r ≤ 2^m`), preserving arbitrary
   dirty qubits `dirty` identically.
2. `sp_csp_approx_HSTCNOT`: approximate complex state preparation within any `ε > 0` over the
   discrete fault-tolerant gate set `{H, S, T, CNOT}` in depth `O(n + log(n / ε))` and spacetime
   allocation `O(2^n log(n / ε))` (under Eq. 15), preserving arbitrary dirty qubits `dirtyB, dirtyS`
   identically.
3. `sp_csp_dirty_qubits_half`: Appendix A.7 balanced-split (`m = n / 2`, `r = n - n / 2`)
   corollaries holding for every `n ≥ 2` without any extra side condition on `(m, r)`.
-/

open Cslib.Quantum
open scoped Finset

namespace Papers.arxiv_2303_02131

public section

/-! ### 1. Wire-Injectivity and Off-Register Invariance Helpers -/

theorem cspExactDWire_inj (m r : ℕ) : Function.Injective (cspExactDWire m r) := by
  intro u₁ u₂ h
  have h1 := (cspExactLoadfEmb m r).injective h
  have h2 := (leBlockEmb m r ⟨0, by have := Nat.two_pow_pos r; omega⟩).injective h1
  exact (csAddrWire_inj m h2).1

theorem cspExactEWire_inj (m r : ℕ) : Function.Injective (cspExactEWire m r) := by
  intro q₁ q₂ h
  have h1 := (cspExactSpfEmb m r).injective h
  exact (spfDWire_inj r h1).1

theorem cspApproxDWire_inj (m r : ℕ) : Function.Injective (cspApproxDWire m r) := by
  intro u₁ u₂ h
  have h1 := (cspApproxLoadfEmb m r).injective h
  have h2 := (laBlockEmb m r ⟨0, by have := Nat.two_pow_pos r; omega⟩).injective h1
  exact (csAddrWire_inj m h2).1

theorem cspApproxEWire_inj (m r : ℕ) : Function.Injective (cspApproxEWire m r) := by
  intro q₁ q₂ h
  have h1 := (cspApproxSpfEmb m r).injective h
  exact (spfDWire_inj r h1).1

/-- Little-endian `m`-bit binary expansion of a natural number `n`. -/
@[expose] def natToBitsLE (m n : ℕ) : Fin m → Bool := fun i => decide ((n / 2 ^ i.val) % 2 = 1)

theorem natToBitsLE_bitsToNatLE {m : ℕ} (d : Fin m → Bool) :
    natToBitsLE m (bitsToNatLE d) = d := by
  have haux : ∀ (k : ℕ) (f : Fin k → Bool) (i : Fin k),
      decide (((∑ t : Fin k, if f t then 2 ^ t.val else 0) / 2 ^ i.val) % 2 = 1) = f i := by
    intro k; induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ k ih =>
      intro f i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set lo := ∑ t : Fin k, if f t.castSucc then 2 ^ t.val else 0
      have hlo : lo < 2 ^ k := bitsToNatLE_lt (fun t => f t.castSucc)
      cases hfl : f (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.val_last, hfl, Nat.div_eq_of_lt hlo]; decide
        · exact ih (fun t => f t.castSucc) j
      · simp only [↓reduceIte]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.val_last, hfl]
          have hdiv : ((lo + 2 ^ k) / 2 ^ k) % 2 = 1 := by
            rw [Nat.add_div_right lo (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo]
          simp only [hdiv]; decide
        · simp only [Fin.val_castSucc]
          have hpow : 2 ^ k = 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val := by
            have hj := j.isLt
            calc 2 ^ k = 2 ^ (1 + (k - j.val - 1) + j.val) := by congr 1; omega
              _ = 2 ^ (1 + (k - j.val - 1)) * 2 ^ j.val := Nat.pow_add 2 _ _
              _ = 2 * 2 ^ (k - j.val - 1) * 2 ^ j.val := by rw [Nat.pow_add, pow_one]
          have hdiv : ((lo + 2 ^ k) / 2 ^ j.val) % 2 = (lo / 2 ^ j.val) % 2 := by
            rw [hpow, Nat.add_mul_div_right lo _ (Nat.two_pow_pos j.val),
              mul_comm 2 (2 ^ (k - j.val - 1)), Nat.add_mul_mod_self_right]
          simp only [hdiv]
          exact ih (fun t => f t.castSucc) j
  funext i; exact haux m d i

private theorem mkCspExactState_eq_of_ne_D (m r : ℕ) (d₁ d₂ : Fin m → Bool)
    (e : Fin r → Bool) (f b0 : Fin (2 ^ r) → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (cspExactQubits m r)) (hnotD : ¬∃ u : Fin m, cspExactDWire m r u = w) :
    mkCspExactState m r d₁ e f b0 dirty w = mkCspExactState m r d₂ e f b0 dirty w := by
  by_cases hw : w.val < loadfExactQubits m r
  · simp only [mkCspExactState_apply, hw, ↓reduceDIte, mkLoadfExactState_apply]
    have hq : 0 < copySwapQubits m := by
      simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
    by_cases hb : w.val / copySwapQubits m < 2 ^ r
    · simp only [hb, ↓reduceDIte]
      by_cases hoff : w.val % copySwapQubits m < 2 ^ m - 1
      · simp only [mkCopySwapState_apply, hoff, ↓reduceDIte]
        by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
            csAddrWire m u i = ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
        · simp only [hex, ↓reduceDIte]
          have hnot0 : ¬(w.val / copySwapQubits m = 0 ∧ hex.choose_spec.choose.val = 0) := by
            rintro ⟨hb0, hi0⟩
            apply hnotD
            refine ⟨hex.choose, Fin.ext ?_⟩
            change 0 * copySwapQubits m +
              (csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩).val = w.val
            have hce : csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩ =
                ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩ :=
              (congrArg (csAddrWire m hex.choose) (Fin.ext hi0.symm)).trans
                hex.choose_spec.choose_spec
            rw [hce]; dsimp only
            have hdm := Nat.div_add_mod w.val (copySwapQubits m)
            rw [hb0, mul_zero, zero_add] at hdm
            omega
          have hfalse : ((decide (copySwapQubits m = 0) || decide (w.val < copySwapQubits m)) &&
              decide (hex.choose_spec.choose = 0)) = false := by
            have hne0 : copySwapQubits m ≠ 0 := by omega
            by_cases hlt : w.val < copySwapQubits m
            · have hi_ne : hex.choose_spec.choose ≠ 0 := fun h =>
                hnot0 ⟨Nat.div_eq_of_lt hlt, by simp [h]⟩
              simp [hne0, hlt, hi_ne]
            · simp [hne0, hlt]
          simp [hfalse]
        · simp only [hex, ↓reduceDIte]
      · simp [mkCopySwapState_apply, hoff]
    · simp [hb]
  · simp [mkCspExactState_apply, hw]

private theorem mkCspExactState_zero_eq_false_of_ne_E (m : ℕ) (d : Fin m → Bool)
    (w : Fin (cspExactQubits 0 m)) (hnotE : ¬∃ u : Fin m, cspExactEWire 0 m u = w) :
    mkCspExactState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
      (fun _ _ => false) w = false := by
  by_cases hw : w.val < loadfExactQubits 0 m
  · simp only [mkCspExactState_apply, hw, ↓reduceDIte, mkLoadfExactState_apply]
    have h0 : ¬(w.val % copySwapQubits 0 < 2 ^ 0 - 1) := by norm_num
    by_cases hb : w.val / copySwapQubits 0 < 2 ^ m
    · simp only [hb, ↓reduceDIte, mkCopySwapState_apply, h0]
      split_ifs <;> rfl
    · simp only [hb, ↓reduceDIte, mkCopySwapState_apply, h0]
      split_ifs <;> rfl
  · simp only [mkCspExactState_apply, hw, ↓reduceDIte]
    have hsub : w.val - loadfExactQubits 0 m < 2 ^ m := by
      have := w.isLt; simp only [cspExactQubits_eq] at this; omega
    let j : Fin (2 ^ (m + 1)) := ⟨w.val - loadfExactQubits 0 m, by
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
    change mkSpfState m (fun q k => if k.val = 0 then d q else false) (fun _ _ => false) j = false
    by_cases hD : ∃ (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)), j = spfDWire m q k
    · rcases hD with ⟨q, k, hjk⟩
      rw [hjk, mkSpfState_D]
      have hk0 : k.val ≠ 0 := by
        intro h0; apply hnotE
        refine ⟨q, Fin.ext ?_⟩
        rw [cspExactEWire_val]
        have hk_eq : k = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext h0
        rw [hk_eq] at hjk
        have hv := congrArg Fin.val hjk
        dsimp only [j] at hv; omega
      simp [hk0]
    · by_cases hA : ∃ (s : Fin m) (p : Fin (2 ^ s.val)), j = spfAWire m s p
      · rcases hA with ⟨s, p, hjp⟩; rw [hjp, mkSpfState_A]
      · exact mkSpfState_other m _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hA ⟨s, p, h⟩)

private theorem mkCspApproxState_eq_of_ne_D (m r : ℕ) (d₁ d₂ : Fin m → Bool)
    (e : Fin r → Bool) (f b0 s0 : Fin (2 ^ r) → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool)
    (w : Fin (cspApproxQubits m r)) (hnotD : ¬∃ u : Fin m, cspApproxDWire m r u = w) :
    mkCspApproxState m r d₁ e f b0 s0 dirtyB dirtyS w =
      mkCspApproxState m r d₂ e f b0 s0 dirtyB dirtyS w := by
  by_cases hw : w.val < loadfApproxQubits m r
  · simp only [mkCspApproxState_apply, hw, ↓reduceDIte, mkLoadfApproxState_apply]
    have hq : 0 < copySwapQubits m := by
      simp only [copySwapQubits_eq]; have := Nat.two_pow_pos m; omega
    by_cases hblk : w.val < 3 * 2 ^ r * copySwapQubits m
    · simp only [hblk, ↓reduceDIte]
      by_cases hb1 : w.val / copySwapQubits m < 2 ^ r
      · simp only [hb1, ↓reduceDIte]
        by_cases hoff : w.val % copySwapQubits m < 2 ^ m - 1
        · simp only [mkCopySwapState_apply, hoff, ↓reduceDIte]
          by_cases hex : ∃ u : Fin m, ∃ i : Fin (2 ^ u.val),
              csAddrWire m u i = ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩
          · simp only [hex, ↓reduceDIte]
            have hnot0 : ¬(w.val / copySwapQubits m = 0 ∧ hex.choose_spec.choose.val = 0) := by
              rintro ⟨hb0, hi0⟩
              apply hnotD
              refine ⟨hex.choose, Fin.ext ?_⟩
              change 0 * copySwapQubits m +
                (csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩).val = w.val
              have hce : csAddrWire m hex.choose ⟨0, Nat.two_pow_pos _⟩ =
                  ⟨w.val % copySwapQubits m, Nat.mod_lt _ hq⟩ :=
                (congrArg (csAddrWire m hex.choose) (Fin.ext hi0.symm)).trans
                  hex.choose_spec.choose_spec
              rw [hce]; dsimp only
              have hdm := Nat.div_add_mod w.val (copySwapQubits m)
              rw [hb0, mul_zero, zero_add] at hdm
              omega
            have hfalse : ((decide (copySwapQubits m = 0) || decide (w.val < copySwapQubits m)) &&
                decide (hex.choose_spec.choose = 0)) = false := by
              have hne0 : copySwapQubits m ≠ 0 := by omega
              by_cases hlt : w.val < copySwapQubits m
              · have hi_ne : hex.choose_spec.choose ≠ 0 := fun h =>
                  hnot0 ⟨Nat.div_eq_of_lt hlt, by simp [h]⟩
                simp [hne0, hlt, hi_ne]
              · simp [hne0, hlt]
            simp [hfalse]
          · simp only [hex, ↓reduceDIte]
        · simp [mkCopySwapState_apply, hoff]
      · simp [hb1]
    · simp [hblk]
  · simp [mkCspApproxState_apply, hw]

private theorem mkCspApproxState_zero_eq_false_of_ne_E (m : ℕ) (d : Fin m → Bool)
    (w : Fin (cspApproxQubits 0 m)) (hnotE : ¬∃ u : Fin m, cspApproxEWire 0 m u = w) :
    mkCspApproxState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ _ => false) (fun _ _ => false) w = false := by
  by_cases hw : w.val < loadfApproxQubits 0 m
  · simp only [mkCspApproxState_apply, hw, ↓reduceDIte, mkLoadfApproxState_apply]
    have h0 : ¬(w.val % copySwapQubits 0 < 2 ^ 0 - 1) := by norm_num
    by_cases hblk : w.val < 3 * 2 ^ m * copySwapQubits 0
    · simp only [hblk, ↓reduceDIte]
      by_cases hb1 : w.val / copySwapQubits 0 < 2 ^ m
      · simp only [hb1, ↓reduceDIte, mkCopySwapState_apply, h0]
        split_ifs <;> rfl
      · by_cases hb2 : w.val / copySwapQubits 0 < 2 * 2 ^ m
        · simp only [hb1, hb2, ↓reduceDIte, mkCopySwapState_apply, h0]
          split_ifs <;> rfl
        · simp only [hb1, hb2, ↓reduceDIte, mkCopySwapState_apply, h0]
          split_ifs <;> rfl
    · simp [hblk]
  · simp only [mkCspApproxState_apply, hw, ↓reduceDIte]
    have hsub : w.val - loadfApproxQubits 0 m < 2 ^ m := by
      have := w.isLt; simp only [cspApproxQubits_eq] at this; omega
    let j : Fin (2 ^ (m + 1)) := ⟨w.val - loadfApproxQubits 0 m, by
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
    change mkSpfState m (fun q k => if k.val = 0 then d q else false) (fun _ _ => false) j = false
    by_cases hD : ∃ (q : Fin m) (k : Fin (2 ^ spfCopyExp m q)), j = spfDWire m q k
    · rcases hD with ⟨q, k, hjk⟩
      rw [hjk, mkSpfState_D]
      have hk0 : k.val ≠ 0 := by
        intro h0; apply hnotE
        refine ⟨q, Fin.ext ?_⟩
        rw [cspApproxEWire_val]
        have hk_eq : k = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext h0
        rw [hk_eq] at hjk
        have hv := congrArg Fin.val hjk
        dsimp only [j] at hv; omega
      simp [hk0]
    · by_cases hA : ∃ (s : Fin m) (p : Fin (2 ^ s.val)), j = spfAWire m s p
      · rcases hA with ⟨s, p, hjp⟩; rw [hjp, mkSpfState_A]
      · exact mkSpfState_other m _ _ j (fun q k h => hD ⟨q, k, h⟩) (fun s p h => hA ⟨s, p, h⟩)

/-! ### 2. Exact `SP + CSP` Composition over `{U(2), CNOT}` (Section 3.3, Appendix C) -/

/-- Total qubits for exact `SP(0, m) ; CSP(m, r)`. -/
@[expose] def spCspExactQubits (m r : ℕ) : ℕ :=
  cspExactQubits m r + cspExactQubits 0 m

theorem spCspExactQubits_eq (m r : ℕ) :
    spCspExactQubits m r = cspExactQubits m r + cspExactQubits 0 m := rfl

theorem spCspExactQubits_le (m r : ℕ) : spCspExactQubits m r ≤ 10 * 2 ^ (m + r) := by
  have h1 := cspExactQubits_le m r
  have h2 := cspExactQubits_le 0 m
  have h3 : 2 ^ m ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [spCspExactQubits, zero_add] at h2 ⊢
  omega

/-- Embedding of `CSP(m, r)` wires into `spCspExactQubits m r`. -/
@[expose] def cspExactEmb (m r : ℕ) :
    Fin (cspExactQubits m r) ↪ Fin (spCspExactQubits m r) where
  toFun w := ⟨w.val, by simp only [spCspExactQubits]; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; exact this)

/-- Embedding of `SP = CSP(0, m)` wires into `spCspExactQubits m r`:
identifies `SP`'s `m` output wires `cspExactEWire 0 m u` directly with `CSP`'s `m` control wires
`cspExactDWire m r u`, and places all of `SP`'s ancillas in the upper disjoint block. -/
noncomputable def spExactEmb (m r : ℕ) :
    Fin (cspExactQubits 0 m) ↪ Fin (spCspExactQubits m r) where
  toFun w :=
    if h : ∃ u : Fin m, cspExactEWire 0 m u = w then
      cspExactEmb m r (cspExactDWire m r h.choose)
    else
      ⟨cspExactQubits m r + w.val, by simp only [spCspExactQubits]; omega⟩
  inj' w₁ w₂ h := by
    dsimp only at h
    by_cases h1 : ∃ u : Fin m, cspExactEWire 0 m u = w₁ <;>
      by_cases h2 : ∃ u : Fin m, cspExactEWire 0 m u = w₂
    · rw [dite_eq_left h1, dite_eq_left h2] at h
      have hu := cspExactDWire_inj m r ((cspExactEmb m r).injective h)
      exact h1.choose_spec.symm.trans ((congrArg (cspExactEWire 0 m) hu).trans h2.choose_spec)
    · rw [dite_eq_left h1, dite_eq_right h2] at h
      have hv := congrArg Fin.val h
      have hlt := (cspExactDWire m r h1.choose).isLt
      change (cspExactDWire m r h1.choose).val = cspExactQubits m r + w₂.val at hv; omega
    · rw [dite_eq_right h1, dite_eq_left h2] at h
      have hv := congrArg Fin.val h
      have hlt := (cspExactDWire m r h2.choose).isLt
      change cspExactQubits m r + w₁.val = (cspExactDWire m r h2.choose).val at hv; omega
    · rw [dite_eq_right h1, dite_eq_right h2] at h
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)

private theorem spExactEmb_of_mem (m r : ℕ) (v : Fin (cspExactQubits 0 m))
    (hv : ∃ u : Fin m, cspExactEWire 0 m u = v) :
    spExactEmb m r v = cspExactEmb m r (cspExactDWire m r hv.choose) := by
  change (if h : ∃ u : Fin m, cspExactEWire 0 m u = v then
    cspExactEmb m r (cspExactDWire m r h.choose) else _) = _
  rw [dite_eq_left hv]

private theorem spExactEmb_val_of_not_mem (m r : ℕ) (v : Fin (cspExactQubits 0 m))
    (hv : ¬∃ u : Fin m, cspExactEWire 0 m u = v) :
    (spExactEmb m r v).val = cspExactQubits m r + v.val := by
  change (if h : ∃ u : Fin m, cspExactEWire 0 m u = v then _ else
    (⟨cspExactQubits m r + v.val, _⟩ : Fin (spCspExactQubits m r))).val = _
  rw [dite_eq_right hv]

/-- Output wire `i : Fin (m + r)` of exact `SP + CSP`: wires `i < m` are `D` (from `SP`),
and wires `i ≥ m` are `E` (from `CSP`). -/
@[expose] def spCspExactOutWire (m r : ℕ) (i : Fin (m + r)) : Fin (spCspExactQubits m r) :=
  if h : i.val < m then
    cspExactEmb m r (cspExactDWire m r ⟨i.val, h⟩)
  else
    cspExactEmb m r (cspExactEWire m r ⟨i.val - m, by omega⟩)

/-- Computational basis state for exact `SP + CSP` holding `|d⟩_D |e⟩_E |dirty⟩_{B₁} |0⟩_anc`. -/
@[expose] noncomputable def mkSpCspExactState (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) : Fin (spCspExactQubits m r) → Bool := fun w =>
  if hw : w.val < cspExactQubits m r then
    mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty ⟨w.val, hw⟩
  else false

theorem mkSpCspExactState_apply (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (w : Fin (spCspExactQubits m r)) :
    mkSpCspExactState m r d e dirty w =
      if hw : w.val < cspExactQubits m r then
        mkCspExactState m r d e (fun _ => false) (fun _ => false) dirty ⟨w.val, hw⟩
      else false := rfl

theorem mkSpCspExactState_out (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (i : Fin (m + r)) :
    mkSpCspExactState m r d e dirty (spCspExactOutWire m r i) = concatBits d e i := by
  simp only [spCspExactOutWire, concatBits_apply]
  split_ifs with h
  · have hlt : (cspExactEmb m r (cspExactDWire m r ⟨i.val, h⟩)).val < cspExactQubits m r :=
      (cspExactDWire m r ⟨i.val, h⟩).isLt
    have hfin : (⟨(cspExactEmb m r (cspExactDWire m r ⟨i.val, h⟩)).val, hlt⟩ :
        Fin (cspExactQubits m r)) = cspExactDWire m r ⟨i.val, h⟩ := Fin.ext rfl
    rw [mkSpCspExactState, dite_eq_left hlt, hfin, mkCspExactState_D]
  · have hlt : (cspExactEmb m r (cspExactEWire m r ⟨i.val - m, by omega⟩)).val <
        cspExactQubits m r := (cspExactEWire m r ⟨i.val - m, by omega⟩).isLt
    have hfin : (⟨(cspExactEmb m r (cspExactEWire m r ⟨i.val - m, by omega⟩)).val, hlt⟩ :
        Fin (cspExactQubits m r)) = cspExactEWire m r ⟨i.val - m, by omega⟩ := Fin.ext rfl
    rw [mkSpCspExactState, dite_eq_left hlt, hfin, mkCspExactState_E]

/-- Full exact `SP(0, m) ; CSP(m, r)` circuit over `{U(2), CNOT}`. -/
noncomputable def spCspExactCircuit (m r : ℕ)
    (paramsSP : Fin (2 ^ 0) → Fin (2 ^ m) → ℝ × ℝ × ℝ)
    (paramsCSP : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
    SpacetimeCircuit (spCspExactQubits m r) :=
  ((cspExactCircuit 0 m paramsSP).mapWires (spExactEmb m r)).append
    ((cspExactCircuit m r paramsCSP).mapWires (cspExactEmb m r))

private theorem embedKet_spExactEmb (m r : ℕ) (d : Fin m → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (spExactEmb m r)
      (mkSpCspExactState m r (fun _ => false) (fun _ => false) dirty)
      (ket (mkCspExactState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
        (fun _ _ => false))) =
    ket (mkSpCspExactState m r d (fun _ => false) dirty) := by
  classical
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ v : Fin (cspExactQubits 0 m), spExactEmb m r v = w
  · rcases hhit with ⟨v, rfl⟩
    rw [embedState_apply_emb]
    by_cases hv : ∃ u : Fin m, cspExactEWire 0 m u = v
    · have hemb := spExactEmb_of_mem m r v hv
      rw [hemb]
      have hlt : (cspExactEmb m r (cspExactDWire m r hv.choose)).val < cspExactQubits m r :=
        (cspExactDWire m r hv.choose).isLt
      have hfin : (⟨(cspExactEmb m r (cspExactDWire m r hv.choose)).val, hlt⟩ :
          Fin (cspExactQubits m r)) = cspExactDWire m r hv.choose := Fin.ext rfl
      have hE : mkCspExactState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
          (fun _ _ => false) v = d hv.choose :=
        (congrArg (mkCspExactState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
          (fun _ _ => false)) hv.choose_spec.symm).trans
          (mkCspExactState_E 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
            (fun _ _ => false) hv.choose)
      rw [mkSpCspExactState, dite_eq_left hlt, hfin, mkCspExactState_D, hE]
    · have hemb := spExactEmb_val_of_not_mem m r v hv
      have hge : ¬((spExactEmb m r v).val < cspExactQubits m r) := by rw [hemb]; omega
      rw [mkSpCspExactState, dite_eq_right hge]
      exact mkCspExactState_zero_eq_false_of_ne_E m d v hv
  · rw [embedState_apply_not_mem _ _ _ _ hhit]
    by_cases hw : w.val < cspExactQubits m r
    · simp only [mkSpCspExactState, hw, ↓reduceDIte]
      refine mkCspExactState_eq_of_ne_D m r (fun _ => false) d (fun _ => false)
        (fun _ => false) (fun _ => false) dirty ⟨w.val, hw⟩ ?_
      rintro ⟨u, hu⟩
      apply hhit
      refine ⟨cspExactEWire 0 m u, ?_⟩
      have hex : ∃ u' : Fin m, cspExactEWire 0 m u' = cspExactEWire 0 m u := ⟨u, rfl⟩
      have hch : hex.choose = u := cspExactEWire_inj 0 m hex.choose_spec
      rw [spExactEmb_of_mem m r _ hex, hch]
      exact Fin.ext (by change (cspExactDWire m r u).val = w.val; exact congrArg Fin.val hu)
    · simp [mkSpCspExactState, hw]

private theorem embedKet_cspExactEmb (m r : ℕ) (d : Fin m → Bool) (e e' : Fin r → Bool)
    (dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspExactEmb m r) (mkSpCspExactState m r d e dirty)
      (ket (mkCspExactState m r d e' (fun _ => false) (fun _ => false) dirty)) =
    ket (mkSpCspExactState m r d e' dirty) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hw : w.val < cspExactQubits m r
  · have hw_eq : cspExactEmb m r ⟨w.val, hw⟩ = w := Fin.ext rfl
    rw [← hw_eq, embedState_apply_emb]
    have hlt : (cspExactEmb m r ⟨w.val, hw⟩).val < cspExactQubits m r := hw
    have hfin : (⟨(cspExactEmb m r ⟨w.val, hw⟩).val, hlt⟩ : Fin (cspExactQubits m r)) =
        ⟨w.val, hw⟩ := Fin.ext rfl
    rw [mkSpCspExactState, dite_eq_left hlt, hfin]
  · have hnot : ¬∃ v : Fin (cspExactQubits m r), cspExactEmb m r v = w := by
      rintro ⟨v, rfl⟩; exact hw v.isLt
    rw [embedState_apply_not_mem _ _ _ _ hnot]
    simp [mkSpCspExactState, hw]

/-- **Exact Complex State Preparation over `{U(2), CNOT}` (Section 3.3, Table 2, Appendix C)**:
For any `m ≥ 1`, `r ≥ 1`, and any unit `n`-qubit state `ψ : Qubits (m + r)` (`‖ψ‖ = 1`),
there exist parameters `(paramsSP, paramsCSP)` such that `spCspExactCircuit m r paramsSP paramsCSP`:
1. uses only gates in `{U(2), CNOT}`,
2. has depth `≤ 336 * m + 224 * r + 68 = O(m + r)`,
3. has spacetime allocation `≤ 16 * m * 2^r + 756 * 2^(m+r) + (440 * r + 20) * 2^r +
   (440 * m + 776) * 2^m` (which is `≤ 2448 * 2^(m+r) = O(2^n)` whenever `m ≤ 2^r` and `r ≤ 2^m`,
   Eq. 15!),
4. prepares `ψ` **exactly** on the `m + r` output wires `spCspExactOutWire m r`, returning all
   clean ancillas to `|0⟩` and preserving **every** dirty-qubit assignment `dirty` identically! -/
theorem sp_csp_exact_U2CNOT {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) :
    ∃ (paramsSP : Fin (2 ^ 0) → Fin (2 ^ m) → ℝ × ℝ × ℝ)
      (paramsCSP : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ),
      let C := spCspExactCircuit m r paramsSP paramsCSP
      C.IsOver gateSetU2CNOT ∧
      C.depth ≤ 336 * m + 224 * r + 68 ∧
      C.spacetimeAlloc ≤
        16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r +
          (440 * m + 776) * 2 ^ m ∧
      (m ≤ 2 ^ r → r ≤ 2 ^ m → C.spacetimeAlloc ≤ 2448 * 2 ^ (m + r)) ∧
      ∀ dirty : Fin (2 ^ r) → Fin (2 ^ m) → Bool,
        C.eval (ket (mkSpCspExactState m r (fun _ => false) (fun _ => false) dirty)) =
          ∑ x : Fin (m + r) → Bool,
            ψ.ofLp x • ket (mkSpCspExactState m r
              (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩) dirty) := by
  let ψPre : Qubits m := splitPrefixState ψ
  have hPre : ‖ψPre‖ = 1 := norm_splitPrefixState ψ hψ
  let paramsSP : Fin (2 ^ 0) → Fin (2 ^ m) → ℝ × ℝ × ℝ := fun _ k =>
    if hk : k.val < 2 ^ m - 1 then
      let sp := treeNodeOfIdx m k hk
      treeParams ψPre sp.1 sp.2
    else (0, 0, 0)
  let paramsCSP : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ := fun p k =>
    if hk : k.val < 2 ^ r - 1 then
      let sp := treeNodeOfIdx r k hk
      treeParams (splitSuffixState ψ (natToBitsLE m p.val)) sp.1 sp.2
    else (0, 0, 0)
  have hsa_base : (spCspExactCircuit m r paramsSP paramsCSP).spacetimeAlloc ≤
      16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r +
        (440 * m + 776) * 2 ^ m := by
    simp only [spCspExactCircuit, SpacetimeCircuit.spacetimeAlloc_append]
    have h1 := (SpacetimeCircuit.spacetimeAlloc_mapWires_le (spExactEmb m r) _).trans
      (spacetimeAlloc_cspExactCircuit_le 0 m paramsSP)
    have h2 := (SpacetimeCircuit.spacetimeAlloc_mapWires_le (cspExactEmb m r) _).trans
      (spacetimeAlloc_cspExactCircuit_le m r paramsCSP)
    simp only [mul_zero, zero_mul, zero_add] at h1
    have hlin : (756 * 2 ^ m + (440 * m + 20) * 2 ^ m) +
        (16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r) =
        16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r +
        (440 * m + 776) * 2 ^ m := by ring
    omega
  refine ⟨paramsSP, paramsCSP, ?_, ?_, hsa_base, ?_, ?_⟩
  · exact SpacetimeCircuit.isOver_append
      (SpacetimeCircuit.isOver_mapWires _ (isOver_cspExactCircuit_U2CNOT 0 m paramsSP))
      (SpacetimeCircuit.isOver_mapWires _ (isOver_cspExactCircuit_U2CNOT m r paramsCSP))
  · simp only [spCspExactCircuit, SpacetimeCircuit.depth_append, SpacetimeCircuit.depth_mapWires]
    have h1 := depth_cspExactCircuit_le 0 m paramsSP
    have h2 := depth_cspExactCircuit_le m r paramsCSP
    omega
  · intro hmr hrm
    have hm2 : m * 2 ^ r ≤ 2 ^ (m + r) := by
      have hm_le : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
      calc m * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hm_le
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have hr2 : r * 2 ^ r ≤ 2 ^ (m + r) := by
      calc r * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hrm
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have hmr2 : m * 2 ^ m ≤ 2 ^ (m + r) := by
      calc m * 2 ^ m ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ hmr
        _ = 2 ^ (m + r) := by rw [Nat.pow_add, mul_comm]
    have h2r : 2 ^ r ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2m : 2 ^ m ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlin : 16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r +
        (440 * m + 776) * 2 ^ m =
        16 * (m * 2 ^ r) + 756 * 2 ^ (m + r) + 440 * (r * 2 ^ r) + 20 * 2 ^ r +
        440 * (m * 2 ^ m) + 776 * 2 ^ m := by ring
    omega
  · intro dirty
    simp only [spCspExactCircuit, SpacetimeCircuit.eval_append]
    -- Stage 1: `SP = CSP(0, m)` prepares `|ψPre⟩` on the `D` register.
    have hSP : ((cspExactCircuit 0 m paramsSP).mapWires (spExactEmb m r)).eval
        (ket (mkSpCspExactState m r (fun _ => false) (fun _ => false) dirty)) =
        ∑ d : Fin m → Bool,
          ψPre.ofLp d • ket (mkSpCspExactState m r d (fun _ => false) dirty) := by
      rw [← embedKet_spExactEmb m r (fun _ => false) dirty,
        SpacetimeCircuit.eval_mapWires_embedKet, eval_cspExactCircuit_ket 0 m paramsSP, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul, embedKet_spExactEmb]
      congr 1
      have hprod : (∏ s : Fin m, treeAmp (paramsSP
            ⟨bitsToNatLE (fun i : Fin 0 => Fin.elim0 i), bitsToNatLE_lt _⟩
            (treeIdx m s (prefixValFin m d s.val (le_of_lt s.isLt)))) (d s)) =
          ψPre.ofLp d := by
        rw [← prod_treeAmp_eq hm ψPre hPre d]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hlt := treeIdx_lt m s (prefixValFin m d s.val (le_of_lt s.isLt))
        have hpar : paramsSP ⟨bitsToNatLE (fun i : Fin 0 => Fin.elim0 i), bitsToNatLE_lt _⟩
            (treeIdx m s (prefixValFin m d s.val (le_of_lt s.isLt))) =
            treeParams ψPre s (prefixValFin m d s.val (le_of_lt s.isLt)) := by
          simp only [paramsSP, hlt, ↓reduceDIte]
          exact congrArg (fun sp : (s : Fin m) × Fin (2 ^ s.val) => treeParams ψPre sp.1 sp.2)
            (treeNodeOfIdx_treeIdx m s (prefixValFin m d s.val (le_of_lt s.isLt)))
        rw [hpar]
      exact hprod
    rw [hSP, map_sum]
    -- Stage 2: `CSP(m, r)` prepares `|ψ^{(d)}⟩` on `E` conditioned on `|d⟩_D`.
    have hCSP : ∀ d : Fin m → Bool,
        ((cspExactCircuit m r paramsCSP).mapWires (cspExactEmb m r)).eval
          (ket (mkSpCspExactState m r d (fun _ => false) dirty)) =
        ∑ e : Fin r → Bool,
          (splitSuffixState ψ d).ofLp e • ket (mkSpCspExactState m r d e dirty) := by
      intro d
      rw [← embedKet_cspExactEmb m r d (fun _ => false) (fun _ => false) dirty,
        SpacetimeCircuit.eval_mapWires_embedKet, eval_cspExactCircuit_ket m r paramsCSP, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, embedKet_cspExactEmb]
      congr 1
      have hprod : (∏ s : Fin r, treeAmp (paramsCSP
            ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
            (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))) (e s)) =
          (splitSuffixState ψ d).ofLp e := by
        rw [← prod_treeAmp_eq hr (splitSuffixState ψ d) (norm_splitSuffixState ψ d) e]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hlt := treeIdx_lt r s (prefixValFin r e s.val (le_of_lt s.isLt))
        have hpar : paramsCSP ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
            (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))) =
            treeParams (splitSuffixState ψ d) s (prefixValFin r e s.val (le_of_lt s.isLt)) := by
          simp only [paramsCSP, hlt, ↓reduceDIte, natToBitsLE_bitsToNatLE]
          exact congrArg (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
              treeParams (splitSuffixState ψ d) sp.1 sp.2)
            (treeNodeOfIdx_treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))
        rw [hpar]
      exact hprod
    simp_rw [map_smul, hCSP, Finset.smul_sum, smul_smul, ψPre, splitPrefix_mul_splitSuffix]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (splitBitsEquiv m r).symm _ _ fun ⟨d, e⟩ => by
      have hinv := Prod.mk.inj ((splitBitsEquiv m r).apply_symm_apply (d, e))
      exact congrArg₂ (· • ·) rfl (congrArg ket (congrArg₂
        (fun a b => mkSpCspExactState m r a b dirty) hinv.1.symm hinv.2.symm))

/-! ### 3. Approximate `SP + CSP` Composition over `{H, S, T, CNOT}` (Section 3.3, Table 2) -/

/-- Total qubits for approximate `SP(0, m) ; CSP(m, r)` over `{H, S, T, CNOT}`. -/
@[expose] def spCspApproxQubits (m r : ℕ) : ℕ :=
  cspApproxQubits m r + cspApproxQubits 0 m

theorem spCspApproxQubits_le (m r : ℕ) : spCspApproxQubits m r ≤ 16 * 2 ^ (m + r) := by
  have h1 := cspApproxQubits_le m r
  have h2 := cspApproxQubits_le 0 m
  have h3 : 2 ^ m ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [spCspApproxQubits, zero_add] at h2 ⊢
  omega

/-- Embedding of `CSP(m, r)` wires into `spCspApproxQubits m r`. -/
@[expose] def cspApproxEmb (m r : ℕ) :
    Fin (cspApproxQubits m r) ↪ Fin (spCspApproxQubits m r) where
  toFun w := ⟨w.val, by simp only [spCspApproxQubits]; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; exact this)

/-- Embedding of `SP = CSP(0, m)` wires into `spCspApproxQubits m r`:
identifies `SP`'s `m` output wires `cspApproxEWire 0 m u` directly with `CSP`'s `m` control wires
`cspApproxDWire m r u`, and places all of `SP`'s ancillas in the upper disjoint block. -/
noncomputable def spApproxEmb (m r : ℕ) :
    Fin (cspApproxQubits 0 m) ↪ Fin (spCspApproxQubits m r) where
  toFun w :=
    if h : ∃ u : Fin m, cspApproxEWire 0 m u = w then
      cspApproxEmb m r (cspApproxDWire m r h.choose)
    else
      ⟨cspApproxQubits m r + w.val, by simp only [spCspApproxQubits]; omega⟩
  inj' w₁ w₂ h := by
    dsimp only at h
    by_cases h1 : ∃ u : Fin m, cspApproxEWire 0 m u = w₁ <;>
      by_cases h2 : ∃ u : Fin m, cspApproxEWire 0 m u = w₂
    · rw [dite_eq_left h1, dite_eq_left h2] at h
      have hu := cspApproxDWire_inj m r ((cspApproxEmb m r).injective h)
      exact h1.choose_spec.symm.trans ((congrArg (cspApproxEWire 0 m) hu).trans h2.choose_spec)
    · rw [dite_eq_left h1, dite_eq_right h2] at h
      have hv := congrArg Fin.val h
      have hlt := (cspApproxDWire m r h1.choose).isLt
      change (cspApproxDWire m r h1.choose).val = cspApproxQubits m r + w₂.val at hv; omega
    · rw [dite_eq_right h1, dite_eq_left h2] at h
      have hv := congrArg Fin.val h
      have hlt := (cspApproxDWire m r h2.choose).isLt
      change cspApproxQubits m r + w₁.val = (cspApproxDWire m r h2.choose).val at hv; omega
    · rw [dite_eq_right h1, dite_eq_right h2] at h
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)

private theorem spApproxEmb_of_mem (m r : ℕ) (v : Fin (cspApproxQubits 0 m))
    (hv : ∃ u : Fin m, cspApproxEWire 0 m u = v) :
    spApproxEmb m r v = cspApproxEmb m r (cspApproxDWire m r hv.choose) := by
  change (if h : ∃ u : Fin m, cspApproxEWire 0 m u = v then
    cspApproxEmb m r (cspApproxDWire m r h.choose) else _) = _
  rw [dite_eq_left hv]

private theorem spApproxEmb_val_of_not_mem (m r : ℕ) (v : Fin (cspApproxQubits 0 m))
    (hv : ¬∃ u : Fin m, cspApproxEWire 0 m u = v) :
    (spApproxEmb m r v).val = cspApproxQubits m r + v.val := by
  change (if h : ∃ u : Fin m, cspApproxEWire 0 m u = v then _ else
    (⟨cspApproxQubits m r + v.val, _⟩ : Fin (spCspApproxQubits m r))).val = _
  rw [dite_eq_right hv]

/-- Output wire `i : Fin (m + r)` of approximate `SP + CSP`. -/
@[expose] def spCspApproxOutWire (m r : ℕ) (i : Fin (m + r)) : Fin (spCspApproxQubits m r) :=
  if h : i.val < m then
    cspApproxEmb m r (cspApproxDWire m r ⟨i.val, h⟩)
  else
    cspApproxEmb m r (cspApproxEWire m r ⟨i.val - m, by omega⟩)

/-- Computational basis state for approximate `SP + CSP` holding
`|d⟩_D |e⟩_E |dirtyB⟩_{B₁} |dirtyS⟩_{S₁} |0⟩_anc`. -/
@[expose] noncomputable def mkSpCspApproxState (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    Fin (spCspApproxQubits m r) → Bool := fun w =>
  if hw : w.val < cspApproxQubits m r then
    mkCspApproxState m r d e (fun _ => false) (fun _ => false) (fun _ => false)
      dirtyB dirtyS ⟨w.val, hw⟩
  else false

theorem mkSpCspApproxState_out (m r : ℕ) (d : Fin m → Bool) (e : Fin r → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) (i : Fin (m + r)) :
    mkSpCspApproxState m r d e dirtyB dirtyS (spCspApproxOutWire m r i) = concatBits d e i := by
  simp only [spCspApproxOutWire, concatBits_apply]
  split_ifs with h
  · have hlt : (cspApproxEmb m r (cspApproxDWire m r ⟨i.val, h⟩)).val < cspApproxQubits m r :=
      (cspApproxDWire m r ⟨i.val, h⟩).isLt
    have hfin : (⟨(cspApproxEmb m r (cspApproxDWire m r ⟨i.val, h⟩)).val, hlt⟩ :
        Fin (cspApproxQubits m r)) = cspApproxDWire m r ⟨i.val, h⟩ := Fin.ext rfl
    rw [mkSpCspApproxState, dite_eq_left hlt, hfin, mkCspApproxState_D]
  · have hlt : (cspApproxEmb m r (cspApproxEWire m r ⟨i.val - m, by omega⟩)).val <
        cspApproxQubits m r := (cspApproxEWire m r ⟨i.val - m, by omega⟩).isLt
    have hfin : (⟨(cspApproxEmb m r (cspApproxEWire m r ⟨i.val - m, by omega⟩)).val, hlt⟩ :
        Fin (cspApproxQubits m r)) = cspApproxEWire m r ⟨i.val - m, by omega⟩ := Fin.ext rfl
    rw [mkSpCspApproxState, dite_eq_left hlt, hfin, mkCspApproxState_E]

/-- Full approximate `SP(0, m) ; CSP(m, r)` circuit over `{H, S, T, CNOT}`. -/
noncomputable def spCspApproxCircuit (m r L : ℕ)
    (opsSP : Fin (2 ^ 0) → Fin (2 ^ m) → List SynthOp)
    (opsCSP : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp) :
    SpacetimeCircuit (spCspApproxQubits m r) :=
  ((cspApproxCircuit 0 m L opsSP).mapWires (spApproxEmb m r)).append
    ((cspApproxCircuit m r L opsCSP).mapWires (cspApproxEmb m r))

private theorem embedKet_spApproxEmb (m r : ℕ) (d : Fin m → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (spApproxEmb m r)
      (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)
      (ket (mkCspApproxState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
        (fun _ => false) (fun _ _ => false) (fun _ _ => false))) =
    ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS) := by
  classical
  rw [embedKet_ket]; congr 1; funext w
  by_cases hhit : ∃ v : Fin (cspApproxQubits 0 m), spApproxEmb m r v = w
  · rcases hhit with ⟨v, rfl⟩
    rw [embedState_apply_emb]
    by_cases hv : ∃ u : Fin m, cspApproxEWire 0 m u = v
    · have hemb := spApproxEmb_of_mem m r v hv
      rw [hemb]
      have hlt : (cspApproxEmb m r (cspApproxDWire m r hv.choose)).val < cspApproxQubits m r :=
        (cspApproxDWire m r hv.choose).isLt
      have hfin : (⟨(cspApproxEmb m r (cspApproxDWire m r hv.choose)).val, hlt⟩ :
          Fin (cspApproxQubits m r)) = cspApproxDWire m r hv.choose := Fin.ext rfl
      have hE : mkCspApproxState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
          (fun _ => false) (fun _ _ => false) (fun _ _ => false) v = d hv.choose :=
        (congrArg (mkCspApproxState 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
          (fun _ => false) (fun _ _ => false) (fun _ _ => false)) hv.choose_spec.symm).trans
          (mkCspApproxState_E 0 m (fun i => Fin.elim0 i) d (fun _ => false) (fun _ => false)
            (fun _ => false) (fun _ _ => false) (fun _ _ => false) hv.choose)
      rw [mkSpCspApproxState, dite_eq_left hlt, hfin, mkCspApproxState_D, hE]
    · have hemb := spApproxEmb_val_of_not_mem m r v hv
      have hge : ¬((spApproxEmb m r v).val < cspApproxQubits m r) := by rw [hemb]; omega
      rw [mkSpCspApproxState, dite_eq_right hge]
      exact mkCspApproxState_zero_eq_false_of_ne_E m d v hv
  · rw [embedState_apply_not_mem _ _ _ _ hhit]
    by_cases hw : w.val < cspApproxQubits m r
    · simp only [mkSpCspApproxState, hw, ↓reduceDIte]
      refine mkCspApproxState_eq_of_ne_D m r (fun _ => false) d (fun _ => false)
        (fun _ => false) (fun _ => false) (fun _ => false) dirtyB dirtyS ⟨w.val, hw⟩ ?_
      rintro ⟨u, hu⟩
      apply hhit
      refine ⟨cspApproxEWire 0 m u, ?_⟩
      have hex : ∃ u' : Fin m, cspApproxEWire 0 m u' = cspApproxEWire 0 m u := ⟨u, rfl⟩
      have hch : hex.choose = u := cspApproxEWire_inj 0 m hex.choose_spec
      rw [spApproxEmb_of_mem m r _ hex, hch]
      exact Fin.ext (by change (cspApproxDWire m r u).val = w.val; exact congrArg Fin.val hu)
    · simp [mkSpCspApproxState, hw]

private theorem embedKet_cspApproxEmb (m r : ℕ) (d : Fin m → Bool) (e e' : Fin r → Bool)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    embedKet (cspApproxEmb m r) (mkSpCspApproxState m r d e dirtyB dirtyS)
      (ket (mkCspApproxState m r d e' (fun _ => false) (fun _ => false) (fun _ => false)
        dirtyB dirtyS)) =
    ket (mkSpCspApproxState m r d e' dirtyB dirtyS) := by
  rw [embedKet_ket]; congr 1; funext w
  by_cases hw : w.val < cspApproxQubits m r
  · have hw_eq : cspApproxEmb m r ⟨w.val, hw⟩ = w := Fin.ext rfl
    rw [← hw_eq, embedState_apply_emb]
    have hlt : (cspApproxEmb m r ⟨w.val, hw⟩).val < cspApproxQubits m r := hw
    have hfin : (⟨(cspApproxEmb m r ⟨w.val, hw⟩).val, hlt⟩ : Fin (cspApproxQubits m r)) =
        ⟨w.val, hw⟩ := Fin.ext rfl
    rw [mkSpCspApproxState, dite_eq_left hlt, hfin]
  · have hnot : ¬∃ v : Fin (cspApproxQubits m r), cspApproxEmb m r v = w := by
      rintro ⟨v, rfl⟩; exact hw v.isLt
    rw [embedState_apply_not_mem _ _ _ _ hnot]
    simp [mkSpCspApproxState, hw]

/-- Precision level `k = ⌈2 log₂((m + r) / ε)⌉₊ + 4` guarantees `12 / 2^k ≤ (ε / (m + r))^2`. -/
private theorem twelve_div_two_pow_le {X : ℝ} (hX : 0 < X) :
    12 / (2 : ℝ) ^ (Nat.ceil (2 * Real.logb 2 X) + 4) ≤ (1 / X) ^ 2 := by
  set k : ℕ := Nat.ceil (2 * Real.logb 2 X) + 4
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h12 : 12 * X ^ 2 ≤ (2 : ℝ) ^ k := by
    by_cases hX1 : X ≤ 1
    · have hXsq : X ^ 2 ≤ 1 := by nlinarith
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ k := by
        have hk4 : 4 ≤ k := Nat.le_add_left 4 _
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ k := by gcongr; norm_num
      linarith
    · push Not at hX1
      have hlog_pos : 0 ≤ 2 * Real.logb 2 X := by
        have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hX1
        linarith
      have hk_ge : 2 * Real.logb 2 X + 4 ≤ (k : ℝ) := by
        have hceil := Nat.le_ceil (2 * Real.logb 2 X)
        push_cast [k]; linarith
      have hrpow : (2 : ℝ) ^ (2 * Real.logb 2 X + 4) ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
      rw [Real.rpow_natCast] at hrpow
      have hcalc : (2 : ℝ) ^ (2 * Real.logb 2 X + 4) = 16 * X ^ 2 := by
        rw [Real.rpow_add (by norm_num), mul_comm 2 (Real.logb 2 X),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hX,
          Real.rpow_two]
        norm_num; ring
      linarith
  rw [one_div, inv_pow, div_le_iff₀ hpow_pos]
  calc (12 : ℝ) = (X ^ 2)⁻¹ * (12 * X ^ 2) := by field_simp
    _ ≤ (X ^ 2)⁻¹ * (2 : ℝ) ^ k := by gcongr

private theorem exists_synthOps_treeAmp (k : ℕ) (par : ℝ × ℝ × ℝ) :
    ∃ ops : List SynthOp, ops.length ≤ 140 * k + 56 ∧
      let v := synth2Amp ops false false
      ‖v false false - treeAmp par false‖ ^ 2 + ‖v false true - treeAmp par true‖ ^ 2 +
      ‖v true false‖ ^ 2 + ‖v true true‖ ^ 2 ≤ 12 / (2 : ℝ) ^ k := by
  obtain ⟨ops, hlen, _, _, hdist⟩ :=
    exists_synthOps_approx_qubitState (treeAmp par false) (treeAmp par true)
      (treeAmp_unit par) k
  refine ⟨ops, hlen, ?_⟩
  set φ := Circuit.eval (synthOpsToCircuit (0 : Fin 2) (1 : Fin 2) (by decide) ops)
    (ket (fun _ => false))
  set tgt : Qubits 2 := treeAmp par false • ket (fun _ => false) +
    treeAmp par true • ket (fun i : Fin 2 => if i = 0 then false else true)
  have hnorm_eq : ‖φ - tgt‖ ^ 2 =
      ‖synth2Amp ops false false false false - treeAmp par false‖ ^ 2 +
      ‖synth2Amp ops false false false true - treeAmp par true‖ ^ 2 +
      ‖synth2Amp ops false false true false‖ ^ 2 +
      ‖synth2Amp ops false false true true‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun ab j => if j.val = 0 then ab.1 else ab.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by funext j; fin_cases j <;> rfl }
    rw [← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, tgt, e2, Equiv.coe_fn_mk]
    have hf0 : (fun j : Fin 2 => if j.val = 0 then false else false) = (fun _ => false) := by
      funext j; fin_cases j <;> rfl
    have hf1 : (fun j : Fin 2 => if j.val = 0 then false else true) =
        (fun i : Fin 2 => if i = 0 then false else true) := by
      funext j; fin_cases j <;> rfl
    have hne01 : (fun _ : Fin 2 => false) ≠
        (fun i : Fin 2 => if i = 0 then false else true) := fun h => by
      have := congrFun h 1; simp at this
    have hne10 : (fun i : Fin 2 => if i = 0 then false else true) ≠
        (fun _ : Fin 2 => false) := fun h => by
      have := congrFun h 1; simp at this
    have hne20 : (fun j : Fin 2 => if j.val = 0 then true else false) ≠
        (fun _ : Fin 2 => false) := fun h => by
      have := congrFun h 0; simp at this
    have hne21 : (fun j : Fin 2 => if j.val = 0 then true else false) ≠
        (fun i : Fin 2 => if i = 0 then false else true) := fun h => by
      have := congrFun h 0; simp at this
    have hne30 : (fun j : Fin 2 => if j.val = 0 then true else true) ≠
        (fun _ : Fin 2 => false) := fun h => by
      have := congrFun h 0; simp at this
    have hne31 : (fun j : Fin 2 => if j.val = 0 then true else true) ≠
        (fun i : Fin 2 => if i = 0 then false else true) := fun h => by
      have := congrFun h 0; simp at this
    have hφ0 : φ.ofLp (fun j : Fin 2 => if j.val = 0 then false else false) =
        synth2Amp ops false false false false := by
      simp only [synth2Amp_eq, φ, hf0]
    have hφ1 : φ.ofLp (fun j : Fin 2 => if j.val = 0 then false else true) =
        synth2Amp ops false false false true := by
      simp only [synth2Amp_eq, φ, hf0]
    have hφ2 : φ.ofLp (fun j : Fin 2 => if j.val = 0 then true else false) =
        synth2Amp ops false false true false := by
      simp only [synth2Amp_eq, φ, hf0]
    have hφ3 : φ.ofLp (fun j : Fin 2 => if j.val = 0 then true else true) =
        synth2Amp ops false false true true := by
      simp only [synth2Amp_eq, φ, hf0]
    rw [hφ0, hφ1, hφ2, hφ3]
    simp only [hf0, hf1, hne01, hne10, hne20, hne21, hne30, hne31, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add, sub_zero]
    ring
  linarith [hdist, hnorm_eq]

private noncomputable def synthTreeOps (k : ℕ) (par : ℝ × ℝ × ℝ) : List SynthOp :=
  (exists_synthOps_treeAmp k par).choose

private theorem synthTreeOps_length_le (k : ℕ) (par : ℝ × ℝ × ℝ) :
    (synthTreeOps k par).length ≤ 140 * k + 56 :=
  (exists_synthOps_treeAmp k par).choose_spec.1

private theorem synthTreeOps_err_sq_le (k : ℕ) (par : ℝ × ℝ × ℝ) :
    let v := synth2Amp (synthTreeOps k par) false false
    ‖v false false - treeAmp par false‖ ^ 2 + ‖v false true - treeAmp par true‖ ^ 2 +
    ‖v true false‖ ^ 2 + ‖v true true‖ ^ 2 ≤ 12 / (2 : ℝ) ^ k :=
  (exists_synthOps_treeAmp k par).choose_spec.2

private noncomputable def spApproxOps {m r : ℕ} (k : ℕ) (ψ : Qubits (m + r)) :
    Fin (2 ^ 0) → Fin (2 ^ m) → List SynthOp := fun _ k0 =>
  if hk : k0.val < 2 ^ m - 1 then
    let sp := treeNodeOfIdx m k0 hk
    synthTreeOps k (treeParams (splitPrefixState ψ) sp.1 sp.2)
  else []

private noncomputable def cspApproxOps {m r : ℕ} (k : ℕ) (ψ : Qubits (m + r)) :
    Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp := fun p k0 =>
  if hk : k0.val < 2 ^ r - 1 then
    let sp := treeNodeOfIdx r k0 hk
    synthTreeOps k (treeParams (splitSuffixState ψ (natToBitsLE m p.val)) sp.1 sp.2)
  else []

private theorem spApproxOps_length_le {m r : ℕ} (k : ℕ) (ψ : Qubits (m + r))
    (p : Fin (2 ^ 0)) (k0 : Fin (2 ^ m)) :
    (spApproxOps k ψ p k0).length ≤ 140 * k + 56 := by
  simp only [spApproxOps]; split_ifs with hk
  · exact synthTreeOps_length_le k _
  · simp

private theorem cspApproxOps_length_le {m r : ℕ} (k : ℕ) (ψ : Qubits (m + r))
    (p : Fin (2 ^ m)) (k0 : Fin (2 ^ r)) :
    (cspApproxOps k ψ p k0).length ≤ 140 * k + 56 := by
  simp only [cspApproxOps]; split_ifs with hk
  · exact synthTreeOps_length_le k _
  · simp

private theorem sp_csp_approx_herr1 {m r : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (h12_le : 12 / (2 : ℝ) ^ k ≤ δ ^ 2)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    ‖((cspApproxCircuit 0 m (140 * k + 56) (spApproxOps k ψ)).mapWires (spApproxEmb m r)).eval
        (ket (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)) -
      ∑ d : Fin m → Bool,
        (splitPrefixState ψ).ofLp d •
          ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)‖ ≤ (m : ℝ) * δ := by
  have hPre : ‖splitPrefixState ψ‖ = 1 := norm_splitPrefixState ψ hψ
  have h1_in :
      ((cspApproxCircuit 0 m (140 * k + 56) (spApproxOps k ψ)).mapWires (spApproxEmb m r)).eval
        (ket (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)) -
      ∑ d : Fin m → Bool,
        (splitPrefixState ψ).ofLp d •
          ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS) =
      embedKet (spApproxEmb m r)
        (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)
        ((cspApproxCircuit 0 m (140 * k + 56) (spApproxOps k ψ)).eval
          (ket (mkCspApproxState 0 m (fun i => Fin.elim0 i) (fun _ => false)
            (fun _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ _ => false))) -
         ∑ d : Fin m → Bool,
           (∏ s : Fin m, treeAmp (treeParams (splitPrefixState ψ) s
             (prefixValFin m d s.val (le_of_lt s.isLt))) (d s)) •
           ket (mkCspApproxState 0 m (fun i => Fin.elim0 i) d (fun _ => false)
             (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false))) := by
    rw [map_sub, ← SpacetimeCircuit.eval_mapWires_embedKet, embedKet_spApproxEmb]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, embedKet_spApproxEmb, prod_treeAmp_eq hm (splitPrefixState ψ) hPre d]
  rw [h1_in, norm_embedKet]
  refine cspApproxCircuit_error_le 0 m (140 * k + 56) hδ_nonneg (spApproxOps k ψ)
    (spApproxOps_length_le k ψ) (fun i => Fin.elim0 i)
    (fun s p b => treeAmp (treeParams (splitPrefixState ψ) s p) b) (fun s p => treeAmp_unit _)
    (fun s p => ?_) (fun _ _ => false) (fun _ _ => false)
  have hlt := treeIdx_lt m s p
  have heq : spApproxOps k ψ ⟨bitsToNatLE (fun i => Fin.elim0 i), bitsToNatLE_lt _⟩
      (treeIdx m s p) = synthTreeOps k (treeParams (splitPrefixState ψ) s p) := by
    simp only [spApproxOps, hlt, ↓reduceDIte]
    apply congrArg (synthTreeOps k)
    exact congrArg (fun sp : (s : Fin m) × Fin (2 ^ s.val) =>
        treeParams (splitPrefixState ψ) sp.1 sp.2)
      (treeNodeOfIdx_treeIdx m s p)
  rw [heq]
  exact (synthTreeOps_err_sq_le k (treeParams (splitPrefixState ψ) s p)).trans h12_le

private theorem sp_csp_approx_herr2 {m r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (h12_le : 12 / (2 : ℝ) ^ k ≤ δ ^ 2)
    (dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool) :
    ‖((cspApproxCircuit m r (140 * k + 56) (cspApproxOps k ψ)).mapWires (cspApproxEmb m r)).eval
        (∑ d : Fin m → Bool,
          (splitPrefixState ψ).ofLp d •
            ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)) -
      ∑ x : Fin (m + r) → Bool,
        ψ.ofLp x • ket (mkSpCspApproxState m r
          (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩)
          dirtyB dirtyS)‖ ≤ (r : ℝ) * δ := by
  have hPre : ‖splitPrefixState ψ‖ = 1 := norm_splitPrefixState ψ hψ
  set C2 := (cspApproxCircuit m r (140 * k + 56) (cspApproxOps k ψ)).mapWires (cspApproxEmb m r)
  let v (d : Fin m → Bool) : Qubits (spCspApproxQubits m r) :=
    C2.eval (ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)) -
    ∑ e : Fin r → Bool,
      (splitSuffixState ψ d).ofLp e • ket (mkSpCspApproxState m r d e dirtyB dirtyS)
  have hvd_norm : ∀ d : Fin m → Bool, ‖v d‖ ≤ (r : ℝ) * δ := by
    intro d
    have hv_eq : v d =
        embedKet (cspApproxEmb m r)
          (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)
          ((cspApproxCircuit m r (140 * k + 56) (cspApproxOps k ψ)).eval
            (ket (mkCspApproxState m r d (fun _ => false) (fun _ => false) (fun _ => false)
              (fun _ => false) dirtyB dirtyS)) -
           ∑ e : Fin r → Bool,
             (∏ s : Fin r, treeAmp (treeParams (splitSuffixState ψ d) s
               (prefixValFin r e s.val (le_of_lt s.isLt))) (e s)) •
             ket (mkCspApproxState m r d e (fun _ => false) (fun _ => false) (fun _ => false)
               dirtyB dirtyS)) := by
      dsimp only [v]
      rw [map_sub, ← SpacetimeCircuit.eval_mapWires_embedKet, embedKet_cspApproxEmb]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, embedKet_cspApproxEmb,
        prod_treeAmp_eq hr (splitSuffixState ψ d) (norm_splitSuffixState ψ d) e]
    rw [hv_eq, norm_embedKet]
    refine cspApproxCircuit_error_le m r (140 * k + 56) hδ_nonneg (cspApproxOps k ψ)
      (cspApproxOps_length_le k ψ) d
      (fun s p b => treeAmp (treeParams (splitSuffixState ψ d) s p) b)
      (fun s p => treeAmp_unit _) (fun s p => ?_) dirtyB dirtyS
    have hlt := treeIdx_lt r s p
    have heq : cspApproxOps k ψ ⟨bitsToNatLE d, bitsToNatLE_lt d⟩ (treeIdx r s p) =
        synthTreeOps k (treeParams (splitSuffixState ψ d) s p) := by
      simp only [cspApproxOps, hlt, ↓reduceDIte, natToBitsLE_bitsToNatLE]
      apply congrArg (synthTreeOps k)
      exact congrArg (fun sp : (s : Fin r) × Fin (2 ^ s.val) =>
          treeParams (splitSuffixState ψ d) sp.1 sp.2)
        (treeNodeOfIdx_treeIdx r s p)
    rw [heq]
    exact (synthTreeOps_err_sq_le k (treeParams (splitSuffixState ψ d) s p)).trans h12_le
  let dOf (x : Fin (spCspApproxQubits m r) → Bool) : Fin m → Bool :=
    fun u => x (cspApproxEmb m r (cspApproxDWire m r u))
  have hvd_supp : ∀ d : Fin m → Bool, ∀ x : Fin (spCspApproxQubits m r) → Bool,
      dOf x ≠ d → (v d).ofLp x = 0 := by
    intro d x hne
    have hv_eval : C2.eval (ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)) =
        embedKet (cspApproxEmb m r)
          (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)
          ((cspApproxCircuit m r (140 * k + 56) (cspApproxOps k ψ)).eval
            (ket (mkCspApproxState m r d (fun _ => false) (fun _ => false) (fun _ => false)
              (fun _ => false) dirtyB dirtyS))) := by
      rw [← SpacetimeCircuit.eval_mapWires_embedKet, embedKet_cspApproxEmb]
    simp only [v, hv_eval,
      eval_cspApproxCircuit_ket m r (140 * k + 56) (cspApproxOps k ψ)
        (cspApproxOps_length_le k ψ) d dirtyB dirtyS,
      map_sum, map_smul, embedKet_ket, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have h1 : (∑ e : Fin r → Bool, ∑ a : Fin r → Bool,
        (∏ s : Fin r, synth2Amp (cspApproxOps k ψ ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
          (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))))
          false false (a s) (e s)) *
        if x = embedState (cspApproxEmb m r)
          (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)
          (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
            dirtyB dirtyS) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun a _ => ?_
      have hne_x : x ≠ embedState (cspApproxEmb m r)
          (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)
          (mkCspApproxState m r d e (fun _ => false) (onPathA r e a) (fun _ => false)
            dirtyB dirtyS) := by
        intro hEq; apply hne; funext u
        have hu := congrFun hEq (cspApproxEmb m r (cspApproxDWire m r u))
        simpa only [dOf, embedState_apply_emb, mkCspApproxState_D] using hu
      simp [hne_x]
    have h2 : (∑ e : Fin r → Bool, (splitSuffixState ψ d).ofLp e *
        if x = mkSpCspApproxState m r d e dirtyB dirtyS then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne_x : x ≠ mkSpCspApproxState m r d e dirtyB dirtyS := by
        intro hEq; apply hne; funext u
        have hu := congrFun hEq (cspApproxEmb m r (cspApproxDWire m r u))
        have hlt : (cspApproxEmb m r (cspApproxDWire m r u)).val < cspApproxQubits m r :=
          (cspApproxDWire m r u).isLt
        have hfin : (⟨(cspApproxEmb m r (cspApproxDWire m r u)).val, hlt⟩ :
            Fin (cspApproxQubits m r)) = cspApproxDWire m r u := Fin.ext rfl
        rw [mkSpCspApproxState, dite_eq_left hlt, hfin, mkCspApproxState_D] at hu
        exact hu
      simp [hne_x]
    rw [h1, h2, sub_self]
  have hdiff_eq :
      C2.eval (∑ d : Fin m → Bool,
        (splitPrefixState ψ).ofLp d •
          ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)) -
      ∑ x : Fin (m + r) → Bool,
        ψ.ofLp x • ket (mkSpCspApproxState m r
          (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩) dirtyB dirtyS) =
      ∑ d : Fin m → Bool, (splitPrefixState ψ).ofLp d • v d := by
    have hfin :
        (∑ x : Fin (m + r) → Bool,
          ψ.ofLp x • ket (mkSpCspApproxState m r
            (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩) dirtyB dirtyS)) =
        ∑ d : Fin m → Bool, (splitPrefixState ψ).ofLp d •
          ∑ e : Fin r → Bool,
            (splitSuffixState ψ d).ofLp e • ket (mkSpCspApproxState m r d e dirtyB dirtyS) := by
      simp_rw [Finset.smul_sum, smul_smul, splitPrefix_mul_splitSuffix]
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (splitBitsEquiv m r).symm _ _ fun ⟨d, e⟩ => by
        have hinv := Prod.mk.inj ((splitBitsEquiv m r).apply_symm_apply (d, e))
        exact congrArg₂ (· • ·) rfl (congrArg ket (congrArg₂
          (fun a b => mkSpCspApproxState m r a b dirtyB dirtyS) hinv.1.symm hinv.2.symm))).symm
    rw [hfin, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by rw [map_smul, ← smul_sub]
  rw [hdiff_eq]
  have hsq : ‖∑ d : Fin m → Bool, (splitPrefixState ψ).ofLp d • v d‖ ^ 2 ≤ ((r : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt (x : Fin (spCspApproxQubits m r) → Bool) :
        ‖(∑ d : Fin m → Bool, (splitPrefixState ψ).ofLp d • v d).ofLp x‖ ^ 2 =
          ‖(splitPrefixState ψ).ofLp (dOf x)‖ ^ 2 * ‖(v (dOf x)).ofLp x‖ ^ 2 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (dOf x)]
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      · intro d _ hne
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          hvd_supp d x hne.symm, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := dOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ d : Fin m → Bool,
          ∑ x ∈ Finset.univ.filter (fun x => dOf x = d),
            ‖(splitPrefixState ψ).ofLp (dOf x)‖ ^ 2 * ‖(v (dOf x)).ofLp x‖ ^ 2
        = ∑ d : Fin m → Bool, ‖(splitPrefixState ψ).ofLp d‖ ^ 2 *
            ∑ x ∈ Finset.univ.filter (fun x => dOf x = d), ‖(v d).ofLp x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ ≤ ∑ d : Fin m → Bool, ‖(splitPrefixState ψ).ofLp d‖ ^ 2 * ‖v d‖ ^ 2 := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      _ ≤ ∑ d : Fin m → Bool, ‖(splitPrefixState ψ).ofLp d‖ ^ 2 * ((r : ℝ) * δ) ^ 2 := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 := hvd_norm d
          nlinarith [norm_nonneg (v d)]
      _ = (∑ d : Fin m → Bool, ‖(splitPrefixState ψ).ofLp d‖ ^ 2) * ((r : ℝ) * δ) ^ 2 :=
          (Finset.sum_mul ..).symm
      _ = ((r : ℝ) * δ) ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq, hPre, one_pow, one_mul]
  nlinarith [norm_nonneg (∑ d : Fin m → Bool, (splitPrefixState ψ).ofLp d • v d),
    mul_nonneg (Nat.cast_nonneg r) hδ_nonneg]

/-- **Approximate Complex State Preparation over `{H, S, T, CNOT}` (Section 3.3, Table 2)**:
For any `m ≥ 1`, `r ≥ 1`, any unit `n`-qubit state `ψ : Qubits (m + r)` (`‖ψ‖ = 1`), and any
target Euclidean accuracy `ε > 0`, taking precision `k = ⌈2 log₂((m + r) / ε)⌉₊ + 4` and
per-node length bound `L = 140 * k + 56 = O(log((m + r) / ε))`, there exist synthesis tables
`(opsSP, opsCSP)` such that `C := spCspApproxCircuit m r L opsSP opsCSP`:
1. uses only fault-tolerant gates in `{H, S, T, CNOT}`,
2. has depth `≤ 336 * m + 224 * r + 960 * L + 64 = O(n + log(n / ε))`,
3. has spacetime allocation `≤ 24 * m * 2^r + (1080 + 1920 * L) * (2^(m+r) + 2^m) +
   (440 * r + 32) * 2^r + (440 * m + 32) * 2^m` (which is `≤ (3128 + 3840 * L) * 2^(m+r) =
   O(2^n log(n / ε))` whenever `m ≤ 2^r` and `r ≤ 2^m`, Eq. 15!),
4. prepares `ψ` within Euclidean distance `≤ ε` on the `m + r` output wires
   `spCspApproxOutWire m r`, preserving **every** dirty-qubit assignment `dirtyB, dirtyS`
   identically! -/
theorem sp_csp_approx_HSTCNOT {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let k : ℕ := Nat.ceil (2 * Real.logb 2 ((m + r : ℝ) / ε)) + 4
    let L : ℕ := 140 * k + 56
    ∃ (opsSP : Fin (2 ^ 0) → Fin (2 ^ m) → List SynthOp)
      (opsCSP : Fin (2 ^ m) → Fin (2 ^ r) → List SynthOp),
      let C := spCspApproxCircuit m r L opsSP opsCSP
      C.IsOver gateSetHSTCNOT ∧
      C.depth ≤ 336 * m + 224 * r + 960 * L + 64 ∧
      C.spacetimeAlloc ≤
        24 * m * 2 ^ r + (1080 + 1920 * L) * (2 ^ (m + r) + 2 ^ m) +
          (440 * r + 32) * 2 ^ r + (440 * m + 32) * 2 ^ m ∧
      (m ≤ 2 ^ r → r ≤ 2 ^ m → C.spacetimeAlloc ≤ (3128 + 3840 * L) * 2 ^ (m + r)) ∧
      ∀ dirtyB dirtyS : Fin (2 ^ r) → Fin (2 ^ m) → Bool,
        ‖C.eval (ket (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)) -
          ∑ x : Fin (m + r) → Bool,
            ψ.ofLp x • ket (mkSpCspApproxState m r
              (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩)
              dirtyB dirtyS)‖ ≤ ε := by
  intro k L
  let δ : ℝ := ε / (m + r : ℝ)
  have hmr_pos : (0 : ℝ) < (m + r : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos hε hmr_pos
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have h12_le : 12 / (2 : ℝ) ^ k ≤ δ ^ 2 := by
    have hX : (0 : ℝ) < (m + r : ℝ) / ε := div_pos hmr_pos hε
    have h := twelve_div_two_pow_le hX
    have hinv : (1 / ((m + r : ℝ) / ε)) ^ 2 = δ ^ 2 := by
      simp only [δ, one_div, inv_div]
    rwa [hinv] at h
  have hsa_base : (spCspApproxCircuit m r L (spApproxOps k ψ) (cspApproxOps k ψ)).spacetimeAlloc ≤
      24 * m * 2 ^ r + (1080 + 1920 * L) * (2 ^ (m + r) + 2 ^ m) +
        (440 * r + 32) * 2 ^ r + (440 * m + 32) * 2 ^ m := by
    simp only [spCspApproxCircuit, SpacetimeCircuit.spacetimeAlloc_append]
    have h1 := (SpacetimeCircuit.spacetimeAlloc_mapWires_le (spApproxEmb m r) _).trans
      (spacetimeAlloc_cspApproxCircuit_le 0 m L (spApproxOps k ψ) (spApproxOps_length_le k ψ))
    have h2 := (SpacetimeCircuit.spacetimeAlloc_mapWires_le (cspApproxEmb m r) _).trans
      (spacetimeAlloc_cspApproxCircuit_le m r L (cspApproxOps k ψ) (cspApproxOps_length_le k ψ))
    simp only [mul_zero, zero_mul, zero_add] at h1
    have hlin : 24 * m * 2 ^ r + (1080 + 1920 * L) * (2 ^ (m + r) + 2 ^ m) +
        (440 * r + 32) * 2 ^ r + (440 * m + 32) * 2 ^ m =
        ((1080 + 1920 * L) * 2 ^ m + (440 * m + 32) * 2 ^ m) +
        (24 * m * 2 ^ r + (1080 + 1920 * L) * 2 ^ (m + r) + (440 * r + 32) * 2 ^ r) := by ring
    omega
  refine ⟨spApproxOps k ψ, cspApproxOps k ψ, ?_, ?_, hsa_base, ?_, ?_⟩
  · exact SpacetimeCircuit.isOver_append
      (SpacetimeCircuit.isOver_mapWires _ (isOver_cspApproxCircuit_HSTCNOT 0 m L _))
      (SpacetimeCircuit.isOver_mapWires _ (isOver_cspApproxCircuit_HSTCNOT m r L _))
  · simp only [spCspApproxCircuit, SpacetimeCircuit.depth_append, SpacetimeCircuit.depth_mapWires]
    have h1 := depth_cspApproxCircuit_le 0 m L (spApproxOps k ψ)
    have h2 := depth_cspApproxCircuit_le m r L (cspApproxOps k ψ)
    omega
  · intro hmr hrm
    have hm2 : m * 2 ^ r ≤ 2 ^ (m + r) := by
      have hm_le : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
      calc m * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hm_le
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have hr2 : r * 2 ^ r ≤ 2 ^ (m + r) := by
      calc r * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hrm
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have hmr2 : m * 2 ^ m ≤ 2 ^ (m + r) := by
      calc m * 2 ^ m ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ hmr
        _ = 2 ^ (m + r) := by rw [Nat.pow_add, mul_comm]
    have h2r : 2 ^ r ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2m : 2 ^ m ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hL2m : (1080 + 1920 * L) * 2 ^ m ≤ (1080 + 1920 * L) * 2 ^ (m + r) :=
      Nat.mul_le_mul_left _ h2m
    have hlin : (3128 + 3840 * L) * 2 ^ (m + r) =
        24 * 2 ^ (m + r) + (1080 + 1920 * L) * 2 ^ (m + r) + (1080 + 1920 * L) * 2 ^ (m + r) +
        440 * 2 ^ (m + r) + 32 * 2 ^ (m + r) + 440 * 2 ^ (m + r) + 32 * 2 ^ (m + r) := by ring
    have hlin2 : 24 * m * 2 ^ r + (1080 + 1920 * L) * (2 ^ (m + r) + 2 ^ m) +
        (440 * r + 32) * 2 ^ r + (440 * m + 32) * 2 ^ m =
        24 * (m * 2 ^ r) + (1080 + 1920 * L) * 2 ^ (m + r) + (1080 + 1920 * L) * 2 ^ m +
        440 * (r * 2 ^ r) + 32 * 2 ^ r + 440 * (m * 2 ^ m) + 32 * 2 ^ m := by ring
    omega
  · intro dirtyB dirtyS
    set C1 := (cspApproxCircuit 0 m L (spApproxOps k ψ)).mapWires (spApproxEmb m r)
    set C2 := (cspApproxCircuit m r L (cspApproxOps k ψ)).mapWires (cspApproxEmb m r)
    set init := ket (mkSpCspApproxState m r (fun _ => false) (fun _ => false) dirtyB dirtyS)
    set midIdeal : Qubits (spCspApproxQubits m r) :=
      ∑ d : Fin m → Bool,
        (splitPrefixState ψ).ofLp d • ket (mkSpCspApproxState m r d (fun _ => false) dirtyB dirtyS)
    set finalIdeal : Qubits (spCspApproxQubits m r) :=
      ∑ x : Fin (m + r) → Bool,
        ψ.ofLp x • ket (mkSpCspApproxState m r
          (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩) dirtyB dirtyS)
    have herr1 : ‖C1.eval init - midIdeal‖ ≤ (m : ℝ) * δ :=
      sp_csp_approx_herr1 hm k ψ hψ hδ_nonneg h12_le dirtyB dirtyS
    have herr2 : ‖C2.eval midIdeal - finalIdeal‖ ≤ (r : ℝ) * δ :=
      sp_csp_approx_herr2 hr k ψ hψ hδ_nonneg h12_le dirtyB dirtyS
    have hsplit : (spCspApproxCircuit m r L (spApproxOps k ψ) (cspApproxOps k ψ)).eval init -
        finalIdeal = C2.eval (C1.eval init - midIdeal) + (C2.eval midIdeal - finalIdeal) := by
      simp only [spCspApproxCircuit, SpacetimeCircuit.eval_append, C1, C2, map_sub]
      abel
    calc ‖(spCspApproxCircuit m r L (spApproxOps k ψ) (cspApproxOps k ψ)).eval init - finalIdeal‖
        = ‖C2.eval (C1.eval init - midIdeal) + (C2.eval midIdeal - finalIdeal)‖ := by rw [hsplit]
      _ ≤ ‖C2.eval (C1.eval init - midIdeal)‖ + ‖C2.eval midIdeal - finalIdeal‖ :=
          norm_add_le _ _
      _ = ‖C1.eval init - midIdeal‖ + ‖C2.eval midIdeal - finalIdeal‖ := by
          rw [SpacetimeCircuit.eval_eq, Circuit.norm_eval]
      _ ≤ (m : ℝ) * δ + (r : ℝ) * δ := add_le_add herr1 herr2
      _ = ε := by
          have hne : (m + r : ℝ) ≠ 0 := ne_of_gt hmr_pos
          simp only [δ]; field_simp

/-! ### 4. Appendix A.7 Balanced-Split Dirty-Qubit Corollaries (`m = n / 2`, `r = n - n / 2`) -/

private theorem half_split_satisfies_eq15 {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n / 2 ∧ 1 ≤ n - n / 2 ∧ n / 2 ≤ 2 ^ (n - n / 2) ∧ n - n / 2 ≤ 2 ^ (n / 2) := by
  have hm : 1 ≤ n / 2 := by omega
  have hr : 1 ≤ n - n / 2 := by omega
  have hpow_ge : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht'
      · norm_num
      · have h := ih ht'
        rw [Nat.pow_succ]; omega
  have h1 : n / 2 ≤ 2 ^ (n - n / 2) :=
    le_trans (by omega : n / 2 ≤ (n - n / 2) + 1) (hpow_ge (n - n / 2) hr)
  have h2 : n - n / 2 ≤ 2 ^ (n / 2) :=
    le_trans (by omega : n - n / 2 ≤ n / 2 + 1) (hpow_ge (n / 2) hm)
  exact ⟨hm, hr, h1, h2⟩

/-- **Balanced-Split Exact `SP + CSP` with Dirty Qubits (Section 3.3 & Appendix A.7)**:
For every `n ≥ 2` and every unit state `ψ : Qubits (n / 2 + (n - n / 2))` (`‖ψ‖ = 1`),
`SP(0, n/2) ; CSP(n/2, n - n/2)` over `{U(2), CNOT}` prepares `ψ` **exactly** in depth
`≤ 336 * n + 68 = O(n)` and spacetime allocation `≤ 2448 * 2^n = O(2^n)`, preserving arbitrary
dirty qubits `dirty` identically! -/
theorem sp_csp_dirty_qubits_half_exact {n : ℕ} (hn : 2 ≤ n)
    (ψ : Qubits (n / 2 + (n - n / 2))) (hψ : ‖ψ‖ = 1) :
    ∃ (paramsSP : Fin (2 ^ 0) → Fin (2 ^ (n / 2)) → ℝ × ℝ × ℝ)
      (paramsCSP : Fin (2 ^ (n / 2)) → Fin (2 ^ (n - n / 2)) → ℝ × ℝ × ℝ),
      let C := spCspExactCircuit (n / 2) (n - n / 2) paramsSP paramsCSP
      C.IsOver gateSetU2CNOT ∧
      C.depth ≤ 336 * n + 68 ∧
      C.spacetimeAlloc ≤ 2448 * 2 ^ n ∧
      ∀ dirty : Fin (2 ^ (n - n / 2)) → Fin (2 ^ (n / 2)) → Bool,
        C.eval (ket (mkSpCspExactState (n / 2) (n - n / 2) (fun _ => false) (fun _ => false)
          dirty)) =
          ∑ x : Fin (n / 2 + (n - n / 2)) → Bool,
            ψ.ofLp x • ket (mkSpCspExactState (n / 2) (n - n / 2)
              (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨n / 2 + j.val, by omega⟩) dirty) := by
  obtain ⟨hm, hr, hmr, hrm⟩ := half_split_satisfies_eq15 hn
  obtain ⟨pSP, pCSP, hover, hdep, _, hsa, hev⟩ := sp_csp_exact_U2CNOT hm hr ψ hψ
  refine ⟨pSP, pCSP, hover, ?_, ?_, hev⟩
  · omega
  · have hadd : n / 2 + (n - n / 2) = n := by omega
    simpa only [hadd] using hsa hmr hrm

/-- **Balanced-Split Approximate `SP + CSP` with Dirty Qubits (Section 3.3 & Appendix A.7)**:
For every `n ≥ 2`, every unit state `ψ : Qubits (n / 2 + (n - n / 2))` (`‖ψ‖ = 1`), and every
accuracy `ε > 0`, `SP(0, n/2) ; CSP(n/2, n - n/2)` over `{H, S, T, CNOT}` prepares `ψ` within
Euclidean distance `≤ ε` in depth `O(n + log(n / ε))` and spacetime allocation
`O(2^n log(n / ε))`, preserving arbitrary dirty qubits `dirtyB, dirtyS` identically! -/
theorem sp_csp_dirty_qubits_half_approx {n : ℕ} (hn : 2 ≤ n)
    (ψ : Qubits (n / 2 + (n - n / 2))) (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let k : ℕ := Nat.ceil (2 * Real.logb 2 ((n : ℝ) / ε)) + 4
    let L : ℕ := 140 * k + 56
    ∃ (opsSP : Fin (2 ^ 0) → Fin (2 ^ (n / 2)) → List SynthOp)
      (opsCSP : Fin (2 ^ (n / 2)) → Fin (2 ^ (n - n / 2)) → List SynthOp),
      let C := spCspApproxCircuit (n / 2) (n - n / 2) L opsSP opsCSP
      C.IsOver gateSetHSTCNOT ∧
      C.depth ≤ 336 * n + 960 * L + 64 ∧
      C.spacetimeAlloc ≤ (3128 + 3840 * L) * 2 ^ n ∧
      ∀ dirtyB dirtyS : Fin (2 ^ (n - n / 2)) → Fin (2 ^ (n / 2)) → Bool,
        ‖C.eval (ket (mkSpCspApproxState (n / 2) (n - n / 2) (fun _ => false) (fun _ => false)
          dirtyB dirtyS)) -
          ∑ x : Fin (n / 2 + (n - n / 2)) → Bool,
            ψ.ofLp x • ket (mkSpCspApproxState (n / 2) (n - n / 2)
              (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨n / 2 + j.val, by omega⟩)
              dirtyB dirtyS)‖ ≤ ε := by
  intro k L
  obtain ⟨hm, hr, hmr, hrm⟩ := half_split_satisfies_eq15 hn
  have hcast : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : n / 2 + (n - n / 2) = n)
  obtain ⟨oSP, oCSP, hover, hdep, _, hsa, herr⟩ := sp_csp_approx_HSTCNOT hm hr ψ hψ hε
  rw [hcast] at hover hdep hsa herr
  refine ⟨oSP, oCSP, hover, ?_, ?_, herr⟩
  · have h336 : 336 * (n / 2) + 224 * (n - n / 2) ≤ 336 * n := by omega
    exact hdep.trans (Nat.add_le_add_right (Nat.add_le_add_right h336 _) _)
  · have hadd : n / 2 + (n - n / 2) = n := by omega
    simpa only [hadd] using hsa hmr hrm

end

end Papers.arxiv_2303_02131
