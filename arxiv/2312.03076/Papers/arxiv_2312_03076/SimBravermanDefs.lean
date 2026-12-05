module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Definitions and Lemmas for Communication-Independent Compression

Shared finite-sequence, threshold-coupling, protocol-factorization, hash-collision, and `C = 0`
padding helpers for `SimBraverman.lean` (`thm:braverman-sim`, Section 9).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBravermanDefs

/-! ### First accepting index on `Fin N` -/

/-- First index `i : Fin N` with `P i = true`, or `none` if none exists. -/
@[expose] def firstTrue : (N : ℕ) → (Fin N → Bool) → Option (Fin N)
  | 0, _ => none
  | N + 1, P =>
    if P 0 then some 0
    else (firstTrue N (fun i => P i.succ)).map Fin.succ

theorem firstTrue_eq_some_iff : ∀ (N : ℕ) (P : Fin N → Bool) (i : Fin N),
    firstTrue N P = some i ↔ P i = true ∧ ∀ j : Fin N, j.val < i.val → P j = false
  | 0, _, i => Fin.elim0 i
  | N + 1, P, i => by
    unfold firstTrue
    cases h0 : P 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hspec := (firstTrue_eq_some_iff N (fun j => P j.succ) k).mp hk
        refine ⟨hspec.1, fun j hj => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0; exact h0
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          exact hspec.2 j' (by simpa [Fin.val_succ] using hj)
      · rintro ⟨hi, hlt⟩
        have hi0 : i ≠ 0 := fun h => by subst h; simp [h0] at hi
        obtain ⟨k, hk_eq⟩ := Fin.exists_succ_eq.mpr hi0
        subst hk_eq
        refine ⟨k, (firstTrue_eq_some_iff N (fun j => P j.succ) k).mpr ⟨hi, fun j hj => ?_⟩, rfl⟩
        exact hlt j.succ (by simpa [Fin.val_succ] using hj)
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨h0, fun j hj => by rw [Fin.val_zero] at hj; omega⟩
      · rintro ⟨_, hlt⟩
        by_contra hne
        have hpos : (0 : Fin (N + 1)).val < i.val := by
          have : i.val ≠ 0 := fun h => hne (Fin.ext h.symm)
          rw [Fin.val_zero]; omega
        have := hlt 0 hpos; simp [h0] at this

/-! ### Exact threshold coupling intersection identity -/

theorem exact_threshold_and_prob {α Ω : Type*} [Fintype Ω] (t : α → ℝ)
    (ν : PMF Ω) (accept : α → Ω → Bool)
    (h1 : ∀ a, ∑ ω : Ω, (if accept a ω then (ν ω).toReal else 0) = t a)
    (h2 : ∀ a b, ∑ ω : Ω, (if accept a ω ≠ accept b ω then (ν ω).toReal else 0) = |t a - t b|)
    (a b : α) :
    ∑ ω : Ω, (if accept a ω = true ∧ accept b ω = true then (ν ω).toReal else 0) =
      min (t a) (t b) := by
  have hpt : ∀ ω : Ω,
      (if accept a ω = true ∧ accept b ω = true then (ν ω).toReal else 0) =
        ((if accept a ω = true then (ν ω).toReal else 0) +
         (if accept b ω = true then (ν ω).toReal else 0) -
         (if accept a ω ≠ accept b ω then (ν ω).toReal else 0)) / 2 := fun ω => by
    cases accept a ω <;> cases accept b ω <;> simp
  simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  rw [min_def]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring

/-! ### Bernoulli-style lower bound `(1 - u)^k ≥ 1 - k * u` -/

theorem one_sub_pow_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * u ≤ (1 - u) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_ge hu0 hu1 k
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - (k : ℝ) * u) * (1 - u) := by
      have hku : 0 ≤ (k : ℝ) * u * u := by positivity
      push_cast; nlinarith
    exact h2.trans h1

/-! ### Protocol-distribution conditional factors `P₁, P₂, P₂A, P₁B` -/

/-- Alice's protocol factor $P_1(x, m)$ (odd-round product times $p(m_0)$). -/
@[expose] noncomputable def bravP1 {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) : ℝ :=
  (margM0 p (m 0)).toReal *
    ∏ i : { i : Fin (C + 1) // 0 < i.val },
      if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else 1

/-- Bob's protocol factor $P_2(y, m)$ (even-round product). -/
@[expose] noncomputable def bravP2 {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) : ℝ :=
  ∏ i : { i : Fin (C + 1) // 0 < i.val },
    if i.1.val % 2 = 1 then 1 else condMsgGivenY p i.1 y m

/-- Alice's view of even-round conditionals $P_{2,A}(x, m)$. -/
@[expose] noncomputable def bravP2A {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) : ℝ :=
  ∏ i : { i : Fin (C + 1) // 0 < i.val },
    if i.1.val % 2 = 1 then 1 else condMsgGivenX p i.1 x m

/-- Bob's view of odd-round conditionals $P_{1,B}(y, m)$ times $p(m_0)$. -/
@[expose] noncomputable def bravP1B {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) : ℝ :=
  (margM0 p (m 0)).toReal *
    ∏ i : { i : Fin (C + 1) // 0 < i.val },
      if i.1.val % 2 = 1 then condMsgGivenY p i.1 y m else 1

theorem condMsgGivenX_le_one {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (x : X) (m : Transcript M) :
    0 ≤ condMsgGivenX p i x m ∧ condMsgGivenX p i x m ≤ 1 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := fun j => Fintype.ofFinite (M j)
  simp_rw [condMsgGivenX_eq_div]
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : (margXPrefixLT p i (x, prefixLT m i)).toReal = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
    rw [margXPrefixLE_eq_map, margXPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      simp only [Prod.mk.injEq] at h1 ⊢
      exact ⟨h1.1, funext fun j => congrFun h1.2 ⟨j.1, le_of_lt j.2⟩⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

theorem condMsgGivenY_le_one {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (C + 1)) (y : Y) (m : Transcript M) :
    0 ≤ condMsgGivenY p i y m ∧ condMsgGivenY p i y m ≤ 1 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := fun j => Fintype.ofFinite (M j)
  simp_rw [condMsgGivenY_eq_div]
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : (margYPrefixLT p i (y, prefixLT m i)).toReal = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))]
    rw [margYPrefixLE_eq_map, margYPrefixLT_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      simp only [Prod.mk.injEq] at h1 ⊢
      exact ⟨h1.1, funext fun j => congrFun h1.2 ⟨j.1, le_of_lt j.2⟩⟩
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

theorem finset_prod_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul_of_nonneg_right h1.2 h2.1).trans (by linarith)⟩

theorem bravP1_bounds {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) :
    0 ≤ bravP1 p x m ∧ bravP1 p x m ≤ 1 := by
  have hm0 : (margM0 p (m 0)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hp := finset_prod_mem_Icc Finset.univ
    (fun i : { i : Fin (C + 1) // 0 < i.val } =>
      if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else 1)
    (fun i _ => by
      split_ifs
      · exact condMsgGivenX_le_one p i.1 x m
      · exact ⟨zero_le_one, le_rfl⟩)
  exact ⟨mul_nonneg ENNReal.toReal_nonneg hp.1,
    (mul_le_mul_of_nonneg_right hm0 hp.1).trans (by linarith)⟩

theorem bravP2_bounds {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) :
    0 ≤ bravP2 p y m ∧ bravP2 p y m ≤ 1 :=
  finset_prod_mem_Icc Finset.univ _ fun i _ => by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact condMsgGivenY_le_one p i.1 y m

theorem bravP2A_bounds {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) :
    0 ≤ bravP2A p x m ∧ bravP2A p x m ≤ 1 :=
  finset_prod_mem_Icc Finset.univ _ fun i _ => by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact condMsgGivenX_le_one p i.1 x m

theorem bravP1B_bounds {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) :
    0 ≤ bravP1B p y m ∧ bravP1B p y m ≤ 1 := by
  have hm0 : (margM0 p (m 0)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hp := finset_prod_mem_Icc Finset.univ
    (fun i : { i : Fin (C + 1) // 0 < i.val } =>
      if i.1.val % 2 = 1 then condMsgGivenY p i.1 y m else 1)
    (fun i _ => by
      split_ifs
      · exact condMsgGivenY_le_one p i.1 y m
      · exact ⟨zero_le_one, le_rfl⟩)
  exact ⟨mul_nonneg ENNReal.toReal_nonneg hp.1,
    (mul_le_mul_of_nonneg_right hm0 hp.1).trans (by linarith)⟩

theorem bravP1_mul_P2 {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type}
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (x : X) (y : Y) (m : Transcript M) :
    (margXY p (x, y)).toReal * (bravP1 p x m * bravP2 p y m) = (p (x, y, m)).toReal := by
  rw [hp x y m]
  unfold bravP1 bravP2
  rw [mul_assoc (margM0 p (m 0)).toReal, ← mul_assoc (margXY p (x, y)).toReal]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring

theorem bravP1_mul_P2A {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (x : X) (m : Transcript M) (hx : 0 < (margX p x).toReal) :
    bravP1 p x m * bravP2A p x m = (margXM p (x, m)).toReal / (margX p x).toReal := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  have hprod : bravP1 p x m * bravP2A p x m =
      (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (C + 1) // 0 < i.val }, condMsgGivenX p i.1 x m := by
    unfold bravP1 bravP2A
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [hprod]
  have hind : ∀ (k : ℕ) (hk : k ≤ C),
      (margM0 p (m 0)).toReal *
        (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k }, condMsgGivenX p i.1 x m) =
      (margXPrefixLE p ⟨k, by omega⟩ (x, prefixLE m ⟨k, by omega⟩)).toReal /
        (margX p x).toReal := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : (Finset.univ : Finset { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ 0 }) = ∅ := by
        ext ⟨i, h1, h2⟩; simp; omega
      rw [hempty, Finset.prod_empty, mul_one]
      have h0 : (margXPrefixLE p ⟨0, by omega⟩ (x, prefixLE m ⟨0, by omega⟩)).toReal =
          (margX p x).toReal * (margM0 p (m 0)).toReal := by
        have hsum : (margXPrefixLE p 0 (x, prefixLE m 0)).toReal =
            ∑ y : Y, (margXYPrefixLE p 0 (x, y, prefixLE m 0)).toReal := by
          rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
          simp_rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (x, prefixLE m 0) = (u.1, prefixLE u.2.2 0)
          · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.2.1]
            · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
            · intro y _ hy; simp [hy]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [hu, ↓reduceIte]
            refine (Finset.sum_eq_zero (M := ℝ) fun y _ => ?_).symm
            have hne : (x, y, prefixLE m 0) ≠ (u.1, u.2.1, prefixLE u.2.2 0) := fun hc =>
              hu (by simp only [Prod.mk.injEq] at hc ⊢; exact ⟨hc.1, hc.2.2⟩)
            simp [hne]
        rw [show (⟨0, by omega⟩ : Fin (C + 1)) = 0 from rfl, hsum]
        simp_rw [hp.margXYPrefixLE_zero_eq x _ m, ← Finset.sum_mul]
        congr 1
        rw [margX_eq_map, margXY_eq_map, PMF.map_apply_toReal]; simp_rw [PMF.map_apply_toReal]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : x = u.1
        · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.2.1]
          · simp
          · intro y _ hy; simp [hy]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : (x, y) ≠ (u.1, u.2.1) := fun hc => hu (Prod.mk.inj hc).1
          simp [hne]
      rw [h0, mul_div_cancel_left₀ _ hx.ne']
    | succ k ih =>
      intro hk
      let ik1 : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k + 1 } :=
        ⟨⟨k + 1, by omega⟩, by dsimp; omega, le_rfl⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ik1), ← mul_assoc]
      have hsplit : (∏ i ∈ Finset.univ.erase ik1, condMsgGivenX p i.1 x m) =
          ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k }, condMsgGivenX p i.1 x m := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
            have hne := (Finset.mem_erase.mp hi).1
            have : i.1.val ≠ k + 1 := fun h => hne (Subtype.ext (Fin.ext h))
            have := i.2.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun i _ => ⟨⟨i.1, i.2.1, by have := i.2.2; omega⟩,
            Finset.mem_erase.mpr ⟨by
              intro h; have := congrArg (fun u => u.1.val) h
              dsimp [ik1] at this; have := i.2.2; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit, ih (by omega)]
      have hlt_eq : (margXPrefixLT p ⟨k + 1, by omega⟩ (x, prefixLT m ⟨k + 1, by omega⟩)).toReal =
          (margXPrefixLE p ⟨k, by omega⟩ (x, prefixLE m ⟨k, by omega⟩)).toReal := by
        rw [margXPrefixLT_eq_map, margXPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, prefixLT m ⟨k + 1, by omega⟩) = (u.1, prefixLT u.2.2 ⟨k + 1, by omega⟩)) ↔
            ((x, prefixLE m ⟨k, by omega⟩) = (u.1, prefixLE u.2.2 ⟨k, by omega⟩)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
              have hj := j.2; dsimp at hj
              simpa [prefixLT_apply, prefixLE_apply] using congrFun h2 ⟨j.1, by dsimp; omega⟩⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
              have hj := j.2; dsimp at hj
              simpa [prefixLT_apply, prefixLE_apply] using congrFun h2 ⟨j.1, by dsimp; omega⟩⟩
        by_cases h : (x, prefixLE m ⟨k, by omega⟩) = (u.1, prefixLE u.2.2 ⟨k, by omega⟩) <;>
          simp [h, hiff]
      dsimp only [ik1, condMsgGivenX_eq_div]; rw [hlt_eq]
      by_cases h0 : (margXPrefixLE p ⟨k, by omega⟩ (x, prefixLE m ⟨k, by omega⟩)).toReal = 0
      · have hnext0 : (margXPrefixLE p ⟨k + 1, by omega⟩
            (x, prefixLE m ⟨k + 1, by omega⟩)).toReal = 0 := by
          have hle : (margXPrefixLE p ⟨k + 1, by omega⟩ (x, prefixLE m ⟨k + 1, by omega⟩)).toReal ≤
              (margXPrefixLE p ⟨k, by omega⟩ (x, prefixLE m ⟨k, by omega⟩)).toReal := by
            rw [margXPrefixLE_eq_map, margXPrefixLE_eq_map, PMF.map_apply_toReal,
              PMF.map_apply_toReal]
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs with h1 h2; · exact le_rfl
            · exfalso; apply h2; simp only [Prod.mk.injEq] at h1 ⊢
              exact ⟨h1.1, funext fun j => by
                simpa [prefixLE_apply] using congrFun h1.2 ⟨j.1, by have := j.2; dsimp at *; omega⟩⟩
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
          have hnn : 0 ≤ (margXPrefixLE p ⟨k + 1, by omega⟩
              (x, prefixLE m ⟨k + 1, by omega⟩)).toReal := ENNReal.toReal_nonneg
          linarith
        simp [h0, hnext0]
      · field_simp [hx.ne', h0]
  have hfull := hind C le_rfl
  have hprod_eq : (∏ i : { i : Fin (C + 1) // 0 < i.val }, condMsgGivenX p i.1 x m) =
      ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ C }, condMsgGivenX p i.1 x m :=
    Finset.prod_bij (fun i _ => ⟨i.1, i.2, Nat.le_of_lt_succ i.1.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun i _ => ⟨⟨i.1, i.2.1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_eq, hfull]; congr 1
  rw [margXPrefixLE_eq_map, margXM_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hiff : ((x, prefixLE m ⟨C, by omega⟩) = (u.1, prefixLE u.2.2 ⟨C, by omega⟩)) ↔
      ((x, m) = (u.1, u.2.2)) := by
    simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
        simpa [prefixLE_apply] using congrFun h2 ⟨j, Nat.le_of_lt_succ j.isLt⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
  by_cases h : (x, m) = (u.1, u.2.2) <;> simp [h, hiff]

theorem bravP1B_mul_P2 {X Y : Type*} [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    (y : Y) (m : Transcript M) (hy : 0 < (margY p y).toReal) :
    bravP1B p y m * bravP2 p y m = (margYM p (y, m)).toReal / (margY p y).toReal := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  have hprod : bravP1B p y m * bravP2 p y m =
      (margM0 p (m 0)).toReal *
        ∏ i : { i : Fin (C + 1) // 0 < i.val }, condMsgGivenY p i.1 y m := by
    unfold bravP1B bravP2
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [hprod]
  have hind : ∀ (k : ℕ) (hk : k ≤ C),
      (margM0 p (m 0)).toReal *
        (∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k }, condMsgGivenY p i.1 y m) =
      (margYPrefixLE p ⟨k, by omega⟩ (y, prefixLE m ⟨k, by omega⟩)).toReal /
        (margY p y).toReal := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : (Finset.univ : Finset { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ 0 }) = ∅ := by
        ext ⟨i, h1, h2⟩; simp; omega
      rw [hempty, Finset.prod_empty, mul_one]
      have h0 : (margYPrefixLE p ⟨0, by omega⟩ (y, prefixLE m ⟨0, by omega⟩)).toReal =
          (margY p y).toReal * (margM0 p (m 0)).toReal := by
        have hsum : (margYPrefixLE p 0 (y, prefixLE m 0)).toReal =
            ∑ x : X, (margXYPrefixLE p 0 (x, y, prefixLE m 0)).toReal := by
          rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
          simp_rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (y, prefixLE m 0) = (u.2.1, prefixLE u.2.2 0)
          · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.1]
            · simp
            · intro x _ hx; simp [hx]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [hu, ↓reduceIte]
            refine (Finset.sum_eq_zero (M := ℝ) fun x _ => ?_).symm
            have hne : (x, y, prefixLE m 0) ≠ (u.1, u.2.1, prefixLE u.2.2 0) := fun hc =>
              hu (by simp only [Prod.mk.injEq] at hc ⊢; exact ⟨hc.2.1, hc.2.2⟩)
            simp [hne]
        rw [show (⟨0, by omega⟩ : Fin (C + 1)) = 0 from rfl, hsum]
        simp_rw [hp.margXYPrefixLE_zero_eq _ y m, ← Finset.sum_mul]
        congr 1
        rw [margY_eq_map, margXY_eq_map, PMF.map_apply_toReal]; simp_rw [PMF.map_apply_toReal]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : y = u.2.1
        · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.1]
          · simp
          · intro x _ hx; simp [hx]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : (x, y) ≠ (u.1, u.2.1) := fun hc => hu (Prod.mk.inj hc).2
          simp [hne]
      rw [h0, mul_div_cancel_left₀ _ hy.ne']
    | succ k ih =>
      intro hk
      let ik1 : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k + 1 } :=
        ⟨⟨k + 1, by omega⟩, by dsimp; omega, le_rfl⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ik1), ← mul_assoc]
      have hsplit : (∏ i ∈ Finset.univ.erase ik1, condMsgGivenY p i.1 y m) =
          ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ k }, condMsgGivenY p i.1 y m := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
            have hne := (Finset.mem_erase.mp hi).1
            have : i.1.val ≠ k + 1 := fun h => hne (Subtype.ext (Fin.ext h))
            have := i.2.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun i _ => ⟨⟨i.1, i.2.1, by have := i.2.2; omega⟩,
            Finset.mem_erase.mpr ⟨by
              intro h; have := congrArg (fun u => u.1.val) h
              dsimp [ik1] at this; have := i.2.2; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit, ih (by omega)]
      have hlt_eq : (margYPrefixLT p ⟨k + 1, by omega⟩ (y, prefixLT m ⟨k + 1, by omega⟩)).toReal =
          (margYPrefixLE p ⟨k, by omega⟩ (y, prefixLE m ⟨k, by omega⟩)).toReal := by
        rw [margYPrefixLT_eq_map, margYPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((y, prefixLT m ⟨k + 1, by omega⟩) =
              (u.2.1, prefixLT u.2.2 ⟨k + 1, by omega⟩)) ↔
            ((y, prefixLE m ⟨k, by omega⟩) = (u.2.1, prefixLE u.2.2 ⟨k, by omega⟩)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
              have hj := j.2; dsimp at hj
              simpa [prefixLT_apply, prefixLE_apply] using congrFun h2 ⟨j.1, by dsimp; omega⟩⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
              have hj := j.2; dsimp at hj
              simpa [prefixLT_apply, prefixLE_apply] using congrFun h2 ⟨j.1, by dsimp; omega⟩⟩
        by_cases h : (y, prefixLE m ⟨k, by omega⟩) = (u.2.1, prefixLE u.2.2 ⟨k, by omega⟩) <;>
          simp [h, hiff]
      dsimp only [ik1, condMsgGivenY_eq_div]; rw [hlt_eq]
      by_cases h0 : (margYPrefixLE p ⟨k, by omega⟩ (y, prefixLE m ⟨k, by omega⟩)).toReal = 0
      · have hnext0 : (margYPrefixLE p ⟨k + 1, by omega⟩
            (y, prefixLE m ⟨k + 1, by omega⟩)).toReal = 0 := by
          have hle : (margYPrefixLE p ⟨k + 1, by omega⟩ (y, prefixLE m ⟨k + 1, by omega⟩)).toReal ≤
              (margYPrefixLE p ⟨k, by omega⟩ (y, prefixLE m ⟨k, by omega⟩)).toReal := by
            rw [margYPrefixLE_eq_map, margYPrefixLE_eq_map, PMF.map_apply_toReal,
              PMF.map_apply_toReal]
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs with h1 h2; · exact le_rfl
            · exfalso; apply h2; simp only [Prod.mk.injEq] at h1 ⊢
              exact ⟨h1.1, funext fun j => by
                simpa [prefixLE_apply] using congrFun h1.2 ⟨j.1, by have := j.2; dsimp at *; omega⟩⟩
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
          have hnn : 0 ≤ (margYPrefixLE p ⟨k + 1, by omega⟩
              (y, prefixLE m ⟨k + 1, by omega⟩)).toReal := ENNReal.toReal_nonneg
          linarith
        simp [h0, hnext0]
      · field_simp [hy.ne', h0]
  have hfull := hind C le_rfl
  have hprod_eq : (∏ i : { i : Fin (C + 1) // 0 < i.val }, condMsgGivenY p i.1 y m) =
      ∏ i : { i : Fin (C + 1) // 0 < i.val ∧ i.val ≤ C }, condMsgGivenY p i.1 y m :=
    Finset.prod_bij (fun i _ => ⟨i.1, i.2, Nat.le_of_lt_succ i.1.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun i _ => ⟨⟨i.1, i.2.1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_eq, hfull]; congr 1
  rw [margYPrefixLE_eq_map, margYM_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hiff : ((y, prefixLE m ⟨C, by omega⟩) = (u.2.1, prefixLE u.2.2 ⟨C, by omega⟩)) ↔
      ((y, m) = (u.2.1, u.2.2)) := by
    simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, funext fun j => by
        simpa [prefixLE_apply] using congrFun h2 ⟨j, Nat.le_of_lt_succ j.isLt⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
  by_cases h : (y, m) = (u.2.1, u.2.2) <;> simp [h, hiff]

/-! ### Independent index-hash collision and coordinate-marginal helpers -/

/-- Uniform hash collision probability on `Fin N → Fin H` for two distinct indices `ia ≠ ib`. -/
theorem uniform_index_hash_collision {N H : ℕ} (hN : 0 < N) (hH : 0 < H)
    {ia ib : Fin N} (hne : ia ≠ ib) :
    (∑ th : Fin N → Fin H,
      if th ib = th ia then
        ((@PMF.uniformOfFintype (Fin N → Fin H) _ ⟨fun _ => ⟨0, hH⟩⟩) th).toReal
      else 0) = 1 / (H : ℝ) := by
  classical
  let e : { th : Fin N → Fin H // th ib = th ia } ≃ ({ j : Fin N // j ≠ ib } → Fin H) :=
    { toFun := fun th j => th.1 j.1
      invFun := fun g => ⟨fun j => if hj : j = ib then g ⟨ia, hne⟩ else g ⟨j, hj⟩,
        by simp [hne]⟩
      left_inv := fun ⟨th, hth⟩ => Subtype.ext (funext fun j => by
        by_cases hj : j = ib
        · subst hj; simp [hth]
        · simp [hj])
      right_inv := fun g => funext fun ⟨j, hj⟩ => by simp [hj] }
  have hcard : (Finset.univ.filter fun th : Fin N → Fin H => th ib = th ia).card =
      H ^ (N - 1) := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at h1
    have hsub : Fintype.card { j : Fin N // j ≠ ib } = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hsub] at h1; exact h1
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have hH_ne : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
  have hpow_ne : (H : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hH_ne
  conv_lhs => arg 2; rw [hN1, pow_succ]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul, one_div]

/-- Marginalizing an i.i.d. product `PMF.pi` over all coordinates except `i`. -/
theorem pi_coord_marginal {N : ℕ} {Cell : Type*} [Fintype Cell]
    (νCell : PMF Cell) (i : Fin N) (P : Cell → Prop) [DecidablePred P] :
    (∑ s : Fin N → Cell, if P (s i) then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) =
      ∑ c : Cell, if P c then (νCell c).toReal else 0 := by
  classical
  let e : (Fin N → Cell) ≃ Cell × ({ j : Fin N // j ≠ i } → Cell) :=
    { toFun := fun s => (s i, fun j => s j.1)
      invFun := fun z j => if hj : j = i then z.1 else z.2 ⟨j, hj⟩
      left_inv := fun s => funext fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun z => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hpi : ∀ rest : { j : Fin N // j ≠ i } → Cell,
      (PMF.pi (fun _ : Fin N => νCell) (e.symm (c, rest))).toReal =
        (νCell c).toReal * ∏ j : { j : Fin N // j ≠ i }, (νCell (rest j)).toReal := fun rest => by
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
  simp_rw [hpi, show ∀ rest, (e.symm (c, rest)) i = c from fun _ => by simp [e]]
  have hrest_sum : ∑ rest : { j : Fin N // j ≠ i } → Cell,
      ∏ j : { j : Fin N // j ≠ i }, (νCell (rest j)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (_ : { j : Fin N // j ≠ i }) (c : Cell) => (νCell c).toReal)]
    exact Finset.prod_eq_one fun _ _ => PMF.sum_toReal νCell
  split_ifs with hc
  · rw [← Finset.mul_sum, hrest_sum, mul_one]
  · simp

/-- Communication cost bound helper for `SimBraverman`: if `H ≤ 2^(10*M_eff + 5*t + 13)` and
`depth ≤ Nat.clog 2 (H * H + 1) + 2`, then `depth ≤ (30 * α + 550) * I`. -/
theorem braverman_depth_bound {α I M_eff t : ℝ} {H d : ℕ}
    (hI : 1 ≤ I) (ht : 16 ≤ t) (ht_le : t ≤ α + 17) (hMeff_ge : 16 ≤ M_eff)
    (hMeff_le : M_eff ≤ (α + 17) * I)
    (hH_def : (H : ℝ) < (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) + 2)
    (hd : d ≤ Nat.clog 2 (H * H + 1) + 2) :
    (d : ℝ) ≤ (30 * α + 550) * I := by
  have hH_ub : (H : ℝ) ≤ (2 : ℝ) ^ (10 * M_eff + 5 * t + 13) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hdoub : (2 : ℝ) ^ (10 * M_eff + 5 * t + 13) =
        2 * (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) := by
      rw [show 10 * M_eff + 5 * t + 13 = (10 * M_eff + 5 * t + 12) + 1 by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]; ring
    linarith
  have hHH_le : ((H * H + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (20 * M_eff + 10 * t + 27) := by
    have hsq : (H : ℝ) * (H : ℝ) ≤ (2 : ℝ) ^ (20 * M_eff + 10 * t + 26) := by
      have h1 := mul_le_mul hH_ub hH_ub (by positivity) (by positivity)
      rw [← Real.rpow_add (by norm_num)] at h1
      exact h1.trans_eq (by ring_nf)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * M_eff + 10 * t + 26) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hdoub : (2 : ℝ) ^ (20 * M_eff + 10 * t + 27) =
        2 * (2 : ℝ) ^ (20 * M_eff + 10 * t + 26) := by
      rw [show 20 * M_eff + 10 * t + 27 = (20 * M_eff + 10 * t + 26) + 1 by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]; ring
    push_cast; linarith
  have hclog_le : (Nat.clog 2 (H * H + 1) : ℝ) ≤ 20 * M_eff + 10 * t + 28 := by
    let k : ℕ := Nat.ceil (20 * M_eff + 10 * t + 27)
    have hk_ge : 20 * M_eff + 10 * t + 27 ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < 20 * M_eff + 10 * t + 28 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * M_eff + 10 * t + 27 by linarith)
      linarith
    have hpow : H * H + 1 ≤ 2 ^ k := by
      have hr : ((H * H + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        refine hHH_le.trans ?_
        rw [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
      exact_mod_cast hr
    have hcl : (Nat.clog 2 (H * H + 1) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow
    linarith
  have hcast : (d : ℝ) ≤ (Nat.clog 2 (H * H + 1) : ℝ) + 2 := by exact_mod_cast hd
  have hα17 : 0 ≤ α + 17 := by linarith
  have htI : t ≤ (α + 17) * I := by nlinarith
  linarith

/-- Final exponential comparison helper for `SimBraverman`. -/
theorem braverman_final_exp {α I M_eff t K_ratio c0 : ℝ}
    (hI : 1 ≤ I) (ht : 16 ≤ t) (ht_le : t ≤ α + 17)
    (hMeff_le : M_eff ≤ (α + 17) * I) (hK : K_ratio = 3 * t)
    (hc0_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) ≤ c0) :
    Real.exp (-(30 * α + 550) * I) ≤ (1 / 4 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) := by
  have h1 : (1 / 8 : ℝ) * (2 : ℝ) ^ (-10 * M_eff - K_ratio - t / 180) ≤
      (1 / 4 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) := by
    have := mul_le_mul_of_nonneg_right hc0_lb
      (show 0 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-K_ratio - t / 180) by positivity)
    rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) *
          ((1 / 4 : ℝ) * (2 : ℝ) ^ (-K_ratio - t / 180)) =
        (1 / 8 : ℝ) * ((2 : ℝ) ^ (-10 * M_eff) * (2 : ℝ) ^ (-K_ratio - t / 180)) by ring,
      ← Real.rpow_add (by norm_num),
      show -10 * M_eff + (-K_ratio - t / 180) = -10 * M_eff - K_ratio - t / 180 by ring] at this
    linarith
  have h2 : (2 : ℝ) ^ (-(30 * α + 550) * I) ≤
      (1 / 8 : ℝ) * (2 : ℝ) ^ (-10 * M_eff - K_ratio - t / 180) := by
    have hrew : (1 / 8 : ℝ) * (2 : ℝ) ^ (-10 * M_eff - K_ratio - t / 180) =
        (2 : ℝ) ^ (-10 * M_eff - K_ratio - t / 180 - 3) := by
      rw [show -10 * M_eff - K_ratio - t / 180 - 3 =
            (-10 * M_eff - K_ratio - t / 180) + (-3 : ℝ) by ring,
        Real.rpow_add (by norm_num)]
      norm_num; ring
    rw [hrew]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hα17 : 0 ≤ α + 17 := by linarith
    have htI : t ≤ (α + 17) * I := by nlinarith
    rw [hK]; linarith
  have h3 : Real.exp (-(30 * α + 550) * I) ≤ (2 : ℝ) ^ (-(30 * α + 550) * I) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    have hln2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos_val : 0 ≤ (30 * α + 550) * I := by
      have : 0 ≤ 30 * α + 550 := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hln2_le1 hpos_val
    linarith
  linarith

/-- Numeric assembly helper for `SimBraverman`: combines the `q`-advantage lower bound with the
hash-collision and cell-collision error terms to yield `(1/4) * c0 * 2^(-K_ratio - t/180)`. -/
theorem braverman_numeric_assembly {Mval M_eff t K_ratio c0 adv : ℝ} {H : ℕ}
    (hI_ge : 1 ≤ M_eff / t) (ht : 16 ≤ t) (hMeff_ge : 16 ≤ M_eff)
    (hMeff_le_t : Mval ≤ M_eff) (hK : K_ratio = 3 * t)
    (hH_pos : 0 < H) (hH_ge : (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) ≤ (H : ℝ))
    (hc0_ub : c0 ≤ (2 : ℝ) ^ (-10 * M_eff))
    (hc0_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) ≤ c0)
    (hGood_lb : c0 * (2 : ℝ) ^ (-K_ratio) *
        ((2 : ℝ) ^ (-deltaConst * Mval / (12 * (M_eff / t))) - 11 * (2 : ℝ) ^ (-t) -
          2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) -
        (6 * t + 4) / (H : ℝ) ≤ adv) :
    (1 / 4 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) ≤ adv := by
  have ht_pos : 0 < t := by linarith
  have hI_pos : 0 < M_eff / t := by linarith
  have htM : t ≤ M_eff := by have := (le_div_iff₀ ht_pos).mp hI_ge; linarith
  have hdelta_le : deltaConst * Mval / (12 * (M_eff / t)) ≤ t / 180 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : t / 180 * (12 * (M_eff / t)) = M_eff / 15 := by field_simp; ring
    rw [hmul]; dsimp [deltaConst_eq_val]; linarith
  have hpow_adv : (2 : ℝ) ^ (-t / 180) ≤ (2 : ℝ) ^ (-deltaConst * Mval / (12 * (M_eff / t))) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [show -deltaConst * Mval / (12 * (M_eff / t)) =
      -(deltaConst * Mval / (12 * (M_eff / t))) by ring]
    linarith
  have h11_le : 11 * (2 : ℝ) ^ (-t) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-t / 180) := by
    have h1 : (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (-t / 180) * (2 : ℝ) ^ (-179 * t / 180) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h2 : (2 : ℝ) ^ (-179 * t / 180) ≤ (2 : ℝ) ^ (-15 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-15 : ℝ) = 1 / 32768 := by norm_num
    rw [h1]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-t / 180)]
  have h4M_le : 2 * (2 : ℝ) ^ (-4 * M_eff) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-t / 180) := by
    have h1 : (2 : ℝ) ^ (-4 * M_eff) ≤ (2 : ℝ) ^ (-t / 180 - 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-t / 180 - 4) = (1 / 16 : ℝ) * (2 : ℝ) ^ (-t / 180) := by
      rw [show -t / 180 - 4 = -t / 180 + (-4 : ℝ) by ring, Real.rpow_add (by norm_num)]
      norm_num; ring
    linarith
  have hH_err : (6 * t + 4) / (H : ℝ) ≤ (1 / 8 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) := by
    have h6t : 6 * t + 4 ≤ (2 : ℝ) ^ (t / 2 + 2) := by
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_right
          (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)])
          (Real.exp_pos (1 / 2 : ℝ)).le
        rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h1
        linarith
      have hsplit : (2 : ℝ) ^ (t / 2 + 2) = 1024 * (2 : ℝ) ^ (t / 2 - 8) := by
        rw [show t / 2 + 2 = (t / 2 - 8) + 10 by ring, Real.rpow_add (by norm_num)]
        norm_num; ring
      have hlin : 1 + (t / 2 - 8) / 2 ≤ (2 : ℝ) ^ (t / 2 - 8) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have : (t / 2 - 8) / 2 ≤ Real.log 2 * (t / 2 - 8) := by nlinarith
        linarith [Real.add_one_le_exp (Real.log 2 * (t / 2 - 8))]
      linarith
    have h1 : (6 * t + 4) / (H : ℝ) ≤ (2 : ℝ) ^ (t / 2 + 2) / (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) :=
      div_le_div₀ (by positivity) h6t (by positivity) hH_ge
    have h2 : (2 : ℝ) ^ (t / 2 + 2) / (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) =
        (2 : ℝ) ^ (-10 * M_eff - 9 * t / 2 - 10) := by
      rw [← Real.rpow_sub (by norm_num)]; ring_nf
    have h3 : (2 : ℝ) ^ (-10 * M_eff - 9 * t / 2 - 10) ≤
        (2 : ℝ) ^ (-10 * M_eff - 3 * t - t / 180 - 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (-10 * M_eff - 3 * t - t / 180 - 4) =
        (1 / 16 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) * (2 : ℝ) ^ (-K_ratio - t / 180) := by
      rw [show -10 * M_eff - 3 * t - t / 180 - 4 =
            (-4 : ℝ) + (-10 * M_eff) + (-K_ratio - t / 180) by rw [hK]; ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      norm_num
    have h5 : (1 / 16 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) * (2 : ℝ) ^ (-K_ratio - t / 180) ≤
        (1 / 8 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) := by
      have := mul_le_mul_of_nonneg_right hc0_lb
        (show 0 ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-K_ratio - t / 180) by positivity)
      linarith
    linarith
  have hH_err_in : (6 * t + 3) / (H : ℝ) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-t / 180) := by
    have h1 : (6 * t + 3) / (H : ℝ) ≤ (6 * t + 4) / (H : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1 / 8 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ (-t / 180) := by
      have hc0_le1 : c0 ≤ 1 := hc0_ub.trans (by
        calc (2 : ℝ) ^ (-10 * M_eff) ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2)
      have hK_le1 : (2 : ℝ) ^ (-K_ratio - t / 180) ≤ (2 : ℝ) ^ (-t / 180) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hK]; linarith)
      have hc0_nn : 0 ≤ c0 := by
        have : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) := by positivity
        linarith
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-K_ratio - t / 180) := by positivity
      nlinarith
    linarith [hH_err]
  have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-t / 180) ≤
      (2 : ℝ) ^ (-deltaConst * Mval / (12 * (M_eff / t))) - 11 * (2 : ℝ) ^ (-t) -
        2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ) := by linarith
  have hc0_nn : 0 ≤ c0 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) by positivity)
  rw [show c0 * (2 : ℝ) ^ (-K_ratio) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t / 180)) =
      (1 / 2 : ℝ) * c0 * ((2 : ℝ) ^ (-K_ratio) * (2 : ℝ) ^ (-t / 180)) by ring,
    ← Real.rpow_add (by norm_num),
    show -K_ratio + -t / 180 = -K_ratio - t / 180 by ring] at h2
  have h3 : (0 : ℝ) ≤ c0 * (2 : ℝ) ^ (-K_ratio - t / 180) := by positivity
  linarith [hGood_lb, hH_err, h2, h3]

/-! ### `C = 0` padding reduction to `C = 1` -/

theorem braverman_pad_zero {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Fin 1 → Type} [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {f : X → Y → Bool} {I α : ℝ} (hM_inf : marginalInfo I p f ≤ ((α * I : ℝ) : EReal)) :
    ∃ (M' : Fin 2 → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (p' : PMF (X × Y × Transcript M')),
      IsProtocolDist p' ∧ margXY p' = margXY p ∧
      marginalInfo I p' f ≤ ((α * I : ℝ) : EReal) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  let M' : Fin 2 → Type := fun j => if j.val = 0 then M 0 else PUnit
  let instFM' : ∀ j : Fin 2, Fintype (M' j) := fun j => by
    dsimp [M']; split_ifs <;> infer_instance
  let instNM' : ∀ j : Fin 2, Nonempty (M' j) := fun j => by
    dsimp [M']; split_ifs <;> infer_instance
  let e : Transcript M ≃ Transcript M' :=
    { toFun := fun m j =>
        if h : j.val = 0 then cast (by dsimp [M']; simp only [h, ↓reduceIte]) (m 0)
        else cast (by dsimp [M']; simp only [h, ↓reduceIte]) PUnit.unit
      invFun := fun m' j =>
        cast (congrArg M (Fin.ext (by have := j.isLt; omega) : (0 : Fin 1) = j)) (m' 0)
      left_inv := fun m => funext fun j => by
        have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
        subst hj; simp
      right_inv := fun m' => funext fun j => by
        by_cases h : j.val = 0
        · have hj : j = 0 := Fin.ext h
          subst hj; simp
        · simp only [h, ↓reduceDIte]
          have h1 : M' j = PUnit := by dsimp [M']; simp only [h, ↓reduceIte]
          exact (Equiv.cast h1).injective (Subsingleton.elim _ _) }
  let eT : X × Y × Transcript M ≃ X × Y × Transcript M' :=
    Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr (Equiv.refl Y) e)
  let p' : PMF (X × Y × Transcript M') := p.map eT
  have hp'_apply : ∀ x y m', (p' (x, y, m')).toReal = (p (x, y, e.symm m')).toReal :=
    fun x y m' => by
      have : (x, y, m') = eT (x, y, e.symm m') := by simp [eT]
      rw [this, PMF.map_apply_of_injective _ eT.injective]
  have hmargXY : margXY p' = margXY p := by
    simp [margXY_eq_map, p', PMF.map_comp, Function.comp_def, eT]
  have hmargM0 : ∀ m', (margM0 p' (m' 0)).toReal = (margM0 p (e.symm m' 0)).toReal := fun m' => by
    rw [margM0_eq_map, margM0_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal, ← eT.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases u with ⟨ux, uy, um⟩
    have hp_eT : (p' (eT (ux, uy, um))).toReal = (p (ux, uy, um)).toReal := by
      dsimp only [p']; rw [PMF.map_apply_of_injective _ eT.injective]
    have he0 : (eT (ux, uy, um)).2.2 0 = um 0 := by simp [eT, e]
    have hes0 : e.symm m' 0 = m' 0 := by simp [e]
    dsimp only; rw [hp_eT, he0, hes0]
  have hp' : IsProtocolDist p' := by
    intro x y m'
    rw [hp'_apply, hmargXY, hmargM0, hp x y (e.symm m')]
    have h0 : (Finset.univ : Finset { i : Fin 1 // 0 < i.val }) = ∅ := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      have := i.isLt; omega
    have h1 : (Finset.univ : Finset { i : Fin 2 // 0 < i.val }) =
        {⟨⟨1, by omega⟩, by dsimp; omega⟩} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Fin.ext (by have := i.isLt; dsimp only at hi ⊢; omega)
    rw [h0, h1, Finset.prod_empty, mul_one, Finset.prod_singleton]
    simp only [↓reduceIte]
    by_cases hsup : 0 < (margXPrefixLT p' ⟨1, by omega⟩ (x, prefixLT m' ⟨1, by omega⟩)).toReal
    · have hcond1 : condMsgGivenX p' ⟨1, by omega⟩ x m' = 1 := by
        simp_rw [condMsgGivenX_eq_div]
        rw [div_eq_one_iff_eq hsup.ne', margXPrefixLE_eq_map, margXPrefixLT_eq_map,
          PMF.map_apply_toReal,
          PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, prefixLE m' ⟨1, by omega⟩) = (u.1, prefixLE u.2.2 ⟨1, by omega⟩)) ↔
            ((x, prefixLT m' ⟨1, by omega⟩) = (u.1, prefixLT u.2.2 ⟨1, by omega⟩)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨hx, h⟩; exact ⟨hx, funext fun j => congrFun h ⟨j.1, le_of_lt j.2⟩⟩
          · rintro ⟨hx, h⟩; refine ⟨hx, funext fun j => ?_⟩
            by_cases hj : j.1.val < 1
            · exact congrFun h ⟨j.1, hj⟩
            · have hj1 : j.1.val = 1 := by have := j.2; dsimp only at this; omega
              have hM1 : M' j.1 = PUnit := by
                dsimp [M']; simp only [show j.1.val ≠ 0 by omega, ↓reduceIte]
              exact (Equiv.cast hM1).injective (Subsingleton.elim _ _)
        simp only [hiff]
      rw [hcond1, mul_one]
    · have h0' : (margXPrefixLT p' ⟨1, by omega⟩ (x, prefixLT m' ⟨1, by omega⟩)).toReal = 0 :=
        le_antisymm (not_lt.mp hsup) ENNReal.toReal_nonneg
      have hle : (p' (x, y, m')).toReal ≤
          (margXPrefixLT p' ⟨1, by omega⟩ (x, prefixLT m' ⟨1, by omega⟩)).toReal := by
        dsimp only [margXPrefixLT_eq_map]
        exact ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p' (fun u => (u.1, prefixLT u.2.2 ⟨1, by omega⟩)) (x, y, m'))
      have hp'0 : (p' (x, y, m')).toReal = 0 :=
        le_antisymm (hle.trans h0'.le) ENNReal.toReal_nonneg
      rw [hp'_apply] at hp'0
      rw [hp x y (e.symm m'), h0, Finset.prod_empty, mul_one] at hp'0
      rw [hp'0, condMsgGivenX_eq_div, h0', div_zero, mul_zero]
  have hM' : marginalInfo I p' f ≤ ((α * I : ℝ) : EReal) := by
    refine le_trans ?_ hM_inf
    refine le_sInf fun v hv => ?_
    rcases hv with ⟨q, hq_rect, rfl⟩
    let q' : PMF (X × Y × Transcript M') := q.map eT
    have hq'_rect : IsRectangularDist (margXY p') q' := by
      rw [hmargXY]
      obtain ⟨A, B, hA, hB, hq_eq⟩ := hq_rect
      refine ⟨fun x m' => A x (e.symm m'), fun y m' => B y (e.symm m'),
        fun _ _ => hA _ _, fun _ _ => hB _ _, fun x y m' => ?_⟩
      have : (x, y, m') = eT (x, y, e.symm m') := by simp [eT]
      rw [this, PMF.map_apply_of_injective _ eT.injective]; exact hq_eq x y (e.symm m')
    have hdist_eq : marginalInfoDist I q' p' f = marginalInfoDist I q p f := by
      have hmap_supp : ∀ x y m', (x, y, m') ∈ q'.support ↔ (x, y, e.symm m') ∈ q.support := by
        intro x y m'
        have : (x, y, m') = eT (x, y, e.symm m') := by simp [eT]
        rw [this, PMF.mem_support_iff, PMF.mem_support_iff,
          PMF.map_apply_of_injective _ eT.injective]
      have hq'_apply : ∀ x y m', (q' (x, y, m')).toReal = (q (x, y, e.symm m')).toReal := by
        intro x y m'
        have : (x, y, m') = eT (x, y, e.symm m') := by simp [eT]
        rw [this, PMF.map_apply_of_injective _ eT.injective]
      have hmargYM : ∀ y m', (margYM q' (y, m')).toReal = (margYM q (y, e.symm m')).toReal := by
        intro y m'
        rw [margYM_eq_map, margYM_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal, ← eT.sum_comp]
        refine Finset.sum_congr rfl fun u _ => ?_
        rcases u with ⟨ux, uy, um⟩
        have hq_eT : (q' (eT (ux, uy, um))).toReal = (q (ux, uy, um)).toReal := by
          dsimp only [q']; rw [PMF.map_apply_of_injective _ eT.injective]
        have hiff : ((y, m') = (uy, e um)) ↔ ((y, e.symm m') = (uy, um)) := by
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, Equiv.symm_apply_apply]⟩,
            fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2, Equiv.apply_symm_apply]⟩⟩
        have heT_val : ((eT (ux, uy, um)).2.1, (eT (ux, uy, um)).2.2) = (uy, e um) := rfl
        dsimp only; rw [hq_eT, heT_val]; simp only [hiff]
      have hmargXM : ∀ x m', (margXM q' (x, m')).toReal = (margXM q (x, e.symm m')).toReal := by
        intro x m'
        rw [margXM_eq_map, margXM_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal, ← eT.sum_comp]
        refine Finset.sum_congr rfl fun u _ => ?_
        rcases u with ⟨ux, uy, um⟩
        have hq_eT : (q' (eT (ux, uy, um))).toReal = (q (ux, uy, um)).toReal := by
          dsimp only [q']; rw [PMF.map_apply_of_injective _ eT.injective]
        have hiff : ((x, m') = (ux, e um)) ↔ ((x, e.symm m') = (ux, um)) := by
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, Equiv.symm_apply_apply]⟩,
            fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2, Equiv.apply_symm_apply]⟩⟩
        have heT_val : ((eT (ux, uy, um)).1, (eT (ux, uy, um)).2.2) = (ux, e um) := rfl
        dsimp only; rw [hq_eT, heT_val]; simp only [hiff]
      have hmargM : ∀ m', (margM q' m').toReal = (margM q (e.symm m')).toReal := by
        intro m'
        rw [margM_eq_map, margM_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal, ← eT.sum_comp]
        refine Finset.sum_congr rfl fun u _ => ?_
        rcases u with ⟨ux, uy, um⟩
        have hq_eT : (q' (eT (ux, uy, um))).toReal = (q (ux, uy, um)).toReal := by
          dsimp only [q']; rw [PMF.map_apply_of_injective _ eT.injective]
        have hiff : (m' = e um) ↔ (e.symm m' = um) :=
          ⟨fun h => by rw [h, Equiv.symm_apply_apply],
           fun h => by rw [← h, Equiv.apply_symm_apply]⟩
        have heT_val : (eT (ux, uy, um)).2.2 = e um := rfl
        dsimp only; rw [hq_eT, heT_val]; simp only [hiff]
      have hcondAdv : ∀ m', condAdv q' f m' = condAdv q f (e.symm m') := fun m' => by
        simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hq'_apply, hmargM]
      simp_rw [marginalInfoDist_eq_iSup]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun ⟨x, y, m'⟩ hm' => ?_
        refine le_iSup₂_of_le (x, y, e.symm m') ((hmap_supp x y m').mp hm') ?_
        simp only [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div, hmargXY,
          hq'_apply, hp'_apply,
          hmargYM, hmargXM, hcondAdv]
        exact le_rfl
      · refine iSup₂_le fun ⟨x, y, m⟩ hm => ?_
        refine le_iSup₂_of_le (x, y, e m) ((hmap_supp x y (e m)).mpr (by simpa using hm)) ?_
        simp only [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div, hmargXY,
          hq'_apply, hp'_apply,
          hmargYM, hmargXM, hcondAdv, Equiv.symm_apply_apply]
        exact le_rfl
    rw [← hdist_eq]
    exact sInf_le ⟨q', hq'_rect, rfl⟩
  exact ⟨M', instFM', instNM', p', hp', hmargXY, hM'⟩

/-! ### Standalone algebraic helpers for `SimBraverman` -/

theorem brav_coord_lb {Cell : Type*} [Fintype Cell] {M : Type*} [DecidableEq M]
    (νCell : PMF Cell) (cellA cellB : Cell → Bool) (cM : Cell → M)
    {N M_pad : ℕ} {L M_eff c0 p12 : ℝ} (i : Fin N) (m : M)
    (hMpad_pos : 0 < M_pad) (hc0 : c0 = (N : ℝ) / (M_pad : ℝ))
    (hc0_ub : c0 ≤ (2 : ℝ) ^ (-10 * M_eff))
    (hL : L = 6 * M_eff) (hp12_nn : 0 ≤ p12)
    (hnone_lb : 1 - 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)) ≤
      ∑ c : Cell, if cellA c = false ∧ cellB c = false then (νCell c).toReal else 0)
    (h2L_le1 : 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)) ≤ 1)
    (hcell_exact :
      (∑ c : Cell, if cellA c = true ∧ cellB c = true ∧ cM c = m then (νCell c).toReal else 0) =
      (1 / (M_pad : ℝ)) * p12) :
    (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * ((1 / (M_pad : ℝ)) * p12) ≤
      ∑ s : Fin N → Cell,
        if (∀ j : Fin N, j.val < i.val → cellA (s j) = false ∧ cellB (s j) = false) ∧
            cellA (s i) = true ∧ cellB (s i) = true ∧ cM (s i) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0 := by
  classical
  have hprod_eq : (∑ s : Fin N → Cell,
      if (∀ j : Fin N, j.val < i.val → cellA (s j) = false ∧ cellB (s j) = false) ∧
          cellA (s i) = true ∧ cellB (s i) = true ∧ cM (s i) = m
      then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) =
      ∏ j : Fin N, ∑ c : Cell,
        if (if j.val < i.val then cellA c = false ∧ cellB c = false
            else if j = i then cellA c = true ∧ cellB c = true ∧ cM c = m
            else True) then (νCell c).toReal else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
    have hiff_j : ((∀ j : Fin N, j.val < i.val → cellA (s j) = false ∧ cellB (s j) = false) ∧
        cellA (s i) = true ∧ cellB (s i) = true ∧ cM (s i) = m) ↔
        ∀ j : Fin N, if j.val < i.val then cellA (s j) = false ∧ cellB (s j) = false
          else if j = i then cellA (s j) = true ∧ cellB (s j) = true ∧ cM (s j) = m
          else True := by
      constructor
      · rintro ⟨h1, h2⟩ j; split_ifs with hj1 hj2
        · exact h1 j hj1
        · subst hj2; exact h2
      · intro h; refine ⟨fun j hj => by simpa [hj] using h j, by simpa [lt_irrefl] using h i⟩
    have hite_t : ∀ (P : Prop) [Decidable P] (v : ℝ), P → (if P then v else 0) = v :=
      fun _ _ _ h => by simp [h]
    have hite_f : ∀ (P : Prop) [Decidable P] (v : ℝ), ¬P → (if P then v else 0) = 0 :=
      fun _ _ _ h => by simp [h]
    by_cases hall : ∀ j : Fin N, if j.val < i.val then cellA (s j) = false ∧ cellB (s j) = false
        else if j = i then cellA (s j) = true ∧ cellB (s j) = true ∧ cM (s j) = m else True
    · rw [hite_t _ _ (hiff_j.mpr hall)]
      exact Finset.prod_congr rfl fun j _ => (hite_t _ _ (hall j)).symm
    · rw [hite_f _ _ (fun hc => hall (hiff_j.mp hc))]
      push Not at hall; obtain ⟨j0, hj0⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ j0) (hite_f _ _ hj0)).symm
  rw [hprod_eq, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, hcell_exact]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hfactor : ∀ j ∈ Finset.univ.erase i,
      (1 - 2 * ((2 : ℝ) ^ L / (M_pad : ℝ))) ≤
      ∑ c : Cell, if (if j.val < i.val then cellA c = false ∧ cellB c = false
          else if j = i then cellA c = true ∧ cellB c = true ∧ cM c = m else True)
        then (νCell c).toReal else 0 := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases hlt : j.val < i.val
    · simp only [hlt, ↓reduceIte]; exact hnone_lb
    · simp only [hlt, hne, ↓reduceIte, PMF.sum_toReal]
      linarith [show 0 ≤ 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)) by positivity]
  have hpl : ∀ {s : Finset (Fin N)} {F G : Fin N → ℝ},
      (∀ j ∈ s, 0 ≤ F j) → (∀ j ∈ s, F j ≤ G j) → ∏ j ∈ s, F j ≤ ∏ j ∈ s, G j := by
    intro s F G hF hFG
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hFG a (Finset.mem_insert_self a s))
        (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
          (fun j hj => hFG j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg fun j hj => hF j (Finset.mem_insert_of_mem hj))
        (le_trans (hF a (Finset.mem_insert_self a s)) (hFG a (Finset.mem_insert_self a s)))
  have h1 := hpl (fun _ _ => by linarith : ∀ j ∈ Finset.univ.erase i,
    0 ≤ (1 - 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)))) hfactor
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at h1
  refine le_trans ?_ h1
  refine le_trans ?_ (one_sub_pow_ge (by positivity) h2L_le1 (N - 1))
  have hN_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hN_mul : (N : ℝ) * (2 * ((2 : ℝ) ^ L / (M_pad : ℝ))) ≤ 2 * (2 : ℝ) ^ (-4 * M_eff) := by
    have hrew : (N : ℝ) * (2 * ((2 : ℝ) ^ L / (M_pad : ℝ))) = 2 * c0 * (2 : ℝ) ^ L := by
      rw [hc0]; ring
    rw [hrew]
    have h2 : c0 * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (-10 * M_eff) * (2 : ℝ) ^ (6 * M_eff) := by
      rw [hL]; exact mul_le_mul_of_nonneg_right hc0_ub (by positivity)
    rw [← Real.rpow_add (by norm_num), show -10 * M_eff + 6 * M_eff = -4 * M_eff by ring] at h2
    linarith
  have := mul_le_mul_of_nonneg_right hN_le (show 0 ≤ 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)) by positivity)
  linarith

theorem brav_good_lb {U : Type*} [Fintype U]
    (q : PMF U) (S T : Set U) (w_fn A_fn : U → ℝ)
    {c0 K_ratio Mval I t M_eff : ℝ} {H : ℕ}
    (hc0_nn : 0 ≤ c0) (ht_nn : 0 ≤ t) (hA_abs : ∀ u, |A_fn u| = 1)
    (hsum_qA : (2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) ≤ ∑ u : U, (q u).toReal * A_fn u)
    (hq_STc : (q.toOuterMeasure (S ∩ T)ᶜ).toReal ≤ 11 * (2 : ℝ) ^ (-t))
    (hw_ub : ∀ u, u ∈ S ∩ q.support →
      0 ≤ w_fn u ∧ w_fn u ≤ c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal)
    (hw_lb : ∀ u, u ∈ S ∩ T ∩ q.support →
      c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal *
        (1 - 2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) ≤ w_fn u) :
    c0 * (2 : ℝ) ^ (-K_ratio) *
      ((2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) - 11 * (2 : ℝ) ^ (-t) -
        2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) ≤
    ∑ u : U, @ite _ (u ∈ S ∩ q.support) (Classical.propDecidable _) (w_fn u * A_fn u) (0) := by
  classical
  have hdiff : c0 * (2 : ℝ) ^ (-K_ratio) * (∑ u : U, (q u).toReal * A_fn u) -
      (∑ u : U, if u ∈ S ∩ q.support then w_fn u * A_fn u else 0) ≤
      c0 * (2 : ℝ) ^ (-K_ratio) *
        (11 * (2 : ℝ) ^ (-t) + 2 * (2 : ℝ) ^ (-4 * M_eff) + (6 * t + 3) / (H : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : U, (c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal -
            if u ∈ S ∩ q.support then w_fn u else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hA_le : ∀ d : ℝ, 0 ≤ d → d * A_fn u ≤ d := fun d hd => by
          have := (abs_le.mp (le_of_eq (hA_abs u))).2; nlinarith
        by_cases hSq : u ∈ S ∩ q.support
        · simp only [hSq, ↓reduceIte]
          have hd : 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal - w_fn u := by
            linarith [(hw_ub u hSq).2]
          have heq : c0 * (2 : ℝ) ^ (-K_ratio) * ((q u).toReal * A_fn u) - w_fn u * A_fn u =
              (c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal - w_fn u) * A_fn u := by ring
          rw [heq]; exact hA_le _ hd
        · simp only [hSq, ↓reduceIte, sub_zero]
          have hd : 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal := by positivity
          have heq : c0 * (2 : ℝ) ^ (-K_ratio) * ((q u).toReal * A_fn u) =
              (c0 * (2 : ℝ) ^ (-K_ratio) * (q u).toReal) * A_fn u := by ring
          rw [heq]; exact hA_le _ hd
      _ ≤ ∑ u : U, c0 * (2 : ℝ) ^ (-K_ratio) *
            ((if u ∈ (S ∩ T)ᶜ then (q u).toReal else 0) +
             (q u).toReal * (2 * (2 : ℝ) ^ (-4 * M_eff) + (6 * t + 3) / (H : ℝ))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hST : u ∈ S ∩ T
        · by_cases hq : u ∈ q.support
          · have hSq : u ∈ S ∩ q.support := ⟨hST.1, hq⟩
            simp only [hSq, ↓reduceIte, Set.mem_compl_iff, hST, not_true_eq_false, zero_add]
            linarith [hw_lb u ⟨hST, hq⟩]
          · have hq0 : (q u).toReal = 0 := by
              rw [(q.apply_eq_zero_iff _).mpr hq, ENNReal.toReal_zero]
            have hSq : u ∉ S ∩ q.support := fun h => hq h.2
            simp [hSq, hq0]
        · simp only [Set.mem_compl_iff, hST, not_false_eq_true, ↓reduceIte]
          have hpos_t : 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) *
              ((q u).toReal * (2 * (2 : ℝ) ^ (-4 * M_eff) + (6 * t + 3) / (H : ℝ))) := by
            have : 0 ≤ (6 * t + 3) / (H : ℝ) := by positivity
            positivity
          by_cases hSq : u ∈ S ∩ q.support
          · simp only [hSq, ↓reduceIte]; linarith [(hw_ub u hSq).1]
          · simp only [hSq, ↓reduceIte, sub_zero]; linarith
      _ = c0 * (2 : ℝ) ^ (-K_ratio) *
            ((q.toOuterMeasure (S ∩ T)ᶜ).toReal +
             (2 * (2 : ℝ) ^ (-4 * M_eff) + (6 * t + 3) / (H : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, PMF.toOuterMeasure_apply_toReal,
          ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      _ ≤ c0 * (2 : ℝ) ^ (-K_ratio) *
            (11 * (2 : ℝ) ^ (-t) + 2 * (2 : ℝ) ^ (-4 * M_eff) + (6 * t + 3) / (H : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_qA (show 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) by positivity)
  have hite : (∑ u : U,
        @ite _ (u ∈ S ∩ q.support) (Classical.propDecidable _) (w_fn u * A_fn u) 0) =
      ∑ u : U, if u ∈ S ∩ q.support then w_fn u * A_fn u else 0 :=
    Finset.sum_congr rfl fun u _ => by by_cases h : u ∈ S ∩ q.support <;> simp [h]
  rw [hite]
  linarith

/-- Upper bound on the Braverman collision-free matching probability `E ∧ m^{i_A} = m`. -/
theorem brav_E_ub {X Y : Type*} {C : ℕ}
    {M : Fin (C + 1) → Type}
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {Cell : Type*} [Fintype Cell] {N M_pad : ℕ}
    (νCell : PMF Cell) (cellA : X → Cell → Bool) (cellB : Y → Cell → Bool)
    (projM : Cell → Transcript M)
    (x : X) (y : Y) (m : Transcript M)
    (hcell_and_le :
      (∑ c : Cell, @ite _ (cellA x c = true ∧ cellB y c = true ∧
        projM c = m) (Classical.propDecidable _) ((νCell c).toReal) (0)) ≤
          (1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m)) :
    (margXY p (x, y)).toReal *
      (∑ s : Fin N → Cell,
        @ite _ (∃ i : Fin N,
          firstTrue N (fun j => cellA x (s j)) = some i ∧
          firstTrue N (fun j => cellB y (s j)) = some i ∧
            projM (s i) = m) (Classical.propDecidable _)
              ((PMF.pi (fun _ : Fin N => νCell) s).toReal) (0)) ≤
    ((N : ℝ) / (M_pad : ℝ)) * (p (x, y, m)).toReal := by
  classical
  have hsub_u : (∑ s : Fin N → Cell,
      if ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
        firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m
      then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) ≤
      ∑ i : Fin N, ∑ s : Fin N → Cell,
        if cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with hex
    · obtain ⟨i, hiA, hiB, hm⟩ := hex
      have hA := (firstTrue_eq_some_iff N _ i).mp hiA
      have hB := (firstTrue_eq_some_iff N _ i).mp hiB
      exact (Finset.single_le_sum (f := fun j : Fin N =>
        if cellA x (s j) = true ∧ cellB y (s j) = true ∧ projM (s j) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0)
        (fun _ _ => ite_nonneg ENNReal.toReal_nonneg le_rfl)
        (Finset.mem_univ i)).trans' (by simp [hA.1, hB.1, hm])
    · exact Finset.sum_nonneg fun _ _ => ite_nonneg ENNReal.toReal_nonneg le_rfl
  have hcoord : ∀ i : Fin N, (∑ s : Fin N → Cell,
      if cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
      then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) =
      ∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ projM c = m
        then (νCell c).toReal else 0 :=
    fun i => pi_coord_marginal νCell i (fun c => cellA x c = true ∧ cellB y c = true ∧ projM c = m)
  have hite_ub : (∑ s : Fin N → Cell,
      @ite _ (∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
        firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m)
        (Classical.propDecidable _) ((PMF.pi (fun _ : Fin N => νCell) s).toReal) 0) =
      ∑ s : Fin N → Cell,
        if ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
          firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0 :=
    Finset.sum_congr rfl fun s _ => by
      by_cases h : ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
        firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m <;> simp [h]
  rw [hite_ub]
  calc
    (margXY p (x, y)).toReal * _ ≤ (margXY p (x, y)).toReal *
        ∑ i : Fin N, ((1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m)) := by
      refine mul_le_mul_of_nonneg_left (hsub_u.trans ?_) ENNReal.toReal_nonneg
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hcoord i]
      convert hcell_and_le using 1
      exact Finset.sum_congr rfl fun c _ => by
        by_cases h : cellA x c = true ∧ cellB y c = true ∧ projM c = m <;> simp [h]
    _ = ((N : ℝ) / (M_pad : ℝ)) * ((margXY p (x, y)).toReal * (bravP1 p x m * bravP2 p y m)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = ((N : ℝ) / (M_pad : ℝ)) * (p (x, y, m)).toReal := by rw [bravP1_mul_P2 hp x y m]

/-- Lower bound on the Braverman collision-free matching probability `E ∧ m^{i_A} = m` on
`setTBraverman ∩ p.support`. -/
theorem brav_E_lb {X Y : Type*} [Finite X] [Finite Y] {C : ℕ}
    {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {Cell : Type*} [Fintype Cell] {N M_pad : ℕ}
    (νCell : PMF Cell) (cellA : X → Cell → Bool) (cellB : Y → Cell → Bool)
    (projM : Cell → Transcript M)
    {I Mval K L M_eff : ℝ} (hM_eff : M_eff = Mval + K * I) (hL : L = 6 * M_eff)
    (hMeff_ge : 1 ≤ M_eff) (hMpad_pos : 0 < M_pad)
    (hMpad_ge : (2 : ℝ) ^ (16 * M_eff) ≤ (M_pad : ℝ))
    (hc0_ub : ((N : ℝ) / (M_pad : ℝ)) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (-4 * M_eff))
    (x : X) (y : Y) (m : Transcript M)
    (hmem : (x, y, m) ∈ setTBraverman p I Mval K ∩ p.support)
    (hcell_and :
      (∑ c : Cell, @ite _ (cellA x c = true ∧ cellB y c = true ∧
        projM c = m) (Classical.propDecidable _) ((νCell c).toReal) (0)) =
      (1 / (M_pad : ℝ)) * min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) *
        min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m))
    (hcellA_le : (∑ c : Cell, @ite _ (cellA x c =
      true) (Classical.propDecidable _) ((νCell c).toReal) (0)) ≤
      (2 : ℝ) ^ L / (M_pad : ℝ))
    (hcellB_le : (∑ c : Cell, @ite _ (cellB y c =
      true) (Classical.propDecidable _) ((νCell c).toReal) (0)) ≤
      (2 : ℝ) ^ L / (M_pad : ℝ)) :
    ((N : ℝ) / (M_pad : ℝ)) * (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (p (x, y, m)).toReal ≤
    (margXY p (x, y)).toReal *
      (∑ s : Fin N → Cell,
        @ite _ (∃ i : Fin N,
          firstTrue N (fun j => cellA x (s j)) = some i ∧
          firstTrue N (fun j => cellB y (s j)) = some i ∧
            projM (s i) = m) (Classical.propDecidable _)
              ((PMF.pi (fun _ : Fin N => νCell) s).toReal) (0)) := by
  classical
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := fun j => Fintype.ofFinite (M j)
  rcases hmem with ⟨hT, hpm⟩
  have hpos := marg_pos_of_mem_support hpm
  have hP1P2 : bravP1 p x m * bravP2 p y m = (p (x, y, m)).toReal / (margXY p (x, y)).toReal := by
    rw [← bravP1_mul_P2 hp x y m, mul_div_cancel_left₀ _ hpos.2.1.ne']
  have hP1_pos : 0 < bravP1 p x m := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (bravP1_bounds p x m).1
    rw [h0, zero_mul] at hP1P2; linarith [div_pos hpos.1 hpos.2.1]
  have hP2_pos : 0 < bravP2 p y m := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (bravP2_bounds p y m).1
    rw [h0, mul_zero] at hP1P2; linarith [div_pos hpos.1 hpos.2.1]
  have hT' : (p (x, y, m)).toReal / (margXY p (x, y)).toReal ≤
      (2 : ℝ) ^ L * (margXM p (x, m)).toReal / (margX p x).toReal ∧
      (p (x, y, m)).toReal / (margXY p (x, y)).toReal ≤
      (2 : ℝ) ^ L * (margYM p (y, m)).toReal / (margY p y).toReal := by
    simp only [mem_setTBraverman] at hT
    have hL' : 6 * (Mval + K * I) = L := by rw [hL, hM_eff]
    rw [hL', mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L), le_min_iff] at hT
    exact ⟨by simpa [mul_div_assoc] using hT.1, by simpa [mul_div_assoc] using hT.2⟩
  have hP1_le : bravP1 p x m ≤ (2 : ℝ) ^ L * bravP1B p y m := by
    have h2 := hT'.2
    rw [mul_div_assoc, ← hP1P2, ← bravP1B_mul_P2 hp y m hpos.2.2.2.1] at h2
    exact le_of_mul_le_mul_right (by linarith) hP2_pos
  have hP2_le : bravP2 p y m ≤ (2 : ℝ) ^ L * bravP2A p x m := by
    have h1 := hT'.1
    rw [mul_div_assoc, ← hP1P2, ← bravP1_mul_P2A hp x m hpos.2.2.1] at h1
    exact le_of_mul_le_mul_left (by linarith) hP1_pos
  have hcell_exact :
      (∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ projM c = m then (νCell c).toReal
        else 0) = (1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m) := by
    have hcell_and' : (∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ projM c = m
        then (νCell c).toReal else 0) =
        (1 / (M_pad : ℝ)) * min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) *
          min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m) := by
      convert hcell_and using 1
      exact Finset.sum_congr rfl fun c _ => by
        by_cases h : cellA x c = true ∧ cellB y c = true ∧ projM c = m <;> simp [h]
    rw [hcell_and', min_eq_left (le_min (bravP1_bounds p x m).2 hP1_le),
      min_eq_right (le_min (bravP2_bounds p y m).2 hP2_le)]; ring
  have hdisj : (∑ i : Fin N, ∑ s : Fin N → Cell,
      if (∀ j : Fin N, j.val < i.val → cellA x (s j) = false ∧ cellB y (s j) = false) ∧
          cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
      then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) ≤
      ∑ s : Fin N → Cell,
        if ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
          firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hex : ∃ i : Fin N,
        (∀ j : Fin N, j.val < i.val → cellA x (s j) = false ∧ cellB y (s j) = false) ∧
        cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
    · obtain ⟨i0, hi0_pre, hi0A, hi0B, hi0m⟩ := hex
      have hA0 : firstTrue N (fun j => cellA x (s j)) = some i0 :=
        (firstTrue_eq_some_iff N _ i0).mpr ⟨hi0A, fun j hj => (hi0_pre j hj).1⟩
      have hB0 : firstTrue N (fun j => cellB y (s j)) = some i0 :=
        (firstTrue_eq_some_iff N _ i0).mpr ⟨hi0B, fun j hj => (hi0_pre j hj).2⟩
      have hEX : ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
          firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m := ⟨i0, hA0, hB0, hi0m⟩
      simp only [hEX, ↓reduceIte]
      rw [Finset.sum_eq_single i0]
      · split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      · intro i' _ hi'
        split_ifs with h'
        · exfalso; apply hi'
          have hA' : firstTrue N (fun j => cellA x (s j)) = some i' :=
            (firstTrue_eq_some_iff N _ i').mpr ⟨h'.2.1, fun j hj => (h'.1 j hj).1⟩
          exact Option.some.inj (hA'.symm.trans hA0)
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · have h0 : (∑ i : Fin N, if (∀ j : Fin N, j.val < i.val →
          cellA x (s j) = false ∧ cellB y (s j) = false) ∧
          cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
          then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by split_ifs with h <;> [exact absurd ⟨i, h⟩ hex; rfl]
      rw [h0]; exact ite_nonneg ENNReal.toReal_nonneg le_rfl
  have hnone_lb : (1 - 2 * ((2 : ℝ) ^ L / (M_pad : ℝ))) ≤
      ∑ c : Cell, if cellA x c = false ∧ cellB y c = false then (νCell c).toReal else 0 := by
    have htot :
        (∑ c : Cell, if cellA x c = false ∧ cellB y c = false then (νCell c).toReal else 0) +
        (∑ c : Cell, if cellA x c = true ∨ cellB y c = true then (νCell c).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← PMF.sum_toReal νCell]
      refine Finset.sum_congr rfl fun c _ => by cases cellA x c <;> cases cellB y c <;> simp
    have hor : (∑ c : Cell, if cellA x c = true ∨ cellB y c = true then (νCell c).toReal else 0) ≤
        (∑ c : Cell, if cellA x c = true then (νCell c).toReal else 0) +
        (∑ c : Cell, if cellB y c = true then (νCell c).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => by
        cases cellA x c <;> cases cellB y c <;> simp [ENNReal.toReal_nonneg]
    have hcellA_le' : (∑ c : Cell, if cellA x c = true then (νCell c).toReal else 0) ≤
        (2 : ℝ) ^ L / (M_pad : ℝ) := by
      convert hcellA_le using 1
      exact Finset.sum_congr rfl fun c _ => by by_cases h : cellA x c = true <;> simp [h]
    have hcellB_le' : (∑ c : Cell, if cellB y c = true then (νCell c).toReal else 0) ≤
        (2 : ℝ) ^ L / (M_pad : ℝ) := by
      convert hcellB_le using 1
      exact Finset.sum_congr rfl fun c _ => by by_cases h : cellB y c = true <;> simp [h]
    linarith [hcellA_le', hcellB_le']
  have h2L_le1 : 2 * ((2 : ℝ) ^ L / (M_pad : ℝ)) ≤ 1 := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ L ≤ (M_pad : ℝ) := by
      have hpow : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (16 * M_eff) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_add (by norm_num), Real.rpow_one] at hpow; linarith
    rw [mul_div_assoc', div_le_one (by exact_mod_cast hMpad_pos)]; exact h1
  have hc0_ub' : (N : ℝ) / (M_pad : ℝ) ≤ (2 : ℝ) ^ (-10 * M_eff) := by
    have hmul := mul_le_mul_of_nonneg_right hc0_ub (show (0 : ℝ) ≤ (2 : ℝ) ^ (-L) by positivity)
    rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add (by norm_num), hL,
      show -4 * M_eff + -(6 * M_eff) = -10 * M_eff by ring] at hmul
    exact hmul
  have hcoord_lb : ∀ i : Fin N,
      (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * ((1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m)) ≤
      ∑ s : Fin N → Cell,
        if (∀ j : Fin N, j.val < i.val → cellA x (s j) = false ∧ cellB y (s j) = false) ∧
            cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
        then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0 := fun i =>
    brav_coord_lb νCell (cellA x) (cellB y) projM i m hMpad_pos rfl hc0_ub' hL
      (mul_nonneg (bravP1_bounds p x m).1 (bravP2_bounds p y m).1) hnone_lb h2L_le1 hcell_exact
  calc
    ((N : ℝ) / (M_pad : ℝ)) * (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (p (x, y, m)).toReal
      = (margXY p (x, y)).toReal * ((N : ℝ) * ((1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) *
            ((1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m)))) := by
        rw [← bravP1_mul_P2 hp x y m]; ring
    _ ≤ (margXY p (x, y)).toReal *
          (∑ i : Fin N, ∑ s : Fin N → Cell,
            if (∀ j : Fin N, j.val < i.val → cellA x (s j) = false ∧ cellB y (s j) = false) ∧
                cellA x (s i) = true ∧ cellB y (s i) = true ∧ projM (s i) = m
            then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc
          _ = ∑ _i : Fin N, (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) *
                ((1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun i _ => hcoord_lb i
    _ ≤ (margXY p (x, y)).toReal *
          (∑ s : Fin N → Cell,
            if ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
              firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m
            then (PMF.pi (fun _ : Fin N => νCell) s).toReal else 0) :=
        mul_le_mul_of_nonneg_left hdisj ENNReal.toReal_nonneg
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun s _ => by
          by_cases h : ∃ i : Fin N, firstTrue N (fun j => cellA x (s j)) = some i ∧
            firstTrue N (fun j => cellB y (s j)) = some i ∧ projM (s i) = m <;> simp [h]

end SimBravermanDefs

@[simp] theorem firstTrue_zero (P : Fin 0 → Bool) : firstTrue 0 P = none := rfl

@[simp] theorem firstTrue_succ (N : ℕ) (P : Fin (N + 1) → Bool) :
    firstTrue (N + 1) P =
      if P 0 then some 0 else (firstTrue N (fun i => P i.succ)).map Fin.succ := rfl

end Papers.arxiv_2312_03076
