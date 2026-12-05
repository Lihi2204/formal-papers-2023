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
public import Papers.arxiv_2312_03076.MkProtocolDist
public import Papers.arxiv_2312_03076.YaoMinMax
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Protocol to Protocol-Distribution Bridges

This module bridges deterministic `Cslib.Communication.Protocol` trees (at `Type 0`) into
sequential `IsProtocolDist` objects suitable for Step 1 (`Step1.thm_construct_rect_dist`),
Step 2 (`SingleShot.thm_single_shot_marg_bound`), and Step 3 (`SimGeneral`, `SimExternal`,
`SimBoundedRound`, `SimBraverman`):

* `detProto_to_bitProtocolDist`: alternating single-bit protocol distribution of length
  `2 * d + 2` with `M j = Bool` for all `j > 0`, `ProtocolCommBound p (2 * d + 2)`, and
  `expectedCondAdv p f ≥ protoAdvDist (PMF.pure proto) μ f`.
* `detProto_to_roundProtocolDist`: `r`-round (`2 ≤ r`) protocol distribution with `M ⟨r, _⟩ = Bool`,
  `ProtocolCommBound p d` (via `leafIdx` injection into `Fin proto.leafCount`), and
  `expectedCondAdv p f ≥ protoAdvDist (PMF.pure proto) μ f`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section ProtocolBridges

/-! ### Unbounded-round bit-by-bit bridge (`detProto_to_bitProtocolDist`) -/

private def bitStepSubtree {X Y Z : Type} (proto : Protocol X Y Z) :
    (k : ℕ) → (Fin k → Bool) → Protocol X Y Z
  | 0, _ => proto
  | k + 1, bs =>
    let cur := bitStepSubtree proto k (fun j => bs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let b := bs ⟨k, Nat.lt_succ_self k⟩
    if (k + 1) % 2 = 1 then
      match cur with
      | .alice _ p₀ p₁ => cond b p₁ p₀
      | _ => cur
    else
      match cur with
      | .bob _ p₀ p₁ => cond b p₁ p₀
      | _ => cur

private def bitStepSendA {X Y Z : Type} (cur : Protocol X Y Z) (x : X) : Bool :=
  match cur with
  | .alice send _ _ => send x
  | _ => false

private def bitStepSendB {X Y Z : Type} (cur : Protocol X Y Z) (y : Y) : Bool :=
  match cur with
  | .bob send _ _ => send y
  | _ => false

private def bitExecBits {X Y Z : Type} (proto : Protocol X Y Z) (x : X) (y : Y) :
    (k : ℕ) → Fin k → Bool
  | 0, i => Fin.elim0 i
  | k + 1, i =>
    if hi : i.val < k then bitExecBits proto x y k ⟨i.val, hi⟩
    else
      let cur := bitStepSubtree proto k (bitExecBits proto x y k)
      if (k + 1) % 2 = 1 then bitStepSendA cur x else bitStepSendB cur y

private theorem bitStepSubtree_bitExecBits_run {X Y Z : Type} (proto : Protocol X Y Z)
    (x : X) (y : Y) :
    ∀ k : ℕ, (bitStepSubtree proto k (bitExecBits proto x y k)).run x y = proto.run x y := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    have hpre : (fun j : Fin k => bitExecBits proto x y (k + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
        bitExecBits proto x y k := funext fun j => by simp [bitExecBits, j.isLt]
    have hlast : bitExecBits proto x y (k + 1) ⟨k, Nat.lt_succ_self k⟩ =
        if (k + 1) % 2 = 1 then bitStepSendA (bitStepSubtree proto k (bitExecBits proto x y k)) x
        else bitStepSendB (bitStepSubtree proto k (bitExecBits proto x y k)) y := by
      simp [bitExecBits]
    simp only [bitStepSubtree, hpre, hlast]
    generalize hcur : bitStepSubtree proto k (bitExecBits proto x y k) = cur at ih ⊢
    split_ifs with hodd
    · cases cur with
      | output _ => exact ih
      | alice send p₀ p₁ => cases h : send x <;> simpa [bitStepSendA, Protocol.run_alice,
        h] using ih
      | bob _ _ _ => exact ih
    · cases cur with
      | output _ => exact ih
      | alice _ _ _ => exact ih
      | bob send p₀ p₁ => cases h : send y <;> simpa [bitStepSendB, Protocol.run_bob, h] using ih

private theorem bitStepSubtree_bitExecBits_depth {X Y Z : Type} (proto : Protocol X Y Z)
    (x : X) (y : Y) :
    ∀ t : ℕ, (bitStepSubtree proto (2 * t) (bitExecBits proto x y (2 * t))).depth ≤
      proto.depth - t := by
  intro t; induction t with
  | zero => simp [bitStepSubtree]
  | succ t ih =>
    have hstep1 : ∀ k, (bitStepSubtree proto (k + 1) (bitExecBits proto x y (k + 1))).depth ≤
        (bitStepSubtree proto k (bitExecBits proto x y k)).depth := fun k => by
      have hpre : (fun j : Fin k => bitExecBits proto x y (k + 1)
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = bitExecBits proto x y k :=
        funext fun j => by simp [bitExecBits, j.isLt]
      simp only [bitStepSubtree, hpre]
      generalize bitStepSubtree proto k (bitExecBits proto x y k) = cur
      split_ifs
      · cases cur with
        | output _ => exact le_rfl
        | alice _ p₀ p₁ =>
          cases bitExecBits proto x y (k + 1) ⟨k, Nat.lt_succ_self k⟩ <;>
            simp [Protocol.depth_alice] <;> omega
        | bob _ _ _ => exact le_rfl
      · cases cur with
        | output _ => exact le_rfl
        | alice _ _ _ => exact le_rfl
        | bob _ p₀ p₁ =>
          cases bitExecBits proto x y (k + 1) ⟨k, Nat.lt_succ_self k⟩ <;>
            simp [Protocol.depth_bob] <;> omega
    have hpre1 : (fun j : Fin (2 * t) => bitExecBits proto x y (2 * t + 1)
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = bitExecBits proto x y (2 * t) :=
      funext fun j => by simp [bitExecBits, j.isLt]
    have hpre2 : (fun j : Fin (2 * t + 1) => bitExecBits proto x y (2 * t + 1 + 1)
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = bitExecBits proto x y (2 * t + 1) :=
      funext fun j => by simp [bitExecBits, j.isLt]
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [h2]
    have hodd1 : (2 * t + 1) % 2 = 1 := by omega
    have heven2 : ¬((2 * t + 1 + 1) % 2 = 1) := by omega
    cases hcur : bitStepSubtree proto (2 * t) (bitExecBits proto x y (2 * t)) with
    | output z =>
      have h1 : (bitStepSubtree proto (2 * t + 1) (bitExecBits proto x y (2 * t + 1))).depth ≤
        0 := by
        simpa [hcur] using hstep1 (2 * t)
      have h2' := (hstep1 (2 * t + 1)).trans h1
      omega
    | alice send p₀ p₁ =>
      have hdrop1 : (bitStepSubtree proto (2 * t + 1)
          (bitExecBits proto x y (2 * t + 1))).depth + 1 ≤
          (Protocol.alice send p₀ p₁).depth := by
        simp only [bitStepSubtree, hpre1, hcur, hodd1, ↓reduceIte, Protocol.depth_alice]
        cases bitExecBits proto x y (2 * t + 1) ⟨2 * t, Nat.lt_succ_self _⟩ <;> simp
      have h2' := hstep1 (2 * t + 1)
      rw [hcur] at ih; omega
    | bob send p₀ p₁ =>
      have hstay : bitStepSubtree proto (2 * t + 1) (bitExecBits proto x y (2 * t + 1)) =
          Protocol.bob send p₀ p₁ := by
        simp only [bitStepSubtree, hpre1, hcur, hodd1, ↓reduceIte]
      have hdrop2 : (bitStepSubtree proto (2 * t + 1 + 1)
          (bitExecBits proto x y (2 * t + 1 + 1))).depth + 1 ≤
          (Protocol.bob send p₀ p₁).depth := by
        rw [bitStepSubtree, hpre2, hstay]
        simp only [heven2, ↓reduceIte, Protocol.depth_bob]
        cases bitExecBits proto x y (2 * t + 1 + 1) ⟨2 * t + 1, Nat.lt_succ_self _⟩ <;> simp
      rw [hcur] at ih; omega

/-- **Unbounded-round bridge (`detProto_to_bitProtocolDist`)**:
Any deterministic protocol `proto : Protocol X Y Bool` of depth at most `d` induces an explicit
alternating single-bit `IsProtocolDist` of length `C_p = 2 * d + 2` (`2 ≤ C_p`, `M j = Bool` for
all `j > 0`) with `margXY p = μ`, `ProtocolCommBound p (2 * d + 2)`, and
`protoAdvDist (PMF.pure proto) μ f ≤ expectedCondAdv p f`. -/
theorem detProto_to_bitProtocolDist {X Y : Type} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) (f : X → Y → Bool) (proto : Protocol X Y Bool)
    {d : ℕ} (hd : proto.depth ≤ d) :
    ∃ (M : Fin (2 * d + 2 + 1) → Type) (_ : ∀ j, Fintype (M j)) (_ : ∀ j, Nonempty (M j))
      (p : PMF (X × Y × Transcript M)),
      (∀ j : Fin (2 * d + 2 + 1), 1 < j.val → M j = Bool) ∧
      IsProtocolDist p ∧
      margXY p = μ ∧
      ProtocolCommBound p (2 * d + 2) ∧
      protoAdvDist (PMF.pure proto) μ f ≤ expectedCondAdv p f := by
  classical
  let C_p := 2 * d + 2
  let M : Fin (C_p + 1) → Type := fun j => if j.val = 0 then Unit else Bool
  have : ∀ j : Fin (C_p + 1), Fintype (M j) := fun j => by
    dsimp only [M]; split_ifs <;> infer_instance
  have : ∀ j : Fin (C_p + 1), Nonempty (M j) := fun j => by
    dsimp only [M]; split_ifs <;> infer_instance
  have hM_bool : ∀ j : Fin (C_p + 1), 0 < j.val → M j = Bool := fun j hj => by
    dsimp only [M]; simp [hj.ne']
  have hM0 : M 0 = Unit := by simp [M]
  let getBits : ∀ (i : Fin (C_p + 1)), 0 < i.val → PrefixLT M i → Fin (i.val - 1) → Bool :=
    fun i hi pre j =>
      cast (hM_bool ⟨j.val + 1, by have := i.isLt; have := j.isLt; omega⟩ (by dsimp; omega))
        (pre ⟨⟨j.val + 1, by have := i.isLt; have := j.isLt; omega⟩,
          by dsimp; have := j.isLt; omega⟩)
  let mkMsg : ∀ (i : Fin (C_p + 1)), 0 < i.val → Bool → M i :=
    fun i hi b => cast (hM_bool i hi).symm b
  let μ0 : PMF (M 0) := PMF.pure (cast hM0.symm ())
  let πA : (i : { i : Fin (C_p + 1) // 0 < i.val ∧ i.val % 2 = 1 }) →
      X → PrefixLT M i.1 → PMF (M i.1) := fun i x pre =>
    PMF.pure (mkMsg i.1 i.2.1 (bitStepSendA (bitStepSubtree proto (i.1.val - 1)
      (getBits i.1 i.2.1 pre)) x))
  let πB : (i : { i : Fin (C_p + 1) // 0 < i.val ∧ i.val % 2 = 0 }) →
      Y → PrefixLT M i.1 → PMF (M i.1) := fun i y pre =>
    PMF.pure (mkMsg i.1 i.2.1 (bitStepSendB (bitStepSubtree proto (i.1.val - 1)
      (getBits i.1 i.2.1 pre)) y))
  let p := mkProtocolDist μ μ0 πA πB
  refine ⟨M, ‹_›, ‹_›, p, fun j hj => hM_bool j (by omega),
    isProtocolDist_mkProtocolDist μ μ0 πA πB, margXY_mkProtocolDist μ μ0 πA πB, ?_, ?_⟩
  · refine ProtocolCommBound.of_card_le p ?_
    have hcard : ∀ i : { i : Fin (C_p + 1) // 0 < i.val }, Fintype.card (M i.1) = 2 := fun i => by
      have heq := hM_bool i.1 i.2
      have hcard_eq : Fintype.card (M i.1) = Fintype.card Bool :=
        Fintype.card_congr (Equiv.cast heq)
      simpa using hcard_eq
    simp_rw [hcard, Finset.prod_const, Finset.card_univ]
    have hcnt : Fintype.card { i : Fin (C_p + 1) // 0 < i.val } = C_p := by
      let e : { i : Fin (C_p + 1) // 0 < i.val } ≃ Fin C_p :=
        { toFun := fun i => ⟨i.1.val - 1, by have := i.1.isLt; have := i.2; omega⟩
          invFun := fun j => ⟨⟨j.val + 1, by omega⟩, by dsimp; omega⟩
          left_inv := fun ⟨⟨v, hv⟩, hpos⟩ => Subtype.ext (Fin.ext (by dsimp at hpos ⊢; omega))
          right_inv := fun ⟨v, hv⟩ => Fin.ext (by simp) }
      rw [Fintype.card_congr e, Fintype.card_fin]
    rw [hcnt]
  · let mBits : Transcript M → Fin (2 * d) → Bool := fun m j =>
      cast (hM_bool ⟨j.val + 1, by omega⟩ (by dsimp; omega)) (m ⟨j.val + 1, by omega⟩)
    let outM : Transcript M → Bool := fun m =>
      match bitStepSubtree proto (2 * d) (mBits m) with
      | .output b => b
      | _ => false
    have hsupp_eq : ∀ x y m, (p (x, y, m)).toReal ≠ 0 → proto.run x y = outM m := by
      intro x y m hp_ne
      rw [mkProtocolDist_apply] at hp_ne
      have hfac_ne : ∀ i : { i : Fin (C_p + 1) // 0 < i.val },
          (if hodd : i.1.val % 2 = 1 then
            (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else
            (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) ≠ 0 := fun i hi0 =>
        hp_ne (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero])
      have hbits : ∀ (k : ℕ) (hk : k ≤ 2 * d) (j : Fin k),
          cast (hM_bool ⟨j.val + 1, by omega⟩ (by dsimp; omega)) (m ⟨j.val + 1, by omega⟩) =
            bitExecBits proto x y k j := by
        intro k; induction k with
        | zero => intro _ j; exact Fin.elim0 j
        | succ k ih =>
          intro hk j
          by_cases hjk : j.val < k
          · simpa [bitExecBits, hjk] using ih (by omega) ⟨j.val, hjk⟩
          · have hj_fin : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            subst hj_fin
            let ik : { i : Fin (C_p + 1) // 0 < i.val } := ⟨⟨k + 1, by omega⟩, by dsimp; omega⟩
            have hne := hfac_ne ik
            have hget : getBits ik.1 ik.2 (prefixLT m ik.1) = bitExecBits proto x y k :=
              funext fun u => by simpa [getBits, prefixLT_apply, ik] using ih (by omega) u
            simp only [bitExecBits, lt_self_iff_false, ↓reduceDIte]
            by_cases hodd : (k + 1) % 2 = 1
            · have hodd' : ik.1.val % 2 = 1 := hodd
              simp only [hodd', ↓reduceDIte, πA] at hne
              have hm_eq : m ik.1 = mkMsg ik.1 ik.2
                  (bitStepSendA (bitStepSubtree proto k (bitExecBits proto x y k)) x) := by
                by_contra hne_m
                apply hne
                have heq_sub : bitStepSubtree proto (ik.1.val - 1) (getBits ik.1 ik.2
                    (prefixLT m ik.1)) = bitStepSubtree proto k (bitExecBits proto x y k) := by
                  rw [hget]; rfl
                rw [heq_sub, PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
              simp only [hodd, ↓reduceIte]
              simpa [ik, mkMsg] using congrArg (cast (hM_bool ik.1 ik.2)) hm_eq
            · have hodd' : ¬(ik.1.val % 2 = 1) := hodd
              simp only [hodd', ↓reduceDIte, πB] at hne
              have hm_eq : m ik.1 = mkMsg ik.1 ik.2
                  (bitStepSendB (bitStepSubtree proto k (bitExecBits proto x y k)) y) := by
                by_contra hne_m
                apply hne
                have heq_sub : bitStepSubtree proto (ik.1.val - 1) (getBits ik.1 ik.2
                    (prefixLT m ik.1)) = bitStepSubtree proto k (bitExecBits proto x y k) := by
                  rw [hget]; rfl
                rw [heq_sub, PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
              simp only [hodd, ↓reduceIte]
              simpa [ik, mkMsg] using congrArg (cast (hM_bool ik.1 ik.2)) hm_eq
      have hmBits : mBits m = bitExecBits proto x y (2 * d) :=
        funext fun j => hbits (2 * d) le_rfl j
      have hdep := bitStepSubtree_bitExecBits_depth proto x y d
      have hrun := bitStepSubtree_bitExecBits_run proto x y (2 * d)
      dsimp only [outM]
      rw [hmBits]
      cases hsub : bitStepSubtree proto (2 * d) (bitExecBits proto x y (2 * d)) with
      | output b => rw [hsub] at hrun; exact hrun.symm
      | alice _ _ _ => rw [hsub, Protocol.depth_alice] at hdep; omega
      | bob _ _ _ => rw [hsub, Protocol.depth_bob] at hdep; omega
    rw [protoAdvDist_pure, Fintype.sum_prod_type]
    have hrew : (∑ x : X, ∑ y : Y, (μ (x, y)).toReal * boolSign (xor (proto.run x y) (f x y))) =
        ∑ m : Transcript M, boolSign (outM m) * ((margM p m).toReal * condAdv p f m) := by
      have h1 : ∀ x y, (μ (x, y)).toReal * boolSign (xor (proto.run x y) (f x y)) =
          ∑ m : Transcript M, (p (x, y, m)).toReal * (boolSign (outM m) * boolSign (f x y)) := by
        intro x y
        rw [← margXY_mkProtocolDist μ μ0 πA πB, margXY_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hp0 : (p (x, y, m)).toReal = 0
        · dsimp only [p] at hp0; rw [hp0, zero_mul, zero_mul]
        · rw [hsupp_eq x y m hp0, boolSign_xor]
      simp_rw [h1]
      trans ∑ x : X, ∑ m : Transcript M, ∑ y : Y,
          (p (x, y, m)).toReal * (boolSign (outM m) * boolSign (f x y))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      by_cases hm0 : (margM p m).toReal = 0
      · have hp0 : ∀ x y, (p (x, y, m)).toReal = 0 := fun x y => by
          have hle : (p (x, y, m)).toReal ≤ (margM p m).toReal := by
            rw [margM_apply_toReal]
            exact (Finset.single_le_sum (f := fun b : Y => (p (x, b, m)).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)).trans
              (Finset.single_le_sum (f := fun a : X => ∑ b : Y, (p (a, b, m)).toReal)
                (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                (Finset.mem_univ x))
          linarith [ENNReal.toReal_nonneg (a := p (x, y, m))]
        simp [hm0, hp0]
      · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        field_simp [hm0]
    rw [hrew]
    simp_rw [expectedCondAdv_eq_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc
      boolSign (outM m) * ((margM p m).toReal * condAdv p f m)
        ≤ |boolSign (outM m) * ((margM p m).toReal * condAdv p f m)| := le_abs_self _
      _ = (margM p m).toReal * |condAdv p f m| := by
        rw [abs_mul, abs_boolSign, one_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-! ### Bounded-round bridge (`detProto_to_roundProtocolDist`, `2 ≤ r`) -/

private def leafIdx {X Y Z : Type} : (p : Protocol X Y Z) → X → Y → Fin p.leafCount
  | .output _, _, _ => ⟨0, by simp⟩
  | .alice send p₀ p₁, x, y =>
    if send x then ⟨p₀.leafCount + (leafIdx p₁ x y).val, by simp [Protocol.leafCount_alice]⟩
    else ⟨(leafIdx p₀ x y).val, by
      have := (leafIdx p₀ x y).isLt; simp [Protocol.leafCount_alice]; omega⟩
  | .bob send p₀ p₁, x, y =>
    if send y then ⟨p₀.leafCount + (leafIdx p₁ x y).val, by simp [Protocol.leafCount_bob]⟩
    else ⟨(leafIdx p₀ x y).val, by
      have := (leafIdx p₀ x y).isLt; simp [Protocol.leafCount_bob]; omega⟩

private def aliceRun {X Y Z : Type} : Protocol X Y Z → X → List Bool × Protocol X Y Z
  | .alice send p₀ p₁, x =>
    if send x then
      let res := aliceRun p₁ x
      (true :: res.1, res.2)
    else
      let res := aliceRun p₀ x
      (false :: res.1, res.2)
  | p, _ => ([], p)

private def bobRun {X Y Z : Type} : Protocol X Y Z → Y → List Bool × Protocol X Y Z
  | .bob send p₀ p₁, y =>
    if send y then
      let res := bobRun p₁ y
      (true :: res.1, res.2)
    else
      let res := bobRun p₀ y
      (false :: res.1, res.2)
  | p, _ => ([], p)

private def followAlice {X Y Z : Type} : Protocol X Y Z → List Bool → Protocol X Y Z
  | .alice _ p₀ p₁, b :: bs => if b then followAlice p₁ bs else followAlice p₀ bs
  | p, _ => p

private def followBob {X Y Z : Type} : Protocol X Y Z → List Bool → Protocol X Y Z
  | .bob _ p₀ p₁, b :: bs => if b then followBob p₁ bs else followBob p₀ bs
  | p, _ => p

private theorem followAlice_aliceRun {X Y Z : Type} (p : Protocol X Y Z) (x : X) :
    followAlice p (aliceRun p x).1 = (aliceRun p x).2 := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceRun]
    cases send x <;> simp [followAlice, ih₀, ih₁]
  | bob _ _ _ => rfl

private theorem followBob_bobRun {X Y Z : Type} (p : Protocol X Y Z) (y : Y) :
    followBob p (bobRun p y).1 = (bobRun p y).2 := by
  induction p with
  | output _ => rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [bobRun]
    cases send y <;> simp [followBob, ih₀, ih₁]
  | alice _ _ _ => rfl

private theorem aliceRun_len_le_depth {X Y Z : Type} (p : Protocol X Y Z) (x : X) :
    (aliceRun p x).1.length ≤ p.depth := by
  induction p with
  | output _ => simp [aliceRun]
  | bob _ _ _ => simp [aliceRun]
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceRun, Protocol.depth_alice]
    cases send x <;> simp <;> omega

private theorem bobRun_len_le_depth {X Y Z : Type} (p : Protocol X Y Z) (y : Y) :
    (bobRun p y).1.length ≤ p.depth := by
  induction p with
  | output _ => simp [bobRun]
  | alice _ _ _ => simp [bobRun]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [bobRun, Protocol.depth_bob]
    cases send y <;> simp <;> omega

private theorem aliceRun_depth_le {X Y Z : Type} (p : Protocol X Y Z) (x : X) :
    (aliceRun p x).2.depth ≤ p.depth := by
  induction p with
  | output _ => exact le_rfl
  | bob _ _ _ => exact le_rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceRun, Protocol.depth_alice]
    cases send x <;> simp <;> omega

private theorem bobRun_depth_le {X Y Z : Type} (p : Protocol X Y Z) (y : Y) :
    (bobRun p y).2.depth ≤ p.depth := by
  induction p with
  | output _ => exact le_rfl
  | alice _ _ _ => exact le_rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [bobRun, Protocol.depth_bob]
    cases send y <;> simp <;> omega

private theorem aliceRun_run {X Y Z : Type} (p : Protocol X Y Z) (x : X) (y : Y) :
    (aliceRun p x).2.run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | bob _ _ _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceRun, Protocol.run_alice]
    cases send x <;> simp [ih₀, ih₁]

private theorem bobRun_run {X Y Z : Type} (p : Protocol X Y Z) (x : X) (y : Y) :
    (bobRun p y).2.run x y = p.run x y := by
  induction p with
  | output _ => rfl
  | alice _ _ _ => rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [bobRun, Protocol.run_bob]
    cases send y <;> simp [ih₀, ih₁]

private theorem aliceRun_rounds {X Y Z : Type} (p : Protocol X Y Z) (x : X) :
    (∀ s p₀ p₁, (aliceRun p x).2 ≠ Protocol.alice s p₀ p₁) ∧
    protocolRoundsAux (some false) (aliceRun p x).2 ≤ protocolRoundsAux (some false) p := by
  induction p with
  | output _ => exact ⟨fun _ _ _ h => (by cases h), le_rfl⟩
  | bob _ _ _ => exact ⟨fun _ _ _ h => (by cases h), le_rfl⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [aliceRun, protocolRoundsAux_alice_false]
    cases send x with
    | false => exact ⟨ih₀.1, ih₀.2.trans (le_max_left _ _)⟩
    | true => exact ⟨ih₁.1, ih₁.2.trans (le_max_right _ _)⟩

private theorem bobRun_rounds {X Y Z : Type} (p : Protocol X Y Z) (y : Y) :
    (∀ s p₀ p₁, (bobRun p y).2 ≠ Protocol.bob s p₀ p₁) ∧
    protocolRoundsAux (some true) (bobRun p y).2 ≤ protocolRoundsAux (some true) p := by
  induction p with
  | output _ => exact ⟨fun _ _ _ h => (by cases h), le_rfl⟩
  | alice _ _ _ => exact ⟨fun _ _ _ h => (by cases h), le_rfl⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [bobRun, protocolRoundsAux_bob_true]
    cases send y with
    | false => exact ⟨ih₀.1, ih₀.2.trans (le_max_left _ _)⟩
    | true => exact ⟨ih₁.1, ih₁.2.trans (le_max_right _ _)⟩

private theorem aliceRun_rounds_from_bob {X Y Z : Type} (p : Protocol X Y Z) (x : X)
    (hnb : ∀ s p₀ p₁, p ≠ Protocol.bob s p₀ p₁) :
    protocolRoundsAux (some false) (aliceRun p x).2 + 1 ≤
      protocolRoundsAux (some true) p ∨ (aliceRun p x).2.depth = 0 := by
  cases p with
  | output _ => right; simp [aliceRun]
  | bob s p₀ p₁ => exact absurd rfl (hnb s p₀ p₁)
  | alice send p₀ p₁ =>
    left
    have h1 := (aliceRun_rounds (Protocol.alice send p₀ p₁) x).2
    simp only [protocolRoundsAux_alice_false, protocolRoundsAux_alice_true] at h1 ⊢
    omega

private theorem bobRun_rounds_from_alice {X Y Z : Type} (p : Protocol X Y Z) (y : Y)
    (hna : ∀ s p₀ p₁, p ≠ Protocol.alice s p₀ p₁) :
    protocolRoundsAux (some true) (bobRun p y).2 + 1 ≤
      protocolRoundsAux (some false) p ∨ (bobRun p y).2.depth = 0 := by
  cases p with
  | output _ => right; simp [bobRun]
  | alice s p₀ p₁ => exact absurd rfl (hna s p₀ p₁)
  | bob send p₀ p₁ =>
    left
    have h1 := (bobRun_rounds (Protocol.bob send p₀ p₁) y).2
    simp only [protocolRoundsAux_bob_false, protocolRoundsAux_bob_true] at h1 ⊢
    omega

private theorem run_indep_y_of_rounds_zero {X Y Z : Type} (p : Protocol X Y Z)
    (h0 : protocolRoundsAux (some false) p = 0) (x : X) (y₁ y₂ : Y) :
    p.run x y₁ = p.run x y₂ := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolRoundsAux_alice_false] at h0
    simp only [Protocol.run_alice]
    cases send x
    · exact ih₀ (by omega)
    · exact ih₁ (by omega)
  | bob _ _ _ => simp  at h0

private theorem run_indep_x_of_rounds_zero {X Y Z : Type} (p : Protocol X Y Z)
    (h0 : protocolRoundsAux (some true) p = 0) (x₁ x₂ : X) (y : Y) :
    p.run x₁ y = p.run x₂ y := by
  induction p with
  | output _ => rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolRoundsAux_bob_true] at h0
    simp only [Protocol.run_bob]
    cases send y
    · exact ih₀ (by omega)
    · exact ih₁ (by omega)
  | alice _ _ _ => simp  at h0

private theorem leafIdx_eq_imp_run {X Y Z : Type} (p : Protocol X Y Z)
    (x₁ x₂ : X) (y₁ y₂ : Y) (h : leafIdx p x₁ y₁ = leafIdx p x₂ y₂) :
    p.run x₁ y₁ = p.run x₂ y₂ := by
  induction p with
  | output _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hv := congrArg Fin.val h
    simp only [leafIdx] at hv
    cases hs1 : send x₁ <;> cases hs2 : send x₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk,
        Nat.add_left_cancel_iff] at hv
    · simp only [Protocol.run_alice, hs1, hs2]; exact ih₀ (Fin.ext hv)
    · have := (leafIdx p₀ x₁ y₁).isLt; omega
    · have := (leafIdx p₀ x₂ y₂).isLt; omega
    · simp only [Protocol.run_alice, hs1, hs2]; exact ih₁ (Fin.ext hv)
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hv := congrArg Fin.val h
    simp only [leafIdx] at hv
    cases hs1 : send y₁ <;> cases hs2 : send y₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk,
        Nat.add_left_cancel_iff] at hv
    · simp only [Protocol.run_bob, hs1, hs2]; exact ih₀ (Fin.ext hv)
    · have := (leafIdx p₀ x₁ y₁).isLt; omega
    · have := (leafIdx p₀ x₂ y₂).isLt; omega
    · simp only [Protocol.run_bob, hs1, hs2]; exact ih₁ (Fin.ext hv)

private theorem leafIdx_eq_imp_aliceRun {X Y Z : Type} (p : Protocol X Y Z)
    (x₁ x₂ : X) (y₁ y₂ : Y) (h : leafIdx p x₁ y₁ = leafIdx p x₂ y₂) :
    (aliceRun p x₁).1 = (aliceRun p x₂).1 ∧
    ∃ _heq : (aliceRun p x₁).2 = (aliceRun p x₂).2,
      (leafIdx (aliceRun p x₁).2 x₁ y₁).val = (leafIdx (aliceRun p x₂).2 x₂ y₂).val := by
  induction p with
  | output _ => exact ⟨rfl, rfl, congrArg Fin.val h⟩
  | bob _ _ _ => exact ⟨rfl, rfl, congrArg Fin.val h⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    have hv := congrArg Fin.val h
    simp only [leafIdx] at hv
    have hvc : ∀ {a b : Protocol X Y Z} (u : X) (v : Y), a = b →
        (leafIdx a u v).val = (leafIdx b u v).val := by rintro _ _ _ _ rfl; rfl
    cases hs1 : send x₁ <;> cases hs2 : send x₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk,
        Nat.add_left_cancel_iff] at hv
    · obtain ⟨hl, hs, hi⟩ := ih₀ (Fin.ext hv)
      have h1 : (aliceRun (Protocol.alice send p₀ p₁) x₁).2 = (aliceRun p₀ x₁).2 := by
        simp [aliceRun, hs1]
      have h2 : (aliceRun (Protocol.alice send p₀ p₁) x₂).2 = (aliceRun p₀ x₂).2 := by
        simp [aliceRun, hs2]
      exact ⟨by simp [aliceRun, hs1, hs2, hl], by simp [aliceRun, hs1, hs2, hs],
        (hvc x₁ y₁ h1).trans (hi.trans (hvc x₂ y₂ h2.symm))⟩
    · have := (leafIdx p₀ x₁ y₁).isLt; omega
    · have := (leafIdx p₀ x₂ y₂).isLt; omega
    · obtain ⟨hl, hs, hi⟩ := ih₁ (Fin.ext hv)
      have h1 : (aliceRun (Protocol.alice send p₀ p₁) x₁).2 = (aliceRun p₁ x₁).2 := by
        simp [aliceRun, hs1]
      have h2 : (aliceRun (Protocol.alice send p₀ p₁) x₂).2 = (aliceRun p₁ x₂).2 := by
        simp [aliceRun, hs2]
      exact ⟨by simp [aliceRun, hs1, hs2, hl], by simp [aliceRun, hs1, hs2, hs],
        (hvc x₁ y₁ h1).trans (hi.trans (hvc x₂ y₂ h2.symm))⟩

private theorem leafIdx_eq_imp_bobRun {X Y Z : Type} (p : Protocol X Y Z)
    (x₁ x₂ : X) (y₁ y₂ : Y) (h : leafIdx p x₁ y₁ = leafIdx p x₂ y₂) :
    (bobRun p y₁).1 = (bobRun p y₂).1 ∧
    ∃ _heq : (bobRun p y₁).2 = (bobRun p y₂).2,
      (leafIdx (bobRun p y₁).2 x₁ y₁).val = (leafIdx (bobRun p y₂).2 x₂ y₂).val := by
  induction p with
  | output _ => exact ⟨rfl, rfl, congrArg Fin.val h⟩
  | alice _ _ _ => exact ⟨rfl, rfl, congrArg Fin.val h⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    have hv := congrArg Fin.val h
    simp only [leafIdx] at hv
    have hvc : ∀ {a b : Protocol X Y Z} (u : X) (v : Y), a = b →
        (leafIdx a u v).val = (leafIdx b u v).val := by rintro _ _ _ _ rfl; rfl
    cases hs1 : send y₁ <;> cases hs2 : send y₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk,
        Nat.add_left_cancel_iff] at hv
    · obtain ⟨hl, hs, hi⟩ := ih₀ (Fin.ext hv)
      have h1 : (bobRun (Protocol.bob send p₀ p₁) y₁).2 = (bobRun p₀ y₁).2 := by
        simp [bobRun, hs1]
      have h2 : (bobRun (Protocol.bob send p₀ p₁) y₂).2 = (bobRun p₀ y₂).2 := by
        simp [bobRun, hs2]
      exact ⟨by simp [bobRun, hs1, hs2, hl], by simp [bobRun, hs1, hs2, hs],
        (hvc x₁ y₁ h1).trans (hi.trans (hvc x₂ y₂ h2.symm))⟩
    · have := (leafIdx p₀ x₁ y₁).isLt; omega
    · have := (leafIdx p₀ x₂ y₂).isLt; omega
    · obtain ⟨hl, hs, hi⟩ := ih₁ (Fin.ext hv)
      have h1 : (bobRun (Protocol.bob send p₀ p₁) y₁).2 = (bobRun p₁ y₁).2 := by
        simp [bobRun, hs1]
      have h2 : (bobRun (Protocol.bob send p₀ p₁) y₂).2 = (bobRun p₁ y₂).2 := by
        simp [bobRun, hs2]
      exact ⟨by simp [bobRun, hs1, hs2, hl], by simp [bobRun, hs1, hs2, hs],
        (hvc x₁ y₁ h1).trans (hi.trans (hvc x₂ y₂ h2.symm))⟩

private abbrev BitBuf (d : ℕ) : Type := Σ len : Fin (d + 1), Fin len.val → Bool

private def listToBitBuf {d : ℕ} (l : List Bool) (hl : l.length ≤ d) : BitBuf d :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l.get ⟨i.val, i.isLt⟩⟩

private def bitBufToList {d : ℕ} (b : BitBuf d) : List Bool :=
  List.ofFn b.2

private theorem bitBufToList_listToBitBuf {d : ℕ} (l : List Bool) (hl : l.length ≤ d) :
    bitBufToList (listToBitBuf l hl) = l := by
  apply List.ext_getElem
  · simp [bitBufToList, listToBitBuf]
  · intro i h1 h2
    simp [bitBufToList, listToBitBuf]

private theorem listToBitBuf_congr {d : ℕ} {l₁ l₂ : List Bool}
    (h₁ : l₁.length ≤ d) (h₂ : l₂.length ≤ d) (heq : l₁ = l₂) :
    listToBitBuf l₁ h₁ = listToBitBuf l₂ h₂ := by
  subst heq; rfl

private def roundSubtree {X Y Z : Type} {d : ℕ} (proto : Protocol X Y Z) :
    (k : ℕ) → (Fin k → BitBuf d) → Protocol X Y Z
  | 0, _ => proto
  | k + 1, bs =>
    let cur := roundSubtree proto k (fun j => bs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let lst := bitBufToList (bs ⟨k, Nat.lt_succ_self k⟩)
    if (k + 1) % 2 = 1 then followAlice cur lst else followBob cur lst

private def roundExec {X Y Z : Type} {d : ℕ} (proto : Protocol X Y Z) (hd : proto.depth ≤ d)
    (x : X) (y : Y) : (k : ℕ) → { bs : Fin k → BitBuf d //
      (roundSubtree proto k bs).depth ≤ d }
  | 0 => ⟨Fin.elim0, hd⟩
  | k + 1 =>
    let prev := roundExec proto hd x y k
    let cur := roundSubtree proto k prev.1
    let cur_hd : cur.depth ≤ d := prev.2
    let msg : BitBuf d :=
      if (k + 1) % 2 = 1 then
        listToBitBuf (aliceRun cur x).1 ((aliceRun_len_le_depth cur x).trans cur_hd)
      else
        listToBitBuf (bobRun cur y).1 ((bobRun_len_le_depth cur y).trans cur_hd)
    let bs : Fin (k + 1) → BitBuf d := fun j =>
      if hj : j.val < k then prev.1 ⟨j.val, hj⟩ else msg
    ⟨bs, by
      have hpre : (fun j : Fin k => bs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = prev.1 :=
        funext fun j => by simp [bs, j.isLt]
      have hlast : bs ⟨k, Nat.lt_succ_self k⟩ = msg := by simp [bs]
      simp only [roundSubtree, hpre, hlast]
      split_ifs with hodd
      · simp only [msg, hodd, ↓reduceIte, bitBufToList_listToBitBuf]
        change (followAlice cur (aliceRun cur x).1).depth ≤ d
        rw [followAlice_aliceRun]
        exact (aliceRun_depth_le cur x).trans cur_hd
      · simp only [msg, hodd, ↓reduceIte, bitBufToList_listToBitBuf]
        change (followBob cur (bobRun cur y).1).depth ≤ d
        rw [followBob_bobRun]
        exact (bobRun_depth_le cur y).trans cur_hd⟩

private theorem roundExec_spec {X Y Z : Type} {d : ℕ} (proto : Protocol X Y Z)
    (hd : proto.depth ≤ d) (hnb : ∀ s p₀ p₁, proto ≠ Protocol.bob s p₀ p₁)
    (x : X) (y : Y) :
    ∀ k : ℕ,
      let sub := roundSubtree proto k (roundExec proto hd x y k).1
      sub.run x y = proto.run x y ∧
      (if k % 2 = 1 then
        (∀ s p₀ p₁, sub ≠ Protocol.alice s p₀ p₁) ∧
        protocolRoundsAux (some false) sub ≤ protocolRounds proto - k
       else
        (∀ s p₀ p₁, sub ≠ Protocol.bob s p₀ p₁) ∧
        protocolRoundsAux (some true) sub ≤ protocolRounds proto - k) := by
  intro k; induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, roundSubtree, Nat.sub_zero]
    refine ⟨hnb, ?_⟩
    cases proto with
    | output _ => simp [protocolRounds_eq_aux]
    | alice _ _ _ => simp [protocolRounds_eq_aux]
    | bob s p₀ p₁ => exact absurd rfl (hnb s p₀ p₁)
  | succ k ih =>
    rcases ih with ⟨hrun, hinv⟩
    set cur := roundSubtree proto k (roundExec proto hd x y k).1
    have hpre : (fun j : Fin k => (roundExec proto hd x y (k + 1)).1
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = (roundExec proto hd x y k).1 :=
      funext fun j => by simp [roundExec, j.isLt]
    have hstep : roundSubtree proto (k + 1) (roundExec proto hd x y (k + 1)).1 =
        if (k + 1) % 2 = 1 then (aliceRun cur x).2 else (bobRun cur y).2 := by
      simp only [roundSubtree, hpre]
      have hlast : (roundExec proto hd x y (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ =
          if (k + 1) % 2 = 1 then
            listToBitBuf (aliceRun cur x).1 ((aliceRun_len_le_depth cur x).trans
              (roundExec proto hd x y k).2)
          else
            listToBitBuf (bobRun cur y).1 ((bobRun_len_le_depth cur y).trans
              (roundExec proto hd x y k).2) := by
        simp [roundExec, cur]
      rw [hlast]
      by_cases hodd : (k + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, bitBufToList_listToBitBuf]
        change followAlice cur (aliceRun cur x).1 = (aliceRun cur x).2
        exact followAlice_aliceRun cur x
      · simp only [hodd, ↓reduceIte, bitBufToList_listToBitBuf]
        change followBob cur (bobRun cur y).1 = (bobRun cur y).2
        exact followBob_bobRun cur y
    rw [hstep]
    by_cases hodd : (k + 1) % 2 = 1
    · have hk_even : ¬(k % 2 = 1) := by omega
      simp only [hk_even, ↓reduceIte] at hinv
      simp only [hodd, ↓reduceIte]
      refine ⟨(aliceRun_run cur x y).trans hrun, (aliceRun_rounds cur x).1, ?_⟩
      rcases aliceRun_rounds_from_bob cur x hinv.1 with hdrop | hdep0
      · omega
      · cases ha : (aliceRun cur x).2 with
        | output _ => simp
        | alice _ _ _ => rw [ha, Protocol.depth_alice] at hdep0; omega
        | bob _ _ _ => rw [ha, Protocol.depth_bob] at hdep0; omega
    · have hk_odd : k % 2 = 1 := by omega
      simp only [hk_odd, ↓reduceIte] at hinv
      simp only [hodd, ↓reduceIte]
      refine ⟨(bobRun_run cur x y).trans hrun, (bobRun_rounds cur y).1, ?_⟩
      rcases bobRun_rounds_from_alice cur y hinv.1 with hdrop | hdep0
      · omega
      · cases hb : (bobRun cur y).2 with
        | output _ => simp
        | alice _ _ _ => rw [hb, Protocol.depth_alice] at hdep0; omega
        | bob _ _ _ => rw [hb, Protocol.depth_bob] at hdep0; omega

private theorem leafIdx_eq_imp_roundExec {X Y Z : Type} {d : ℕ} (proto : Protocol X Y Z)
    (hd : proto.depth ≤ d) (x₁ x₂ : X) (y₁ y₂ : Y)
    (h : leafIdx proto x₁ y₁ = leafIdx proto x₂ y₂) :
    ∀ k : ℕ,
      (roundExec proto hd x₁ y₁ k).1 = (roundExec proto hd x₂ y₂ k).1 ∧
      ∃ _heq : roundSubtree proto k (roundExec proto hd x₁ y₁ k).1 =
          roundSubtree proto k (roundExec proto hd x₂ y₂ k).1,
        (leafIdx (roundSubtree proto k (roundExec proto hd x₁ y₁ k).1) x₁ y₁).val =
          (leafIdx (roundSubtree proto k (roundExec proto hd x₂ y₂ k).1) x₂ y₂).val := by
  intro k; induction k with
  | zero => exact ⟨funext fun i => Fin.elim0 i, rfl, congrArg Fin.val h⟩
  | succ k ih =>
    obtain ⟨hbs, hsub_eq, hidx⟩ := ih
    set cur₁ := roundSubtree proto k (roundExec proto hd x₁ y₁ k).1
    set cur₂ := roundSubtree proto k (roundExec proto hd x₂ y₂ k).1
    have hval_congr : ∀ {p q : Protocol X Y Z}, p = q →
        (leafIdx p x₂ y₂).val = (leafIdx q x₂ y₂).val := by rintro _ _ rfl; rfl
    have hleaf_cur : leafIdx cur₁ x₁ y₁ = leafIdx cur₁ x₂ y₂ :=
      Fin.ext (hidx.trans (hval_congr hsub_eq.symm))
    by_cases hodd : (k + 1) % 2 = 1
    · obtain ⟨hl, hs, hi⟩ := leafIdx_eq_imp_aliceRun cur₁ x₁ x₂ y₁ y₂ hleaf_cur
      have hmsg_eq : (roundExec proto hd x₁ y₁ (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ =
          (roundExec proto hd x₂ y₂ (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ := by
        simp only [roundExec, hodd, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
        exact listToBitBuf_congr _ _ (by
          change (aliceRun cur₁ x₁).1 = (aliceRun cur₂ x₂).1
          rw [← hsub_eq]; exact hl)
      have hbs' : (roundExec proto hd x₁ y₁ (k + 1)).1 = (roundExec proto hd x₂ y₂ (k + 1)).1 := by
        funext j
        by_cases hj : j.val < k
        · simpa [roundExec, hj] using congrFun hbs ⟨j.val, hj⟩
        · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          subst hjk; exact hmsg_eq
      have hsub1 : roundSubtree proto (k + 1) (roundExec proto hd x₁ y₁ (k + 1)).1 =
          (aliceRun cur₁ x₁).2 := by
        simp [roundSubtree, roundExec, hodd, cur₁, bitBufToList_listToBitBuf, followAlice_aliceRun]
      have hsub2 : roundSubtree proto (k + 1) (roundExec proto hd x₂ y₂ (k + 1)).1 =
          (aliceRun cur₂ x₂).2 := by
        simp [roundSubtree, roundExec, hodd, cur₂, bitBufToList_listToBitBuf, followAlice_aliceRun]
      refine ⟨hbs', ?_, ?_⟩
      · rw [hsub1, hsub2, ← hsub_eq]; exact hs
      · rw [hsub1, hsub2]; exact hi.trans (hval_congr (by rw [← hsub_eq]))
    · obtain ⟨hl, hs, hi⟩ := leafIdx_eq_imp_bobRun cur₁ x₁ x₂ y₁ y₂ hleaf_cur
      have hmsg_eq : (roundExec proto hd x₁ y₁ (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ =
          (roundExec proto hd x₂ y₂ (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩ := by
        simp only [roundExec, hodd, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
        exact listToBitBuf_congr _ _ (by
          change (bobRun cur₁ y₁).1 = (bobRun cur₂ y₂).1
          rw [← hsub_eq]; exact hl)
      have hbs' : (roundExec proto hd x₁ y₁ (k + 1)).1 = (roundExec proto hd x₂ y₂ (k + 1)).1 := by
        funext j
        by_cases hj : j.val < k
        · simpa [roundExec, hj] using congrFun hbs ⟨j.val, hj⟩
        · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          subst hjk; exact hmsg_eq
      have hsub1 : roundSubtree proto (k + 1) (roundExec proto hd x₁ y₁ (k + 1)).1 =
          (bobRun cur₁ y₁).2 := by
        simp [roundSubtree, roundExec, hodd, cur₁, bitBufToList_listToBitBuf, followBob_bobRun]
      have hsub2 : roundSubtree proto (k + 1) (roundExec proto hd x₂ y₂ (k + 1)).1 =
          (bobRun cur₂ y₂).2 := by
        simp [roundSubtree, roundExec, hodd, cur₂, bitBufToList_listToBitBuf, followBob_bobRun]
      refine ⟨hbs', ?_, ?_⟩
      · rw [hsub1, hsub2, ← hsub_eq]; exact hs
      · rw [hsub1, hsub2]; exact hi.trans (hval_congr (by rw [← hsub_eq]))

/-- **Bounded-round bridge (`detProto_to_roundProtocolDist`, `2 ≤ r`)**:
Any deterministic protocol `proto : Protocol X Y Bool` of depth at most `d`, at most `r` rounds
(`2 ≤ r`), and not starting with Bob induces an explicit `r`-round `IsProtocolDist` with
`M ⟨r, _⟩ = Bool`, `margXY p = μ`, `ProtocolCommBound p d`, and
`protoAdvDist (PMF.pure proto) μ f ≤ expectedCondAdv p f`. -/
theorem detProto_to_roundProtocolDist {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (μ : PMF (X × Y)) (f : X → Y → Bool)
    {r d : ℕ} (hr : 2 ≤ r) (proto : Protocol X Y Bool)
    (hd : proto.depth ≤ d) (hrounds : protocolRounds proto ≤ r)
    (hnb : ∀ s p₀ p₁, proto ≠ Protocol.bob s p₀ p₁) :
    ∃ (M : Fin (r + 1) → Type) (_ : ∀ j, Fintype (M j)) (_ : ∀ j, Nonempty (M j))
      (p : PMF (X × Y × Transcript M)),
      M ⟨r, Nat.lt_succ_self r⟩ = Bool ∧
      IsProtocolDist p ∧
      margXY p = μ ∧
      ProtocolCommBound p d ∧
      protoAdvDist (PMF.pure proto) μ f ≤ expectedCondAdv p f := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let M : Fin (r + 1) → Type := fun j =>
    if j.val = 0 then Unit else if j.val = r then Bool else BitBuf d
  have hM0 : M 0 = Unit := by simp [M]
  have hMr : M ⟨r, Nat.lt_succ_self r⟩ = Bool := by
    dsimp only [M]; simp [show r ≠ 0 by omega]
  have hMmid : ∀ j : Fin (r + 1), 0 < j.val → j.val < r → M j = BitBuf d := fun j h1 h2 => by
    dsimp only [M]; simp [Nat.ne_of_gt h1, Nat.ne_of_lt h2]
  have hMlast : ∀ j : Fin (r + 1), j.val = r → M j = Bool := fun j hj => by
    dsimp only [M]; simp [hj, show r ≠ 0 by omega]
  have : ∀ j : Fin (r + 1), Fintype (M j) := fun j => by
    dsimp only [M]; split_ifs <;> infer_instance
  have : ∀ j : Fin (r + 1), Nonempty (M j) := fun j => by
    dsimp only [M]
    split_ifs
    · exact ⟨()⟩
    · exact ⟨false⟩
    · exact ⟨⟨⟨0, Nat.zero_lt_succ d⟩, Fin.elim0⟩⟩
  let getBufs : ∀ (i : Fin (r + 1)), 0 < i.val → PrefixLT M i → Fin (i.val - 1) → BitBuf d :=
    fun i hi pre j =>
      cast (hMmid ⟨j.val + 1, by have := i.isLt; have := j.isLt; omega⟩ (by dsimp; omega)
          (by dsimp; have := i.isLt; have := j.isLt; omega))
        (pre ⟨⟨j.val + 1, by have := i.isLt; have := j.isLt; omega⟩,
          by dsimp; have := j.isLt; omega⟩)
  let mkBuf : ∀ (i : Fin (r + 1)), 0 < i.val → i.val < r → BitBuf d → M i :=
    fun i hi hlt b => cast (hMmid i hi hlt).symm b
  let mkBool : ∀ (i : Fin (r + 1)), i.val = r → Bool → M i :=
    fun i hir b => cast (hMlast i hir).symm b
  let emptyBuf : BitBuf d := ⟨⟨0, Nat.zero_lt_succ d⟩, Fin.elim0⟩
  let μ0 : PMF (M 0) := PMF.pure (cast hM0.symm ())
  let πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) →
      X → PrefixLT M i.1 → PMF (M i.1) := fun i x pre =>
    let cur := roundSubtree proto (i.1.val - 1) (getBufs i.1 i.2.1 pre)
    if hir : i.1.val = r then
      PMF.pure (mkBool i.1 hir (cur.run x y₀))
    else
      let l := (aliceRun cur x).1
      let b : BitBuf d := if hl : l.length ≤ d then listToBitBuf l hl else emptyBuf
      PMF.pure (mkBuf i.1 i.2.1 (by have := i.1.isLt; omega) b)
  let πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) →
      Y → PrefixLT M i.1 → PMF (M i.1) := fun i y pre =>
    let cur := roundSubtree proto (i.1.val - 1) (getBufs i.1 i.2.1 pre)
    if hir : i.1.val = r then
      PMF.pure (mkBool i.1 hir (cur.run x₀ y))
    else
      let l := (bobRun cur y).1
      let b : BitBuf d := if hl : l.length ≤ d then listToBitBuf l hl else emptyBuf
      PMF.pure (mkBuf i.1 i.2.1 (by have := i.1.isLt; omega) b)
  let p := mkProtocolDist μ μ0 πA πB
  let detM : X → Y → Transcript M := fun x y j =>
    if hj0 : j.val = 0 then cast (by dsimp [M]; simp [hj0]) ()
    else if hjr : j.val = r then mkBool j hjr (proto.run x y)
    else mkBuf j (by omega) (by have := j.isLt; omega)
      ((roundExec proto hd x y (r - 1)).1 ⟨j.val - 1, by have := j.isLt; omega⟩)
  have hsupp_det : ∀ x y m, (p (x, y, m)).toReal ≠ 0 → m = detM x y := by
    intro x y m hp_ne
    rw [mkProtocolDist_apply] at hp_ne
    have hμ0_ne : (μ0 (m 0)).toReal ≠ 0 := fun h0 => hp_ne (by simp [h0])
    have hfac_ne : ∀ i : { i : Fin (r + 1) // 0 < i.val },
        (if hodd : i.1.val % 2 = 1 then
          (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
        else
          (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) ≠ 0 := fun i hi0 =>
      hp_ne (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0, mul_zero])
    have hbufs : ∀ (k : ℕ) (hk : k ≤ r - 1) (j : Fin k),
        cast (hMmid ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)
            (by dsimp; have := j.isLt; omega))
          (m ⟨j.val + 1, by have := j.isLt; omega⟩) = (roundExec proto hd x y k).1 j := by
      intro k; induction k with
      | zero => intro _ j; exact Fin.elim0 j
      | succ k ih =>
        intro hk j
        by_cases hjk : j.val < k
        · simpa [roundExec, hjk] using ih (by omega) ⟨j.val, hjk⟩
        · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          subst hj_eq
          let ik : { i : Fin (r + 1) // 0 < i.val } := ⟨⟨k + 1, by omega⟩, by dsimp; omega⟩
          have hik_ne_r : ik.1.val ≠ r := by dsimp [ik]; omega
          have hget : getBufs ik.1 ik.2 (prefixLT m ik.1) = (roundExec proto hd x y k).1 :=
            funext fun u => by simpa [getBufs, prefixLT_apply, ik] using ih (by omega) u
          have hne := hfac_ne ik
          by_cases hodd : (k + 1) % 2 = 1
          · have hodd' : ik.1.val % 2 = 1 := hodd
            simp only [hodd', ↓reduceDIte, πA, hik_ne_r] at hne
            have hl_le : (aliceRun (roundSubtree proto k (roundExec proto hd x y k).1) x).1.length ≤
                d := (aliceRun_len_le_depth _ x).trans (roundExec proto hd x y k).2
            have hm_eq : m ik.1 = mkBuf ik.1 ik.2 (by dsimp [ik]; omega)
                (listToBitBuf (aliceRun (roundSubtree proto k (roundExec proto hd x y k).1) x).1
                  hl_le) := by
              by_contra hne_m
              apply hne
              have heq_sub : roundSubtree proto (ik.1.val - 1)
                  (getBufs ik.1 ik.2 (prefixLT m ik.1)) =
                  roundSubtree proto k (roundExec proto hd x y k).1 := by rw [hget]; rfl
              rw [heq_sub]; simp only [hl_le, ↓reduceDIte]
              rw [PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
            simp only [roundExec, hodd, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
            simpa [ik, mkBuf] using congrArg
              (cast (hMmid ik.1 ik.2 (by dsimp [ik]; omega))) hm_eq
          · have hodd' : ¬(ik.1.val % 2 = 1) := hodd
            simp only [hodd', ↓reduceDIte, πB, hik_ne_r] at hne
            have hl_le : (bobRun (roundSubtree proto k (roundExec proto hd x y k).1) y).1.length ≤
                d := (bobRun_len_le_depth _ y).trans (roundExec proto hd x y k).2
            have hm_eq : m ik.1 = mkBuf ik.1 ik.2 (by dsimp [ik]; omega)
                (listToBitBuf (bobRun (roundSubtree proto k (roundExec proto hd x y k).1) y).1
                  hl_le) := by
              by_contra hne_m
              apply hne
              have heq_sub : roundSubtree proto (ik.1.val - 1)
                  (getBufs ik.1 ik.2 (prefixLT m ik.1)) =
                  roundSubtree proto k (roundExec proto hd x y k).1 := by rw [hget]; rfl
              rw [heq_sub]; simp only [hl_le, ↓reduceDIte]
              rw [PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
            simp only [roundExec, hodd, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
            simpa [ik, mkBuf] using congrArg
              (cast (hMmid ik.1 ik.2 (by dsimp [ik]; omega))) hm_eq
    funext j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      have hm0 : m 0 = cast hM0.symm () := by
        by_contra hne
        exact hμ0_ne (by
          rw [show μ0 (m 0) = 0 from PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero])
      simpa [detM] using hm0
    · by_cases hjr : j.val = r
      · let ir : { i : Fin (r + 1) // 0 < i.val } := ⟨j, by omega⟩
        have hget : roundSubtree proto (j.val - 1) (getBufs ir.1 ir.2 (prefixLT m ir.1)) =
            roundSubtree proto (r - 1) (roundExec proto hd x y (r - 1)).1 := by
          have hj_eq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hjr
          subst hj_eq
          congr 1; funext u
          simpa [getBufs, prefixLT_apply, ir] using hbufs (r - 1) le_rfl u
        have hspec := roundExec_spec proto hd hnb x y (r - 1)
        have hne := hfac_ne ir
        set sub := roundSubtree proto (r - 1) (roundExec proto hd x y (r - 1)).1
        by_cases hodd : r % 2 = 1
        · have hrm1_even : ¬((r - 1) % 2 = 1) := by omega
          simp only [hrm1_even, ↓reduceIte] at hspec
          have hsub_r0 : protocolRoundsAux (some false) sub = 0 := by
            cases hsub_c : sub with
            | output _ => simp
            | bob s p₀ p₁ => exact absurd hsub_c (hspec.2.1 s p₀ p₁)
            | alice s p₀ p₁ =>
              have hle : protocolRoundsAux (some true) (Protocol.alice s p₀ p₁) ≤ 1 := by
                rw [← hsub_c]; exact hspec.2.2.trans (by omega)
              simp only [protocolRoundsAux_alice_false, protocolRoundsAux_alice_true] at hle ⊢
              omega
          have hrun_eq : sub.run x y₀ = proto.run x y :=
            (run_indep_y_of_rounds_zero sub hsub_r0 x y₀ y).trans hspec.1
          have hodd_j : ir.1.val % 2 = 1 := by dsimp [ir]; omega
          simp only [hodd_j, ↓reduceDIte, πA] at hne
          dsimp only [ir] at hne
          simp only [hjr, ↓reduceDIte] at hne
          have hm_r : m j = mkBool j hjr (sub.run x y₀) := by
            by_contra hne_m
            apply hne
            rw [hget, PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
          simpa [detM, hj0, show j ≠ 0 from fun h => hj0 (by simp [h]), hjr, hrun_eq] using hm_r
        · have hrm1_odd : (r - 1) % 2 = 1 := by omega
          simp only [hrm1_odd, ↓reduceIte] at hspec
          have hsub_r0 : protocolRoundsAux (some true) sub = 0 := by
            cases hsub_c : sub with
            | output _ => simp
            | alice s p₀ p₁ => exact absurd hsub_c (hspec.2.1 s p₀ p₁)
            | bob s p₀ p₁ =>
              have hle : protocolRoundsAux (some false) (Protocol.bob s p₀ p₁) ≤ 1 := by
                rw [← hsub_c]; exact hspec.2.2.trans (by omega)
              simp only [protocolRoundsAux_bob_false, protocolRoundsAux_bob_true] at hle ⊢
              omega
          have hrun_eq : sub.run x₀ y = proto.run x y :=
            (run_indep_x_of_rounds_zero sub hsub_r0 x₀ x y).trans hspec.1
          have hodd_j : ¬(ir.1.val % 2 = 1) := by dsimp [ir]; omega
          simp only [hodd_j, ↓reduceDIte, πB] at hne
          dsimp only [ir] at hne
          simp only [hjr, ↓reduceDIte] at hne
          have hm_r : m j = mkBool j hjr (sub.run x₀ y) := by
            by_contra hne_m
            apply hne
            rw [hget, PMF.pure_apply_of_ne _ _ hne_m, ENNReal.toReal_zero]
          simpa [detM, hj0, show j ≠ 0 from fun h => hj0 (by simp [h]), hjr, hrun_eq] using hm_r
      · have hj_lt : j.val - 1 < r - 1 := by have := j.isLt; omega
        have hb := hbufs (r - 1) le_rfl ⟨j.val - 1, hj_lt⟩
        have hfin : (⟨(j.val - 1) + 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp; omega)
        dsimp only [detM]
        simp only [hj0, hjr, ↓reduceDIte]
        rw [← hb]
        simp only [mkBuf]
        have hcast : ∀ {a b : Fin (r + 1)} (_hab : a = b) (ha1 : 0 < a.val) (ha2 : a.val < r)
            (hb1 : 0 < b.val) (hb2 : b.val < r),
            cast (hMmid b hb1 hb2).symm (cast (hMmid a ha1 ha2) (m a)) = m b := by
          rintro a _ rfl _ _ _ _; simp
        exact (hcast hfin (by dsimp; omega) (by dsimp; omega) (by omega)
          (by have := j.isLt; omega)).symm
  refine ⟨M, ‹_›, ‹_›, p, hMr, isProtocolDist_mkProtocolDist μ μ0 πA πB,
    margXY_mkProtocolDist μ μ0 πA πB, ?_, ?_⟩
  · intro m0
    let S := Finset.univ.filter fun m : Transcript M => m 0 = m0 ∧ (margM p m).toReal ≠ 0
    have hex_xy : ∀ m ∈ S, ∃ xy : X × Y, m = detM xy.1 xy.2 := fun m hm => by
      have hm_ne : (margM p m).toReal ≠ 0 := (Finset.mem_filter.mp hm).2.2
      rw [margM_apply_toReal] at hm_ne
      by_contra hall; push Not at hall
      exact hm_ne (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        by_contra hp_ne; exact hall (x, y) (hsupp_det x y m hp_ne))
    have hcard_le : S.card ≤ proto.leafCount := by
      have hsub : S ⊆ Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2) := fun m hm => by
        obtain ⟨xy, hxy⟩ := hex_xy m hm
        exact Finset.mem_image.mpr ⟨xy, Finset.mem_univ xy, hxy.symm⟩
      have himg_le : (Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2)).card ≤
          (Finset.univ.image (fun xy : X × Y => leafIdx proto xy.1 xy.2)).card := by
        let g : Fin proto.leafCount → Option (Transcript M) := fun idx =>
          if h : ∃ xy : X × Y, leafIdx proto xy.1 xy.2 = idx then
            some (detM (Classical.choose h).1 (Classical.choose h).2)
          else none
        have hdet_eq : ∀ xy₁ xy₂ : X × Y, leafIdx proto xy₁.1 xy₁.2 = leafIdx proto xy₂.1 xy₂.2 →
            detM xy₁.1 xy₁.2 = detM xy₂.1 xy₂.2 := fun xy₁ xy₂ hleaf => by
          have hrun := leafIdx_eq_imp_run proto xy₁.1 xy₂.1 xy₁.2 xy₂.2 hleaf
          have hre := (leafIdx_eq_imp_roundExec proto hd xy₁.1 xy₂.1 xy₁.2 xy₂.2 hleaf (r - 1)).1
          funext j
          dsimp only [detM]
          split_ifs
          · rfl
          · rw [hrun]
          · rw [hre]
        have hsub2 : (Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2)).image some ⊆
            (Finset.univ.image (fun xy : X × Y => leafIdx proto xy.1 xy.2)).image g := by
          intro o ho
          rcases Finset.mem_image.mp ho with ⟨m, hm, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨xy, _, rfl⟩
          refine Finset.mem_image.mpr ⟨leafIdx proto xy.1 xy.2,
            Finset.mem_image_of_mem _ (Finset.mem_univ xy), ?_⟩
          have hex : ∃ xy' : X × Y, leafIdx proto xy'.1 xy'.2 = leafIdx proto xy.1 xy.2 := ⟨xy, rfl⟩
          dsimp only [g]
          rw [dite_eq_left hex]
          exact congrArg some (hdet_eq _ xy (Classical.choose_spec hex))
        calc
          (Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2)).card
            = ((Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2)).image some).card :=
              (Finset.card_image_of_injective _ (Option.some_injective (Transcript M))).symm
          _ ≤ ((Finset.univ.image (fun xy : X × Y => leafIdx proto xy.1 xy.2)).image g).card :=
              Finset.card_le_card hsub2
          _ ≤ (Finset.univ.image (fun xy : X × Y => leafIdx proto xy.1 xy.2)).card :=
              Finset.card_image_le
      calc
        S.card ≤ (Finset.univ.image (fun xy : X × Y => detM xy.1 xy.2)).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.univ.image (fun xy : X × Y => leafIdx proto xy.1 xy.2)).card := himg_le
        _ ≤ (Finset.univ : Finset (Fin proto.leafCount)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = proto.leafCount := by simp
    have hS_eq : @Finset.filter _ (fun m => m 0 = m0 ∧ (margM p m).toReal ≠ 0)
        (Classical.decPred _) Finset.univ = S := by ext m; simp [S]
    rw [hS_eq]
    exact hcard_le.trans ((Protocol.leafCount_le_two_pow_depth proto).trans
      (Nat.pow_le_pow_right (by norm_num) hd))
  · let outM : Transcript M → Bool := fun m => cast hMr (m ⟨r, Nat.lt_succ_self r⟩)
    have hsupp_out : ∀ x y m, (p (x, y, m)).toReal ≠ 0 → proto.run x y = outM m :=
      fun x y m hp => by
      rw [hsupp_det x y m hp]
      dsimp only [outM, detM, mkBool]
      simp [show r ≠ 0 by omega]
    rw [protoAdvDist_pure, Fintype.sum_prod_type]
    have hrew : (∑ x : X, ∑ y : Y, (μ (x, y)).toReal * boolSign (xor (proto.run x y) (f x y))) =
        ∑ m : Transcript M, boolSign (outM m) * ((margM p m).toReal * condAdv p f m) := by
      have h1 : ∀ x y, (μ (x, y)).toReal * boolSign (xor (proto.run x y) (f x y)) =
          ∑ m : Transcript M, (p (x, y, m)).toReal * (boolSign (outM m) * boolSign (f x y)) := by
        intro x y
        rw [← margXY_mkProtocolDist μ μ0 πA πB, margXY_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hp0 : (p (x, y, m)).toReal = 0
        · dsimp only [p] at hp0; rw [hp0, zero_mul, zero_mul]
        · rw [hsupp_out x y m hp0, boolSign_xor]
      simp_rw [h1]
      trans ∑ x : X, ∑ m : Transcript M, ∑ y : Y,
          (p (x, y, m)).toReal * (boolSign (outM m) * boolSign (f x y))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      by_cases hm0 : (margM p m).toReal = 0
      · have hp0 : ∀ x y, (p (x, y, m)).toReal = 0 := fun x y => by
          have hle : (p (x, y, m)).toReal ≤ (margM p m).toReal := by
            rw [margM_apply_toReal]
            exact (Finset.single_le_sum (f := fun b : Y => (p (x, b, m)).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)).trans
              (Finset.single_le_sum (f := fun a : X => ∑ b : Y, (p (a, b, m)).toReal)
                (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                (Finset.mem_univ x))
          linarith [ENNReal.toReal_nonneg (a := p (x, y, m))]
        simp [hm0, hp0]
      · rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        field_simp [hm0]
    rw [hrew]
    simp_rw [expectedCondAdv_eq_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc
      boolSign (outM m) * ((margM p m).toReal * condAdv p f m)
        ≤ |boolSign (outM m) * ((margM p m).toReal * condAdv p f m)| := le_abs_self _
      _ = (margM p m).toReal * |condAdv p f m| := by
        rw [abs_mul, abs_boolSign, one_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

end ProtocolBridges

end Papers.arxiv_2312_03076
