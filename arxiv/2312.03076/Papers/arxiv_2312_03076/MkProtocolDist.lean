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
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Sequential Protocol-Distribution Constructor

This module provides the reusable sequential protocol-distribution constructor `mkProtocolDist`,
which builds a `PMF (X × Y × Transcript M)` from an input distribution, a public-coin distribution,
and per-round Alice/Bob conditional message PMFs, together with exact marginal and `IsProtocolDist`
lemmas.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Sequential protocol-distribution constructor `mkProtocolDist` -/

section MkProtocolDist

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Extend a partial transcript defined on `{j : Fin (r + 1) // j.val < k}` by one coordinate
`v : M ⟨k, hk⟩` to a partial transcript on `{j // j.val < k + 1}`. -/
private def extendPrefix {r : ℕ} {M : Fin (r + 1) → Type*} {k : ℕ} (hk : k < r + 1)
    (pre : ∀ j : { j : Fin (r + 1) // j.val < k }, M j.1) (v : M ⟨k, hk⟩) :
    ∀ j : { j : Fin (r + 1) // j.val < k + 1 }, M j.1 :=
  fun j => if h : j.1.val < k then pre ⟨j.1, h⟩ else
    (show j.1 = ⟨k, hk⟩ from Fin.ext (by have := j.2; dsimp only; omega)) ▸ v

/-- Recursively sample the first `k` coordinates (`0, 1, ..., k - 1`) of a transcript for fixed
`(x, y)` from public-coin distribution `μ0` and per-round conditional PMFs `πA`, `πB`. -/
private noncomputable def mkPrefixPMF {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 → PMF (M i.1))
    (x : X) (y : Y) : (k : ℕ) → (hk : k ≤ r + 1) →
      PMF (∀ j : { j : Fin (r + 1) // j.val < k }, M j.1)
  | 0, _ => PMF.pure (fun j => (Nat.not_lt_zero j.1.val j.2).elim)
  | 1, _ => μ0.map fun m0 j => (show j.1 = 0 from Fin.ext (Nat.lt_one_iff.mp j.2)) ▸ m0
  | k' + 2, hk =>
    let k := k' + 1
    let kFin : Fin (r + 1) := ⟨k, by omega⟩
    let prev := mkPrefixPMF μ0 πA πB x y k (by omega)
    prev.bind fun pre =>
      let step : PMF (M kFin) :=
        if hodd : k % 2 = 1 then
          πA ⟨kFin, by dsimp [kFin, k]; omega, by dsimp [kFin]; exact hodd⟩ x pre
        else πB ⟨kFin, by dsimp [kFin, k]; omega, by dsimp [kFin]; omega⟩ y pre
      step.map (extendPrefix (by omega) pre)

omit [Fintype X] [Fintype Y] in
private theorem mkPrefixPMF_apply {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 → PMF (M i.1))
    (x : X) (y : Y) (k : ℕ) (hk : k ≤ r + 1) (m : Transcript M) :
    (mkPrefixPMF μ0 πA πB x y k hk (fun j => m j.1)).toReal =
      if k = 0 then 1
      else (μ0 (m 0)).toReal *
        ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val < k },
          if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2.1, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else (πB ⟨i.1, i.2.1, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal := by
  classical
  induction k with
  | zero =>
    simp only [mkPrefixPMF, ↓reduceIte]
    have heq : (fun j : { j : Fin (r + 1) // j.val < 0 } => m j.1) =
        (fun j => (Nat.not_lt_zero j.1.val j.2).elim) :=
          funext fun j => (Nat.not_lt_zero _ j.2).elim
    rw [heq, PMF.pure_apply_self, ENNReal.toReal_one]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [mkPrefixPMF, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hempty : IsEmpty { i : Fin (r + 1) // 0 < i.val ∧ i.val < 1 } := ⟨fun i => by omega⟩
      rw [Finset.prod_eq_one (fun i _ => (hempty.false i).elim), mul_one]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (m 0)]
      · have heq : (fun j : { j : Fin (r + 1) // j.val < 1 } => m j.1) =
            (fun j => (show j.1 = 0 from Fin.ext (Nat.lt_one_iff.mp j.2)) ▸ m 0) := by
          funext j
          rcases j with ⟨j1, hj1⟩
          have h0 : j1 = 0 := Fin.ext (Nat.lt_one_iff.mp hj1)
          subst h0; rfl
        simp [heq]
      · intro v _ hv
        have hne : (fun j : { j : Fin (r + 1) // j.val < 1 } => m j.1) ≠
            (fun j => (show j.1 = 0 from Fin.ext (Nat.lt_one_iff.mp j.2)) ▸ v) := by
          intro h; apply hv; have := congrFun h ⟨0, Nat.zero_lt_one⟩; simpa using this.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k' =>
      set k := k' + 1
      have hk_pos : 0 < k := Nat.succ_pos k'
      let kFin : Fin (r + 1) := ⟨k, by omega⟩
      have hbind : (mkPrefixPMF μ0 πA πB x y (k + 1) hk (fun j => m j.1)) =
          mkPrefixPMF μ0 πA πB x y k (by omega) (fun j => m j.1) *
            (if hodd : k % 2 = 1 then
              πA ⟨kFin, by dsimp [kFin, k]; omega,
                by dsimp [kFin]; exact hodd⟩ x (prefixLT m kFin) (m kFin)
             else
              πB ⟨kFin, by dsimp [kFin, k]; omega,
                by dsimp [kFin]; omega⟩ y (prefixLT m kFin) (m kFin)) := by
        dsimp only [k]
        simp only [mkPrefixPMF, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (fun j : { j : Fin (r + 1) // j.val < k } => m j.1)]
        · congr 1
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (m kFin)]
          · have heq : (fun j : { j : Fin (r + 1) // j.val < k + 1 } => m j.1) =
                extendPrefix (by omega) (fun j => m j.1) (m kFin) := by
              funext j; unfold extendPrefix
              split_ifs with hj
              · rfl
              · have hjk : j.1 = kFin := Fin.ext (by have := j.2; dsimp [kFin]; omega)
                rcases j with ⟨j1, hj1⟩; dsimp only at hjk; subst hjk; rfl
            rw [← heq]
            split_ifs with hc hodd
            · rfl
            · rfl
            · exact absurd rfl hc
            · exact absurd rfl hc
          · intro v _ hv
            have hne : (fun j : { j : Fin (r + 1) // j.val < k + 1 } => m j.1) ≠
                extendPrefix (by omega) (fun j => m j.1) v := by
              intro h; apply hv
              have := congrFun h ⟨kFin, by dsimp [kFin]; omega⟩
              simp [extendPrefix, kFin] at this; exact this.symm
            split_ifs with hc hodd
            · exact absurd hc hne
            · exact absurd hc hne
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro pre _ hpre
          have hzero : ((if hodd : k % 2 = 1 then
              πA ⟨kFin, by dsimp [kFin, k]; omega, by dsimp [kFin]; exact hodd⟩ x pre
              else πB ⟨kFin, by dsimp [kFin, k]; omega, by dsimp [kFin]; omega⟩ y pre :
                PMF (M kFin)).map
              (extendPrefix (by omega) pre)) (fun j => m j.1) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hne : (fun j : { j : Fin (r + 1) // j.val < k + 1 } => m j.1) ≠
                extendPrefix (by omega) pre v := by
              intro h; apply hpre; funext j
              have := congrFun h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
              simpa [extendPrefix, j.2] using this.symm
            simp [hne]
          rw [hzero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hbind, ENNReal.toReal_mul, ih (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show k ≠ 0 by omega]
      rw [mul_assoc]
      congr 1
      let ek : { i : Fin (r + 1) // 0 < i.val ∧ i.val < k + 1 } :=
        ⟨kFin, by dsimp [kFin]; omega, by dsimp [kFin]; omega⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ek)]
      have hrest : (∏ i ∈ Finset.univ.erase ek,
          if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2.1, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else (πB ⟨i.1, i.2.1, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) =
          ∏ i : { i : Fin (r + 1) // 0 < i.val ∧ i.val < k },
            if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2.1, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
            else (πB ⟨i.1, i.2.1, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, i.2.1, by
            have hne : i ≠ ek := (Finset.mem_erase.mp hi).1
            have : i.1.val ≠ k := fun h => hne (Subtype.ext (Fin.ext h))
            have := i.2.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg
            (fun z : { i : Fin (r + 1) // 0 < i.val ∧ i.val < k } => z.1) h))
          (fun j _ => ⟨⟨j.1, j.2.1, Nat.lt_succ_of_lt j.2.2⟩,
            Finset.mem_erase.mpr ⟨by
              intro h
              have := congrArg (fun z => z.1.val) h
              dsimp [ek, kFin] at this; have := j.2.2; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hrest]; congr 1
      dsimp only [ek, kFin]
      split_ifs <;> rfl

/-- Construct a protocol distribution sequentially from input distribution `μ`, public-coin
distribution `μ0`, and per-round Alice/Bob conditional PMFs `πA`, `πB`. -/
noncomputable def mkProtocolDist {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 →
      PMF (M i.1)) :
    PMF (X × Y × Transcript M) :=
  μ.bind fun xy =>
    (mkPrefixPMF μ0 πA πB xy.1 xy.2 (r + 1) le_rfl).map fun full =>
      (xy.1, xy.2, fun j => full ⟨j, j.isLt⟩)

omit [Fintype X] [Fintype Y] in
theorem mkProtocolDist_apply [Finite X] [Finite Y] {r : ℕ} {M : Fin (r + 1) → Type*}
    [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 → PMF (M i.1))
    (x : X) (y : Y) (m : Transcript M) :
    (mkProtocolDist μ μ0 πA πB (x, y, m)).toReal =
      (μ (x, y)).toReal * (μ0 (m 0)).toReal *
        ∏ i : { i : Fin (r + 1) // 0 < i.val },
          if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
          else (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have h1 : mkProtocolDist μ μ0 πA πB (x, y, m) =
      μ (x, y) * mkPrefixPMF μ0 πA πB x y (r + 1) le_rfl (fun j => m j.1) := by
    simp only [mkProtocolDist, PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single (x, y)]
    · congr 1
      rw [PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single (fun j : { j : Fin (r + 1) // j.val < r + 1 } => m j.1)]
      · simp
      · intro full _ hfull
        have hne : (x, y, m) ≠ (x, y, fun j => full ⟨j, j.isLt⟩) := by
          intro h; apply hfull; simp only [Prod.mk.injEq, true_and] at h
          funext j; exact (congrFun h j.1).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro xy _ hxy
      have hzero : ((mkPrefixPMF μ0 πA πB xy.1 xy.2 (r + 1) le_rfl).map
          (fun full => (xy.1, xy.2, fun j => full ⟨j, j.isLt⟩))) (x, y, m) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun full _ => ?_
        have hne : (x, y, m) ≠ (xy.1, xy.2, fun j => full ⟨j, j.isLt⟩) := by
          intro h; apply hxy; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.symm h.2.1.symm
        simp [hne]
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, ENNReal.toReal_mul, mkPrefixPMF_apply]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ← mul_assoc]
  congr 1
  let e : { i : Fin (r + 1) // 0 < i.val } ≃ { i : Fin (r + 1) // 0 < i.val ∧ i.val < r + 1 } :=
    { toFun := fun i => ⟨i.1, i.2, i.1.isLt⟩
      invFun := fun i => ⟨i.1, i.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.prod_comp e _).symm

omit [Fintype X] [Fintype Y] in
theorem margXY_mkProtocolDist {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 →
      PMF (M i.1)) :
    margXY (mkProtocolDist μ μ0 πA πB) = μ := by
  have h1 : ∀ xy : X × Y,
      (mkPrefixPMF μ0 πA πB xy.1 xy.2 (r + 1) le_rfl).map (fun _ => xy) = PMF.pure xy :=
    fun _ => PMF.map_const _ _
  simp only [margXY_eq_map, mkProtocolDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp_rw [h1]
  exact PMF.bind_pure μ

omit [Fintype X] [Fintype Y] in
theorem margM0_mkProtocolDist {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 →
      PMF (M i.1)) :
    margM0 (mkProtocolDist μ μ0 πA πB) = μ0 := by
  classical
  have hpref0 : ∀ (x : X) (y : Y) (k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r + 1),
      (mkPrefixPMF μ0 πA πB x y k hkr).map
        (fun full => full ⟨(0 : Fin (r + 1)), by rw [Fin.val_zero]; omega⟩) = μ0 := by
    intro x y k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkr
      cases k with
      | zero =>
        simp only [mkPrefixPMF, PMF.map_comp, Function.comp_def]
        exact PMF.map_id μ0
      | succ k' =>
        simp only [mkPrefixPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
        have hstep : ∀ pre : ∀ j : { j : Fin (r + 1) // j.val < k' + 1 }, M j.1,
            ((if hodd : (k' + 1) % 2 = 1 then
              πA ⟨⟨k' + 1, by omega⟩, by dsimp; omega, by dsimp; exact hodd⟩ x pre
             else πB ⟨⟨k' + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩ y pre :
                PMF (M ⟨k' + 1, by omega⟩))).map
              (fun v => extendPrefix (by omega) pre v ⟨0, by rw [Fin.val_zero]; omega⟩) =
            PMF.pure (pre ⟨0, by rw [Fin.val_zero]; omega⟩) := fun pre => by
          have : (fun (v : M ⟨k' + 1, by omega⟩) =>
              extendPrefix (by omega) pre v ⟨0, by rw [Fin.val_zero]; omega⟩) =
              fun _ => pre ⟨0, by rw [Fin.val_zero]; omega⟩ := by
            funext v; simp [extendPrefix]
          rw [this]
          exact PMF.map_const _ _
        simp_rw [hstep]
        exact (PMF.bind_pure_comp
          (fun (a : ∀ j : { j : Fin (r + 1) // j.val < k' + 1 }, M j.1) =>
            a ⟨0, by rw [Fin.val_zero]; omega⟩) _).trans (ih (by omega) (by omega))
  simp only [margM0_eq_map, mkProtocolDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp_rw [hpref0 _ _ (r + 1) (Nat.succ_pos r) le_rfl]
  exact PMF.bind_const μ μ0

omit [Fintype X] [Fintype Y] in
/-- Exact prefix-marginal formula for `mkProtocolDist`. -/
private theorem margXYPrefixLE_mkProtocolDist [Finite X] [Finite Y] {r : ℕ}
    {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 → PMF (M i.1))
    (x : X) (y : Y) (k : ℕ) (hk : k < r + 1) (m : Transcript M) :
    (margXYPrefixLE (mkProtocolDist μ μ0 πA πB) ⟨k, hk⟩ (x, y, prefixLE m ⟨k, hk⟩)).toReal =
      (μ (x, y)).toReal * (mkPrefixPMF μ0 πA πB x y (k +
        1) (by omega) (fun j => m j.1)).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let p := mkProtocolDist μ μ0 πA πB
  have hproj : ∀ (n : ℕ) (hn : k + 1 ≤ n) (hnr : n ≤ r + 1),
      ((mkPrefixPMF μ0 πA πB x y n hnr).map
        (fun full (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩)) =
      (mkPrefixPMF μ0 πA πB x y (k + 1) (by omega)).map
        (fun full (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn hnr
      by_cases heq : n = k
      · subst heq; rfl
      · have hkn : k + 1 ≤ n := by omega
        have hstep : ∀ pre : ∀ j : { j : Fin (r + 1) // j.val < n }, M j.1,
            ((if hodd : n % 2 = 1 then
              πA ⟨⟨n, by omega⟩, by dsimp; omega, by dsimp; exact hodd⟩ x pre
             else πB ⟨⟨n, by omega⟩, by dsimp; omega, by dsimp; omega⟩ y pre :
                PMF (M ⟨n, by omega⟩))).map
              (fun v (j : { j : Fin (r + 1) // j.val ≤ k }) =>
                extendPrefix (by omega) pre v ⟨j.1, by have := j.2; omega⟩) =
            PMF.pure (fun (j : { j : Fin (r + 1) // j.val ≤ k }) =>
              pre ⟨j.1, by have := j.2; omega⟩) := fun pre => by
          have hconst : (fun (v : M ⟨n, by omega⟩) (j : { j : Fin (r + 1) // j.val ≤ k }) =>
              extendPrefix (by omega) pre v ⟨j.1, by have := j.2; omega⟩) =
              fun _ (j : { j : Fin (r + 1) // j.val ≤ k }) =>
                pre ⟨j.1, by have := j.2; omega⟩ := by
            funext v j
            have hlt : j.1.val < n := by have := j.2; omega
            simp [extendPrefix, hlt]
          rw [hconst]
          exact PMF.map_const _ _
        have hrew : (mkPrefixPMF μ0 πA πB x y (n + 1) hnr).map
            (fun full (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩) =
            (mkPrefixPMF μ0 πA πB x y n (by omega)).map
              (fun full (j : { j : Fin (r + 1) // j.val ≤ k }) =>
                full ⟨j.1, by have := j.2; omega⟩) := by
          cases n with
          | zero => omega
          | succ n' =>
            simp only [mkPrefixPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
            simp_rw [hstep]
            exact PMF.bind_pure_comp _ _
        rw [hrew, ih hkn (by omega)]
  have hmap_eq : margXYPrefixLE p ⟨k, hk⟩ (x, y, prefixLE m ⟨k, hk⟩) =
      μ (x, y) * mkPrefixPMF μ0 πA πB x y (k + 1) (by omega) (fun j => m j.1) := by
    simp only [p, margXYPrefixLE_eq_map, mkProtocolDist, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
    · congr 1
      have hp := congrFun (congrArg DFunLike.coe (hproj (r +
        1) (by omega) le_rfl)) (prefixLE m ⟨k, hk⟩)
      have hR : ((mkPrefixPMF μ0 πA πB x y (k + 1) (by omega)).map
          (fun full (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩))
          (prefixLE m ⟨k, hk⟩) =
          mkPrefixPMF μ0 πA πB x y (k + 1) (by omega) (fun j => m j.1) := by
        rw [PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single (fun (j : { j : Fin (r + 1) // j.val < k + 1 }) => m j.1)]
        · have heq : prefixLE m ⟨k, hk⟩ = fun (j : { j : Fin (r + 1) // j.val ≤ k }) => m j.1 := rfl
          simp only [heq, ↓reduceIte]
        · intro full _ hfull
          have hne : prefixLE m ⟨k, hk⟩ ≠
              fun (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩ := by
            intro h; apply hfull; funext j
            exact (congrFun h ⟨j.1, Nat.le_of_lt_succ j.2⟩).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hR, ← hp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun full _ => ?_
      have hiff : ((x, y, prefixLE m ⟨k, hk⟩) =
          (x, y, prefixLE (fun j => full ⟨j, j.isLt⟩) ⟨k, hk⟩)) ↔
          (prefixLE m ⟨k, hk⟩ =
            fun (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩) := by
        simp only [Prod.mk.injEq, true_and]; rfl
      by_cases h : prefixLE m ⟨k, hk⟩ =
          fun (j : { j : Fin (r + 1) // j.val ≤ k }) => full ⟨j.1, by have := j.2; omega⟩
      · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
    · intro xy _ hxy
      have h0 : ((mkPrefixPMF μ0 πA πB xy.1 xy.2 (r + 1) le_rfl).map
          (fun full => (xy.1, xy.2, prefixLE (fun j => full ⟨j, j.isLt⟩) ⟨k, hk⟩)))
          (x, y, prefixLE m ⟨k, hk⟩) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun full _ => ?_
        have hne : (x, y, prefixLE m ⟨k, hk⟩) ≠
            (xy.1, xy.2, prefixLE (fun j => full ⟨j, j.isLt⟩) ⟨k, hk⟩) := by
          intro h; apply hxy; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.symm h.2.1.symm
        simp [hne]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmap_eq, ENNReal.toReal_mul]

omit [Fintype X] [Fintype Y] in
/-- Exact round-`i` conditional probability for `mkProtocolDist` on its support. -/
theorem condMsgGivenXY_mkProtocolDist [Finite X] [Finite Y] {r : ℕ}
    {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 → PMF (M i.1))
    {x : X} {y : Y} {m : Transcript M}
    (hmem : (x, y, m) ∈ (mkProtocolDist μ μ0 πA πB).support)
    {i : Fin (r + 1)} (hi : 0 < i.val) :
    condMsgGivenXY (mkProtocolDist μ μ0 πA πB) i x y m =
      if hodd : i.val % 2 = 1 then (πA ⟨i, hi, hodd⟩ x (prefixLT m i) (m i)).toReal
      else (πB ⟨i, hi, by omega⟩ y (prefixLT m i) (m i)).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let p := mkProtocolDist μ μ0 πA πB
  have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
  have hlt_eq : (margXYPrefixLT p i (x, y, prefixLT m i)).toReal =
      (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x, y, prefixLE m ⟨i.val - 1, by omega⟩)).toReal := by
    rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
      tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : ((x, y, prefixLT m i) = (u.1, u.2.1, prefixLT u.2.2 i)) ↔
        ((x, y, prefixLE m ⟨i.val - 1, by omega⟩) =
          (u.1, u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩)) := by
      simp only [Prod.mk.injEq]; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, funext fun j => congrFun h3 ⟨j.1, by have := j.2; dsimp only at this; omega⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, funext fun j => congrFun h3 ⟨j.1, by have := j.2; dsimp only; omega⟩⟩
    by_cases h : (x, y, prefixLT m i) = (u.1, u.2.1, prefixLT u.2.2 i)
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hlt_pos : 0 < (margXYPrefixLT p i (x, y, prefixLT m i)).toReal := by
    rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
    exact lt_of_lt_of_le hp_pos ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
      (Finset.mem_univ (x, y, m))).trans' (by simp))
  simp_rw [condMsgGivenXY_eq_div]
  rw [show margXYPrefixLE p i (x, y, prefixLE m i) =
      margXYPrefixLE p ⟨i.val, i.isLt⟩ (x, y, prefixLE m ⟨i.val, i.isLt⟩) from rfl,
    margXYPrefixLE_mkProtocolDist μ μ0 πA πB x y i.val i.isLt m,
    hlt_eq, margXYPrefixLE_mkProtocolDist μ μ0 πA πB x y (i.val - 1) (by omega) m,
    mkPrefixPMF_apply, mkPrefixPMF_apply]
  have hne1 : i.val + 1 ≠ 0 := by omega
  have hne2 : i.val - 1 + 1 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte]
  let ei : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val + 1 } := ⟨i, hi, Nat.lt_succ_self _⟩
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ei)]
  have hrest : (∏ j ∈ Finset.univ.erase ei,
      if hodd' : j.1.val % 2 = 1 then (πA ⟨j.1, j.2.1, hodd'⟩ x (prefixLT m j.1) (m j.1)).toReal
      else (πB ⟨j.1, j.2.1, by omega⟩ y (prefixLT m j.1) (m j.1)).toReal) =
      ∏ j : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 },
        if hodd' : j.1.val % 2 = 1 then (πA ⟨j.1, j.2.1, hodd'⟩ x (prefixLT m j.1) (m j.1)).toReal
        else (πB ⟨j.1, j.2.1, by omega⟩ y (prefixLT m j.1) (m j.1)).toReal := by
    refine Finset.prod_bij (fun j hj => ⟨j.1, j.2.1, by
        have hne : j ≠ ei := (Finset.mem_erase.mp hj).1
        have : j.1.val ≠ i.val := fun h => hne (Subtype.ext (Fin.ext h))
        have := j.2.2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg
        (fun z : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 } => z.1) h))
      (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; omega⟩,
        Finset.mem_erase.mpr ⟨by
          intro h
          have := congrArg (fun z => z.1.val) h
          dsimp [ei] at this; have := j.2.2; omega,
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hrest]; simp only [← mul_assoc]
  rw [mul_div_cancel_left₀]
  · rw [hlt_eq, margXYPrefixLE_mkProtocolDist μ μ0 πA πB x y (i.val - 1) (by omega) m,
      mkPrefixPMF_apply] at hlt_pos
    simpa [hne2, ← mul_assoc] using hlt_pos.ne'

omit [Fintype X] [Fintype Y] in
/-- `mkProtocolDist` always produces a genuine protocol distribution (`IsProtocolDist`). -/
theorem isProtocolDist_mkProtocolDist [Finite X] [Finite Y] {r : ℕ} {M : Fin (r + 1) → Type*}
    [∀ j, Fintype (M j)]
    (μ : PMF (X × Y)) (μ0 : PMF (M 0))
    (πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) → X → PrefixLT M i.1 → PMF (M i.1))
    (πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) → Y → PrefixLT M i.1 →
      PMF (M i.1)) :
    IsProtocolDist (mkProtocolDist μ μ0 πA πB) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let p := mkProtocolDist μ μ0 πA πB
  have hprefix_marg := margXYPrefixLE_mkProtocolDist μ μ0 πA πB
  intro x y m
  rw [mkProtocolDist_apply, margXY_mkProtocolDist, margM0_mkProtocolDist]
  have hcondX : ∀ (i : Fin (r + 1)) (hi : 0 < i.val) (hodd : i.val % 2 = 1),
      0 < (margXPrefixLT p i (x, prefixLT m i)).toReal →
      condMsgGivenX p i x m = (πA ⟨i, hi, hodd⟩ x (prefixLT m i) (m i)).toReal := by
    intro i hi hodd hden_pos
    simp_rw [condMsgGivenX_eq_div]
    have hnum_eq : (margXPrefixLE p i (x, prefixLE m i)).toReal =
        (margXPrefixLT p i (x, prefixLT m i)).toReal * (πA ⟨i, hi,
          hodd⟩ x (prefixLT m i) (m i)).toReal := by
      -- Sum `hprefix_marg x y' i` over `y' : Y`!
      have hL : (margXPrefixLE p i (x, prefixLE m i)).toReal =
          ∑ y' : Y, (margXYPrefixLE p i (x, y', prefixLE m i)).toReal := by
        have hm1 : ∀ y', (margXYPrefixLE p i (x, y', prefixLE m i)).toReal =
            ∑ u : X × Y × Transcript M, if (x, y', prefixLE m i) =
              (u.1, u.2.1, prefixLE u.2.2 i) then (p u).toReal else 0 := fun y' => by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hm1]; rw [Finset.sum_comm, margXPrefixLE_eq_map, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : (x, prefixLE m i) = (u.1, prefixLE u.2.2 i)
        · rw [Finset.sum_eq_single u.2.1]
          · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          exact (Finset.sum_eq_zero fun y' _ => by
            have : (x, y', prefixLE m i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) :=
              fun h => hu (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
            simp [this]).symm
      have hR : (margXPrefixLT p i (x, prefixLT m i)).toReal =
          ∑ y' : Y, (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x, y', prefixLE m ⟨i.val -
            1, by omega⟩)).toReal := by
        have hm1 : ∀ y', (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x, y', prefixLE m ⟨i.val -
          1, by omega⟩)).toReal =
            ∑ u : X × Y × Transcript M, if (x, y', prefixLE m ⟨i.val - 1, by omega⟩) =
              (u.1, u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩) then (p u).toReal else 0 :=
                fun y' => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hm1]; rw [Finset.sum_comm, margXPrefixLT_eq_map, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, prefixLT m i) = (u.1, prefixLT u.2.2 i)) ↔
            ((x, prefixLE m ⟨i.val - 1, by omega⟩) =
              (u.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, funext fun j => congrFun h2 ⟨j.1, by have := j.2; dsimp only at this; omega⟩⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, funext fun j => congrFun h2 ⟨j.1, by have := j.2; dsimp only; omega⟩⟩
        by_cases hu : (x, prefixLT m i) = (u.1, prefixLT u.2.2 i)
        · rw [Finset.sum_eq_single u.2.1]
          · have h2 := hiff.mp hu
            simp only [hu, ↓reduceIte]; simp only [Prod.mk.injEq] at h2 ⊢; simp [h2.1, h2.2]
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          exact (Finset.sum_eq_zero fun y' _ => by
            have : (x, y', prefixLE m ⟨i.val - 1, by omega⟩) ≠
              (u.1, u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩) :=
              fun h => hu (hiff.mpr (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩))
            simp [this]).symm
      rw [hL, hR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have h1 := hprefix_marg x y' i.val i.isLt m
      have h2 := hprefix_marg x y' (i.val - 1) (by omega) m
      rw [h1, h2, mul_assoc]; congr 1
      rw [mkPrefixPMF_apply, mkPrefixPMF_apply]
      have hne1 : i.val + 1 ≠ 0 := by omega
      have hne2 : i.val - 1 + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      have hsub_add : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi
      rw [mul_assoc]
      congr 1
      let ei : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val + 1 } := ⟨i, hi, Nat.lt_succ_self _⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ei)]
      have hrest : (∏ j ∈ Finset.univ.erase ei,
          if hodd' : j.1.val % 2 = 1 then (πA ⟨j.1, j.2.1, hodd'⟩ x (prefixLT m j.1) (m j.1)).toReal
          else (πB ⟨j.1, j.2.1, by omega⟩ y' (prefixLT m j.1) (m j.1)).toReal) =
          ∏ j : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 },
            if hodd' : j.1.val % 2 =
              1 then (πA ⟨j.1, j.2.1, hodd'⟩ x (prefixLT m j.1) (m j.1)).toReal
            else (πB ⟨j.1, j.2.1, by omega⟩ y' (prefixLT m j.1) (m j.1)).toReal := by
        refine Finset.prod_bij (fun j hj => ⟨j.1, j.2.1, by
            have hne : j ≠ ei := (Finset.mem_erase.mp hj).1
            have : j.1.val ≠ i.val := fun h => hne (Subtype.ext (Fin.ext h))
            have := j.2.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg
            (fun z : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 } => z.1) h))
          (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; omega⟩,
            Finset.mem_erase.mpr ⟨by
              intro h
              have := congrArg (fun z => z.1.val) h
              dsimp [ei] at this; have := j.2.2; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hrest]; congr 1; simp [ei, hodd]
    rw [hnum_eq, mul_div_cancel_left₀ _ hden_pos.ne']
  have hcondY : ∀ (i : Fin (r + 1)) (hi : 0 < i.val) (heven : i.val % 2 = 0),
      0 < (margYPrefixLT p i (y, prefixLT m i)).toReal →
      condMsgGivenY p i y m = (πB ⟨i, hi, heven⟩ y (prefixLT m i) (m i)).toReal := by
    intro i hi heven hden_pos
    simp_rw [condMsgGivenY_eq_div]
    have hnum_eq : (margYPrefixLE p i (y, prefixLE m i)).toReal =
        (margYPrefixLT p i (y, prefixLT m i)).toReal * (πB ⟨i, hi,
          heven⟩ y (prefixLT m i) (m i)).toReal := by
      have hL : (margYPrefixLE p i (y, prefixLE m i)).toReal =
          ∑ x' : X, (margXYPrefixLE p i (x', y, prefixLE m i)).toReal := by
        have hm1 : ∀ x', (margXYPrefixLE p i (x', y, prefixLE m i)).toReal =
            ∑ u : X × Y × Transcript M, if (x', y, prefixLE m i) =
              (u.1, u.2.1, prefixLE u.2.2 i) then (p u).toReal else 0 := fun x' => by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hm1]; rw [Finset.sum_comm, margYPrefixLE_eq_map, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : (y, prefixLE m i) = (u.2.1, prefixLE u.2.2 i)
        · rw [Finset.sum_eq_single u.1]
          · simp only [Prod.mk.injEq] at hu ⊢; simp [hu.1, hu.2]
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          exact (Finset.sum_eq_zero fun x' _ => by
            have : (x', y, prefixLE m i) ≠ (u.1, u.2.1, prefixLE u.2.2 i) :=
              fun h => hu (by simp only [Prod.mk.injEq] at h ⊢; exact h.2)
            simp [this]).symm
      have hR : (margYPrefixLT p i (y, prefixLT m i)).toReal =
          ∑ x' : X, (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x', y, prefixLE m ⟨i.val -
            1, by omega⟩)).toReal := by
        have hm1 : ∀ x', (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x', y, prefixLE m ⟨i.val -
          1, by omega⟩)).toReal =
            ∑ u : X × Y × Transcript M, if (x', y, prefixLE m ⟨i.val - 1, by omega⟩) =
              (u.1, u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩) then (p u).toReal else 0 :=
                fun x' => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [hm1]; rw [Finset.sum_comm, margYPrefixLT_eq_map, PMF.map_apply_toReal]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((y, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)) ↔
            ((y, prefixLE m ⟨i.val - 1, by omega⟩) =
              (u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, funext fun j => congrFun h2 ⟨j.1, by have := j.2; dsimp only at this; omega⟩⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, funext fun j => congrFun h2 ⟨j.1, by have := j.2; dsimp only; omega⟩⟩
        by_cases hu : (y, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)
        · rw [Finset.sum_eq_single u.1]
          · have h2 := hiff.mp hu
            simp only [hu, ↓reduceIte]; simp only [Prod.mk.injEq] at h2 ⊢; simp [h2.1, h2.2]
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hu, ↓reduceIte]
          exact (Finset.sum_eq_zero fun x' _ => by
            have : (x', y, prefixLE m ⟨i.val - 1, by omega⟩) ≠
              (u.1, u.2.1, prefixLE u.2.2 ⟨i.val - 1, by omega⟩) :=
              fun h => hu (hiff.mpr (by simp only [Prod.mk.injEq] at h ⊢; exact h.2))
            simp [this]).symm
      rw [hL, hR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      have h1 := hprefix_marg x' y i.val i.isLt m
      have h2 := hprefix_marg x' y (i.val - 1) (by omega) m
      rw [h1, h2, mul_assoc]; congr 1
      rw [mkPrefixPMF_apply, mkPrefixPMF_apply]
      have hne1 : i.val + 1 ≠ 0 := by omega
      have hne2 : i.val - 1 + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      rw [mul_assoc]; congr 1
      let ei : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val + 1 } := ⟨i, hi, Nat.lt_succ_self _⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ ei)]
      have hrest : (∏ j ∈ Finset.univ.erase ei,
          if hodd' : j.1.val % 2 =
            1 then (πA ⟨j.1, j.2.1, hodd'⟩ x' (prefixLT m j.1) (m j.1)).toReal
          else (πB ⟨j.1, j.2.1, by omega⟩ y (prefixLT m j.1) (m j.1)).toReal) =
          ∏ j : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 },
            if hodd' : j.1.val % 2 =
              1 then (πA ⟨j.1, j.2.1, hodd'⟩ x' (prefixLT m j.1) (m j.1)).toReal
            else (πB ⟨j.1, j.2.1, by omega⟩ y (prefixLT m j.1) (m j.1)).toReal := by
        refine Finset.prod_bij (fun j hj => ⟨j.1, j.2.1, by
            have hne : j ≠ ei := (Finset.mem_erase.mp hj).1
            have : j.1.val ≠ i.val := fun h => hne (Subtype.ext (Fin.ext h))
            have := j.2.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg
            (fun z : { j : Fin (r + 1) // 0 < j.val ∧ j.val < i.val - 1 + 1 } => z.1) h))
          (fun j _ => ⟨⟨j.1, j.2.1, by have := j.2.2; omega⟩,
            Finset.mem_erase.mpr ⟨by
              intro h
              have := congrArg (fun z => z.1.val) h
              dsimp [ei] at this; have := j.2.2; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hrest]; congr 1
      have hnotodd : ¬(i.val % 2 = 1) := by omega
      simp [ei, hnotodd]
    rw [hnum_eq, mul_div_cancel_left₀ _ hden_pos.ne']
  -- Now finish both cases: `p(x, y, m) > 0` vs `p(x, y, m) = 0`!
  by_cases hp_pos : 0 < (p (x, y, m)).toReal
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hodd
    · refine (hcondX i.1 i.2 hodd ?_).symm
      have hle : (p (x, y, m)).toReal ≤ (margXPrefixLT p i.1 (x, prefixLT m i.1)).toReal := by
        rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith
    · refine (hcondY i.1 i.2 (by omega) ?_).symm
      have hle : (p (x, y, m)).toReal ≤ (margYPrefixLT p i.1 (y, prefixLT m i.1)).toReal := by
        rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith
  · have hp0 : (p (x, y, m)).toReal = 0 := le_antisymm (not_lt.mp hp_pos) ENNReal.toReal_nonneg
    -- On LHS, `(p(x,y,m)).toReal = 0`. On RHS, show some factor is `0`!
    by_cases hμ : (μ (x, y)).toReal = 0
    · simp [hμ]
    · by_cases hμ0 : (μ0 (m 0)).toReal = 0
      · simp [hμ0]
      · -- Some `i > 0` has `π_i = 0`! Pick the smallest such `i`.
        have hex : ∃ (n : ℕ), ∃ (hn0 : 0 < n) (hnr : n < r + 1),
            (if hodd : n % 2 = 1 then
                (πA ⟨⟨n, hnr⟩, hn0, hodd⟩ x (prefixLT m ⟨n, hnr⟩) (m ⟨n, hnr⟩)).toReal
             else
                (πB ⟨⟨n, hnr⟩, hn0, Nat.mod_two_ne_one.mp hodd⟩ y
                  (prefixLT m ⟨n, hnr⟩) (m ⟨n, hnr⟩)).toReal) = 0 := by
          by_contra hall; push Not at hall
          have hprod_pos : 0 < ∏ i : { i : Fin (r + 1) // 0 < i.val },
              if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
              else (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal :=
            Finset.prod_pos fun i _ => lt_of_le_of_ne (by split_ifs <;> exact ENNReal.toReal_nonneg)
              (Ne.symm (hall i.1.val i.2 i.1.isLt))
          have hμ_pos : 0 < (μ (x, y)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
          have hμ0_pos : 0 < (μ0 (m 0)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
          have hpos_p : 0 < (p (x, y, m)).toReal := by
            dsimp only [p]
            rw [mkProtocolDist_apply]; exact mul_pos (mul_pos hμ_pos hμ0_pos) hprod_pos
          linarith
        let n₀ := Nat.find hex
        obtain ⟨hn0_pos, hn0_lt, hn0_eq⟩ := Nat.find_spec hex
        let i₀ : { i : Fin (r + 1) // 0 < i.val } := ⟨⟨n₀, hn0_lt⟩, hn0_pos⟩
        -- Since `n₀` is minimal, `p(x, y, m_{<i₀}) > 0`!
        have hlt_pos : 0 < (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal := by
          have heq_pre : (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal =
              (margXYPrefixLE p ⟨n₀ - 1, by omega⟩ (x, y, prefixLE m ⟨n₀ -
                1, by omega⟩)).toReal := by
            rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply,
              tsum_fintype,
              tsum_fintype]
            congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, y, prefixLT m i₀.1) = (u.1, u.2.1, prefixLT u.2.2 i₀.1)) ↔
                ((x, y, prefixLE m ⟨n₀ - 1, by omega⟩) =
                  (u.1, u.2.1, prefixLE u.2.2 ⟨n₀ - 1, by omega⟩)) := by
              simp only [Prod.mk.injEq]; constructor
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun j =>
                  congrFun h3 ⟨j.1, by have hj := j.2; dsimp [i₀] at hj ⊢; omega⟩⟩
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun j =>
                  congrFun h3 ⟨j.1, by have hj := j.2; dsimp [i₀] at hj ⊢; omega⟩⟩
            by_cases h : (x, y, prefixLT m i₀.1) = (u.1, u.2.1, prefixLT u.2.2 i₀.1)
            · simp only [h, hiff.mp h, ↓reduceIte]
            · simp only [h, mt hiff.mpr h, ↓reduceIte]
          rw [heq_pre, hprefix_marg x y (n₀ - 1) (by omega) m, mkPrefixPMF_apply]
          have hne0 : n₀ - 1 + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          have hμ_pos : 0 < (μ (x, y)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
          have hμ0_pos : 0 < (μ0 (m 0)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
          refine mul_pos hμ_pos (mul_pos hμ0_pos (Finset.prod_pos fun j _ => ?_))
          have hlt_n₀ : j.1.val < n₀ := by have := j.2.2; omega
          have hnot := Nat.find_min hex hlt_n₀
          have hne_j : (if hodd : j.1.val % 2 =
            1 then (πA ⟨j.1, j.2.1, hodd⟩ x (prefixLT m j.1) (m j.1)).toReal
              else (πB ⟨j.1, j.2.1, by omega⟩ y (prefixLT m j.1) (m j.1)).toReal) ≠ 0 :=
            fun h0 => hnot ⟨j.2.1, j.1.isLt, h0⟩
          exact lt_of_le_of_ne (by split_ifs <;> exact ENNReal.toReal_nonneg) (Ne.symm hne_j)
        -- Therefore the `i₀`-th factor on RHS is `0`, making RHS `= 0 = LHS`!
        have hfac0 : (if i₀.1.val % 2 =
          1 then condMsgGivenX p i₀.1 x m else condMsgGivenY p i₀.1 y m) = 0 := by
          split_ifs with hodd
          · have hden_x : 0 < (margXPrefixLT p i₀.1 (x, prefixLT m i₀.1)).toReal := by
              have hle : (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal ≤
                  (margXPrefixLT p i₀.1 (x, prefixLT m i₀.1)).toReal := by
                have hm1 : (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal =
                    ∑ u : X × Y × Transcript M, if (x, y, prefixLT m i₀.1) =
                      (u.1, u.2.1, prefixLT u.2.2 i₀.1) then (p u).toReal else 0 := by
                  rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
                rw [hm1, margXPrefixLT_eq_map, PMF.map_apply_toReal]
                refine Finset.sum_le_sum fun u _ => ?_
                by_cases h1 : (x, y, prefixLT m i₀.1) = (u.1, u.2.1, prefixLT u.2.2 i₀.1)
                · have h2 : (x, prefixLT m i₀.1) = (u.1, prefixLT u.2.2 i₀.1) := by
                    simp only [Prod.mk.injEq] at h1 ⊢; exact ⟨h1.1, h1.2.2⟩
                  simp only [h1, h2, ↓reduceIte, le_rfl]
                · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
              linarith
            rw [hcondX i₀.1 i₀.2 hodd hden_x]
            dsimp only [i₀, n₀] at hodd ⊢; simpa only [hodd, ↓reduceDIte] using hn0_eq
          · have hden_y : 0 < (margYPrefixLT p i₀.1 (y, prefixLT m i₀.1)).toReal := by
              have hle : (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal ≤
                  (margYPrefixLT p i₀.1 (y, prefixLT m i₀.1)).toReal := by
                have hm1 : (margXYPrefixLT p i₀.1 (x, y, prefixLT m i₀.1)).toReal =
                    ∑ u : X × Y × Transcript M, if (x, y, prefixLT m i₀.1) =
                      (u.1, u.2.1, prefixLT u.2.2 i₀.1) then (p u).toReal else 0 := by
                  rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
                rw [hm1, margYPrefixLT_eq_map, PMF.map_apply_toReal]
                refine Finset.sum_le_sum fun u _ => ?_
                by_cases h1 : (x, y, prefixLT m i₀.1) = (u.1, u.2.1, prefixLT u.2.2 i₀.1)
                · have h2 : (y, prefixLT m i₀.1) = (u.2.1, prefixLT u.2.2 i₀.1) := by
                    simp only [Prod.mk.injEq] at h1 ⊢; exact h1.2
                  simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte, le_rfl]
                · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
              linarith
            rw [hcondY i₀.1 i₀.2 (by omega) hden_y]
            dsimp only [i₀, n₀] at hodd ⊢; simpa only [hodd, ↓reduceDIte] using hn0_eq
        have hprod0 : (∏ i : { i : Fin (r + 1) // 0 < i.val },
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 x m else condMsgGivenY p i.1 y m) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0
        have hLHS0 : (μ (x, y)).toReal * (μ0 (m 0)).toReal *
            (∏ i : { i : Fin (r + 1) // 0 < i.val },
              if hodd : i.1.val % 2 = 1 then (πA ⟨i.1, i.2, hodd⟩ x (prefixLT m i.1) (m i.1)).toReal
              else (πB ⟨i.1, i.2, by omega⟩ y (prefixLT m i.1) (m i.1)).toReal) = 0 := by
          have hfac0' : (if hodd : i₀.1.val % 2 =
            1 then (πA ⟨i₀.1, i₀.2, hodd⟩ x (prefixLT m i₀.1) (m i₀.1)).toReal
              else (πB ⟨i₀.1, i₀.2, by omega⟩ y (prefixLT m i₀.1) (m i₀.1)).toReal) = 0 := hn0_eq
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0', mul_zero]
        rw [hLHS0, hprod0, mul_zero]

end MkProtocolDist

end Papers.arxiv_2312_03076
