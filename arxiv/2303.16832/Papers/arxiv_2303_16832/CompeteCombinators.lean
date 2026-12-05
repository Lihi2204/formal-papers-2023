module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteCore
public import Papers.arxiv_2303_16832.IntraClusterProp

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinators, Widening Casts & Drift Engine for `Compete(S)`

This module provides:
1. Truncation-widening casts (`castClusterNodeInfo`, `castScheduleNodeInfo`) preserving
   `PartitionGood` and `ScheduleGood`, allowing all fine and background clusterings to share a
   single homogeneous `ScheduleNodeInfo TMax B` type for `icpProtocol`.
2. Generic radio-protocol combinators (`RadioProtocol.withCarry`, `radioRepeatCollect`) with exact
   `PMF.pi` product-distribution theorems for sequential independent clustering construction.
3. Inverse-scale exponential supermartingale drift bound (`scaleWeight_drift_le_one`) and lazy
   table-revelation coupling theorem (`pmf_pi_lazy_eval_eq`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section TruncationWideningCasts

/-- Widen the truncation bound `T₁ ≤ T₂` on a `ClusterNodeInfo` without changing any shift value,
ID, distance, boundary flag, or interior layer. -/
def castClusterNodeInfo {T₁ T₂ B : ℕ} (hT : T₁ ≤ T₂) (c : ClusterNodeInfo T₁ B) :
    ClusterNodeInfo T₂ B where
  inM := c.inM
  shift := c.shift.castLE (Nat.succ_le_succ hT)
  selfId := c.selfId
  centerId := c.centerId
  dist := c.dist
  isBoundary := c.isBoundary
  interiorLvl := c.interiorLvl

/-- Widen the truncation bound `T₁ ≤ T₂` on a `ScheduleNodeInfo`. -/
def castScheduleNodeInfo {T₁ T₂ B : ℕ} (hT : T₁ ≤ T₂) (s : ScheduleNodeInfo T₁ B) :
    ScheduleNodeInfo T₂ B where
  cluster := castClusterNodeInfo hT s.cluster
  rk := s.rk
  locked := s.locked
  parentId := s.parentId
  isFastChild := s.isFastChild
  isFastParent := s.isFastParent

theorem castClusterNodeInfo_rfl {T B : ℕ} (c : ClusterNodeInfo T B) :
    castClusterNodeInfo le_rfl c = c := by
  cases c; rfl

theorem castClusterNodeInfo_shift_val {T₁ T₂ B : ℕ} (hT : T₁ ≤ T₂) (c : ClusterNodeInfo T₁ B) :
    (castClusterNodeInfo hT c).shift.1 = c.shift.1 := by
  rfl

theorem castScheduleNodeInfo_cluster {T₁ T₂ B : ℕ} (hT : T₁ ≤ T₂) (s : ScheduleNodeInfo T₁ B) :
    (castScheduleNodeInfo hT s).cluster = castClusterNodeInfo hT s.cluster := by
  rfl

theorem PartitionGood.castLE {V : Type*} {G : SimpleGraph V} {M : Finset V} {T₁ T₂ B : ℕ}
    (hT : T₁ ≤ T₂) {info : V → ClusterNodeInfo T₁ B} (hpart : PartitionGood G M T₁ B info) :
    PartitionGood G M T₂ B (fun v ↦ castClusterNodeInfo hT (info v)) where
  ids_injective := hpart.ids_injective
  claimed_winner v := by
    rcases hpart.claimed_winner v with ⟨w, hcid, hd, hwin, hle⟩
    exact ⟨w, hcid, hd, hwin, by omega⟩
  isBoundary_false_iff := hpart.isBoundary_false_iff
  interior_nonBoundary v d hd := by
    rcases hpart.interior_nonBoundary v d hd with ⟨hb, hle⟩
    exact ⟨hb, by omega⟩
  interior_layer_zero_iff := hpart.interior_layer_zero_iff
  interior_pred := hpart.interior_pred
  interior_adj := hpart.interior_adj
  hasGap_interior := hpart.hasGap_interior

theorem ScheduleGood.castLE {V : Type*} {G : SimpleGraph V} {M : Finset V} {T₁ T₂ B L : ℕ}
    (hT : T₁ ≤ T₂) {info : V → ClusterNodeInfo T₁ B} {sched : V → ScheduleNodeInfo T₁ B}
    (hsched : ScheduleGood G M T₁ B L info sched) :
    ScheduleGood G M T₂ B L (fun v ↦ castClusterNodeInfo hT (info v))
      (fun v ↦ castScheduleNodeInfo hT (sched v)) where
  cluster_eq v := congrArg (castClusterNodeInfo hT) (hsched.cluster_eq v)
  rk_le := hsched.rk_le
  layer_zero_root := hsched.layer_zero_root
  nonInterior_inactive := hsched.nonInterior_inactive
  parent_spec := hsched.parent_spec

end TruncationWideningCasts

section ProtocolCombinators

/-- Carry an arbitrary local state `C` untouched alongside any `RadioProtocol`. -/
def RadioProtocol.withCarry {I S R M O : Type*} (P : RadioProtocol I S R M O) (C : Type*) :
    RadioProtocol (I × C) (S × C) R M (O × C) where
  init ic := (P.init ic.1, ic.2)
  coin r sc := P.coin r sc.1
  send r sc c := P.send r sc.1 c
  recv r sc c h := (P.recv r sc.1 c h, sc.2)
  output sc := (P.output sc.1, sc.2)

theorem RadioProtocol.withCarry_runState {V I S R M O C : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (carry : V → C) (t : ℕ) :
    (P.withCarry C).runState G (fun v ↦ (x v, carry v)) t =
      (P.runState G x t).map (fun st v ↦ (st v, carry v)) := by
  induction t with
  | zero =>
    rw [RadioProtocol.runState_zero, RadioProtocol.runState_zero, PMF.pure_map]
    rfl
  | succ t ih =>
    rw [RadioProtocol.runState_succ, RadioProtocol.runState_succ, ih, PMF.bind_map, PMF.map_bind]
    congr 1; funext st
    dsimp only [Function.comp_apply]
    rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi, PMF.map_comp]
    rfl

theorem RadioProtocol.withCarry_run {V I S R M O C : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) (G : SimpleGraph V) (x : V → I) (carry : V → C) (t : ℕ) :
    (P.withCarry C).run G (fun v ↦ (x v, carry v)) t =
      (P.run G x t).map (fun out v ↦ (out v, carry v)) := by
  rw [RadioProtocol.run_eq_map_runState, RadioProtocol.run_eq_map_runState,
    RadioProtocol.withCarry_runState, PMF.map_comp, PMF.map_comp]
  rfl

/-- Repeat `P` (of duration `T > 0`) `K` independent times on the same static input `x : V → I`,
collecting all `K` outputs into a per-node table `Fin K → O` in `K * T` rounds. -/
def radioRepeatCollect {I S R M O : Type*} (P : RadioProtocol I S R M O) (T K : ℕ) (dflt : O) :
    RadioProtocol I (I × S × (Fin K → O)) R M (Fin K → O) where
  init x := (x, P.init x, fun _ ↦ dflt)
  coin r st := P.coin (r % T) st.2.1
  send r st c := if r / T < K then P.send (r % T) st.2.1 c else none
  recv r st c h :=
    if r / T < K then
      let sub' := P.recv (r % T) st.2.1 c h
      if r % T + 1 = T then
        (st.1, P.init st.1, fun i ↦ if i.1 = r / T then P.output sub' else st.2.2 i)
      else
        (st.1, sub', st.2.2)
    else
      st
  output st := st.2.2

/-- Finite product of `ENNReal` `tsum`s over `Fin K` distributes into a single `tsum` over
dependent functions `∀ i : Fin K, α i`, without requiring `Finite (α i)`. -/
theorem ennreal_prod_tsum_fin {K : ℕ} {α : Fin K → Type*} (f : ∀ i : Fin K, α i → ℝ≥0∞) :
    (∏ i : Fin K, ∑' a : α i, f i a) = ∑' (a : ∀ i : Fin K, α i), ∏ i : Fin K, f i (a i) := by
  induction K with
  | zero =>
    rw [tsum_eq_single (fun i ↦ Fin.elim0 i)
      (fun a ha ↦ absurd (funext fun i ↦ Fin.elim0 i) ha)]
    simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, ih (fun j ↦ f j.castSucc), ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod (f := fun (a : ∀ j : Fin k, α j.castSucc) (b : α (Fin.last k)) ↦
      (∏ i : Fin k, f i.castSucc (a i)) * f (Fin.last k) b)]
    let e : ((∀ j : Fin k, α j.castSucc) × α (Fin.last k)) ≃ (∀ i : Fin (k + 1), α i) :=
      { toFun := fun p i ↦
          if h : i.1 < k then
            (show α ⟨i.1, Nat.lt_succ_of_lt h⟩ = α i from by congr 1) ▸ p.1 ⟨i.1, h⟩
          else
            (show α (Fin.last k) = α i from by
              congr 1; exact Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)) ▸ p.2
        invFun := fun a ↦ (fun j ↦ a j.castSucc, a (Fin.last k))
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext
          (funext fun j ↦ by simp [j.2])
          (by simp)
        right_inv := fun a ↦ funext fun i ↦ by
          by_cases h : i.1 < k
          · simp only [h, ↓reduceDIte]
            have hi : (⟨i.1, h⟩ : Fin k).castSucc = i := Fin.ext rfl
            cases hi; rfl
          · simp only [h, ↓reduceDIte]
            have hi : Fin.last k = i :=
              Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
            cases hi; rfl }
    rw [← Equiv.tsum_eq e (fun a ↦ ∏ i : Fin (k + 1), f i (a i))]
    refine tsum_congr fun ⟨a, b⟩ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1 : e (a, b) j.castSucc = a j := by
        dsimp only [e, Equiv.coe_fn_mk]; simp [j.2]
      rw [h1]
    · have h2 : e (a, b) (Fin.last k) = b := by
        dsimp only [e, Equiv.coe_fn_mk]; simp
      rw [h2]

/-- Finite product of `ENNReal` `tsum`s over any `[Fintype ι]` distributes into a single `tsum`
over `∀ i : ι, α i`, without requiring `Finite (α i)`. -/
theorem ennreal_prod_tsum {ι : Type*} [Fintype ι] {α : ι → Type*} (f : ∀ i : ι, α i → ℝ≥0∞) :
    (∏ i : ι, ∑' a : α i, f i a) = ∑' (a : ∀ i : ι, α i), ∏ i : ι, f i (a i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hts_congr : ∀ {x y : ι}, x = y → (∑' a : α x, f x a) = ∑' a : α y, f y a := by
    rintro _ _ rfl; rfl
  rw [Fintype.prod_equiv e (fun i ↦ ∑' a : α i, f i a)
      (fun k ↦ ∑' a : α (e.symm k), f (e.symm k) a)
      (fun i ↦ (hts_congr (e.symm_apply_apply i)).symm)]
  rw [ennreal_prod_tsum_fin (fun k a ↦ f (e.symm k) a)]
  let ePi : (∀ k : Fin (Fintype.card ι), α (e.symm k)) ≃ (∀ i : ι, α i) :=
    { toFun := fun g i ↦ cast (congrArg α (e.symm_apply_apply i)) (g (e i))
      invFun := fun a k ↦ a (e.symm k)
      left_inv := fun g ↦ funext fun k ↦ by
        have hk : ∀ {k₁ k₂ : Fin (Fintype.card ι)} (h : k₁ = k₂),
            cast (congrArg (fun j ↦ α (e.symm j)) h) (g k₁) = g k₂ := by
          rintro _ _ rfl; rfl
        simpa using hk (e.apply_symm_apply k)
      right_inv := fun a ↦ funext fun i ↦ by
        have hi : ∀ {x y : ι} (h : x = y),
            cast (congrArg α h) (a x) = a y := by
          rintro _ _ rfl; rfl
        exact hi (e.symm_apply_apply i) }
  rw [← Equiv.tsum_eq ePi (fun a ↦ ∏ i : ι, f i (a i))]
  refine tsum_congr fun g ↦ ?_
  rw [Fintype.prod_equiv e (fun i ↦ f i (ePi g i))
      (fun k ↦ f (e.symm k) (g k)) (fun i ↦ ?_)]
  dsimp only [ePi, Equiv.coe_fn_mk]
  have hcast : ∀ {x y : ι} (h : x = y) (v : α x),
      f y (cast (congrArg α h) v) = f x v := by
    rintro _ _ rfl _; rfl
  exact hcast (e.symm_apply_apply i) (g (e i))

/-- Finite independent product of PMFs over any `[Fintype ι]`, without requiring `[Finite (α i)]`
(generalizing `Cslib.Probability.PMF.pi` to arbitrary output types such as `ScheduleNodeInfo`). -/
noncomputable def pmfPi {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) :
    PMF (∀ i, α i) :=
  ⟨fun a ↦ ∏ i : ι, p i (a i), by
    have h1 : (∑' a : ∀ i, α i, ∏ i : ι, p i (a i)) = 1 := by
      rw [← ennreal_prod_tsum (fun i a ↦ p i a)]
      simp_rw [PMF.tsum_coe, Finset.prod_const_one]
    exact h1 ▸ CompleteLattice.summable.hasSum⟩

theorem pmfPi_apply {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ i, PMF (α i)) (a : ∀ i, α i) :
    pmfPi p a = ∏ i : ι, p i (a i) := by
  rfl

theorem pmfPi_eq_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) :
    pmfPi p = Cslib.Probability.PMF.pi p := by
  ext a; rw [pmfPi_apply, Cslib.Probability.PMF.pi_apply]

/-- `pmfPi` commutes with coordinatewise `PMF.bind` (for arbitrary output types). -/
theorem pmfPi_bind {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → PMF (β i)) :
    pmfPi (fun i ↦ (p i).bind (f i)) =
      (pmfPi p).bind (fun a ↦ pmfPi (fun i ↦ f i (a i))) := by
  ext b
  rw [pmfPi_apply, PMF.bind_apply]
  simp_rw [PMF.bind_apply]
  rw [ennreal_prod_tsum (fun i a ↦ p i a * f i a (b i))]
  refine tsum_congr fun a ↦ ?_
  rw [pmfPi_apply, pmfPi_apply, Finset.prod_mul_distrib]

/-- `pmfPi` commutes with coordinatewise `PMF.map` (for arbitrary output types). -/
theorem pmfPi_map {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    pmfPi (fun i ↦ (p i).map (f i)) = (pmfPi p).map (fun a i ↦ f i (a i)) := by
  classical
  ext b
  rw [pmfPi_apply, PMF.map_apply]
  simp_rw [PMF.map_apply]
  rw [ennreal_prod_tsum (fun i a ↦ if b i = f i a then p i a else 0)]
  refine tsum_congr fun a ↦ ?_
  by_cases h : b = fun i ↦ f i (a i)
  · subst h
    simp only [↓reduceIte, pmfPi_apply]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i, b i ≠ f i (a i) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Coordinate projection marginal of `pmfPi` (for arbitrary output types). -/
theorem pmfPi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    (q : ∀ i, PMF (α i)) (k : ι) :
    (pmfPi q).map (fun f ↦ f k) = q k := by
  classical
  ext a
  rw [PMF.map_apply]
  let e : (∀ i, α i) ≃ α k × (∀ j : {j : ι // j ≠ k}, α j.1) :=
    { toFun := fun f ↦ (f k, fun j ↦ f j.1)
      invFun := fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun f ↦ funext fun j ↦ by
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp)
        (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  rw [← Equiv.tsum_eq e.symm (fun f ↦ if a = f k then pmfPi q f else 0)]
  rw [tsum_prod (f := fun (x : α k) (y : ∀ j : {j : ι // j ≠ k}, α j.1) ↦
    if a = e.symm (x, y) k then pmfPi q (e.symm (x, y)) else 0)]
  have houter : ∀ x : α k,
      (∑' y : (∀ j : {j : ι // j ≠ k}, α j.1),
        if a = e.symm (x, y) k then pmfPi q (e.symm (x, y)) else 0) =
      if x = a then q k a else 0 := fun x ↦ by
    have hfk : ∀ y, e.symm (x, y) k = x := fun y ↦ by simp [e]
    simp_rw [hfk]
    by_cases hx : x = a
    · subst hx
      simp only [↓reduceIte]
      have hprod : ∀ y : (∀ j : {j : ι // j ≠ k}, α j.1),
          pmfPi q (e.symm (x, y)) =
            q k x * pmfPi (fun j : {j : ι // j ≠ k} ↦ q j.1) y := fun y ↦ by
        rw [pmfPi_apply, pmfPi_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hfk y]
        congr 1
        refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h' ↦ congrArg Subtype.val h')
          (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by
            have hne : j ≠ k := (Finset.mem_erase.mp hj).1
            simp [e, hne])
      simp_rw [hprod, ENNReal.tsum_mul_left]
      rw [(pmfPi (fun j : {j : ι // j ≠ k} ↦ q j.1)).tsum_coe, mul_one]
    · have hne : a ≠ x := Ne.symm hx
      simp [hx, hne]
  simp_rw [houter, tsum_ite_eq]

/-- Union bound over coordinate bad events on `pmfPi` (for arbitrary output types). -/
theorem pmfPi_exists_bad_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (Bad : ∀ i, Set (α i)) :
    ((pmfPi p).toOuterMeasure {a | ∃ i, a i ∈ Bad i}).toReal ≤
      ∑ i : ι, ((p i).toOuterMeasure (Bad i)).toReal := by
  classical
  let μ := pmfPi p
  have hsub : ({a : ∀ i, α i | ∃ i, a i ∈ Bad i} : Set _) ⊆
      ⋃ i ∈ (Finset.univ : Finset ι), (fun a ↦ a i) ⁻¹' Bad i := by
    intro a ⟨i, hi⟩
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  have hle_enn : μ.toOuterMeasure {a | ∃ i, a i ∈ Bad i} ≤
      ∑ i : ι, (p i).toOuterMeasure (Bad i) := by
    calc μ.toOuterMeasure {a | ∃ i, a i ∈ Bad i}
        ≤ μ.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset ι), (fun a ↦ a i) ⁻¹' Bad i) :=
          MeasureTheory.OuterMeasure.mono _ hsub
      _ ≤ ∑ i : ι, μ.toOuterMeasure ((fun a ↦ a i) ⁻¹' Bad i) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ i : ι, (p i).toOuterMeasure (Bad i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← PMF.toOuterMeasure_map_apply, pmfPi_map_eval p i]
  have hne : ∀ i : ι, (p i).toOuterMeasure (Bad i) ≠ ⊤ := fun i ↦
    ne_of_lt (lt_of_le_of_lt (by
      calc (p i).toOuterMeasure (Bad i) ≤ (p i).toOuterMeasure Set.univ :=
            MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [(p i).tsum_coe]) ENNReal.one_lt_top)
  have hsum_ne : (∑ i : ι, (p i).toOuterMeasure (Bad i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ hne i
  calc (μ.toOuterMeasure {a | ∃ i, a i ∈ Bad i}).toReal
      ≤ (∑ i : ι, (p i).toOuterMeasure (Bad i)).toReal := ENNReal.toReal_mono hsum_ne hle_enn
    _ = ∑ i : ι, ((p i).toOuterMeasure (Bad i)).toReal := ENNReal.toReal_sum fun i _ ↦ hne i

/-- Exact `pmfPi` characterization of `radioRepeatCollect`: running `radioRepeatCollect P T K`
for `K * T` rounds on static input `x` yields `K` i.i.d. draws from `P.run G x T` (for arbitrary
output type `O`, without requiring `Finite O`). -/
theorem radioRepeatCollect_run {V I S R M O : Type*} [Fintype V] [Finite R]
    (P : RadioProtocol I S R M O) {T : ℕ} (hT : 0 < T) (K : ℕ) (dflt : O)
    (G : SimpleGraph V) (x : V → I) :
    (radioRepeatCollect P T K dflt).run G x (K * T) =
      (pmfPi fun _ : Fin K ↦ P.run G x T).map (fun tbl v i ↦ tbl i v) := by
  classical
  let Q := radioRepeatCollect P T K dflt
  have hblock : ∀ (k : ℕ), k < K → ∀ (tbl : V → Fin K → O),
      Q.runStateFrom G (k * T) (fun v ↦ (x v, P.init (x v), tbl v)) T =
        (P.run G x T).map (fun out v ↦
          (x v, P.init (x v), fun i ↦ if i.1 = k then out v else tbl v i)) := by
    intro k hk tbl
    have hpre : ∀ m < T,
        Q.runStateFrom G (k * T) (fun v ↦ (x v, P.init (x v), tbl v)) m =
          (P.runState G x m).map (fun sub v ↦ (x v, sub v, tbl v)) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [RadioProtocol.runStateFrom_zero, RadioProtocol.runState_zero, PMF.pure_map]
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        rw [RadioProtocol.runStateFrom_succ, RadioProtocol.runState_succ, ihm, PMF.bind_map,
          PMF.map_bind]
        congr 1; funext sub
        dsimp only [Function.comp_apply]
        rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi, PMF.map_comp]
        have hdiv : (k * T + m) / T = k := by
          rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (k * T + m) % T = m := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hne : m + 1 ≠ T := by omega
        have hcoin : (fun v ↦ Q.coin (k * T + m) (x v, sub v, tbl v)) =
            fun v ↦ P.coin m (sub v) := funext fun v ↦ by simp [Q, radioRepeatCollect, hmod]
        rw [hcoin]
        congr 1; funext coins; funext v
        simp [Q, radioRepeatCollect, hdiv, hmod, hk, hne]
    have hTm : (T - 1) + 1 = T := by omega
    have hstepQ := RadioProtocol.runStateFrom_succ Q G (k * T)
      (fun v ↦ (x v, P.init (x v), tbl v)) (T - 1)
    rw [hTm] at hstepQ
    have hstepP := RadioProtocol.runState_succ P G x (T - 1)
    rw [hTm] at hstepP
    rw [hstepQ, hpre (T - 1) (by omega), PMF.bind_map, RadioProtocol.run_eq_map_runState,
      hstepP, PMF.map_comp, PMF.map_bind]
    congr 1; funext sub
    dsimp only [Function.comp_apply]
    rw [RadioProtocol.step_eq_map_pi, RadioProtocol.step_eq_map_pi, PMF.map_comp]
    have hdiv : (k * T + (T - 1)) / T = k := by
      rw [Nat.mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (k * T + (T - 1)) % T = T - 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hcoin : (fun v ↦ Q.coin (k * T + (T - 1)) (x v, sub v, tbl v)) =
        fun v ↦ P.coin (T - 1) (sub v) := funext fun v ↦ by simp [Q, radioRepeatCollect, hmod]
    rw [hcoin]
    congr 1; funext coins; funext v
    simp [Q, radioRepeatCollect, hdiv, hmod, hk, hTm]
  have hind : ∀ k ≤ K,
      Q.runState G x (k * T) =
        (pmfPi fun _ : Fin k ↦ P.run G x T).map
          (fun tbl v ↦ (x v, P.init (x v),
            fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_mul, RadioProtocol.runState_zero]
      have hpi0 : (pmfPi fun _ : Fin 0 ↦ P.run G x T) = PMF.pure Fin.elim0 := by
        ext f
        have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst hf; simp [pmfPi_apply]
      rw [hpi0, PMF.pure_map]
      rfl
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      rw [Nat.succ_mul, RadioProtocol.runState_add, ihk, PMF.bind_map]
      have hbind_eq :
          (pmfPi fun _ : Fin k ↦ P.run G x T).bind
            (fun tbl ↦ Q.runStateFrom G (k * T)
              (fun v ↦ (x v, P.init (x v),
                fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt)) T) =
          (pmfPi fun _ : Fin k ↦ P.run G x T).bind
            (fun tbl ↦ (P.run G x T).map fun out v ↦
              (x v, P.init (x v),
                fun i : Fin K ↦ if hi : i.1 < k + 1 then
                  (if hlt : i.1 < k then tbl ⟨i.1, hlt⟩ v else out v) else dflt)) := by
        congr 1; funext tbl
        rw [hblock k (by omega)]
        congr 1; funext out; funext v
        refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
        by_cases hik : i.1 = k
        · simp [hik]
        · by_cases hlt : i.1 < k
          · have h1 : i.1 < k + 1 := by omega
            simp [hik, hlt, h1]
          · have h1 : ¬ i.1 < k + 1 := by omega
            simp [hik, hlt, h1]
      change (pmfPi fun _ : Fin k ↦ P.run G x T).bind
          (fun tbl ↦ Q.runStateFrom G (k * T)
            (fun v ↦ (x v, P.init (x v),
              fun i : Fin K ↦ if hi : i.1 < k then tbl ⟨i.1, hi⟩ v else dflt)) T) = _
      rw [hbind_eq]
      let snoc (tbl : Fin k → V → O) (out : V → O) : Fin (k + 1) → V → O :=
        fun j ↦ if hj : j.1 < k then tbl ⟨j.1, hj⟩ else out
      have hpi_succ :
          (pmfPi fun _ : Fin (k + 1) ↦ P.run G x T) =
          (pmfPi fun _ : Fin k ↦ P.run G x T).bind
            (fun tbl ↦ (P.run G x T).map (snoc tbl)) := by
        ext f
        rw [pmfPi_apply, PMF.bind_apply]
        have hterm : ∀ tbl : Fin k → V → O,
            (pmfPi fun _ : Fin k ↦ P.run G x T) tbl * ((P.run G x T).map (snoc tbl)) f =
            if tbl = (fun j : Fin k ↦ f j.castSucc) then
              (∏ j : Fin k, P.run G x T (f j.castSucc)) * P.run G x T (f (Fin.last k))
            else 0 := by
          intro tbl
          by_cases htbl : tbl = fun j : Fin k ↦ f j.castSucc
          · subst htbl
            simp only [↓reduceIte, pmfPi_apply]
            congr 1
            rw [PMF.map_apply, tsum_eq_single (f (Fin.last k))]
            · have heq : f = snoc (fun j : Fin k ↦ f j.castSucc) (f (Fin.last k)) := by
                funext j
                by_cases hj : j.1 < k
                · simp [snoc, hj]
                · have hlast : j = Fin.last k :=
                    Fin.ext (by simp only [Fin.val_last]; have := j.2; omega)
                  subst hlast; simp [snoc]
              rw [ite_eq_left heq]
            · intro out hout
              have hne : f ≠ snoc (fun j : Fin k ↦ f j.castSucc) out := fun h ↦ by
                have h1 := congrFun h (Fin.last k)
                simp [snoc] at h1
                exact hout h1.symm
              simp [hne]
          · simp only [htbl, ↓reduceIte]
            have h0 : ((P.run G x T).map (snoc tbl)) f = 0 := by
              rw [PMF.map_apply]
              refine tsum_eq_zero_iff.mpr fun out ↦ ?_
              have hne : f ≠ snoc tbl out := fun h ↦ by
                apply htbl
                funext j
                have h1 := congrFun h j.castSucc
                simp [snoc, j.2] at h1
                exact h1.symm
              simp [hne]
            rw [h0, mul_zero]
        simp_rw [hterm, tsum_ite_eq]
        exact Fin.prod_univ_castSucc (fun j : Fin (k + 1) ↦ P.run G x T (f j))
      rw [hpi_succ, PMF.map_bind]
      congr 1; funext tbl
      rw [PMF.map_comp]
      congr 1; funext out; funext v
      refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_))
      dsimp only [Function.comp_apply, snoc]
      by_cases hi : i.1 < k + 1
      · by_cases hlt : i.1 < k
        · simp only [hi, hlt, ↓reduceDIte]
        · simp only [hi, hlt, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
  rw [RadioProtocol.run_eq_map_runState, hind K le_rfl, PMF.map_comp]
  congr 1; funext tbl; funext v; funext i
  simp [radioRepeatCollect]

end ProtocolCombinators

section ScaleWeightDriftAndLazyRevelation

/-- Uniform distribution on `Fin K` for `0 < K`. -/
noncomputable def uniformFinPMF (K : ℕ) (hK : 0 < K) : PMF (Fin K) :=
  PMF.ofFintype (fun _ : Fin K ↦ (K : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.ne_of_gt hK) (ENNReal.natCast_ne_top K))

theorem uniformFinPMF_apply (K : ℕ) (hK : 0 < K) (k : Fin K) :
    uniformFinPMF K hK k = (K : ℝ≥0∞)⁻¹ := by
  rw [uniformFinPMF, PMF.ofFintype_apply]

/-- **Inverse-Scale Exponential Supermartingale Drift Bound (`scaleWeight_drift_le_one`)**:
For any nonempty scale set `S` (`S ⊆ [jMin, jMax]`, `2 ^ j ≥ 1000` on `S`), good scale subset
`G ⊆ S` (`0.77 * |S| ≤ |G|`), per-scale good fine-clustering sets `Kgood j ⊆ Fin K_fine`
(`K_fine / 2 ≤ |Kgood j|` for `j ∈ G`), clock cost `Δclk j ≤ 1410000 * lamAlpha * 2 ^ j`, and
progress `Δpos j k ≥ (if j ∈ G ∧ k ∈ Kgood j then C1 * (2 ^ j / 20) else 0)`, taking
`C1 = 10 ^ 8 * lamAlpha` and `θ = 1 / (1000 * C1 * 2 ^ jMax)` yields
`∑' (j, k), fineStepPMF (j, k) * ofReal (exp (-θ * (Δpos j k - Δclk j))) ≤ 1`! -/
theorem scaleWeight_drift_le_one {S G : Finset ℕ} (hS : S.Nonempty) (hGS : G ⊆ S)
    {jMax lamAlpha K_fine : ℕ} (hlam : 1 ≤ lamAlpha) (hK : 0 < K_fine)
    (hmax : ∀ j ∈ S, j ≤ jMax) (hmin : ∀ j ∈ S, 1000 ≤ 2 ^ j)
    (hfrac : (0.77 : ℝ) * (S.card : ℝ) ≤ (G.card : ℝ))
    (Kgood : ℕ → Finset (Fin K_fine))
    (hKgood : ∀ j ∈ G, (K_fine : ℝ) / 2 ≤ ((Kgood j).card : ℝ))
    (Δclk : S → ℝ) (hclk0 : ∀ j, 0 ≤ Δclk j)
    (hclk_le : ∀ j : S, Δclk j ≤ 1410000 * (lamAlpha : ℝ) * (2 : ℝ) ^ (j.1 : ℕ))
    (Δpos : S × Fin K_fine → ℝ)
    (hpos_lb : ∀ jk : S × Fin K_fine,
      (if jk.1.1 ∈ G ∧ jk.2 ∈ Kgood jk.1.1 then
        ((10 ^ 8 : ℝ) * (lamAlpha : ℝ)) * ((2 ^ jk.1.1 / 20 : ℕ) : ℝ) else 0) ≤ Δpos jk) :
    let C1 : ℝ := (10 ^ 8 : ℝ) * (lamAlpha : ℝ)
    let θ : ℝ := 1 / (1000 * C1 * (2 : ℝ) ^ jMax)
    let fineStepPMF : PMF (S × Fin K_fine) :=
      (scaleWeightPMF S hS).bind fun j ↦
        (uniformFinPMF K_fine hK).map fun k ↦ (j, k)
    (∑' jk : S × Fin K_fine,
      fineStepPMF jk * ENNReal.ofReal (Real.exp (-θ * (Δpos jk - Δclk jk.1)))) ≤ 1 := by
  classical
  intro C1 θ fineStepPMF
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hZ_pos : 0 < scaleWeightNorm S := scaleWeightNorm_pos hS
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hKf_pos : (0 : ℝ) < (K_fine : ℝ) := by exact_mod_cast hK
  have hpmf_eq : ∀ j : S, ∀ k : Fin K_fine,
      fineStepPMF (j, k) = scaleWeightPMF S hS j * (K_fine : ℝ≥0∞)⁻¹ := by
    intro j k
    simp only [fineStepPMF, PMF.bind_apply]
    rw [tsum_eq_single j]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single k]
      · simp [uniformFinPMF_apply]
      · intro k' hk'; simp [hk'.symm]
    · intro j' hj'
      have h0 : ((uniformFinPMF K_fine hK).map fun k' ↦ (j', k')) (j, k) = 0 := by
        rw [PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun k' ↦ by
          have : (j, k) ≠ (j', k') := fun h ↦ hj' (congrArg Prod.fst h).symm
          simp [this]
      rw [h0, mul_zero]
  let posLB (jk : S × Fin K_fine) : ℝ :=
    if jk.1.1 ∈ G ∧ jk.2 ∈ Kgood jk.1.1 then C1 * ((2 ^ jk.1.1 / 20 : ℕ) : ℝ) else 0
  have hstep_le : ∀ jk : S × Fin K_fine,
      Real.exp (-θ * (Δpos jk - Δclk jk.1)) ≤
        1 - θ * (posLB jk - Δclk jk.1) + θ ^ 2 * (C1 * (2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2 := by
    intro jk
    have hexp_mono : Real.exp (-θ * (Δpos jk - Δclk jk.1)) ≤
        Real.exp (-θ * (posLB jk - Δclk jk.1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlb := hpos_lb jk
      dsimp only [posLB, C1] at hlb ⊢
      nlinarith
    have hposLB_nn : 0 ≤ posLB jk := by dsimp [posLB]; split_ifs <;> positivity
    have hposLB_le : posLB jk ≤ C1 * (2 : ℝ) ^ (jk.1.1 : ℕ) := by
      dsimp only [posLB]
      split_ifs
      · have hdiv : ((2 ^ jk.1.1 / 20 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (jk.1.1 : ℕ) := by
          exact_mod_cast Nat.div_le_self (2 ^ jk.1.1) 20
        exact mul_le_mul_of_nonneg_left hdiv (le_of_lt hC1_pos)
      · positivity
    have hclk_le_C1 : Δclk jk.1 ≤ C1 * (2 : ℝ) ^ (jk.1.1 : ℕ) := by
      have h1 := hclk_le jk.1
      dsimp only [C1]
      have : (0 : ℝ) ≤ (lamAlpha : ℝ) * (2 : ℝ) ^ (jk.1.1 : ℕ) := by positivity
      linarith
    have habs_diff : |posLB jk - Δclk jk.1| ≤ C1 * (2 : ℝ) ^ (jk.1.1 : ℕ) := by
      rw [abs_le]
      have := hclk0 jk.1
      constructor <;> linarith
    have habs_θ : |θ * (posLB jk - Δclk jk.1)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hθ_pos]
      have hj_le : (2 : ℝ) ^ (jk.1.1 : ℕ) ≤ (2 : ℝ) ^ jMax :=
        pow_le_pow_right₀ (by norm_num) (hmax jk.1.1 jk.1.2)
      have h1 : θ * |posLB jk - Δclk jk.1| ≤ θ * (C1 * (2 : ℝ) ^ jMax) := by
        refine mul_le_mul_of_nonneg_left (habs_diff.trans ?_) (le_of_lt hθ_pos)
        exact mul_le_mul_of_nonneg_left hj_le (le_of_lt hC1_pos)
      have h2 : θ * (C1 * (2 : ℝ) ^ jMax) = 1 / 1000 := by
        dsimp only [θ]; field_simp
      linarith
    have hquad := exp_neg_le_one_sub_add_sq habs_θ
    have hneg : -(θ * (posLB jk - Δclk jk.1)) = -θ * (posLB jk - Δclk jk.1) := by ring
    rw [hneg] at hquad
    have hsq : (θ * (posLB jk - Δclk jk.1)) ^ 2 ≤
        θ ^ 2 * (C1 * (2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg θ)
      have hsq_abs : (posLB jk - Δclk jk.1) ^ 2 = |posLB jk - Δclk jk.1| ^ 2 := (sq_abs _).symm
      rw [hsq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
    linarith
  have hreal_sum :
      (∑ jk : S × Fin K_fine,
        (fineStepPMF jk).toReal * Real.exp (-θ * (Δpos jk - Δclk jk.1))) ≤ 1 := by
    have htoReal : ∀ j : S, ∀ k : Fin K_fine,
        (fineStepPMF (j, k)).toReal = (scaleWeightPMF S hS j).toReal / (K_fine : ℝ) := by
      intro j k
      rw [hpmf_eq j k, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    have hsum_step :
        (∑ jk : S × Fin K_fine,
          (fineStepPMF jk).toReal * Real.exp (-θ * (Δpos jk - Δclk jk.1))) ≤
        1 - θ * (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * posLB jk) +
          θ * (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * Δclk jk.1) +
          θ ^ 2 * C1 ^ 2 *
            (∑ jk : S × Fin K_fine,
              (fineStepPMF jk).toReal * ((2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2) := by
      have hpt :
          (∑ jk : S × Fin K_fine,
            (fineStepPMF jk).toReal * Real.exp (-θ * (Δpos jk - Δclk jk.1))) ≤
          (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal *
            (1 - θ * (posLB jk - Δclk jk.1) + θ ^ 2 * (C1 * (2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2)) :=
        Finset.sum_le_sum fun jk _ ↦
          mul_le_mul_of_nonneg_left (hstep_le jk) ENNReal.toReal_nonneg
      have hsum1 : (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal) = 1 := by
        have hts := fineStepPMF.tsum_coe
        rw [tsum_fintype] at hts
        have hne : ∀ jk : S × Fin K_fine, fineStepPMF jk ≠ ⊤ := fun jk ↦ PMF.apply_ne_top _ _
        have htr := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum (fun jk _ ↦ hne jk), ENNReal.toReal_one] at htr
        exact htr
      have hexp_rhs :
          (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal *
            (1 - θ * (posLB jk - Δclk jk.1) + θ ^ 2 * (C1 * (2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2)) =
          (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal) -
          θ * (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * posLB jk) +
          θ * (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * Δclk jk.1) +
          θ ^ 2 * C1 ^ 2 *
            (∑ jk : S × Fin K_fine,
              (fineStepPMF jk).toReal * ((2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun jk _ ↦ by ring
      rw [hexp_rhs, hsum1] at hpt
      exact hpt
    have hE_pos : (0.77 / 42 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S) ≤
        ∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * posLB jk := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : S,
          (scaleWeightPMF S hS j).toReal *
            (if j.1 ∈ G then (C1 / 42) * (2 : ℝ) ^ (j.1 : ℕ) else 0) ≤
          ∑ k : Fin K_fine, (fineStepPMF (j, k)).toReal * posLB (j, k) := by
        intro j
        by_cases hjG : j.1 ∈ G
        · simp only [hjG, ↓reduceIte]
          have hdiv21 : (2 : ℝ) ^ (j.1 : ℕ) / 21 ≤ ((2 ^ j.1 / 20 : ℕ) : ℝ) := by
            have h1000 : 1000 ≤ 2 ^ j.1 := hmin j.1 j.2
            have hmod : 2 ^ j.1 ≤ 20 * (2 ^ j.1 / 20) + 19 := by omega
            have hR : (2 : ℝ) ^ (j.1 : ℕ) ≤ 20 * ((2 ^ j.1 / 20 : ℕ) : ℝ) + 19 := by
              exact_mod_cast hmod
            have h1000R : (1000 : ℝ) ≤ (2 : ℝ) ^ (j.1 : ℕ) := by exact_mod_cast h1000
            linarith
          have hsum_k :
              ∑ k : Fin K_fine, (fineStepPMF (j, k)).toReal * posLB (j, k) =
              ((scaleWeightPMF S hS j).toReal / (K_fine : ℝ)) *
                (((Kgood j.1).card : ℝ) * (C1 * ((2 ^ j.1 / 20 : ℕ) : ℝ))) := by
            simp_rw [htoReal j, posLB, hjG, true_and]
            rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
            congr 2
            have hfilt : (Finset.univ.filter fun k : Fin K_fine ↦ k ∈ Kgood j.1) = Kgood j.1 := by
              ext k; simp
            rw [hfilt]
          rw [hsum_k]
          have hKg := hKgood j.1 hjG
          have hsw_nn : 0 ≤ (scaleWeightPMF S hS j).toReal := ENNReal.toReal_nonneg
          have hprod1 : (K_fine : ℝ) / 2 * (C1 * ((2 : ℝ) ^ (j.1 : ℕ) / 21)) ≤
              ((Kgood j.1).card : ℝ) * (C1 * ((2 ^ j.1 / 20 : ℕ) : ℝ)) :=
            mul_le_mul hKg (mul_le_mul_of_nonneg_left hdiv21 (le_of_lt hC1_pos))
              (by positivity) (by positivity)
          have hmul1 := mul_le_mul_of_nonneg_left hprod1 (div_nonneg hsw_nn (le_of_lt hKf_pos))
          have hsimp : ((scaleWeightPMF S hS j).toReal / (K_fine : ℝ)) *
              ((K_fine : ℝ) / 2 * (C1 * ((2 : ℝ) ^ (j.1 : ℕ) / 21))) =
              (scaleWeightPMF S hS j).toReal * (C1 / 42 * (2 : ℝ) ^ (j.1 : ℕ)) := by
            field_simp; ring
          linarith
        · simp only [hjG, ↓reduceIte, mul_zero]
          exact Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
            dsimp [posLB]; split_ifs <;> positivity)
      calc (0.77 / 42 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)
          = (C1 / 42) * ((0.77 * (S.card : ℝ)) / scaleWeightNorm S) := by ring
        _ ≤ (C1 / 42) * ((G.card : ℝ) / scaleWeightNorm S) := by gcongr
        _ = (C1 / 42) *
              (∑ j : S, (scaleWeightPMF S hS j).toReal *
                if j.1 ∈ G then (2 : ℝ) ^ (j.1 : ℕ) else 0) := by
              rw [scaleWeightPMF_sum_filter_pow_two hS hGS]
        _ = ∑ j : S, (scaleWeightPMF S hS j).toReal *
              (if j.1 ∈ G then (C1 / 42) * (2 : ℝ) ^ (j.1 : ℕ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        _ ≤ ∑ j : S, ∑ k : Fin K_fine, (fineStepPMF (j, k)).toReal * posLB (j, k) :=
              Finset.sum_le_sum fun j _ ↦ hinner j
    have hE_clk : (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * Δclk jk.1) ≤
        (1410000 / 10 ^ 8 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : S,
          (∑ k : Fin K_fine, (fineStepPMF (j, k)).toReal * Δclk j) =
            (scaleWeightPMF S hS j).toReal * Δclk j := fun j ↦ by
        simp_rw [htoReal j]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      simp_rw [hinner]
      calc ∑ j : S, (scaleWeightPMF S hS j).toReal * Δclk j
          ≤ ∑ j : S, (scaleWeightPMF S hS j).toReal *
              (1410000 * (lamAlpha : ℝ) * (2 : ℝ) ^ (j.1 : ℕ)) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hclk_le j) ENNReal.toReal_nonneg
        _ = (1410000 * (lamAlpha : ℝ)) *
              (∑ j : S, (scaleWeightPMF S hS j).toReal * (2 : ℝ) ^ (j.1 : ℕ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1410000 / 10 ^ 8 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S) := by
            rw [scaleWeightPMF_sum_pow_two hS]; dsimp only [C1]; ring
    have hE_sq : (∑ jk : S × Fin K_fine,
          (fineStepPMF jk).toReal * ((2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2) ≤
        2 * (2 : ℝ) ^ jMax / scaleWeightNorm S := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : S,
          (∑ k : Fin K_fine, (fineStepPMF (j, k)).toReal * ((2 : ℝ) ^ (j.1 : ℕ)) ^ 2) =
            (scaleWeightPMF S hS j).toReal * ((2 : ℝ) ^ (j.1 : ℕ)) ^ 2 := fun j ↦ by
        simp_rw [htoReal j]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      simp_rw [hinner]
      exact scaleWeightPMF_sum_sq_pow_two hS hmax
    have hquad_le :
        θ ^ 2 * C1 ^ 2 * (2 * (2 : ℝ) ^ jMax / scaleWeightNorm S) ≤
          θ * ((0.002 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)) := by
      have hθC : θ * (C1 * (2 : ℝ) ^ jMax) = 1 / 1000 := by dsimp only [θ]; field_simp
      have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
      have hlhs : θ ^ 2 * C1 ^ 2 * (2 * (2 : ℝ) ^ jMax / scaleWeightNorm S) =
          θ * ((2 : ℝ) * (θ * (C1 * (2 : ℝ) ^ jMax)) * (C1 / scaleWeightNorm S)) := by ring
      rw [hlhs, hθC]
      have hnn : 0 ≤ θ * (0.002 * C1 / scaleWeightNorm S) := by positivity
      have heq : θ * (2 * (1 / 1000 : ℝ) * (C1 / scaleWeightNorm S)) =
          θ * (0.002 * C1 / scaleWeightNorm S) := by ring
      have heq2 : θ * (0.002 * C1 * ((S.card : ℝ) / scaleWeightNorm S)) =
          (S.card : ℝ) * (θ * (0.002 * C1 / scaleWeightNorm S)) := by ring
      rw [heq, heq2]
      nlinarith
    have hdrift_margin :
        θ * ((1410000 / 10 ^ 8 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)) +
        θ * ((0.002 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)) ≤
        θ * ((0.77 / 42 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)) := by
      have hnn : 0 ≤ θ * C1 * ((S.card : ℝ) / scaleWeightNorm S) := by positivity
      nlinarith
    have hquad_full :
        θ ^ 2 * C1 ^ 2 *
          (∑ jk : S × Fin K_fine, (fineStepPMF jk).toReal * ((2 : ℝ) ^ (jk.1.1 : ℕ)) ^ 2) ≤
        θ * ((0.002 : ℝ) * C1 * ((S.card : ℝ) / scaleWeightNorm S)) :=
      (mul_le_mul_of_nonneg_left hE_sq (by positivity)).trans hquad_le
    nlinarith [mul_le_mul_of_nonneg_left hE_pos (le_of_lt hθ_pos),
      mul_le_mul_of_nonneg_left hE_clk (le_of_lt hθ_pos)]
  rw [tsum_fintype]
  have hconv : (∑ jk : S × Fin K_fine,
      fineStepPMF jk * ENNReal.ofReal (Real.exp (-θ * (Δpos jk - Δclk jk.1)))) =
      ENNReal.ofReal (∑ jk : S × Fin K_fine,
        (fineStepPMF jk).toReal * Real.exp (-θ * (Δpos jk - Δclk jk.1))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (le_of_lt (Real.exp_pos _)))]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  rw [hconv, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hreal_sum

/-- Deterministic `k`-step table-query execution `detQueryRun`: at each step, `nextQuery s`
returns `none` (pure step `trans s none`) or `some slot` (queries `seq slot` and transitions via
`trans s (some (seq slot))`). -/
def detQueryRun {Slot Val σ : Type*} (nextQuery : σ → Option Slot)
    (trans : σ → Option Val → σ) (seq : Slot → Val) : ℕ → σ → σ
  | 0, s => s
  | k + 1, s =>
    detQueryRun nextQuery trans seq k
      (match nextQuery s with
       | none => trans s none
       | some slot => trans s (some (seq slot)))

theorem detQueryRun_zero {Slot Val σ : Type*} (nextQuery : σ → Option Slot)
    (trans : σ → Option Val → σ) (seq : Slot → Val) (s : σ) :
    detQueryRun nextQuery trans seq 0 s = s := by
  rfl

theorem detQueryRun_succ {Slot Val σ : Type*} (nextQuery : σ → Option Slot)
    (trans : σ → Option Val → σ) (seq : Slot → Val) (k : ℕ) (s : σ) :
    detQueryRun nextQuery trans seq (k + 1) s =
      detQueryRun nextQuery trans seq k
        (match nextQuery s with
         | none => trans s none
         | some slot => trans s (some (seq slot))) := by
  rfl

/-- Lazy-revelation Markov kernel `lazyQueryKern`: whenever `nextQuery s = some _`, samples a
fresh value from `P_val` instead of reading a pre-drawn table. -/
noncomputable def lazyQueryKern {Slot Val σ : Type*} (P_val : PMF Val)
    (nextQuery : σ → Option Slot) (trans : σ → Option Val → σ) (s : σ) : PMF σ :=
  match nextQuery s with
  | none => PMF.pure (trans s none)
  | some _ => P_val.map (fun val ↦ trans s (some val))

theorem lazyQueryKern_none {Slot Val σ : Type*} (P_val : PMF Val)
    (nextQuery : σ → Option Slot) (trans : σ → Option Val → σ) {s : σ}
    (hq : nextQuery s = none) :
    lazyQueryKern P_val nextQuery trans s = PMF.pure (trans s none) := by
  unfold lazyQueryKern; rw [hq]

theorem lazyQueryKern_some {Slot Val σ : Type*} (P_val : PMF Val)
    (nextQuery : σ → Option Slot) (trans : σ → Option Val → σ) {s : σ} {slot : Slot}
    (hq : nextQuery s = some slot) :
    lazyQueryKern P_val nextQuery trans s = P_val.map (fun val ↦ trans s (some val)) := by
  unfold lazyQueryKern; rw [hq]

private theorem iterBind_succ' {α : Type*} (kern : α → PMF α) (k : ℕ) (a : α) :
    iterBind kern (k + 1) a = (kern a).bind (iterBind kern k) := by
  induction k generalizing a with
  | zero =>
    rw [iterBind_succ, iterBind_zero, PMF.pure_bind]
    have : iterBind kern 0 = PMF.pure := funext fun x ↦ iterBind_zero kern x
    rw [this, PMF.bind_pure]
  | succ k ih =>
    rw [iterBind_succ, ih, PMF.bind_bind]
    congr 1; funext b
    rw [iterBind_succ]

/-- **Lazy Table-Revelation Coupling (`pmf_pi_lazy_eval_eq`)**:
If every state `s` tracks a set `visited s : Finset Slot` of previously queried slots such that
`nextQuery s = some slot` guarantees `slot ∉ visited s` and `visited (trans s (some v)) = insert
slot (visited s)` (while `nextQuery s = none` preserves `visited`), then evaluating `detQueryRun`
for `k` steps on an i.i.d. table `seq ~ PMF.pi (fun _ : Slot ↦ P_val)` starting from any state
`s₀` with `visited s₀ = ∅` has the **EXACT SAME** distribution as `iterBind (lazyQueryKern P_val
nextQuery trans) k s₀`! -/
theorem pmf_pi_lazy_eval_eq {Slot Val σ : Type*} [Fintype Slot] [DecidableEq Slot]
    [Finite Val] (P_val : PMF Val) (dflt : Val)
    (nextQuery : σ → Option Slot) (trans : σ → Option Val → σ) (visited : σ → Finset Slot)
    (hfresh : ∀ s slot, nextQuery s = some slot → slot ∉ visited s)
    (hvis_some : ∀ s slot v, nextQuery s = some slot →
      visited (trans s (some v)) = insert slot (visited s))
    (hvis_none : ∀ s, nextQuery s = none → visited (trans s none) = visited s)
    (k : ℕ) (s₀ : σ) (hvis0 : visited s₀ = ∅) :
    (Cslib.Probability.PMF.pi fun _ : Slot ↦ P_val).map
        (fun seq ↦ detQueryRun nextQuery trans seq k s₀) =
      iterBind (lazyQueryKern P_val nextQuery trans) k s₀ := by
  classical
  let : Fintype Val := Fintype.ofFinite Val
  have hdet_congr : ∀ m (s : σ) (seq₁ seq₂ : Slot → Val),
      (∀ u, u ∉ visited s → seq₁ u = seq₂ u) →
      detQueryRun nextQuery trans seq₁ m s = detQueryRun nextQuery trans seq₂ m s := by
    intro m
    induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
      intro s seq₁ seq₂ hag
      dsimp only [detQueryRun]
      cases hq : nextQuery s with
      | none =>
        exact ih (trans s none) seq₁ seq₂ fun u hu ↦
          hag u (by rwa [← hvis_none s hq])
      | some slot =>
        dsimp only
        have hnot : slot ∉ visited s := hfresh s slot hq
        rw [hag slot hnot]
        exact ih (trans s (some (seq₂ slot))) seq₁ seq₂ fun u hu ↦ by
          rw [hvis_some s slot (seq₂ slot) hq, Finset.mem_insert, not_or] at hu
          exact hag u hu.2
  let extTbl (S : Finset Slot) (rem : {u : Slot // u ∉ S} → Val) : Slot → Val :=
    fun u ↦ if hu : u ∉ S then rem ⟨u, hu⟩ else dflt
  let Prem (S : Finset Slot) : PMF ({u : Slot // u ∉ S} → Val) :=
    Cslib.Probability.PMF.pi fun _ ↦ P_val
  have hmain : ∀ m (s : σ),
      (Prem (visited s)).map
          (fun rem ↦ detQueryRun nextQuery trans (extTbl (visited s) rem) m s) =
        iterBind (lazyQueryKern P_val nextQuery trans) m s := by
    intro m
    induction m with
    | zero =>
      intro s
      rw [iterBind_zero]
      ext y
      simp only [detQueryRun, PMF.map_apply, PMF.pure_apply]
      by_cases hy : y = s
      · subst hy
        simp only [↓reduceIte]
        rw [(Prem (visited y)).tsum_coe]
      · simp [hy]
    | succ m ih =>
      intro s
      rw [iterBind_succ']
      cases hq : nextQuery s with
      | none =>
        have hlk : lazyQueryKern P_val nextQuery trans s = PMF.pure (trans s none) := by
          simp [lazyQueryKern, hq]
        rw [hlk, PMF.pure_bind, ← ih (trans s none)]
        have hv : visited (trans s none) = visited s := hvis_none s hq
        have hrew : (Prem (visited s)).map
            (fun rem ↦ detQueryRun nextQuery trans (extTbl (visited s) rem) (m + 1) s) =
          (Prem (visited s)).map
            (fun rem ↦ detQueryRun nextQuery trans (extTbl (visited s) rem) m (trans s none)) := by
          congr 1; funext rem; simp [detQueryRun, hq]
        rw [hrew, hv]
      | some slot =>
        have hlk : lazyQueryKern P_val nextQuery trans s =
            P_val.map (fun v ↦ trans s (some v)) := by
          simp [lazyQueryKern, hq]
        rw [hlk, PMF.bind_map]
        have hnot : slot ∉ visited s := hfresh s slot hq
        let S := visited s
        let S' := insert slot S
        let joinRem (v : Val) (rem' : {u : Slot // u ∉ S'} → Val) :
            {u : Slot // u ∉ S} → Val := fun u ↦
          if hu : u.1 = slot then v
          else rem' ⟨u.1, by simp [S', hu, u.2]⟩
        have hsplit_pi : Prem S = P_val.bind (fun v ↦ (Prem S').map (joinRem v)) := by
          ext rem
          dsimp only [Prem]
          rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply]
          have hslot_mem : (⟨slot, hnot⟩ : {u : Slot // u ∉ S}) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.mul_prod_erase Finset.univ _ hslot_mem]
          have hterm : ∀ v : Val,
              P_val v * ((Cslib.Probability.PMF.pi fun _ : {u : Slot // u ∉ S'} ↦ P_val).map
                (joinRem v)) rem =
              if v = rem ⟨slot, hnot⟩ then
                P_val (rem ⟨slot, hnot⟩) *
                  ∏ u ∈ Finset.univ.erase (⟨slot, hnot⟩ : {u : Slot // u ∉ S}), P_val (rem u)
              else 0 := by
            intro v
            by_cases hv : v = rem ⟨slot, hnot⟩
            · subst hv
              simp only [↓reduceIte]
              congr 1
              let rem0 : {u : Slot // u ∉ S'} → Val := fun u ↦
                rem ⟨u.1, fun hmem ↦ u.2 (Finset.mem_insert_of_mem hmem)⟩
              rw [PMF.map_apply, tsum_eq_single rem0]
              · have heq : rem = joinRem (rem ⟨slot, hnot⟩) rem0 := by
                  funext ⟨u, hu⟩
                  by_cases hus : u = slot
                  · subst hus; simp [joinRem]
                  · simp [joinRem, rem0, hus]
                rw [ite_eq_left heq, Cslib.Probability.PMF.pi_apply]
                refine Finset.prod_bij
                  (fun u _ ↦ ⟨u.1, fun hm ↦ u.2 (Finset.mem_insert_of_mem hm)⟩)
                  (fun u _ ↦ Finset.mem_erase.mpr
                    ⟨fun he ↦ u.2 (by
                      have : u.1 = slot := congrArg Subtype.val he
                      simp [S', this]), Finset.mem_univ _⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                  (fun u hu ↦ by
                    have hne : u.1 ≠ slot := fun h ↦
                      (Finset.mem_erase.mp hu).1 (Subtype.ext h)
                    exact ⟨⟨u.1, by simp [S', hne, u.2]⟩, Finset.mem_univ _, rfl⟩)
                  (fun u _ ↦ rfl)
              · intro rem' hne'
                have hne : rem ≠ joinRem (rem ⟨slot, hnot⟩) rem' := fun h ↦ by
                  apply hne'
                  funext ⟨u, hu⟩
                  have hne_s : u ≠ slot := fun h' ↦ hu (by simp [S', h'])
                  have h1 := congrFun h ⟨u, fun hm ↦ hu (Finset.mem_insert_of_mem hm)⟩
                  simp [joinRem, hne_s] at h1
                  exact h1.symm
                simp [hne]
            · simp only [hv, ↓reduceIte]
              have h0 : ((Cslib.Probability.PMF.pi fun _ : {u : Slot // u ∉ S'} ↦ P_val).map
                  (joinRem v)) rem = 0 := by
                rw [PMF.map_apply]
                refine tsum_eq_zero_iff.mpr fun rem' ↦ ?_
                have hne : rem ≠ joinRem v rem' := fun h ↦ by
                  have h1 := congrFun h ⟨slot, hnot⟩
                  simp [joinRem] at h1
                  exact hv h1.symm
                simp [hne]
              rw [h0, mul_zero]
          simp_rw [hterm, tsum_ite_eq]
        change (Prem S).map
          (fun rem ↦ detQueryRun nextQuery trans (extTbl S rem) (m + 1) s) = _
        rw [hsplit_pi, PMF.map_bind]
        congr 1; funext v
        dsimp only [Function.comp_apply]
        rw [PMF.map_comp, ← ih (trans s (some v))]
        have hv_eq : visited (trans s (some v)) = S' := hvis_some s slot v hq
        rw [hv_eq]
        congr 1; funext rem'
        dsimp only [Function.comp_apply, detQueryRun]
        rw [hq]
        dsimp only
        have hnotS : slot ∉ S := hnot
        have hval : extTbl S (joinRem v rem') slot = v := by
          dsimp only [extTbl, joinRem]
          rw [dite_eq_left hnotS]
          simp
        rw [hval]
        refine hdet_congr m (trans s (some v)) _ _ fun u hu ↦ ?_
        rw [hv_eq] at hu
        have huS : u ∉ S := fun hm ↦ hu (Finset.mem_insert_of_mem hm)
        have hus : u ≠ slot := fun h ↦ hu (by simp [S', h])
        simp [extTbl, joinRem, hu, huS, hus]
  rw [← hmain k s₀]
  have hequiv : (Cslib.Probability.PMF.pi fun _ : Slot ↦ P_val) =
      (Prem (visited s₀)).map (fun rem ↦ extTbl (visited s₀) rem) := by
    ext seq
    rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply]
    let rem0 : {u : Slot // u ∉ visited s₀} → Val := fun u ↦ seq u.1
    rw [tsum_eq_single rem0]
    · have heq : seq = extTbl (visited s₀) rem0 := funext fun u ↦ by
        have hu : u ∉ visited s₀ := by simp [hvis0]
        simp [extTbl, rem0, hu]
      simp only [heq, ↓reduceIte, Prem, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_bij (fun u _ ↦ ⟨u, by simp [hvis0]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ by simp [extTbl, rem0, hvis0])
    · intro rem hne
      have hseq : seq ≠ extTbl (visited s₀) rem := fun h ↦ by
        apply hne; funext u
        have h1 := congrFun h u.1
        simp [extTbl, u.2] at h1
        exact h1.symm
      simp [hseq]
  rw [hequiv, PMF.map_comp]
  rfl

private theorem pmf_map_congr_comb {α β : Type*} (μ : PMF α) (f g : α → β)
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [hz]

/-- **2-Round Stutter Causal Isolation Theorem**: extends `radio_causal_isolation` to
round-multiplexed protocols where `P₁` executes an active `P₂`-matching step on rounds `r₀ + 2 * k`
(with external neighbors `u ∉ A` silent) and a stutter step leaving `proj` unchanged on rounds
`r₀ + 2 * k + 1` (regardless of coins or radio traffic on the interleaved channel!).
Then the `A`-marginal of `P₁.runStateFrom G r₀ cfg₁ (2 * T)` through `proj` equals the `A`-marginal
of `P₂.runStateFrom G 0 cfg₂ T` identically. -/
theorem radio_causal_isolation_stutter2 {V I₁ I₂ S₁ S₂ R M O₁ O₂ : Type*} [Fintype V] [Finite R]
    {G : SimpleGraph V}
    (P₁ : RadioProtocol I₁ S₁ R M O₁) (P₂ : RadioProtocol I₂ S₂ R M O₂)
    (r₀ T : ℕ) (cfg₁ : V → S₁) (cfg₂ : V → S₂)
    (A : Finset V) (proj : S₁ → S₂)
    (hinit : ∀ v ∈ A, proj (cfg₁ v) = cfg₂ v)
    (hcoin : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support,
      ∀ v ∈ A, P₁.coin (r₀ + 2 * k) (s₁ v) = P₂.coin k (proj (s₁ v)))
    (hsend : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support,
      ∀ v ∈ A, ∀ c ∈ (P₁.coin (r₀ + 2 * k) (s₁ v)).support,
        P₁.send (r₀ + 2 * k) (s₁ v) c = P₂.send k (proj (s₁ v)) c)
    (hrecv : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support,
      ∀ v ∈ A, ∀ c ∈ (P₁.coin (r₀ + 2 * k) (s₁ v)).support, ∀ h : Option M,
        proj (P₁.recv (r₀ + 2 * k) (s₁ v) c h) = P₂.recv k (proj (s₁ v)) c h)
    (hsil₁ : ∀ k < T, ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support,
      ∀ v ∈ A, ∀ u, G.Adj v u → u ∉ A →
        ∀ c ∈ (P₁.coin (r₀ + 2 * k) (s₁ u)).support, P₁.send (r₀ + 2 * k) (s₁ u) c = none)
    (hsil₂ : ∀ k < T, ∀ s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support,
      ∀ v ∈ A, ∀ u, G.Adj v u → u ∉ A →
        ∀ c ∈ (P₂.coin k (s₂ u)).support, P₂.send k (s₂ u) c = none)
    (hstutter : ∀ k < T, ∀ s₁' ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k + 1)).support,
      ∀ v ∈ A, ∀ c ∈ (P₁.coin (r₀ + 2 * k + 1) (s₁' v)).support, ∀ h : Option M,
        proj (P₁.recv (r₀ + 2 * k + 1) (s₁' v) c h) = proj (s₁' v)) :
    (P₁.runStateFrom G r₀ cfg₁ (2 * T)).map (fun s (v : A) ↦ proj (s v.1)) =
      (P₂.runStateFrom G 0 cfg₂ T).map (fun s (v : A) ↦ s v.1) := by
  classical
  let : Fintype R := Fintype.ofFinite R
  have hpi_restrict : ∀ (p : V → PMF R),
      (Cslib.Probability.PMF.pi p).map (fun c (v : A) ↦ c v.1) =
        Cslib.Probability.PMF.pi fun v : A ↦ p v.1 := fun p ↦ by
    ext cA
    rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
    let B : Finset V := Finset.univ \ A
    let e : (V → R) ≃ ((A → R) × (B → R)) :=
      { toFun := fun c ↦ (fun v ↦ c v.1, fun v ↦ c v.1)
        invFun := fun pair v ↦
          if hv : v ∈ A then pair.1 ⟨v, hv⟩
          else pair.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
        left_inv := fun c ↦ funext fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
        right_inv := fun ⟨ca, cb⟩ ↦ Prod.ext
          (funext fun ⟨v, hv⟩ ↦ by simp [hv])
          (funext fun ⟨v, hv⟩ ↦ by
            have hnot : v ∉ A := (Finset.mem_sdiff.mp hv).2
            simp [hnot]) }
    have hprod : ∀ c : V → R, Cslib.Probability.PMF.pi p c =
        (∏ v : A, p v.1 (c v.1)) * (∏ v : B, p v.1 (c v.1)) := fun c ↦ by
      rw [Cslib.Probability.PMF.pi_apply]
      have hcov : Finset.univ = A ∪ B := by
        ext v; simp only [Finset.mem_union, Finset.mem_univ, true_iff, B, Finset.mem_sdiff,
          true_and]; exact em (v ∈ A)
      rw [hcov, Finset.prod_union disjoint_sdiff_self_right]
      congr 1
      · rw [Finset.univ_eq_attach]; exact (Finset.prod_attach A fun v ↦ p v (c v)).symm
      · rw [Finset.univ_eq_attach]; exact (Finset.prod_attach B fun v ↦ p v (c v)).symm
    rw [Fintype.sum_equiv e _
        (fun pair ↦ if cA = pair.1 then
          (∏ v : A, p v.1 (pair.1 v)) * (∏ v : B, p v.1 (pair.2 v)) else 0)
        (fun c ↦ by
          dsimp only [e, Equiv.coe_fn_mk]
          by_cases h : cA = fun v ↦ c v.1
          · simp only [h, ↓reduceIte]; exact hprod c
          · simp [h])]
    rw [Fintype.sum_prod_type]
    have houter : ∀ ca : A → R,
        (∑ cb : B → R, if cA = ca then
          (∏ v : A, p v.1 (ca v)) * (∏ v : B, p v.1 (cb v)) else 0) =
        if ca = cA then ∏ v : A, p v.1 (cA v) else 0 := fun ca ↦ by
      by_cases hca : ca = cA
      · subst hca
        simp only [↓reduceIte, ← Finset.mul_sum]
        have hsum1 : (∑ cb : B → R, ∏ v : B, p v.1 (cb v)) = 1 := by
          have hts := (Cslib.Probability.PMF.pi fun v : B ↦ p v.1).tsum_coe
          rw [tsum_fintype] at hts
          simpa [Cslib.Probability.PMF.pi_apply] using hts
        rw [hsum1, mul_one]
      · have hne : cA ≠ ca := Ne.symm hca
        simp [hca, hne]
    simp_rw [houter]; simp
  have hmain : ∀ k ≤ T,
      (P₁.runStateFrom G r₀ cfg₁ (2 * k)).map (fun s (v : A) ↦ proj (s v.1)) =
        (P₂.runStateFrom G 0 cfg₂ k).map (fun s (v : A) ↦ s v.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.mul_zero, RadioProtocol.runStateFrom_zero, PMF.pure_map]
      congr 1; funext ⟨v, hv⟩; exact hinit v hv
    | succ k ih =>
      intro hk
      have hkl : k < T := by omega
      have hih := ih (by omega)
      let txA (sA : A → S₂) (cA : A → R) (u : V) : Option M :=
        if hu : u ∈ A then P₂.send k (sA ⟨u, hu⟩) (cA ⟨u, hu⟩) else none
      let stepA (sA : A → S₂) : PMF (A → S₂) :=
        (Cslib.Probability.PMF.pi fun v : A ↦ P₂.coin k (sA v)).map
          (fun cA v ↦ P₂.recv k (sA v) (cA v) (radioDeliver G (txA sA cA) v.1))
      have hstep_stut : ∀ s₁' ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k + 1)).support,
          (P₁.step G (r₀ + 2 * k + 1) s₁').map (fun s (v : A) ↦ proj (s v.1)) =
            PMF.pure (fun v : A ↦ proj (s₁' v.1)) := by
        intro s₁' hs₁'
        rw [RadioProtocol.step_eq_map_pi, PMF.map_comp]
        let μc := Cslib.Probability.PMF.pi fun v : V ↦ P₁.coin (r₀ + 2 * k + 1) (s₁' v)
        have hconst : μc.map ((fun s (v : A) ↦ proj (s v.1)) ∘ fun coins v ↦
              P₁.recv (r₀ + 2 * k + 1) (s₁' v) (coins v)
                (radioDeliver G (fun w ↦ P₁.send (r₀ + 2 * k + 1) (s₁' w) (coins w)) v)) =
            μc.map (fun _ (v : A) ↦ proj (s₁' v.1)) := by
          refine pmf_map_congr_comb μc _ _ fun c hc ↦ funext fun ⟨v, hv⟩ ↦ ?_
          have hcv : c v ∈ (P₁.coin (r₀ + 2 * k + 1) (s₁' v)).support := by
            rw [PMF.mem_support_iff] at hc ⊢
            intro h0; apply hc
            rw [Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ v) h0
          exact hstutter k hkl s₁' hs₁' v hv (c v) hcv _
        rw [hconst]
        ext y
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hy : y = fun v : A ↦ proj (s₁' v.1)
        · subst hy; simp only [↓reduceIte]; exact μc.tsum_coe
        · simp [hy]
      have hstep1 : ∀ s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support,
          (P₁.step G (r₀ + 2 * k) s₁).map (fun s (v : A) ↦ proj (s v.1)) =
            stepA (fun v : A ↦ proj (s₁ v.1)) := by
        intro s₁ hs₁
        rw [RadioProtocol.step_eq_map_pi, PMF.map_comp]
        let μc := Cslib.Probability.PMF.pi fun v : V ↦ P₁.coin (r₀ + 2 * k) (s₁ v)
        have hmap_eq : ∀ c ∈ μc.support,
            (fun (v : A) ↦ proj (P₁.recv (r₀ + 2 * k) (s₁ v.1) (c v.1)
              (radioDeliver G (fun u ↦ P₁.send (r₀ + 2 * k) (s₁ u) (c u)) v.1))) =
            (fun (v : A) ↦ P₂.recv k (proj (s₁ v.1)) (c v.1)
              (radioDeliver G
                (txA (fun u : A ↦ proj (s₁ u.1)) (fun u : A ↦ c u.1)) v.1)) := by
          intro c hc
          have hcv : ∀ u : V, c u ∈ (P₁.coin (r₀ + 2 * k) (s₁ u)).support := fun u ↦ by
            rw [PMF.mem_support_iff] at hc ⊢
            intro h0; apply hc
            rw [Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ u) h0
          funext ⟨v, hv⟩
          rw [hrecv k hkl s₁ hs₁ v hv (c v) (hcv v)]
          congr 1
          refine radioDeliver_congr G ?_ fun u hvu ↦ ?_
          · simp only [txA, hv, ↓reduceDIte]
            exact hsend k hkl s₁ hs₁ v hv (c v) (hcv v)
          · by_cases hu : u ∈ A
            · simp only [txA, hu, ↓reduceDIte]
              exact hsend k hkl s₁ hs₁ u hu (c u) (hcv u)
            · simp only [txA, hu, ↓reduceDIte]
              exact hsil₁ k hkl s₁ hs₁ v hv u hvu hu (c u) (hcv u)
        have hrew : μc.map ((fun s (v : A) ↦ proj (s v.1)) ∘ fun coins v ↦
              P₁.recv (r₀ + 2 * k) (s₁ v) (coins v)
                (radioDeliver G (fun w ↦ P₁.send (r₀ + 2 * k) (s₁ w) (coins w)) v)) =
            (μc.map (fun c (v : A) ↦ c v.1)).map
              (fun cA (v : A) ↦ P₂.recv k (proj (s₁ v.1)) (cA v)
                (radioDeliver G (txA (fun u : A ↦ proj (s₁ u.1)) cA) v.1)) := by
          rw [PMF.map_comp]
          exact pmf_map_congr_comb μc _ _ hmap_eq
        rw [hrew, hpi_restrict]
        have hcoin_eq : (fun v : A ↦ P₁.coin (r₀ + 2 * k) (s₁ v.1)) =
            fun v : A ↦ P₂.coin k (proj (s₁ v.1)) :=
          funext fun ⟨v, hv⟩ ↦ hcoin k hkl s₁ hs₁ v hv
        rw [hcoin_eq]
      have hstep2 : ∀ s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support,
          (P₂.step G k s₂).map (fun s (v : A) ↦ s v.1) =
            stepA (fun v : A ↦ s₂ v.1) := by
        intro s₂ hs₂
        rw [RadioProtocol.step_eq_map_pi, PMF.map_comp]
        let μc := Cslib.Probability.PMF.pi fun v : V ↦ P₂.coin k (s₂ v)
        have hmap_eq : ∀ c ∈ μc.support,
            (fun (v : A) ↦ P₂.recv k (s₂ v.1) (c v.1)
              (radioDeliver G (fun u ↦ P₂.send k (s₂ u) (c u)) v.1)) =
            (fun (v : A) ↦ P₂.recv k (s₂ v.1) (c v.1)
              (radioDeliver G (txA (fun u : A ↦ s₂ u.1) (fun u : A ↦ c u.1)) v.1)) := by
          intro c hc
          have hcv : ∀ u : V, c u ∈ (P₂.coin k (s₂ u)).support := fun u ↦ by
            rw [PMF.mem_support_iff] at hc ⊢
            intro h0; apply hc
            rw [Cslib.Probability.PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ u) h0
          funext ⟨v, hv⟩
          congr 1
          refine radioDeliver_congr G (by simp [txA, hv]) fun u hvu ↦ ?_
          by_cases hu : u ∈ A
          · simp [txA, hu]
          · simp only [txA, hu, ↓reduceDIte]
            exact hsil₂ k hkl s₂ hs₂ v hv u hvu hu (c u) (hcv u)
        have hrew : μc.map ((fun s (v : A) ↦ s v.1) ∘ fun coins v ↦
              P₂.recv k (s₂ v) (coins v)
                (radioDeliver G (fun w ↦ P₂.send k (s₂ w) (coins w)) v)) =
            (μc.map (fun c (v : A) ↦ c v.1)).map
              (fun cA (v : A) ↦ P₂.recv k (s₂ v.1) (cA v)
                (radioDeliver G (txA (fun u : A ↦ s₂ u.1) cA) v.1)) := by
          rw [PMF.map_comp]
          exact pmf_map_congr_comb μc _ _ hmap_eq
        rw [hrew, hpi_restrict]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, RadioProtocol.runStateFrom_succ,
        PMF.map_bind]
      have hdrop_stut :
          (P₁.runStateFrom G r₀ cfg₁ (2 * k + 1)).bind
            (fun s₁' ↦ (P₁.step G (r₀ + (2 * k + 1)) s₁').map (fun s (v : A) ↦ proj (s v.1))) =
          (P₁.runStateFrom G r₀ cfg₁ (2 * k + 1)).map (fun s (v : A) ↦ proj (s v.1)) := by
        rw [← PMF.bind_pure_comp]
        ext out; simp only [PMF.bind_apply]
        refine tsum_congr fun s₁' ↦ ?_
        by_cases hs₁' : s₁' ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k + 1)).support
        · rw [show r₀ + (2 * k + 1) = r₀ + 2 * k + 1 by omega, hstep_stut s₁' hs₁']; rfl
        · have hz : P₁.runStateFrom G r₀ cfg₁ (2 * k + 1) s₁' = 0 := by
            simpa [PMF.mem_support_iff] using hs₁'
          simp [hz]
      rw [hdrop_stut, RadioProtocol.runStateFrom_succ, RadioProtocol.runStateFrom_succ,
        Nat.zero_add, PMF.map_bind, PMF.map_bind]
      have hbind1 :
          (P₁.runStateFrom G r₀ cfg₁ (2 * k)).bind
            (fun s₁ ↦ (P₁.step G (r₀ + 2 * k) s₁).map (fun s (v : A) ↦ proj (s v.1))) =
          ((P₁.runStateFrom G r₀ cfg₁ (2 * k)).map
            (fun s (v : A) ↦ proj (s v.1))).bind stepA := by
        rw [PMF.bind_map]
        ext out; simp only [PMF.bind_apply]
        refine tsum_congr fun s₁ ↦ ?_
        by_cases hs₁ : s₁ ∈ (P₁.runStateFrom G r₀ cfg₁ (2 * k)).support
        · rw [hstep1 s₁ hs₁]; rfl
        · have hz : P₁.runStateFrom G r₀ cfg₁ (2 * k) s₁ = 0 := by
            simpa [PMF.mem_support_iff] using hs₁
          simp [hz]
      have hbind2 :
          (P₂.runStateFrom G 0 cfg₂ k).bind
            (fun s₂ ↦ (P₂.step G k s₂).map (fun s (v : A) ↦ s v.1)) =
          ((P₂.runStateFrom G 0 cfg₂ k).map (fun s (v : A) ↦ s v.1)).bind stepA := by
        rw [PMF.bind_map]
        ext out; simp only [PMF.bind_apply]
        refine tsum_congr fun s₂ ↦ ?_
        by_cases hs₂ : s₂ ∈ (P₂.runStateFrom G 0 cfg₂ k).support
        · rw [hstep2 s₂ hs₂]; rfl
        · have hz : P₂.runStateFrom G 0 cfg₂ k s₂ = 0 := by
            simpa [PMF.mem_support_iff] using hs₂
          simp [hz]
      rw [hbind1, hbind2, hih]
  exact hmain T le_rfl

end ScaleWeightDriftAndLazyRevelation

end Papers.arxiv_2303_16832
