module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.UnitSquaresGreedy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 (Part 2): Self-Contained Polynomial-Time Two-Sided MWU LP Solver

This module implements a self-contained, unconditional step-counted `TimeM ℕ` two-sided
multiplicative-weights LP solver for generalized MMGSC with unit squares:

* `timeSumR`: step-counted real-valued summation over a list.
* `mwuAttempt`: `O(n^4)` feasibility oracle that returns a fractional set cover with fractional
  membership at most `4 * M` whenever accepted, and is guaranteed to accept whenever
  `mmgscOpt S S' Q ≤ M`.
* `mwuSearchM`: `O(n^5)` linear search over `M = 1, ..., |Q|` returning `(M, x)` with
  `M ≤ mmgscOpt S S' Q` and `fracMemb S' Q x ≤ 4 * M`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### List Folding & Geometric Intersection Helpers -/

private theorem ret_foldl_and' {α : Type} (p : α → Bool) (acc : Bool) (l : List α) :
    l.foldl (fun b a ↦ b && p a) acc = (acc && l.all p) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

private theorem ret_foldl_or {α : Type} (p : α → Bool) (acc : Bool) (l : List α) :
    l.foldl (fun b a ↦ b || p a) acc = (acc || l.any p) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- Arithmetic characterization of when a unit square intersects `gridCell i j`. -/
theorem unitSquare_inter_gridCell_iff (i j : ℤ) (q : UnitSquare) :
    ((q : Set (Point 2)) ∩ gridCell i j).Nonempty ↔
      (i : ℝ) ≤ q.x ∧ q.x < (i : ℝ) + 2 ∧ (j : ℝ) ≤ q.y ∧ q.y < (j : ℝ) + 2 := by
  constructor
  · rintro ⟨r, hrq, hrc⟩
    rw [SetLike.mem_coe, mem_unitSquare_iff] at hrq
    rw [mem_gridCell_iff] at hrc
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨mkPt2 (max (i : ℝ) (q.x - 1)) (max (j : ℝ) (q.y - 1)), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_unitSquare_iff, mkPt2_zero, mkPt2_one]
      exact ⟨le_max_right _ _, max_le hx1 (by linarith),
        le_max_right _ _, max_le hy1 (by linarith)⟩
    · rw [mem_gridCell_iff]
      simp only [mkPt2_zero, mkPt2_one]
      exact ⟨le_max_left _ _, max_lt (by linarith) (by linarith),
        le_max_left _ _, max_lt (by linarith) (by linarith)⟩

/-! ### Self-Contained Polynomial-Time Two-Sided MWU LP Solver -/

/-- State of the two-sided multiplicative-weights solver for a fixed target membership `M ≥ 1`. -/
private structure MWUState where
  cnt : UnitSquare → ℕ
  cov : Point 2 → ℕ
  hit : Point 2 → ℕ
  u : Point 2 → ℝ
  w : Point 2 → ℝ

/-- Step-counted sum over a list of `ℝ` values. -/
def timeSumR {α : Type} (f : α → ℝ) (l : List α) : TimeM ℕ ℝ :=
  timeFoldl (fun acc a ↦ tickRet (acc + f a)) 0 l

/-- Return value of `timeSumR` is `(l.map f).sum`. -/
theorem ret_timeSumR {α : Type} (f : α → ℝ) (l : List α) :
    (timeSumR f l).ret = (l.map f).sum := by
  unfold timeSumR
  rw [ret_timeFoldl]
  simp only [ret_tickRet]
  have hgen : ∀ (acc : ℝ) (xs : List α),
      xs.foldl (fun s a ↦ s + f a) acc = acc + (xs.map f).sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  simpa using hgen 0 l

/-- Linear time bound for `timeSumR`. -/
theorem time_timeSumR_le {α : Type} (f : α → ℝ) (l : List α) :
    (timeSumR f l).time ≤ 2 * l.length := by
  unfold timeSumR
  refine (time_timeFoldl_le _ 0 l 1 (fun _ _ _ ↦ by simp)).trans ?_
  omega

/-- Find the first square `q ∈ Qrem` satisfying the MWU ratio condition
`M * a(q) * W ≥ b(q) * U` in `O(|Qrem| * (|A| + |S'|))` steps. -/
private noncomputable def mwuFindSquare (M : ℕ) (A S' : List (Point 2)) (U W : ℝ)
    (u w : Point 2 → ℝ) : List UnitSquare → TimeM ℕ (Option UnitSquare)
  | [] => pure none
  | q :: qs => by
    classical
    exact do
      let a ← timeSumR (fun p ↦ if p ∈ q then u p else 0) A
      let b ← timeSumR (fun p' ↦ if p' ∈ q then w p' else 0) S'
      TimeM.tick 1
      if (M : ℝ) * a * W ≥ b * U then return some q
      else mwuFindSquare M A S' U W u w qs

private theorem mwuFindSquare_spec (M : ℕ) (A S' : List (Point 2)) (U W : ℝ)
    (u w : Point 2 → ℝ) (Qrem : List UnitSquare) :
    (match (mwuFindSquare M A S' U W u w Qrem).ret with
    | none => ∀ q ∈ Qrem,
        (M : ℝ) * ((A.map (fun p ↦ by classical exact if p ∈ q then u p else 0)).sum) * W <
        ((S'.map (fun p' ↦ by classical exact if p' ∈ q then w p' else 0)).sum) * U
    | some q => q ∈ Qrem ∧
        ((S'.map (fun p' ↦ by classical exact if p' ∈ q then w p' else 0)).sum) * U ≤
        (M : ℝ) * ((A.map (fun p ↦ by classical exact if p ∈ q then u p else 0)).sum) * W) := by
  classical
  induction Qrem with
  | nil => simp [mwuFindSquare]
  | cons q qs ih =>
    unfold mwuFindSquare
    simp only [TimeM.ret_bind, ret_timeSumR]
    split_ifs with hcond
    · simp only [TimeM.ret_pure]
      exact ⟨List.mem_cons_self .., hcond⟩
    · push Not at hcond
      cases hret : (mwuFindSquare M A S' U W u w qs).ret with
      | none =>
        rw [hret] at ih
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrs
        · exact hcond
        · exact ih r hrs
      | some r =>
        rw [hret] at ih
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

private theorem mwuFindSquare_time_le (M : ℕ) (A S' : List (Point 2)) (U W : ℝ)
    (u w : Point 2 → ℝ) (Qrem : List UnitSquare) :
    (mwuFindSquare M A S' U W u w Qrem).time ≤
      Qrem.length * (2 * A.length + 2 * S'.length + 1) := by
  classical
  induction Qrem with
  | nil => simp [mwuFindSquare]
  | cons q qs ih =>
    unfold mwuFindSquare
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := time_timeSumR_le (fun p ↦ if p ∈ q then u p else 0) A
    have h2 := time_timeSumR_le (fun p' ↦ if p' ∈ q then w p' else 0) S'
    split_ifs
    · simp only [TimeM.time_pure]
      nlinarith
    · nlinarith

/-- Fuel-bounded two-sided MWU loop. -/
private noncomputable def mwuLoop (M K : ℕ) (Srem S' : List (Point 2))
    (Qrem : List UnitSquare) : ℕ → MWUState → TimeM ℕ (Option MWUState)
  | 0, st => pure (if Srem.all (fun p ↦ decide (K ≤ st.cov p)) then some st else none)
  | fuel + 1, st => do
    let A ← timeFilter (fun p ↦ tickRet (decide (st.cov p < K))) Srem
    match A with
    | [] => pure (some st)
    | _ :: _ => do
      let U ← timeSumR st.u A
      let W ← timeSumR st.w S'
      let oq ← mwuFindSquare M A S' U W st.u st.w Qrem
      match oq with
      | none => pure none
      | some q => do
        TimeM.tick 1
        let st' : MWUState := by
          classical
          exact {
            cnt := fun r ↦ if r = q then st.cnt r + 1 else st.cnt r
            cov := fun p ↦ if p ∈ q then st.cov p + 1 else st.cov p
            hit := fun p' ↦ if p' ∈ q then st.hit p' + 1 else st.hit p'
            u := fun p ↦ if p ∈ q then st.u p / 2 else st.u p
            w := fun p' ↦ if p' ∈ q then st.w p' * (1 + 1 / (2 * (M : ℝ))) else st.w p'
          }
        mwuLoop M K Srem S' Qrem fuel st'

private noncomputable def mwuHitSum (Qrem : List UnitSquare) (cnt : UnitSquare → ℕ)
    (p : Point 2) : ℕ := by
  classical exact ∑ q ∈ Qrem.toFinset with p ∈ q, cnt q

private def MWUInv (M K : ℕ) (Srem S' : List (Point 2)) (Qrem : List UnitSquare)
    (st : MWUState) : Prop :=
  (∀ p ∈ Srem, st.cov p = mwuHitSum Qrem st.cnt p) ∧
  (∀ p' ∈ S', st.hit p' = mwuHitSum Qrem st.cnt p') ∧
  (∀ p ∈ Srem, st.u p = (1 / 2 : ℝ) ^ st.cov p) ∧
  (∀ p' ∈ S', st.w p' = (1 + 1 / (2 * (M : ℝ))) ^ st.hit p') ∧
  ((∑ p ∈ (toFset Srem) with st.cov p < K, st.u p) *
      (∑ p' ∈ (toFset S'), st.w p') ≤
    (Srem.length : ℝ) * (S'.length : ℝ)) ∧
  (∀ p' ∈ S', st.hit p' ≤ 4 * M * K)

private def mwuRemPot (K : ℕ) (Srem : List (Point 2)) (st : MWUState) : ℕ :=
  (Srem.map fun p ↦ K - st.cov p).sum

private theorem two_le_pow_two_mul (M : ℕ) (hM : 1 ≤ M) :
    (2 : ℝ) ≤ (1 + 1 / (2 * (M : ℝ))) ^ (2 * M) := by
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hbern := one_add_mul_le_pow (a := 1 / (2 * (M : ℝ)))
    (by linarith [div_nonneg zero_le_one hMpos.le]) (2 * M)
  have hmul : (2 * M : ℕ) * (1 / (2 * (M : ℝ))) = 1 := by
    push_cast
    field_simp
  linarith

private theorem mwuLoop_spec {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K)
    {Srem S' : List (Point 2)} {Qrem : List UnitSquare}
    (hSnd : Srem.Nodup) (hS'nd : S'.Nodup)
    (hS'ne : S' ≠ [])
    (hQhit : ∀ q ∈ Qrem, ∃ p' ∈ S', p' ∈ q)
    (hKbound : Srem.length * S'.length ≤ 2 ^ (K - 2)) :
    ∀ (fuel : ℕ) (st : MWUState),
      MWUInv M K Srem S' Qrem st →
      mwuRemPot K Srem st ≤ fuel →
      (∀ stFin, (mwuLoop M K Srem S' Qrem fuel st).ret = some stFin →
        (∀ p ∈ Srem, K ≤ stFin.cov p) ∧
        (∀ p ∈ Srem, stFin.cov p = mwuHitSum Qrem stFin.cnt p) ∧
        (∀ p' ∈ S', stFin.hit p' = mwuHitSum Qrem stFin.cnt p') ∧
        (∀ p' ∈ S', stFin.hit p' ≤ 4 * M * K)) ∧
      ((∃ xstar : UnitSquare → ℝ,
          IsNonnegFracCover (toFset Srem) (toFset Qrem) xstar ∧
          fracMemb (toFset S') (toFset Qrem) xstar ≤ M) →
        (mwuLoop M K Srem S' Qrem fuel st).ret.isSome) := by
  classical
  simp only [toFset_eq_toFinset]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hbound_hit : ∀ (st : MWUState), MWUInv M K Srem S' Qrem st →
      (∃ p ∈ Srem, st.cov p < K) → ∀ p' ∈ S', st.hit p' + 1 ≤ 4 * M * K := by
    intro st hinv ⟨p₀, hp₀, hp₀lt⟩ p' hp'
    have hU_ge : (1 / 2 : ℝ) ^ (K - 1) ≤
        ∑ p ∈ Srem.toFinset with st.cov p < K, st.u p := by
      have hmem : p₀ ∈ Srem.toFinset.filter (fun p ↦ st.cov p < K) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp₀, hp₀lt⟩
      have hnn : ∀ p ∈ Srem.toFinset.filter (fun p ↦ st.cov p < K), 0 ≤ st.u p := by
        intro p hp
        rw [hinv.2.2.1 p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)]
        positivity
      have h1 := Finset.single_le_sum hnn hmem
      rw [hinv.2.2.1 p₀ hp₀] at h1
      have hpow : (1 / 2 : ℝ) ^ (K - 1) ≤ (1 / 2 : ℝ) ^ st.cov p₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact hpow.trans h1
    have hW_ge : (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' ≤ ∑ r ∈ S'.toFinset, st.w r := by
      have hnn : ∀ r ∈ S'.toFinset, 0 ≤ st.w r := by
        intro r hr
        rw [hinv.2.2.2.1 r (List.mem_toFinset.mp hr)]
        positivity
      have h1 := Finset.single_le_sum hnn (List.mem_toFinset.mpr hp')
      rwa [hinv.2.2.2.1 p' hp'] at h1
    have hprod : (1 / 2 : ℝ) ^ (K - 1) * (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' ≤
        (Srem.length : ℝ) * (S'.length : ℝ) := by
      calc (1 / 2 : ℝ) ^ (K - 1) * (1 + 1 / (2 * (M : ℝ))) ^ st.hit p'
          ≤ (∑ p ∈ Srem.toFinset with st.cov p < K, st.u p) * (∑ r ∈ S'.toFinset, st.w r) :=
            mul_le_mul hU_ge hW_ge (by positivity)
              ((by positivity : (0 : ℝ) ≤ (1 / 2) ^ (K - 1)).trans hU_ge)
        _ ≤ (Srem.length : ℝ) * (S'.length : ℝ) := by
            simpa [toFset_eq_toFinset] using hinv.2.2.2.2.1
    have hKb : (Srem.length : ℝ) * (S'.length : ℝ) ≤ (2 : ℝ) ^ (K - 2) := by
      exact_mod_cast hKbound
    have hpow_le : (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' ≤ (2 : ℝ) ^ (2 * K - 3) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
      have hmul : (1 / 2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' ≤
          (2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 2) := by
        have hstep := mul_le_mul_of_nonneg_left (hprod.trans hKb) h2pos.le
        have hlhs : (2 : ℝ) ^ (K - 1) * ((1 / 2 : ℝ) ^ (K - 1) *
            (1 + 1 / (2 * (M : ℝ))) ^ st.hit p') =
            (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' := by
          calc (2 : ℝ) ^ (K - 1) * ((1 / 2 : ℝ) ^ (K - 1) *
                  (1 + 1 / (2 * (M : ℝ))) ^ st.hit p')
              = ((1 / 2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ (K - 1)) *
                  (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' := by ring
            _ = (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' := by rw [hmul, one_mul]
        linarith
      rw [← pow_add] at h1
      have hexp : K - 1 + (K - 2) = 2 * K - 3 := by omega
      rwa [hexp] at h1
    let q := st.hit p' / (2 * M)
    have h2q : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 * K - 3) := by
      calc (2 : ℝ) ^ q
          ≤ ((1 + 1 / (2 * (M : ℝ))) ^ (2 * M)) ^ q :=
            pow_le_pow_left₀ (by norm_num) (two_le_pow_two_mul M hM) q
        _ = (1 + 1 / (2 * (M : ℝ))) ^ (2 * M * q) := (pow_mul _ _ _).symm
        _ ≤ (1 + 1 / (2 * (M : ℝ))) ^ st.hit p' :=
            pow_le_pow_right₀
              (by linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 2 * M)])
              (Nat.mul_div_le (st.hit p') (2 * M))
        _ ≤ (2 : ℝ) ^ (2 * K - 3) := hpow_le
    have hq_le : q ≤ 2 * K - 3 := by
      by_contra hgt
      push Not at hgt
      have hlt : (2 : ℝ) ^ (2 * K - 3) < (2 : ℝ) ^ q :=
        pow_lt_pow_right₀ (by norm_num) hgt
      linarith
    have hdiv_lt : st.hit p' < 2 * M * (q + 1) := by
      have hpos : 0 < 2 * M := by omega
      have := Nat.lt_mul_div_succ (st.hit p') hpos
      omega
    have hmul_le : 2 * M * (q + 1) ≤ 2 * M * (2 * K - 2) :=
      Nat.mul_le_mul_left (2 * M) (by omega)
    have hfin : 2 * M * (2 * K - 2) ≤ 4 * M * K := by
      have : 2 * K - 2 ≤ 2 * K := by omega
      calc 2 * M * (2 * K - 2) ≤ 2 * M * (2 * K) := Nat.mul_le_mul_left _ this
        _ = 4 * M * K := by ring
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hpot
    unfold mwuLoop
    simp only [TimeM.ret_pure]
    have hall : ∀ p ∈ Srem, K ≤ st.cov p := by
      intro p hp
      have hzero : K - st.cov p = 0 := by
        have hle : K - st.cov p ≤ (Srem.map fun r ↦ K - st.cov r).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hp)
        have hpot0 : (Srem.map fun r ↦ K - st.cov r).sum = 0 := Nat.eq_zero_of_le_zero hpot
        omega
      omega
    have hallb : Srem.all (fun p ↦ decide (K ≤ st.cov p)) = true := by
      rw [List.all_eq_true]
      intro p hp
      exact decide_eq_true (hall p hp)
    simp only [hallb, ↓reduceIte]
    refine ⟨fun stFin hst ↦ ?_, fun _ ↦ rfl⟩
    cases hst
    exact ⟨hall, hinv.1, hinv.2.1, hinv.2.2.2.2.2⟩
  | succ fuel ih =>
    intro st hinv hpot
    unfold mwuLoop
    simp only [TimeM.ret_bind, ret_timeFilter, ret_tickRet]
    set A := Srem.filter (fun p ↦ decide (st.cov p < K)) with hA_def
    have hA_nd : A.Nodup := hSnd.filter _
    have hA_finset : A.toFinset = Srem.toFinset.filter (fun p ↦ st.cov p < K) := by
      ext p
      simp [hA_def]
    cases hA_eq : A with
    | nil =>
      simp only [TimeM.ret_pure]
      have hall : ∀ p ∈ Srem, K ≤ st.cov p := by
        intro p hp
        by_contra hlt
        push Not at hlt
        have hmem : p ∈ A := by
          rw [hA_def]
          exact List.mem_filter.mpr ⟨hp, decide_eq_true hlt⟩
        rw [hA_eq] at hmem
        cases hmem
      refine ⟨fun stFin hst ↦ ?_, fun _ ↦ rfl⟩
      cases hst
      exact ⟨hall, hinv.1, hinv.2.1, hinv.2.2.2.2.2⟩
    | cons a₀ As =>
      simp only [TimeM.ret_bind, ret_timeSumR]
      have ha₀_mem : a₀ ∈ A := by rw [hA_eq]; exact List.mem_cons_self ..
      have ha₀S : a₀ ∈ Srem ∧ st.cov a₀ < K := by
        rw [hA_def, List.mem_filter] at ha₀_mem
        exact ⟨ha₀_mem.1, of_decide_eq_true ha₀_mem.2⟩
      set U := ((a₀ :: As).map st.u).sum
      set W := (S'.map st.w).sum
      have hU_eq : U = ∑ p ∈ Srem.toFinset with st.cov p < K, st.u p := by
        rw [← hA_finset]
        dsimp only [U]
        rw [← hA_eq, List.sum_toFinset _ hA_nd]
      have hW_eq : W = ∑ p' ∈ S'.toFinset, st.w p' :=
        (List.sum_toFinset _ hS'nd).symm
      have hU_pos : 0 < U := by
        rw [hU_eq]
        refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨a₀,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha₀S.1, ha₀S.2⟩, ?_⟩
        · rw [hinv.2.2.1 p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)]; positivity
        · rw [hinv.2.2.1 a₀ ha₀S.1]; positivity
      have hW_pos : 0 < W := by
        obtain ⟨p'₀, hp'₀⟩ := List.exists_mem_of_ne_nil S' hS'ne
        rw [hW_eq]
        refine Finset.sum_pos' (fun p' hp' ↦ ?_) ⟨p'₀, List.mem_toFinset.mpr hp'₀, ?_⟩
        · rw [hinv.2.2.2.1 p' (List.mem_toFinset.mp hp')]; positivity
        · rw [hinv.2.2.2.1 p'₀ hp'₀]; positivity
      have hfind := mwuFindSquare_spec M (a₀ :: As) S' U W st.u st.w Qrem
      cases hoq : (mwuFindSquare M (a₀ :: As) S' U W st.u st.w Qrem).ret with
      | none =>
        rw [hoq] at hfind
        simp only [TimeM.ret_pure]
        refine ⟨fun stFin h ↦ (by cases h), fun ⟨xstar, hxstar, hfm⟩ ↦ ?_⟩
        exfalso
        have hlhs : (M : ℝ) * U * W ≤ ∑ q ∈ Qrem.toFinset, xstar q *
            ((M : ℝ) * (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) * W) := by
          have ha_eq : ∀ q : UnitSquare,
              (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) =
              ∑ p ∈ A.toFinset, if p ∈ q then st.u p else 0 := fun q ↦ by
            rw [← hA_eq, List.sum_toFinset _ hA_nd]
          simp_rw [ha_eq]
          have hswap : ∑ q ∈ Qrem.toFinset, xstar q *
                ((M : ℝ) * (∑ p ∈ A.toFinset, if p ∈ q then st.u p else 0) * W) =
              (M : ℝ) * W * ∑ p ∈ A.toFinset, st.u p * fracPointMemb p Qrem.toFinset xstar := by
            have h1 : ∀ q ∈ Qrem.toFinset,
                xstar q * ((M : ℝ) * (∑ p ∈ A.toFinset, if p ∈ q then st.u p else 0) * W) =
                (M : ℝ) * W * ∑ p ∈ A.toFinset, if p ∈ q then st.u p * xstar q else 0 := by
              intro q _
              rw [show xstar q * ((M : ℝ) * (∑ p ∈ A.toFinset, if p ∈ q then st.u p else 0) * W) =
                  (M : ℝ) * W * (xstar q * ∑ p ∈ A.toFinset, if p ∈ q then st.u p else 0) by ring,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              split_ifs <;> ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [fracPointMemb_eq_sum, Finset.mul_sum, Finset.sum_filter]
          rw [hswap]
          have hge : U ≤ ∑ p ∈ A.toFinset, st.u p * fracPointMemb p Qrem.toFinset xstar := by
            rw [hU_eq, ← hA_finset]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpS : p ∈ Srem :=
              (List.mem_filter.mp (by rw [← hA_def]; exact List.mem_toFinset.mp hp)).1
            have hunn : 0 ≤ st.u p := by rw [hinv.2.2.1 p hpS]; positivity
            have hcovp := hxstar.2 p (List.mem_toFinset.mpr hpS)
            nlinarith
          have hMW_nn : 0 ≤ (M : ℝ) * W := by positivity
          nlinarith
        have hrhs : ∑ q ∈ Qrem.toFinset, xstar q *
            (((S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum) * U) ≤
            (M : ℝ) * U * W := by
          have hb_eq : ∀ q : UnitSquare,
              ((S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum) =
              ∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0 := fun q ↦
            (List.sum_toFinset _ hS'nd).symm
          simp_rw [hb_eq]
          have hswap : ∑ q ∈ Qrem.toFinset, xstar q *
                ((∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0) * U) =
              U * ∑ p' ∈ S'.toFinset, st.w p' * fracPointMemb p' Qrem.toFinset xstar := by
            have h1 : ∀ q ∈ Qrem.toFinset,
                xstar q * ((∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0) * U) =
                U * ∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' * xstar q else 0 := by
              intro q _
              rw [show xstar q * ((∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0) * U) =
                  U * (xstar q * ∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0) by ring,
                Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun p' _ ↦ ?_
              split_ifs <;> ring
            rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun p' _ ↦ ?_
            rw [fracPointMemb_eq_sum, Finset.mul_sum, Finset.sum_filter]
          rw [hswap]
          have hle : ∑ p' ∈ S'.toFinset, st.w p' * fracPointMemb p' Qrem.toFinset xstar ≤
              (M : ℝ) * W := by
            rw [hW_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun p' hp' ↦ ?_
            have hwnn : 0 ≤ st.w p' := by
              rw [hinv.2.2.2.1 p' (List.mem_toFinset.mp hp')]; positivity
            have hfp : fracPointMemb p' Qrem.toFinset xstar ≤ M :=
              (fracPointMemb_le_fracMemb hp').trans hfm
            nlinarith
          nlinarith
        have hpos_sum : (0 : ℝ) < ∑ q ∈ Qrem.toFinset, xstar q *
            ((M : ℝ) * (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) * W) :=
          lt_of_lt_of_le (by positivity) hlhs
        have hex_pos : ∃ q ∈ Qrem.toFinset, 0 < xstar q := by
          by_contra hall0
          push Not at hall0
          have h0 : ∑ q ∈ Qrem.toFinset, xstar q *
              ((M : ℝ) * (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) * W) = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hx0 : xstar q = 0 := le_antisymm (hall0 q hq) (hxstar.1 q hq)
            simp [hx0]
          linarith
        have hstrict : ∑ q ∈ Qrem.toFinset, xstar q *
              ((M : ℝ) * (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) * W) <
            ∑ q ∈ Qrem.toFinset, xstar q *
              (((S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum) * U) := by
          refine Finset.sum_lt_sum (fun q hq ↦ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hfind q (List.mem_toFinset.mp hq)).le (hxstar.1 q hq)
          · obtain ⟨q₀, hq₀, hxq₀⟩ := hex_pos
            exact ⟨q₀, hq₀, mul_lt_mul_of_pos_left (hfind q₀ (List.mem_toFinset.mp hq₀)) hxq₀⟩
        linarith
      | some q =>
        rw [hoq] at hfind
        obtain ⟨hqQrem, hratio⟩ := hfind
        simp only [TimeM.ret_bind]
        let st' : MWUState := {
          cnt := fun r ↦ if r = q then st.cnt r + 1 else st.cnt r
          cov := fun p ↦ if p ∈ q then st.cov p + 1 else st.cov p
          hit := fun p' ↦ if p' ∈ q then st.hit p' + 1 else st.hit p'
          u := fun p ↦ if p ∈ q then st.u p / 2 else st.u p
          w := fun p' ↦ if p' ∈ q then st.w p' * (1 + 1 / (2 * (M : ℝ))) else st.w p'
        }
        have hb_pos : 0 < ((S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum) := by
          obtain ⟨p'₀, hp'₀, hp'₀q⟩ := hQhit q hqQrem
          rw [← List.sum_toFinset _ hS'nd]
          refine Finset.sum_pos' (fun p' hp' ↦ ?_) ⟨p'₀, List.mem_toFinset.mpr hp'₀, ?_⟩
          · split_ifs
            · rw [hinv.2.2.2.1 p' (List.mem_toFinset.mp hp')]; positivity
            · exact le_rfl
          · simp only [hp'₀q, ↓reduceIte]
            rw [hinv.2.2.2.1 p'₀ hp'₀]; positivity
        have ha_pos : 0 < (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) := by
          by_contra hle
          push Not at hle
          have h1 : (M : ℝ) *
              (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) * W ≤ 0 := by
            have hMW : 0 ≤ (M : ℝ) * W := by positivity
            nlinarith
          have h2 : 0 < ((S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum) * U := by positivity
          linarith
        have hex_act : ∃ p ∈ Srem, st.cov p < K ∧ p ∈ q := by
          by_contra hnone
          push Not at hnone
          have h0 : (((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum) = 0 := by
            rw [← List.sum_toFinset _ (by rw [← hA_eq]; exact hA_nd)]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpA : p ∈ A := by rw [hA_eq]; exact List.mem_toFinset.mp hp
            rw [hA_def, List.mem_filter] at hpA
            have hnotq : p ∉ q := hnone p hpA.1 (of_decide_eq_true hpA.2)
            simp [hnotq]
          linarith
        have hpot' : mwuRemPot K Srem st' ≤ fuel := by
          obtain ⟨p₁, hp₁S, hp₁lt, hp₁q⟩ := hex_act
          have hlt : mwuRemPot K Srem st' < mwuRemPot K Srem st := by
            unfold mwuRemPot
            rw [← List.sum_toFinset _ hSnd, ← List.sum_toFinset _ hSnd]
            refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₁, List.mem_toFinset.mpr hp₁S, ?_⟩
            · simp only [st']
              split_ifs <;> omega
            · simp only [st', hp₁q, ↓reduceIte]
              omega
          omega
        have hinv' : MWUInv M K Srem S' Qrem st' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            simp only [st']
            rw [hinv.1 p hp]
            simp only [mwuHitSum]
            by_cases hpq : p ∈ q
            · simp only [hpq, ↓reduceIte]
              have hmem : q ∈ Qrem.toFinset.filter (fun r ↦ p ∈ r) :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqQrem, hpq⟩
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              simp only [↓reduceIte]
              have hcongr : ∑ r ∈ (Qrem.toFinset.filter fun r ↦ p ∈ r).erase q,
                    (if r = q then st.cnt r + 1 else st.cnt r) =
                  ∑ r ∈ (Qrem.toFinset.filter fun r ↦ p ∈ r).erase q, st.cnt r :=
                Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
              rw [hcongr]
              omega
            · simp only [hpq, ↓reduceIte]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hne : r ≠ q := fun heq ↦ hpq (heq ▸ (Finset.mem_filter.mp hr).2)
              simp [hne]
          · intro p' hp'
            simp only [st']
            rw [hinv.2.1 p' hp']
            simp only [mwuHitSum]
            by_cases hp'q : p' ∈ q
            · simp only [hp'q, ↓reduceIte]
              have hmem : q ∈ Qrem.toFinset.filter (fun r ↦ p' ∈ r) :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqQrem, hp'q⟩
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              simp only [↓reduceIte]
              have hcongr : ∑ r ∈ (Qrem.toFinset.filter fun r ↦ p' ∈ r).erase q,
                    (if r = q then st.cnt r + 1 else st.cnt r) =
                  ∑ r ∈ (Qrem.toFinset.filter fun r ↦ p' ∈ r).erase q, st.cnt r :=
                Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
              rw [hcongr]
              omega
            · simp only [hp'q, ↓reduceIte]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hne : r ≠ q := fun heq ↦ hp'q (heq ▸ (Finset.mem_filter.mp hr).2)
              simp [hne]
          · intro p hp
            simp only [st']
            split_ifs
            · rw [hinv.2.2.1 p hp, pow_succ]; ring
            · exact hinv.2.2.1 p hp
          · intro p' hp'
            simp only [st']
            split_ifs
            · rw [hinv.2.2.2.1 p' hp', pow_succ]
            · exact hinv.2.2.2.1 p' hp'
          · simp only [toFset_eq_toFinset]
            set a := ((a₀ :: As).map fun p ↦ if p ∈ q then st.u p else 0).sum
            set b := (S'.map fun p' ↦ if p' ∈ q then st.w p' else 0).sum
            have ha_eq : a = ∑ p ∈ Srem.toFinset with st.cov p < K,
                if p ∈ q then st.u p else 0 := by
              rw [← hA_finset]
              dsimp only [a]
              rw [← hA_eq, List.sum_toFinset _ hA_nd]
            have hb_eq : b = ∑ p' ∈ S'.toFinset, if p' ∈ q then st.w p' else 0 :=
              (List.sum_toFinset _ hS'nd).symm
            have hU'_le : ∑ p ∈ Srem.toFinset with st'.cov p < K, st'.u p ≤ U - a / 2 := by
              have hsub : Srem.toFinset.filter (fun p ↦ st'.cov p < K) ⊆
                  Srem.toFinset.filter (fun p ↦ st.cov p < K) := by
                intro p hp
                obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
                refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
                simp only [st'] at hlt
                split_ifs at hlt <;> omega
              have hnn : ∀ p ∈ Srem.toFinset.filter (fun p ↦ st.cov p < K), 0 ≤ st'.u p := by
                intro p hp
                have hpS := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
                simp only [st']
                split_ifs
                · rw [hinv.2.2.1 p hpS]; positivity
                · rw [hinv.2.2.1 p hpS]; positivity
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnn p hp
              have h2 : ∑ p ∈ Srem.toFinset with st.cov p < K, st'.u p = U - a / 2 := by
                rw [hU_eq, ha_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                simp only [st']
                split_ifs <;> ring
              linarith
            have hW'_eq : ∑ p' ∈ S'.toFinset, st'.w p' = W + b / (2 * (M : ℝ)) := by
              rw [hW_eq, hb_eq, Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p' _ ↦ ?_
              simp only [st']
              split_ifs <;> ring
            have hUW_le : (U - a / 2) * (W + b / (2 * (M : ℝ))) ≤ U * W := by
              have hab : b * U ≤ (M : ℝ) * a * W := hratio
              have h1 : (U - a / 2) * (W + b / (2 * (M : ℝ))) - U * W =
                  (b * U - (M : ℝ) * a * W) / (2 * (M : ℝ)) - a * b / (4 * (M : ℝ)) := by
                field_simp
                ring
              have hterm1 : (b * U - (M : ℝ) * a * W) / (2 * (M : ℝ)) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              have hterm2 : 0 ≤ a * b / (4 * (M : ℝ)) := by positivity
              linarith
            have hW'_nn : 0 ≤ ∑ p' ∈ S'.toFinset, st'.w p' := by
              rw [hW'_eq]; positivity
            have hstep_mul : (∑ p ∈ Srem.toFinset with st'.cov p < K, st'.u p) *
                (∑ p' ∈ S'.toFinset, st'.w p') ≤ (U - a / 2) * (W + b / (2 * (M : ℝ))) := by
              rw [← hW'_eq]
              exact mul_le_mul_of_nonneg_right hU'_le hW'_nn
            rw [hU_eq, hW_eq] at hstep_mul hUW_le
            exact (hstep_mul.trans hUW_le).trans
              (by simpa [toFset_eq_toFinset] using hinv.2.2.2.2.1)
          · intro p' hp'
            have hbh := hbound_hit st hinv ⟨a₀, ha₀S.1, ha₀S.2⟩ p' hp'
            simp only [st']
            split_ifs <;> omega
        exact ih st' hinv' hpot'

private theorem mwuLoop_time_le (M K : ℕ) (Srem S' : List (Point 2))
    (Qrem : List UnitSquare) :
    ∀ (fuel : ℕ) (st : MWUState),
      (mwuLoop M K Srem S' Qrem fuel st).time ≤
        fuel * (6 * Srem.length + 2 * S'.length +
          Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1) := by
  intro fuel
  induction fuel with
  | zero => intro st; simp [mwuLoop]
  | succ fuel ih =>
    intro st
    unfold mwuLoop
    simp only [TimeM.time_bind]
    have hfilt := time_timeFilter_le
      (fun p ↦ tickRet (decide (st.cov p < K))) Srem 1 (fun _ _ ↦ by simp)
    set A := (timeFilter (fun p ↦ tickRet (decide (st.cov p < K))) Srem).ret
    have hAlen : A.length ≤ Srem.length := by
      simp only [A, ret_timeFilter]
      exact List.length_filter_le _ _
    cases hA : A with
    | nil =>
      simp only [TimeM.time_pure, add_zero]
      have hstep : Srem.length * (1 + 1) ≤
          6 * Srem.length + 2 * S'.length +
            Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1 := by omega
      calc (timeFilter (fun p ↦ tickRet (decide (st.cov p < K))) Srem).time
          ≤ Srem.length * (1 + 1) := hfilt
        _ ≤ 1 * (6 * Srem.length + 2 * S'.length +
              Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1) := by omega
        _ ≤ (fuel + 1) * (6 * Srem.length + 2 * S'.length +
              Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1) :=
            Nat.mul_le_mul_right _ (by omega)
    | cons a₀ As =>
      simp only [TimeM.time_bind]
      have hU := time_timeSumR_le st.u (a₀ :: As)
      have hW := time_timeSumR_le st.w S'
      have hfind := mwuFindSquare_time_le M (a₀ :: As) S'
        (timeSumR st.u (a₀ :: As)).ret (timeSumR st.w S').ret st.u st.w Qrem
      have hAlen' : (a₀ :: As).length ≤ Srem.length := hA ▸ hAlen
      cases (mwuFindSquare M (a₀ :: As) S'
          (timeSumR st.u (a₀ :: As)).ret (timeSumR st.w S').ret st.u st.w Qrem).ret with
      | none =>
        simp only [TimeM.time_pure]
        have hfind' : (mwuFindSquare M (a₀ :: As) S' (timeSumR st.u (a₀ :: As)).ret
            (timeSumR st.w S').ret st.u st.w Qrem).time ≤
            Qrem.length * (2 * Srem.length + 2 * S'.length + 1) :=
          hfind.trans (Nat.mul_le_mul_left _ (by omega))
        nlinarith
      | some q =>
        simp only [TimeM.time_bind, TimeM.time_tick]
        have hfind' : (mwuFindSquare M (a₀ :: As) S' (timeSumR st.u (a₀ :: As)).ret
            (timeSumR st.w S').ret st.u st.w Qrem).time ≤
            Qrem.length * (2 * Srem.length + 2 * S'.length + 1) :=
          hfind.trans (Nat.mul_le_mul_left _ (by omega))
        refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _) _) _) _).trans ?_
        nlinarith

/-- Step-counted two-sided MWU feasibility test for target `M ≥ 1` on deduplicated inputs. -/
noncomputable def mwuAttempt (S S' : List (Point 2)) (Q : List UnitSquare) (M : ℕ) :
    TimeM ℕ (Option (UnitSquare → ℝ)) := do
  let Q0 ← timeFilter (fun q ↦
    timeFoldl (fun ok p' ↦ by classical exact tickRet (ok && decide (p' ∉ q)))
      true S') Q
  let Qrem ← timeFilter (fun q ↦
    timeFoldl (fun hit p' ↦ by classical exact tickRet (hit || decide (p' ∈ q)))
      false S') Q
  let Srem ← timeFilter (fun p ↦
    timeFoldl (fun uncov q ↦ by classical exact tickRet (uncov && decide (p ∉ q)))
      true Q0) S
  if Srem.isEmpty then
    return some (fun q ↦ by classical exact if q ∈ Q0 then 1 else 0)
  else
    let K := Nat.clog 2 (Srem.length * S'.length) + 2
    let st0 : MWUState := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    let res ← mwuLoop M K Srem S' Qrem (K * Srem.length) st0
    match res with
    | none => return none
    | some stFin =>
      return some (fun q ↦ by
        classical exact if q ∈ Q0 then 1 else min ((stFin.cnt q : ℝ) / (K : ℝ)) 1)

/-- Soundness and completeness of `mwuAttempt`: any returned `x` is a fractional set cover with
`fracMemb ≤ 4 * M`, and whenever `mmgscOpt ≤ M` a fractional set cover is returned. -/
theorem mwuAttempt_spec {S S' : List (Point 2)} {Q : List UnitSquare} {M : ℕ}
    (hSnd : S.Nodup) (hS'nd : S'.Nodup) (hM : 1 ≤ M) :
    (∀ x, (mwuAttempt S S' Q M).ret = some x →
      IsFracSetCover (toFset S) (toFset Q) x ∧
      fracMemb (toFset S') (toFset Q) x ≤ 4 * (M : ℝ)) ∧
    ((IsSetCover (toFset S) (toFset Q) ∧
        mmgscOpt (toFset S) (toFset S') (toFset Q) ≤ M) →
      (mwuAttempt S S' Q M).ret.isSome) := by
  classical
  simp only [toFset_eq_toFinset]
  unfold mwuAttempt
  simp only [TimeM.ret_bind, ret_timeFilter, ret_timeFoldl, ret_tickRet]
  set Q0 := Q.filter (fun q ↦ S'.foldl (fun ok p' ↦ ok && decide (p' ∉ q)) true)
  set Qrem := Q.filter (fun q ↦ S'.foldl (fun hit p' ↦ hit || decide (p' ∈ q)) false)
  set Srem := S.filter (fun p ↦ Q0.foldl (fun uncov q ↦ uncov && decide (p ∉ q)) true)
  have hQ0_mem : ∀ q, q ∈ Q0 ↔ q ∈ Q ∧ ∀ p' ∈ S', p' ∉ q := by
    intro q
    simp only [Q0, List.mem_filter, ret_foldl_and', Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
  have hQrem_mem : ∀ q, q ∈ Qrem ↔ q ∈ Q ∧ ∃ p' ∈ S', p' ∈ q := by
    intro q
    simp only [Qrem, List.mem_filter, ret_foldl_or, Bool.false_or, List.any_eq_true,
      decide_eq_true_eq]
  have hSrem_mem : ∀ p, p ∈ Srem ↔ p ∈ S ∧ ∀ q ∈ Q0, p ∉ q := by
    intro p
    simp only [Srem, List.mem_filter, ret_foldl_and', Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
  by_cases hSem : Srem.isEmpty = true
  · simp only [hSem, ↓reduceIte, TimeM.ret_pure]
    have hSrem_nil : Srem = [] := List.isEmpty_iff.mp hSem
    refine ⟨fun x hx ↦ ?_, fun _ ↦ rfl⟩
    cases hx
    refine ⟨⟨fun q _ ↦ by dsimp only; split_ifs <;> norm_num, fun p hp ↦ ?_⟩, ?_⟩
    · have hpnot : p ∉ Srem := by rw [hSrem_nil]; simp
      have hex : ∃ q ∈ Q0, p ∈ q := by
        by_contra hno
        push Not at hno
        exact hpnot ((hSrem_mem p).mpr ⟨List.mem_toFinset.mp hp, hno⟩)
      obtain ⟨q, hq0, hpq⟩ := hex
      rw [fracPointMemb_eq_sum]
      have hmem : q ∈ Q.toFinset.filter (fun r ↦ p ∈ r) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hQ0_mem q).mp hq0).1, hpq⟩
      have hle := Finset.single_le_sum (f := fun r ↦ if r ∈ Q0 then (1 : ℝ) else 0)
        (fun r _ ↦ by split_ifs <;> norm_num) hmem
      simpa [hq0] using hle
    · rw [fracMemb_le_iff (by positivity)]
      intro p' hp'
      rw [fracPointMemb_eq_sum]
      have h0 : ∑ q ∈ Q.toFinset with p' ∈ q, (if q ∈ Q0 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hp'q := (Finset.mem_filter.mp hq).2
        have hnot0 : q ∉ Q0 := fun h0 ↦ ((hQ0_mem q).mp h0).2 p' (List.mem_toFinset.mp hp') hp'q
        simp [hnot0]
      rw [h0]
      positivity
  · have hSemF : Srem.isEmpty = false := Bool.eq_false_iff.mpr hSem
    simp only [hSemF, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
    have hSrem_ne : Srem ≠ [] := fun h ↦ hSem (List.isEmpty_iff.mpr h)
    set K := Nat.clog 2 (Srem.length * S'.length) + 2
    set st0 : MWUState := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    by_cases hS'nil : S' = []
    · have hQrem_nil : Qrem = [] := by
        cases hq : Qrem with
        | nil => rfl
        | cons q qs =>
          have hmem : q ∈ Qrem := by rw [hq]; exact List.mem_cons_self ..
          obtain ⟨_, p', hp', _⟩ := (hQrem_mem q).mp hmem
          rw [hS'nil] at hp'
          cases hp'
      have hfuel_pos : 1 ≤ K * Srem.length := by
        have hlen : 1 ≤ Srem.length := List.length_pos_iff.mpr hSrem_ne
        have hK2 : 2 ≤ K := by omega
        nlinarith
      obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K * Srem.length ≠ 0)
      have hloop_none : (mwuLoop M K Srem S' Qrem (K * Srem.length) st0).ret = none := by
        rw [hf', hQrem_nil]
        unfold mwuLoop
        simp only [TimeM.ret_bind, ret_timeFilter, ret_tickRet]
        have hfilt_eq : Srem.filter (fun p ↦ decide (st0.cov p < K)) = Srem :=
          List.filter_eq_self.mpr fun p _ ↦ decide_eq_true (by simp [st0, K])
        rw [hfilt_eq]
        cases hsr : Srem with
        | nil => exact (hSrem_ne hsr).elim
        | cons a₀ As =>
          simp only [TimeM.ret_bind, mwuFindSquare, TimeM.ret_pure]
      rw [hloop_none]
      simp only [TimeM.ret_pure]
      refine ⟨fun _ h ↦ (by cases h), fun ⟨hcov, _⟩ ↦ ?_⟩
      exfalso
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil Srem hSrem_ne
      obtain ⟨hpS, hpNoQ0⟩ := (hSrem_mem p).mp hp
      obtain ⟨q, hqQ, hpq⟩ := hcov p (List.mem_toFinset.mpr hpS)
      have hq0 : q ∈ Q0 := (hQ0_mem q).mpr ⟨List.mem_toFinset.mp hqQ, fun p' hp' ↦ by
        rw [hS'nil] at hp'; cases hp'⟩
      exact hpNoQ0 q hq0 hpq
    · have hSrem_nd : Srem.Nodup := hSnd.filter _
      have hQhit : ∀ q ∈ Qrem, ∃ p' ∈ S', p' ∈ q := fun q hq ↦ ((hQrem_mem q).mp hq).2
      have hK2 : 2 ≤ K := by omega
      have hKbound : Srem.length * S'.length ≤ 2 ^ (K - 2) := by
        have hsub : K - 2 = Nat.clog 2 (Srem.length * S'.length) := by omega
        rw [hsub]
        exact Nat.le_pow_clog (by norm_num) (Srem.length * S'.length)
      have hinv0 : MWUInv M K Srem S' Qrem st0 := by
        refine ⟨fun _ _ ↦ by simp [st0, mwuHitSum], fun _ _ ↦ by simp [st0, mwuHitSum],
          fun _ _ ↦ by simp [st0], fun _ _ ↦ by simp [st0], ?_, fun _ _ ↦ by simp [st0]⟩
        simp only [toFset_eq_toFinset]
        have h1 : ∑ p ∈ Srem.toFinset with st0.cov p < K, st0.u p = (Srem.length : ℝ) := by
          have hfilt : Srem.toFinset.filter (fun p ↦ st0.cov p < K) = Srem.toFinset := by
            ext p; simp [st0, K]
          rw [hfilt]
          simp [st0, List.toFinset_card_of_nodup hSrem_nd]
        have h2 : ∑ p' ∈ S'.toFinset, st0.w p' = (S'.length : ℝ) := by
          simp [st0, List.toFinset_card_of_nodup hS'nd]
        rw [h1, h2]
      have hpot0 : mwuRemPot K Srem st0 ≤ K * Srem.length := by
        unfold mwuRemPot
        have hmap : Srem.map (fun p ↦ K - st0.cov p) = List.replicate Srem.length K := by
          simp [st0, List.map_const']
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
      have hspec := mwuLoop_spec hM hK2 hSrem_nd hS'nd hS'nil hQhit hKbound
        (K * Srem.length) st0 hinv0 hpot0
      refine ⟨fun x hx ↦ ?_, fun ⟨hcov, hopt⟩ ↦ ?_⟩
      · cases hres : (mwuLoop M K Srem S' Qrem (K * Srem.length) st0).ret with
        | none =>
          rw [hres] at hx
          simp only [TimeM.ret_pure] at hx
          cases hx
        | some stFin =>
          rw [hres] at hx
          simp only [TimeM.ret_pure] at hx
          cases hx
          obtain ⟨hcovFin, hcovEq, hhitEq, hhitLe⟩ := hspec.1 stFin hres
          have hKpos : (0 : ℝ) < K := by positivity
          refine ⟨⟨fun q _ ↦ ?_, fun p hp ↦ ?_⟩, ?_⟩
          · dsimp only
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
          · by_cases hex0 : ∃ q ∈ Q0, p ∈ q
            · obtain ⟨q, hq0, hpq⟩ := hex0
              rw [fracPointMemb_eq_sum]
              have hmem : q ∈ Q.toFinset.filter (fun r ↦ p ∈ r) :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hQ0_mem q).mp hq0).1, hpq⟩
              have hle := Finset.single_le_sum
                (f := fun r ↦ if r ∈ Q0 then (1 : ℝ) else min ((stFin.cnt r : ℝ) / K) 1)
                (fun r _ ↦ by
                  split_ifs
                  · exact zero_le_one
                  · exact le_min (by positivity) zero_le_one)
                hmem
              simpa [hq0] using hle
            · push Not at hex0
              have hpSrem : p ∈ Srem := (hSrem_mem p).mpr ⟨List.mem_toFinset.mp hp, hex0⟩
              by_cases hexbig : ∃ q ∈ Qrem.toFinset, p ∈ q ∧ K ≤ stFin.cnt q
              · obtain ⟨q, hqrem, hpq, hcntK⟩ := hexbig
                have hqQ : q ∈ Q.toFinset :=
                  List.mem_toFinset.mpr ((hQrem_mem q).mp (List.mem_toFinset.mp hqrem)).1
                have hqnot0 : q ∉ Q0 := by
                  intro hq0
                  obtain ⟨_, p', hp', hp'q⟩ := (hQrem_mem q).mp (List.mem_toFinset.mp hqrem)
                  exact ((hQ0_mem q).mp hq0).2 p' hp' hp'q
                rw [fracPointMemb_eq_sum]
                have hmem : q ∈ Q.toFinset.filter (fun r ↦ p ∈ r) :=
                  Finset.mem_filter.mpr ⟨hqQ, hpq⟩
                have hle := Finset.single_le_sum
                  (f := fun r ↦ if r ∈ Q0 then (1 : ℝ) else min ((stFin.cnt r : ℝ) / K) 1)
                  (fun r _ ↦ by
                    split_ifs
                    · exact zero_le_one
                    · exact le_min (by positivity) zero_le_one)
                  hmem
                have hdiv1 : (1 : ℝ) ≤ (stFin.cnt q : ℝ) / (K : ℝ) := by
                  rw [le_div_iff₀ hKpos, one_mul]
                  exact_mod_cast hcntK
                have hmin1 : min ((stFin.cnt q : ℝ) / (K : ℝ)) 1 = 1 := min_eq_right hdiv1
                simpa [hqnot0, hmin1] using hle
              · push Not at hexbig
                rw [fracPointMemb_eq_sum]
                have hsub : Qrem.toFinset.filter (fun r ↦ p ∈ r) ⊆
                    Q.toFinset.filter (fun r ↦ p ∈ r) := by
                  intro r hr
                  obtain ⟨hrrem, hpr⟩ := Finset.mem_filter.mp hr
                  exact Finset.mem_filter.mpr
                    ⟨List.mem_toFinset.mpr ((hQrem_mem r).mp (List.mem_toFinset.mp hrrem)).1, hpr⟩
                have hge1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (f := fun r ↦ if r ∈ Q0 then (1 : ℝ) else min ((stFin.cnt r : ℝ) / K) 1)
                  fun r _ _ ↦ by
                    split_ifs
                    · exact zero_le_one
                    · exact le_min (by positivity) zero_le_one
                have hsum_eq : ∑ r ∈ Qrem.toFinset with p ∈ r,
                    (if r ∈ Q0 then (1 : ℝ) else min ((stFin.cnt r : ℝ) / (K : ℝ)) 1) =
                    (∑ r ∈ Qrem.toFinset with p ∈ r, (stFin.cnt r : ℝ)) / (K : ℝ) := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun r hr ↦ ?_
                  obtain ⟨hrrem, hpr⟩ := Finset.mem_filter.mp hr
                  have hrnot0 : r ∉ Q0 := by
                    intro hr0
                    obtain ⟨_, p', hp', hp'r⟩ := (hQrem_mem r).mp (List.mem_toFinset.mp hrrem)
                    exact ((hQ0_mem r).mp hr0).2 p' hp' hp'r
                  have hltK : (stFin.cnt r : ℝ) / (K : ℝ) ≤ 1 := by
                    rw [div_le_one hKpos]
                    exact_mod_cast (hexbig r hrrem hpr).le
                  simp [hrnot0, min_eq_left hltK]
                rw [hsum_eq] at hge1
                have hcov_ge : (1 : ℝ) ≤ (∑ r ∈ Qrem.toFinset with p ∈ r, (stFin.cnt r : ℝ)) /
                    (K : ℝ) := by
                  rw [le_div_iff₀ hKpos, one_mul]
                  have hnat := hcovFin p hpSrem
                  rw [hcovEq p hpSrem, mwuHitSum] at hnat
                  exact_mod_cast hnat
                linarith
          · rw [fracMemb_le_iff (by positivity)]
            intro p' hp'
            have hp'L : p' ∈ S' := List.mem_toFinset.mp hp'
            rw [fracPointMemb_eq_sum]
            have hfilt_eq : Q.toFinset.filter (fun r ↦ p' ∈ r) =
                Qrem.toFinset.filter (fun r ↦ p' ∈ r) := by
              ext r
              simp only [Finset.mem_filter, List.mem_toFinset, hQrem_mem]
              exact ⟨fun ⟨hrQ, hp'r⟩ ↦ ⟨⟨hrQ, p', hp'L, hp'r⟩, hp'r⟩,
                fun ⟨⟨hrQ, _⟩, hp'r⟩ ↦ ⟨hrQ, hp'r⟩⟩
            rw [hfilt_eq]
            have hle_div : ∑ r ∈ Qrem.toFinset with p' ∈ r,
                (if r ∈ Q0 then (1 : ℝ) else min ((stFin.cnt r : ℝ) / (K : ℝ)) 1) ≤
                (∑ r ∈ Qrem.toFinset with p' ∈ r, (stFin.cnt r : ℝ)) / (K : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_le_sum fun r hr ↦ ?_
              obtain ⟨hrrem, hp'r⟩ := Finset.mem_filter.mp hr
              have hrnot0 : r ∉ Q0 := fun hr0 ↦ ((hQ0_mem r).mp hr0).2 p' hp'L hp'r
              simp only [hrnot0, ↓reduceIte]
              exact min_le_left _ _
            have hhit_le : (∑ r ∈ Qrem.toFinset with p' ∈ r, (stFin.cnt r : ℝ)) / (K : ℝ) ≤
                4 * (M : ℝ) := by
              rw [div_le_iff₀ hKpos]
              have hnat := hhitLe p' hp'L
              rw [hhitEq p' hp'L, mwuHitSum] at hnat
              have hcast : (∑ r ∈ Qrem.toFinset with p' ∈ r, (stFin.cnt r : ℝ)) ≤
                  (4 * M * K : ℕ) := by exact_mod_cast hnat
              push_cast at hcast
              linarith
            linarith
      · obtain ⟨Z, hZQ, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S'.toFinset) hcov
        let xstar : UnitSquare → ℝ := fun q ↦ if q ∈ Z then 1 else 0
        have hxstar_cov : IsNonnegFracCover (toFset Srem) (toFset Qrem) xstar := by
          simp only [toFset_eq_toFinset]
          refine ⟨fun q _ ↦ by simp only [xstar]; split_ifs <;> norm_num, fun p hp ↦ ?_⟩
          obtain ⟨hpS, hpNoQ0⟩ := (hSrem_mem p).mp (List.mem_toFinset.mp hp)
          obtain ⟨q, hqZ, hpq⟩ := hZcov p (List.mem_toFinset.mpr hpS)
          have hqQ : q ∈ Q := List.mem_toFinset.mp (hZQ hqZ)
          have hqnot0 : q ∉ Q0 := fun h0 ↦ hpNoQ0 q h0 hpq
          have hqrem : q ∈ Qrem := by
            refine (hQrem_mem q).mpr ⟨hqQ, ?_⟩
            by_contra hnone
            push Not at hnone
            exact hqnot0 ((hQ0_mem q).mpr ⟨hqQ, hnone⟩)
          rw [fracPointMemb_eq_sum]
          have hmem : q ∈ Qrem.toFinset.filter (fun r ↦ p ∈ r) :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hqrem, hpq⟩
          have hle := Finset.single_le_sum (f := xstar)
            (fun r _ ↦ by simp only [xstar]; split_ifs <;> norm_num) hmem
          simpa [xstar, hqZ] using hle
        have hxstar_fm : fracMemb (toFset S') (toFset Qrem) xstar ≤ (M : ℝ) := by
          simp only [toFset_eq_toFinset]
          rw [fracMemb_le_iff (by positivity)]
          intro p' hp'
          rw [fracPointMemb_eq_sum]
          have hsub : Qrem.toFinset.filter (fun r ↦ p' ∈ r) ⊆
              Q.toFinset.filter (fun r ↦ p' ∈ r) := by
            intro r hr
            obtain ⟨hrrem, hp'r⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr ((hQrem_mem r).mp (List.mem_toFinset.mp hrrem)).1, hp'r⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := xstar)
            fun r _ _ ↦ by simp only [xstar]; split_ifs <;> norm_num
          have hsumZ : ∑ r ∈ Q.toFinset with p' ∈ r, xstar r = (pointMemb p' Z : ℝ) := by
            rw [pointMemb_eq_card_filter]
            simp only [xstar, Finset.sum_boole]
            congr 2
            ext r
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨hZQ h2, h1⟩, h2⟩⟩
          rw [hsumZ] at hle1
          have hpm : pointMemb p' Z ≤ M :=
            (pointMemb_le_memb hp').trans (by omega)
          have hpmR : (pointMemb p' Z : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpm
          linarith
        have hsome := hspec.2 ⟨xstar, hxstar_cov, hxstar_fm⟩
        cases hres : (mwuLoop M K Srem S' Qrem (K * Srem.length) st0).ret with
        | none => rw [hres] at hsome; simp at hsome
        | some stFin => simp

private theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ a + b := by
  refine Nat.clog_le_of_le_pow ?_
  have ha : a ≤ 2 ^ a := (Nat.lt_two_pow_self (n := a)).le
  have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self (n := b)).le
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

/-- Polynomial `O(n^4)` time bound for `mwuAttempt`. -/
theorem mwuAttempt_time_le (S S' : List (Point 2)) (Q : List UnitSquare) (M : ℕ) :
    (mwuAttempt S S' Q M).time ≤ 40 * (S.length + S'.length + Q.length + 1) ^ 4 := by
  unfold mwuAttempt
  simp only [TimeM.time_bind]
  have hQ0 := time_timeFilter_le
    (fun q ↦ timeFoldl (fun ok p' ↦ by classical exact tickRet (ok && decide (p' ∉ q)))
      true S') Q (2 * S'.length)
    (fun q _ ↦ by
      refine (time_timeFoldl_le _ true S' 1 (fun _ _ _ ↦ by classical simp)).trans ?_
      omega)
  have hQrem := time_timeFilter_le
    (fun q ↦ timeFoldl (fun hit p' ↦ by classical exact tickRet (hit || decide (p' ∈ q)))
      false S') Q (2 * S'.length)
    (fun q _ ↦ by
      refine (time_timeFoldl_le _ false S' 1 (fun _ _ _ ↦ by classical simp)).trans ?_
      omega)
  set Q0 := (timeFilter (fun q ↦
    timeFoldl (fun ok p' ↦ by classical exact tickRet (ok && decide (p' ∉ q)))
      true S') Q).ret
  set Qrem := (timeFilter (fun q ↦
    timeFoldl (fun hit p' ↦ by classical exact tickRet (hit || decide (p' ∈ q)))
      false S') Q).ret
  have hQ0_len : Q0.length ≤ Q.length := by
    simp only [Q0, ret_timeFilter]; exact List.length_filter_le _ _
  have hQrem_len : Qrem.length ≤ Q.length := by
    simp only [Qrem, ret_timeFilter]; exact List.length_filter_le _ _
  have hSrem := time_timeFilter_le
    (fun p ↦ timeFoldl (fun uncov q ↦ by classical exact tickRet (uncov && decide (p ∉ q)))
      true Q0) S (2 * Q0.length)
    (fun p _ ↦ by
      refine (time_timeFoldl_le _ true Q0 1 (fun _ _ _ ↦ by classical simp)).trans ?_
      omega)
  set Srem := (timeFilter (fun p ↦
    timeFoldl (fun uncov q ↦ by classical exact tickRet (uncov && decide (p ∉ q)))
      true Q0) S).ret
  have hSrem_len : Srem.length ≤ S.length := by
    simp only [Srem, ret_timeFilter]; exact List.length_filter_le _ _
  set N := S.length + S'.length + Q.length + 1
  have hN1 : 1 ≤ N := by omega
  have hpre : Q.length * (2 * S'.length + 1) + Q.length * (2 * S'.length + 1) +
      S.length * (2 * Q0.length + 1) ≤ 9 * N ^ 2 := by
    have : Q0.length ≤ N := by omega
    have : Q.length ≤ N := by omega
    have : S.length ≤ N := by omega
    have : S'.length ≤ N := by omega
    nlinarith
  split_ifs
  · simp only [TimeM.time_pure]
    have hN24 : N ^ 2 ≤ N ^ 4 := by
      have h1 : 1 ≤ N ^ 2 := by nlinarith
      nlinarith
    omega
  · simp only [TimeM.time_bind]
    set K := Nat.clog 2 (Srem.length * S'.length) + 2
    have hK_le : K ≤ 2 * N := by
      have hc := clog_two_mul_le Srem.length S'.length
      omega
    have hloop := mwuLoop_time_le M K Srem S' Qrem (K * Srem.length)
      ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    have hbody : 6 * Srem.length + 2 * S'.length +
        Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1 ≤ 14 * N ^ 2 := by
      have : Srem.length ≤ N := by omega
      have : S'.length ≤ N := by omega
      have : Qrem.length ≤ N := by omega
      nlinarith
    have hfuel : K * Srem.length ≤ 2 * N ^ 2 := by
      have : Srem.length ≤ N := by omega
      nlinarith
    have hloop' : (mwuLoop M K Srem S' Qrem (K * Srem.length)
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩).time ≤ 28 * N ^ 4 := by
      calc (mwuLoop M K Srem S' Qrem (K * Srem.length)
            ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩).time
          ≤ (K * Srem.length) * (6 * Srem.length + 2 * S'.length +
              Qrem.length * (2 * Srem.length + 2 * S'.length + 1) + 1) := hloop
        _ ≤ (2 * N ^ 2) * (14 * N ^ 2) := Nat.mul_le_mul hfuel hbody
        _ = 28 * N ^ 4 := by ring
    have hN24 : N ^ 2 ≤ N ^ 4 := by
      have h1 : 1 ≤ N ^ 2 := by nlinarith
      nlinarith
    cases (mwuLoop M K Srem S' Qrem (K * Srem.length)
        ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩).ret <;>
    · simp only [TimeM.time_pure]
      omega

/-- Linear search over `M = cur, ..., cur + rem - 1` returning the first `M` and fractional cover
accepted by `mwuAttempt`. -/
noncomputable def mwuSearchM (S S' : List (Point 2)) (Q : List UnitSquare) :
    ℕ → ℕ → TimeM ℕ (Option (ℕ × (UnitSquare → ℝ)))
  | _, 0 => pure none
  | cur, rem + 1 => do
    let res ← mwuAttempt S S' Q cur
    match res with
    | some x => return some (cur, x)
    | none => mwuSearchM S S' Q (cur + 1) rem

/-- Correctness of `mwuSearchM`: finds `(M, x)` with `M ≤ mmgscOpt` and `fracMemb ≤ 4 * M`. -/
theorem mwuSearchM_spec {S S' : List (Point 2)} {Q : List UnitSquare}
    (hSnd : S.Nodup) (hS'nd : S'.Nodup)
    (hcov : IsSetCover (toFset S) (toFset Q)) :
    ∀ (rem cur : ℕ),
      1 ≤ cur →
      cur ≤ mmgscOpt (toFset S) (toFset S') (toFset Q) →
      mmgscOpt (toFset S) (toFset S') (toFset Q) < cur + rem →
      ∃ M x, (mwuSearchM S S' Q cur rem).ret = some (M, x) ∧
        1 ≤ M ∧
        M ≤ mmgscOpt (toFset S) (toFset S') (toFset Q) ∧
        IsFracSetCover (toFset S) (toFset Q) x ∧
        fracMemb (toFset S') (toFset Q) x ≤ 4 * (M : ℝ) := by
  classical
  intro rem
  induction rem with
  | zero => intro cur _ hle hlt; omega
  | succ rem ih =>
    intro cur hcur1 hle hlt
    unfold mwuSearchM
    simp only [TimeM.ret_bind]
    have hatt := mwuAttempt_spec (Q := Q) (M := cur) hSnd hS'nd hcur1
    cases hres : (mwuAttempt S S' Q cur).ret with
    | some x =>
      simp only [TimeM.ret_pure]
      obtain ⟨hfrac, hfm⟩ := hatt.1 x hres
      exact ⟨cur, x, rfl, hcur1, hle, hfrac, hfm⟩
    | none =>
      have hgt : cur < mmgscOpt (toFset S) (toFset S') (toFset Q) := by
        by_contra hle'
        push Not at hle'
        have hsome := hatt.2 ⟨hcov, hle'⟩
        rw [hres] at hsome
        simp at hsome
      exact ih (cur + 1) (by omega) (by omega) (by omega)

/-- Polynomial `O(rem * n^4)` time bound for `mwuSearchM`. -/
theorem mwuSearchM_time_le (S S' : List (Point 2)) (Q : List UnitSquare) :
    ∀ (rem cur : ℕ),
      (mwuSearchM S S' Q cur rem).time ≤
        rem * (40 * (S.length + S'.length + Q.length + 1) ^ 4) := by
  intro rem
  induction rem with
  | zero => intro cur; simp [mwuSearchM]
  | succ rem ih =>
    intro cur
    unfold mwuSearchM
    simp only [TimeM.time_bind]
    have h1 := mwuAttempt_time_le S S' Q cur
    cases (mwuAttempt S S' Q cur).ret with
    | some x =>
      simp only [TimeM.time_pure]
      have : 1 ≤ rem + 1 := by omega
      nlinarith
    | none =>
      have h2 := ih (cur + 1)
      nlinarith

end Papers.arxiv_2305_03985
