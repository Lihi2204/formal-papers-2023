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

public import Papers.arxiv_2305_03985.DomSweep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Width-Independent Phase-Halving Covering LP Solver (Young 2001)

This module formalizes Neal Young's width-independent phase-halving solver (`youngCoveringLP` and
`youngCoveringLP_spec`): given `O(T_mv)` oracles for matrix-vector products `A x` and `A^T y` of
a `{0, 1}` set-cover incidence matrix, it computes a feasible fractional cover `x` of total
weight `≤ 18 * opt` in `O(log³(n + m) · (T_mv + n + m))` steps.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Width-Independent Phase-Halving Covering LP Solver (Young 2001) -/

/-- Step-counted `zipWith` over two lists. -/
private def timeZipWithLocal {α β γ : Type} (f : α → β → TimeM ℕ γ) :
    List α → List β → TimeM ℕ (List γ)
  | [], _ => pure []
  | _, [] => pure []
  | a :: as, b :: bs => do
    let c ← f a b
    let cs ← timeZipWithLocal f as bs
    TimeM.tick 1
    return c :: cs

private theorem timeZipWithLocal_spec {α β γ : Type} (f : α → β → TimeM ℕ γ)
    (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length) (B : ℕ)
    (hB : ∀ a b, (f a b).time ≤ B) :
    ∃ hlen : (timeZipWithLocal f l₁ l₂).ret.length = l₁.length,
      (∀ (i : ℕ) (hi : i < l₁.length),
        (timeZipWithLocal f l₁ l₂).ret[i]'(by rw [hlen]; exact hi) =
          (f l₁[i] (l₂[i]'(by rw [← h]; exact hi))).ret) ∧
      (timeZipWithLocal f l₁ l₂).time ≤ l₁.length * (B + 1) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [timeZipWithLocal] at h ⊢
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hl, hg, ht⟩ := ih bs (by simpa using h)
      refine ⟨by simp [timeZipWithLocal, hl], fun i hi ↦ ?_, ?_⟩
      · cases i with
        | zero => simp [timeZipWithLocal]
        | succ i =>
          simp only [timeZipWithLocal, TimeM.ret_bind, TimeM.ret_pure, List.getElem_cons_succ]
          exact hg i (by simp at hi; omega)
      · simp only [timeZipWithLocal, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          List.length_cons]
        have h1 := hB a b
        nlinarith

/-- One multiplicative update step of Young's covering LP solver at threshold `D / 2`. -/
private noncomputable def youngStep (L : ℕ) (η D : ℝ)
    (fwd bwd : List ℝ → TimeM ℕ (List ℝ)) (x : List ℝ) : TimeM ℕ (List ℝ) := do
  let cov ← fwd x
  let y ← timeMap (fun c ↦ tickRet (if c < 1 then Real.exp (-(L : ℝ) * c) else 0)) cov
  let d ← bwd y
  timeZipWithLocal (fun xj dj ↦ tickRet (if D / 2 ≤ dj then (1 + η) * xj else xj)) x d

/-- Run `k` inner steps of Young's covering LP solver at fixed threshold `D`. -/
private noncomputable def youngPhase (L : ℕ) (η D : ℝ)
    (fwd bwd : List ℝ → TimeM ℕ (List ℝ)) : ℕ → List ℝ → TimeM ℕ (List ℝ)
  | 0, x => tickRet x
  | k + 1, x => do
    let x' ← youngStep L η D fwd bwd x
    youngPhase L η D fwd bwd k x'

/-- Run `p` halving phases (`D ↦ D / 2`), each of `K` inner steps. -/
private noncomputable def youngOuter (L K : ℕ) (η : ℝ)
    (fwd bwd : List ℝ → TimeM ℕ (List ℝ)) : ℕ → ℝ → List ℝ → TimeM ℕ (List ℝ)
  | 0, _, x => tickRet x
  | p + 1, D, x => do
    let x' ← youngPhase L η D fwd bwd K x
    youngOuter L K η fwd bwd p (D / 2) x'

/-- Width-independent covering LP solver (`O(log³(n + m))` oracle evaluations of `A x` and `A^T y`),
computing a feasible fractional cover `x` of total weight `≤ 18 * opt`. -/
noncomputable def youngCoveringLP (n m : ℕ) (fwd bwd : List ℝ → TimeM ℕ (List ℝ)) :
    TimeM ℕ (List ℝ) :=
  if n = 0 ∨ m = 0 then tickRet (List.replicate m 0)
  else
    let L : ℕ := 2 * (Nat.clog 2 (n + 1) + 2)
    let η : ℝ := 1 / (2 * (L : ℝ))
    let K : ℕ := 2 * L * Nat.clog 2 (2 * m) + 1
    let P : ℕ := 2 * L + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 2
    let x₀ : List ℝ := List.replicate m (1 / (2 * (m : ℝ)))
    youngOuter L K η fwd bwd P (n : ℝ) x₀

private theorem exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg]
  have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hpos h1
  have hmul : 1 ≤ (1 + u) * (1 - u / 2) := by nlinarith
  have h2 : (1 + u)⁻¹ ≤ 1 - u / 2 := (inv_le_iff_one_le_mul₀' hpos).mpr hmul
  exact hinv.trans h2

private theorem list_sum_eq_fin_sum (l : List ℝ) :
    l.sum = ∑ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

private theorem young_exp_small {n L P : ℕ} (hn0 : n ≠ 0) (hL4 : 4 ≤ L)
    (hP : 2 * L + Nat.clog 2 (n + 1) ≤ P) :
    (n : ℝ) / (2 : ℝ) ^ P < Real.exp (-(L : ℝ)) := by
  rw [div_lt_iff₀ (by positivity), Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
  have he4 : Real.exp 1 < 4 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) h1
      rw [inv_inv] at this; linarith
    calc Real.exp 1 = Real.exp (1 / 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 3
      _ < 4 := by norm_num
  have heL : Real.exp (L : ℝ) < (2 : ℝ) ^ (2 * L) := by
    calc Real.exp (L : ℝ) = (Real.exp 1) ^ L := by rw [← Real.exp_nat_mul, mul_one]
      _ < (4 : ℝ) ^ L := pow_lt_pow_left₀ he4 (Real.exp_pos 1).le (by omega)
      _ = (2 : ℝ) ^ (2 * L) := by rw [pow_mul]; norm_num
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 1)) := by
    have hclog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    exact_mod_cast (show n ≤ 2 ^ Nat.clog 2 (n + 1) by omega)
  have hpow : (2 : ℝ) ^ (Nat.clog 2 (n + 1)) * (2 : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ P := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (n : ℝ) * Real.exp (L : ℝ)
      < (n : ℝ) * (2 : ℝ) ^ (2 * L) := mul_lt_mul_of_pos_left heL hnR_pos
    _ ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 1)) * (2 : ℝ) ^ (2 * L) :=
        mul_le_mul_of_nonneg_right hn2 (by positivity)
    _ ≤ (2 : ℝ) ^ P := hpow

private theorem young_time_arith (n m B_mv : ℕ) :
    let L : ℕ := 2 * (Nat.clog 2 (n + 1) + 2)
    let K : ℕ := 2 * L * Nat.clog 2 (2 * m) + 1
    let P : ℕ := 2 * L + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 2
    P * (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) + 1 ≤
      (6 * (Nat.clog 2 (n + m + 2) + 3)) ^ 3 * (2 * B_mv + 4 * (n + m) + 5) + 1 := by
  dsimp only
  set L : ℕ := 2 * (Nat.clog 2 (n + 1) + 2)
  set K : ℕ := 2 * L * Nat.clog 2 (2 * m) + 1
  set P : ℕ := 2 * L + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 2
  set Clog := Nat.clog 2 (n + m + 2) + 3
  have hcn : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + m + 2) := Nat.clog_mono_right 2 (by omega)
  have hcm : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (n + m + 2) := Nat.clog_mono_right 2 (by omega)
  have hc2m : Nat.clog 2 (2 * m) ≤ Nat.clog 2 (n + m + 2) + 1 := by
    have h1 : 2 * m ≤ 2 * (n + m + 2) := by omega
    have h2 : Nat.clog 2 (2 * (n + m + 2)) ≤ Nat.clog 2 (n + m + 2) + 1 := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) (n + m + 2))
    exact (Nat.clog_mono_right 2 h1).trans h2
  have hL_le : L ≤ 2 * Clog := by omega
  have hP_le : P ≤ 6 * Clog := by omega
  have hC3 : 3 ≤ Clog := by omega
  have hK_le : K ≤ 6 * (Clog * Clog) := by
    have h1 : 2 * L * Nat.clog 2 (2 * m) ≤ (4 * Clog) * Clog :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ Clog * Clog := by
      have : 3 * 3 ≤ Clog * Clog := Nat.mul_le_mul hC3 hC3
      omega
    have h3 : (4 * Clog) * Clog = 4 * (Clog * Clog) := by ring
    omega
  have hPK_le : P * (K + 1) ≤ (6 * Clog) ^ 3 := by
    have hK1 : K + 1 ≤ (6 * Clog) ^ 2 := by
      have hsq : (6 * Clog) ^ 2 = 36 * (Clog * Clog) := by ring
      have h1 : 1 ≤ Clog * Clog := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    calc P * (K + 1) ≤ (6 * Clog) * (6 * Clog) ^ 2 := Nat.mul_le_mul hP_le hK1
      _ = (6 * Clog) ^ 3 := by ring
  have hstep_le : K * (2 * B_mv + 2 * n + 2 * m + 2) + 1 ≤
      (K + 1) * (2 * B_mv + 4 * (n + m) + 5) := by
    have : (K + 1) * (2 * B_mv + 4 * (n + m) + 5) =
        K * (2 * B_mv + 4 * (n + m) + 5) + (2 * B_mv + 4 * (n + m) + 5) := by ring
    have : K * (2 * B_mv + 2 * n + 2 * m + 2) ≤ K * (2 * B_mv + 4 * (n + m) + 5) :=
      Nat.mul_le_mul_left K (by omega)
    omega
  have htotal : P * (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) ≤
      (6 * Clog) ^ 3 * (2 * B_mv + 4 * (n + m) + 5) :=
    (Nat.mul_le_mul_left P hstep_le).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hPK_le)
  omega

/-- Correctness and `O(log³(n + m) · B_mv)` step bound of `youngCoveringLP`. -/
theorem youngCoveringLP_spec {n m B_mv : ℕ} (mem : Fin n → Fin m → Prop) [DecidableRel mem]
    (fwd bwd : List ℝ → TimeM ℕ (List ℝ))
    (hfwd : ∀ (x : List ℝ) (hx : x.length = m),
      ∃ hlen : (fwd x).ret.length = n,
        (∀ i : Fin n, (fwd x).ret[i.1]'(by rw [hlen]; exact i.2) =
          ∑ j : Fin m, if mem i j then x[j.1]'(by rw [hx]; exact j.2) else 0) ∧
        (fwd x).time ≤ B_mv)
    (hbwd : ∀ (y : List ℝ) (hy : y.length = n),
      ∃ hlen : (bwd y).ret.length = m,
        (∀ j : Fin m, (bwd y).ret[j.1]'(by rw [hlen]; exact j.2) =
          ∑ i : Fin n, if mem i j then y[i.1]'(by rw [hy]; exact i.2) else 0) ∧
        (bwd y).time ≤ B_mv)
    (optIdx : Finset (Fin m)) (hoptCov : ∀ i : Fin n, ∃ j ∈ optIdx, mem i j) :
    let x := (youngCoveringLP n m fwd bwd).ret
    ∃ hlen : x.length = m,
      (∀ j : Fin m, 0 ≤ x[j.1]'(by rw [hlen]; exact j.2)) ∧
      (∀ i : Fin n, 1 ≤ ∑ j : Fin m, if mem i j then x[j.1]'(by rw [hlen]; exact j.2) else 0) ∧
      x.sum ≤ 18 * (optIdx.card : ℝ) ∧
      (youngCoveringLP n m fwd bwd).time ≤
        (6 * (Nat.clog 2 (n + m + 2) + 3)) ^ 3 * (2 * B_mv + 4 * (n + m) + 5) + 1 := by
  classical
  by_cases hnm : n = 0 ∨ m = 0
  · rcases hnm with rfl | rfl
    · refine ⟨by simp [youngCoveringLP], fun j ↦ by simp [youngCoveringLP],
        fun i ↦ Fin.elim0 i, by simp [youngCoveringLP], by simp [youngCoveringLP]⟩
    · have hn0 : n = 0 := by
        by_contra hne
        obtain ⟨j, _, _⟩ := hoptCov ⟨0, by omega⟩
        exact Fin.elim0 j
      subst hn0
      refine ⟨by simp [youngCoveringLP], fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i,
        by simp [youngCoveringLP], by simp [youngCoveringLP]⟩
  push Not at hnm
  obtain ⟨hn0, hm0⟩ := hnm
  have hopt_pos : 1 ≤ optIdx.card := by
    obtain ⟨j, hj, _⟩ := hoptCov ⟨0, by omega⟩
    exact Finset.one_le_card.mpr ⟨j, hj⟩
  set L : ℕ := 2 * (Nat.clog 2 (n + 1) + 2)
  set η : ℝ := 1 / (2 * (L : ℝ))
  set K : ℕ := 2 * L * Nat.clog 2 (2 * m) + 1
  set P : ℕ := 2 * L + Nat.clog 2 (m + 1) + Nat.clog 2 (n + 1) + 2
  set x₀ : List ℝ := List.replicate m (1 / (2 * (m : ℝ)))
  have hL_ge4 : 4 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge4
    linarith
  have hLη : (L : ℝ) * η = 1 / 2 := by
    dsimp only [η]; field_simp [hL_pos.ne']
  have hoptR_pos : (0 : ℝ) < (optIdx.card : ℝ) := by positivity
  -- Functional views of `cov`, `y`, `Φ`, `d`.
  let covOf : List ℝ → Fin n → ℝ := fun x i ↦
    ∑ j : Fin m, if mem i j then x.getD j.1 0 else 0
  let yOf : List ℝ → Fin n → ℝ := fun x i ↦
    if covOf x i < 1 then Real.exp (-(L : ℝ) * covOf x i) else 0
  let phiOf : List ℝ → ℝ := fun x ↦ ∑ i : Fin n, yOf x i
  let dOf : List ℝ → Fin m → ℝ := fun x j ↦ ∑ i : Fin n, if mem i j then yOf x i else 0
  have hgetD_eq : ∀ {x : List ℝ} (hx : x.length = m) (j : Fin m),
      x.getD j.1 0 = x[j.1]'(by omega) := fun {x} hx j ↦ by
    change x[j.1]?.getD 0 = x[j.1]'(by omega)
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hsum_getD : ∀ {x : List ℝ} (hx : x.length = m),
      x.sum = ∑ j : Fin m, x.getD j.1 0 := fun hx ↦ by
    rw [list_sum_eq_fin_sum]
    refine Fintype.sum_equiv (finCongr hx) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.getElem_fin]
    exact (hgetD_eq hx ⟨j.1, by omega⟩).symm
  have hy_nonneg : ∀ x i, 0 ≤ yOf x i := fun x i ↦ by
    dsimp only [yOf]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hphi_nonneg : ∀ x, 0 ≤ phiOf x := fun x ↦ Finset.sum_nonneg fun i _ ↦ hy_nonneg x i
  have hd_nonneg : ∀ x j, 0 ≤ dOf x j := fun x j ↦
    Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact hy_nonneg x i
      · exact le_rfl
  have hd_mono : ∀ {x₁ x₂ : List ℝ}, (∀ j : Fin m, x₁.getD j.1 0 ≤ x₂.getD j.1 0) →
      (∀ i, yOf x₂ i ≤ yOf x₁ i) ∧ (∀ j, dOf x₂ j ≤ dOf x₁ j) := by
    intro x₁ x₂ hle
    have hcov_le : ∀ i, covOf x₁ i ≤ covOf x₂ i := fun i ↦
      Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · exact hle j
        · exact le_rfl
    have hy_le : ∀ i, yOf x₂ i ≤ yOf x₁ i := fun i ↦ by
      dsimp only [yOf]
      have hc := hcov_le i
      split_ifs with h2 h1 h1
      · exact Real.exp_le_exp.mpr (by nlinarith)
      · linarith
      · exact (Real.exp_pos _).le
      · exact le_rfl
    exact ⟨hy_le, fun j ↦ Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact hy_le i
      · exact le_rfl⟩
  -- Weak LP duality: `phiOf x ≤ D * optIdx.card` whenever `∀ j, dOf x j ≤ D`!
  have hduality : ∀ {x : List ℝ} {D : ℝ}, (∀ j : Fin m, dOf x j ≤ D) →
      phiOf x ≤ D * (optIdx.card : ℝ) := by
    intro x D hD
    have h1 : phiOf x ≤ ∑ i : Fin n, ∑ j ∈ optIdx, if mem i j then yOf x i else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨j₀, hj₀, hmem₀⟩ := hoptCov i
      calc yOf x i = if mem i j₀ then yOf x i else 0 := by simp [hmem₀]
        _ ≤ ∑ j ∈ optIdx, if mem i j then yOf x i else 0 :=
            Finset.single_le_sum (f := fun j ↦ if mem i j then yOf x i else 0)
              (fun j _ ↦ by
                split_ifs
                · exact hy_nonneg x i
                · exact le_rfl) hj₀
    calc phiOf x
        ≤ ∑ i : Fin n, ∑ j ∈ optIdx, if mem i j then yOf x i else 0 := h1
      _ = ∑ j ∈ optIdx, dOf x j := by rw [Finset.sum_comm]
      _ ≤ ∑ _j ∈ optIdx, D := Finset.sum_le_sum fun j _ ↦ hD j
      _ = D * (optIdx.card : ℝ) := by simp [mul_comm]
  -- Core invariant maintained at EVERY step:
  let Inv : List ℝ → Prop := fun x ↦
    x.length = m ∧
    (∀ j : Fin m, 1 / (2 * (m : ℝ)) ≤ x.getD j.1 0) ∧
    (0 < phiOf x →
      phiOf x ≤ (n : ℝ) * Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2))) ∧
    (phiOf x = 0 → x.sum ≤ 18 * (optIdx.card : ℝ))
  -- Single-step analysis for `youngStep`.
  have hstep_ok : ∀ {x : List ℝ} {D : ℝ}, Inv x → 0 < D → (∀ j : Fin m, dOf x j ≤ D) →
      let x' := (youngStep L η D fwd bwd x).ret
      Inv x' ∧
      (∀ j : Fin m, x.getD j.1 0 ≤ x'.getD j.1 0) ∧
      (∀ j : Fin m, D / 2 ≤ dOf x j → x'.getD j.1 0 = (1 + η) * x.getD j.1 0) ∧
      (∀ j : Fin m, dOf x' j ≤ D) ∧
      (youngStep L η D fwd bwd x).time ≤ 2 * B_mv + 2 * n + 2 * m + 2 := by
    intro x D hInv hDpos hDle
    obtain ⟨hxlen, hxlb, hphi_pos_bnd, hphi_zero_bnd⟩ := hInv
    have hxnn : ∀ j : Fin m, 0 ≤ x.getD j.1 0 := fun j ↦
      le_trans (by positivity) (hxlb j)
    obtain ⟨hf_len, hf_get, hf_time⟩ := hfwd x hxlen
    let yList : List ℝ := (fwd x).ret.map fun c ↦ if c < 1 then Real.exp (-(L : ℝ) * c) else 0
    have hylen : yList.length = n := by simp [yList, hf_len]
    have hyget : ∀ i : Fin n, yList[i.1]'(by omega) = yOf x i := fun i ↦ by
      simp only [yList, List.getElem_map, yOf]
      have hc : (fwd x).ret[i.1]'(by omega) = covOf x i := by
        rw [hf_get i]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hgetD_eq hxlen j]
      rw [hc]
    obtain ⟨hb_len, hb_get, hb_time⟩ := hbwd yList hylen
    have hdget : ∀ j : Fin m, (bwd yList).ret[j.1]'(by omega) = dOf x j := fun j ↦ by
      rw [hb_get j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hyget i]
    obtain ⟨hzip_len, hzip_get, hzip_time⟩ := timeZipWithLocal_spec
      (fun xj dj ↦ tickRet (if D / 2 ≤ dj then (1 + η) * xj else xj))
      x (bwd yList).ret (by omega) 1 (fun _ _ ↦ by simp)
    have hret_step : (youngStep L η D fwd bwd x).ret =
        (timeZipWithLocal (fun xj dj ↦ tickRet (if D / 2 ≤ dj then (1 + η) * xj else xj))
          x (bwd yList).ret).ret := by
      unfold youngStep
      simp only [TimeM.ret_bind, ret_timeMap, ret_tickRet]
      rfl
    set x' := (youngStep L η D fwd bwd x).ret
    have hx'len : x'.length = m := by rw [hret_step, hzip_len, hxlen]
    have hx'get : ∀ j : Fin m, x'.getD j.1 0 =
        if D / 2 ≤ dOf x j then (1 + η) * x.getD j.1 0 else x.getD j.1 0 := fun j ↦ by
      rw [hgetD_eq hx'len j]
      simp only [x', hret_step]
      rw [hzip_get j.1 (by omega), ret_tickRet, hdget j, hgetD_eq hxlen j]
    have hx_mono : ∀ j : Fin m, x.getD j.1 0 ≤ x'.getD j.1 0 := fun j ↦ by
      rw [hx'get j]; split_ifs
      · nlinarith [hxnn j]
      · exact le_rfl
    have hx_le2 : ∀ j : Fin m, x'.getD j.1 0 ≤ 2 * x.getD j.1 0 := fun j ↦ by
      rw [hx'get j]; split_ifs
      · nlinarith [hxnn j, hη_le1]
      · nlinarith [hxnn j]
    have hd_next_le : ∀ j : Fin m, dOf x' j ≤ D := fun j ↦
      (hd_mono hx_mono).2 j |>.trans (hDle j)
    have hx'sum_le2 : x'.sum ≤ 2 * x.sum := by
      rw [hsum_getD hx'len, hsum_getD hxlen, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hx_le2 j
    -- Potential drop bound when `0 < phiOf x`.
    have hpot_drop : 0 < phiOf x →
        phiOf x' ≤ phiOf x *
          Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) := by
      intro hphi_pos
      have hdiff_sum : x'.sum - x.sum =
          ∑ j : Fin m, if D / 2 ≤ dOf x j then η * x.getD j.1 0 else 0 := by
        rw [hsum_getD hx'len, hsum_getD hxlen, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hx'get j]; split_ifs <;> ring
      -- Pointwise bound: `yOf x' i ≤ yOf x i * (1 - L * Δ_i / 2)` for every `i : Fin n`!
      let Δi : Fin n → ℝ := fun i ↦ covOf x' i - covOf x i
      have hΔi_eq : ∀ i : Fin n,
          Δi i = ∑ j : Fin m, if mem i j then (if D / 2 ≤ dOf x j then η * x.getD j.1 0 else 0)
            else 0 := fun i ↦ by
        dsimp only [Δi, covOf]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hx'get j]; split_ifs <;> ring
      have hΔi_nn : ∀ i, 0 ≤ Δi i := fun i ↦ by
        rw [hΔi_eq i]
        exact Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact mul_nonneg hη_pos.le (hxnn j)
          · exact le_rfl
          · exact le_rfl
      have hptwise : ∀ i : Fin n, yOf x' i ≤ yOf x i - ((L : ℝ) / 2) * (yOf x i * Δi i) := by
        intro i
        by_cases hc1 : covOf x i < 1
        · have hΔ_le : Δi i ≤ η * covOf x i := by
            rw [hΔi_eq i, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hη_pos.le (hxnn j)
            · simp
          have hLΔ_le : (L : ℝ) * Δi i ≤ 1 / 2 := by
            have h1 : (L : ℝ) * Δi i ≤ (L : ℝ) * (η * covOf x i) :=
              mul_le_mul_of_nonneg_left hΔ_le hL_pos.le
            have h2 : (L : ℝ) * (η * covOf x i) = (1 / 2) * covOf x i := by
              rw [← mul_assoc, hLη]
            linarith
          have hexp_bnd : Real.exp (-(L : ℝ) * Δi i) ≤ 1 - ((L : ℝ) * Δi i) / 2 := by
            have := exp_neg_le_one_sub_half (mul_nonneg hL_pos.le (hΔi_nn i)) (by linarith)
            simpa [neg_mul] using this
          have hyi : yOf x i = Real.exp (-(L : ℝ) * covOf x i) := by simp [yOf, hc1]
          have hyi_pos : 0 < yOf x i := by rw [hyi]; exact Real.exp_pos _
          by_cases hc2 : covOf x' i < 1
          · have hyi' : yOf x' i = yOf x i * Real.exp (-(L : ℝ) * Δi i) := by
              simp only [yOf, hc2, ↓reduceIte, hyi, ← Real.exp_add]
              congr 1; dsimp only [Δi]; ring
            rw [hyi']
            have hmul := mul_le_mul_of_nonneg_left hexp_bnd hyi_pos.le
            linarith
          · have hyi' : yOf x' i = 0 := by simp [yOf, hc2]
            rw [hyi']
            have hpos_rhs : 0 ≤ 1 - ((L : ℝ) * Δi i) / 2 := by linarith
            have hmul : 0 ≤ yOf x i * (1 - ((L : ℝ) * Δi i) / 2) :=
              mul_nonneg hyi_pos.le hpos_rhs
            linarith
        · have hyi : yOf x i = 0 := by simp [yOf, hc1]
          have hc2 : ¬ covOf x' i < 1 := by
            have := hΔi_nn i; dsimp only [Δi] at this; linarith
          have hyi' : yOf x' i = 0 := by simp [yOf, hc2]
          simp [hyi, hyi']
      -- Sum `hptwise` over `i : Fin n` and swap sums!
      have hsum_drop : phiOf x' ≤
          phiOf x - ((L : ℝ) / 2) * (∑ i : Fin n, yOf x i * Δi i) := by
        calc phiOf x' = ∑ i : Fin n, yOf x' i := rfl
          _ ≤ ∑ i : Fin n, (yOf x i - ((L : ℝ) / 2) * (yOf x i * Δi i)) :=
              Finset.sum_le_sum fun i _ ↦ hptwise i
          _ = phiOf x - ((L : ℝ) / 2) * (∑ i : Fin n, yOf x i * Δi i) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hswap : ∑ i : Fin n, yOf x i * Δi i =
          ∑ j : Fin m, (if D / 2 ≤ dOf x j then η * x.getD j.1 0 else 0) * dOf x j := by
        have h1 : ∀ i : Fin n, yOf x i * Δi i =
            ∑ j : Fin m, (if D / 2 ≤ dOf x j then η * x.getD j.1 0 else 0) *
              (if mem i j then yOf x i else 0) := fun i ↦ by
          rw [hΔi_eq i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
      have hge_halfD : (D / 2) * (x'.sum - x.sum) ≤ ∑ i : Fin n, yOf x i * Δi i := by
        rw [hswap, hdiff_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hd
        · have hnn : 0 ≤ η * x.getD j.1 0 := mul_nonneg hη_pos.le (hxnn j)
          nlinarith
        · simp
      have hD_ge : phiOf x / (optIdx.card : ℝ) ≤ D := (div_le_iff₀ hoptR_pos).mpr (hduality hDle)
      have hdx_nn : 0 ≤ x'.sum - x.sum := by
        rw [hdiff_sum]
        exact Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · exact mul_nonneg hη_pos.le (hxnn j)
          · exact le_rfl
      have hdrop2 : ((L : ℝ) / (4 * (optIdx.card : ℝ))) * phiOf x * (x'.sum - x.sum) ≤
          ((L : ℝ) / 2) * (∑ i : Fin n, yOf x i * Δi i) := by
        have h1 : (phiOf x / (2 * (optIdx.card : ℝ))) * (x'.sum - x.sum) ≤
            (D / 2) * (x'.sum - x.sum) := by
          refine mul_le_mul_of_nonneg_right ?_ hdx_nn
          have : phiOf x / (2 * (optIdx.card : ℝ)) = (phiOf x / (optIdx.card : ℝ)) / 2 := by ring
          linarith
        have h2 : ((L : ℝ) / 2) * ((phiOf x / (2 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) ≤
            ((L : ℝ) / 2) * (∑ i : Fin n, yOf x i * Δi i) :=
          mul_le_mul_of_nonneg_left (h1.trans hge_halfD) (by positivity)
        have hEq : ((L : ℝ) / 2) * ((phiOf x / (2 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) =
            ((L : ℝ) / (4 * (optIdx.card : ℝ))) * phiOf x * (x'.sum - x.sum) := by ring
        linarith
      have h1sub : phiOf x' ≤
          phiOf x * (1 - ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) := by
        linarith
      have hexp1 : 1 - ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum) ≤
          Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) := by
        have := Real.add_one_le_exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum))
        linarith
      exact h1sub.trans (mul_le_mul_of_nonneg_left hexp1 hphi_pos.le)
    -- Derive `Inv x'`.
    have hInv' : Inv x' := by
      refine ⟨hx'len, fun j ↦ (hxlb j).trans (hx_mono j), ?_, ?_⟩
      · intro hphi'_pos
        have hphi_pos : 0 < phiOf x := lt_of_lt_of_le hphi'_pos
          (Finset.sum_le_sum fun i _ ↦ (hd_mono hx_mono).1 i)
        calc phiOf x'
            ≤ phiOf x * Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) :=
              hpot_drop hphi_pos
          _ ≤ ((n : ℝ) * Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2))) *
              Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - x.sum)) :=
              mul_le_mul_of_nonneg_right (hphi_pos_bnd hphi_pos) (Real.exp_pos _).le
          _ = (n : ℝ) * Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x'.sum - 1 / 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · intro hphi'_zero
        by_cases hphi_pos : 0 < phiOf x
        · -- `phiOf x > 0` implies `x.sum ≤ 9 * optIdx.card`, so `x'.sum ≤ 2 * x.sum ≤ 18 * opt`.
          have hex_i : ∃ i : Fin n, covOf x i < 1 := by
            by_contra hall; push Not at hall
            have hz : phiOf x = 0 := Finset.sum_eq_zero fun i _ ↦ by
              simp [yOf, show ¬ covOf x i < 1 by linarith [hall i]]
            linarith
          obtain ⟨iStar, hiStar⟩ := hex_i
          have hphi_ge : Real.exp (-(L : ℝ)) ≤ phiOf x := by
            have hterm : Real.exp (-(L : ℝ)) ≤ yOf x iStar := by
              simp only [yOf, hiStar, ↓reduceIte]
              exact Real.exp_le_exp.mpr (by nlinarith)
            exact hterm.trans
              (Finset.single_le_sum (fun i _ ↦ hy_nonneg x i) (Finset.mem_univ iStar))
          have hn_le_exp : (n : ℝ) ≤ Real.exp (L : ℝ) := by
            have h2pow : n ≤ 2 ^ L := by
              have h1 : n + 1 ≤ 2 ^ (Nat.clog 2 (n + 1)) := Nat.le_pow_clog (by norm_num) (n + 1)
              have h2 : 2 ^ (Nat.clog 2 (n + 1)) ≤ 2 ^ L :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast h2pow
              _ ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2e L
              _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
          have hchain : Real.exp (-(L : ℝ)) ≤
              Real.exp ((L : ℝ) - ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2)) := by
            calc Real.exp (-(L : ℝ))
                ≤ phiOf x := hphi_ge
              _ ≤ (n : ℝ) * Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2)) :=
                  hphi_pos_bnd hphi_pos
              _ ≤ Real.exp (L : ℝ) *
                    Real.exp (-((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2)) :=
                  mul_le_mul_of_nonneg_right hn_le_exp (Real.exp_pos _).le
              _ = Real.exp ((L : ℝ) - ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2)) := by
                  rw [← Real.exp_add]; congr 1; ring
          have hexp_ineq : -(L : ℝ) ≤
              (L : ℝ) - ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2) :=
            Real.exp_le_exp.mp hchain
          have hxsum_le : x.sum ≤ 9 * (optIdx.card : ℝ) := by
            have hmul : ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2) ≤ 2 * (L : ℝ) := by
              linarith
            have hdiv : (x.sum - 1 / 2) / (4 * (optIdx.card : ℝ)) ≤ 2 := by
              have h1 : (L : ℝ) * ((x.sum - 1 / 2) / (4 * (optIdx.card : ℝ))) ≤ (L : ℝ) * 2 := by
                linarith [show (L : ℝ) * ((x.sum - 1 / 2) / (4 * (optIdx.card : ℝ))) =
                  ((L : ℝ) / (4 * (optIdx.card : ℝ))) * (x.sum - 1 / 2) by ring]
              exact le_of_mul_le_mul_left h1 hL_pos
            have hle8 : x.sum - 1 / 2 ≤ 8 * (optIdx.card : ℝ) := by
              have := (div_le_iff₀ (show (0 : ℝ) < 4 * (optIdx.card : ℝ) by positivity)).mp hdiv
              linarith
            have hopt1 : (1 : ℝ) ≤ (optIdx.card : ℝ) := by exact_mod_cast hopt_pos
            linarith
          linarith
        · have hphi0 : phiOf x = 0 := le_antisymm (not_lt.mp hphi_pos) (hphi_nonneg x)
          have hall_y0 : ∀ i : Fin n, yOf x i = 0 := fun i ↦ by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hy_nonneg x k)).mp hphi0 i
              (Finset.mem_univ i)
            exact this
          have hall_d0 : ∀ j : Fin m, dOf x j = 0 := fun j ↦
            Finset.sum_eq_zero fun i _ ↦ by simp [hall_y0 i]
          have hx'eq : x'.sum = x.sum := by
            rw [hsum_getD hx'len, hsum_getD hxlen]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hx'get j, hall_d0 j]
            have : ¬ D / 2 ≤ 0 := by linarith
            simp [this]
          rw [hx'eq]
          exact hphi_zero_bnd hphi0
    refine ⟨hInv', hx_mono, fun j hdj ↦ by rw [hx'get j]; simp [hdj], hd_next_le, ?_⟩
    unfold youngStep
    simp only [TimeM.time_bind]
    have ht_map : (timeMap (fun c ↦ tickRet (if c < 1 then Real.exp (-(L : ℝ) * c) else 0))
        (fwd x).ret).time ≤ 2 * n :=
      (time_timeMap_le _ (fwd x).ret 1 (fun _ _ ↦ by simp)).trans (by rw [hf_len]; omega)
    have hret_map : (timeMap (fun c ↦ tickRet (if c < 1 then Real.exp (-(L : ℝ) * c) else 0))
        (fwd x).ret).ret = yList := by simp [ret_timeMap, yList]
    rw [hret_map]
    have ht_zip : (timeZipWithLocal
        (fun xj dj ↦ tickRet (if D / 2 ≤ dj then (1 + η) * xj else xj))
        x (bwd yList).ret).time ≤ 2 * m := hzip_time.trans (by omega)
    omega
  -- Phase lemma: `K` inner steps halve `D` (`∀ j, dOf x_end j ≤ D / 2`) while preserving `Inv`!
  have hphase_ok : ∀ (k : ℕ) (D : ℝ) (x : List ℝ), Inv x → 0 < D → (∀ j : Fin m, dOf x j ≤ D) →
      let x' := (youngPhase L η D fwd bwd k x).ret
      Inv x' ∧
      (∀ j : Fin m, dOf x' j ≤ D) ∧
      (∀ j : Fin m, D / 2 ≤ dOf x' j → (1 + η) ^ k * x.getD j.1 0 ≤ x'.getD j.1 0) ∧
      (youngPhase L η D fwd bwd k x).time ≤ k * (2 * B_mv + 2 * n + 2 * m + 2) + 1 := by
    intro k
    induction k with
    | zero =>
      intro D x hInv _ hDle
      simp only [youngPhase, ret_tickRet, time_tickRet]
      exact ⟨hInv, hDle, fun j _ ↦ by simp, by omega⟩
    | succ k ih =>
      intro D x hInv hDpos hDle
      obtain ⟨hInv1, hxmono1, hxmul1, hDle1, ht1⟩ := hstep_ok hInv hDpos hDle
      set x1 := (youngStep L η D fwd bwd x).ret
      obtain ⟨hInv2, hDle2, hpow2, ht2⟩ := ih D x1 hInv1 hDpos hDle1
      have hret : (youngPhase L η D fwd bwd (k + 1) x).ret = (youngPhase L η D fwd bwd k x1).ret :=
        by simp [youngPhase, x1]
      refine ⟨hret ▸ hInv2, hret ▸ hDle2, fun j hdj ↦ ?_, ?_⟩
      · rw [hret] at hdj ⊢
        -- Since `dOf x2 j ≥ D / 2`, we had `dOf x j ≥ dOf x1 j ≥ dOf x2 j ≥ D / 2`!
        have hmono_phase : ∀ (r : ℕ) (u : List ℝ), Inv u → (∀ j' : Fin m, dOf u j' ≤ D) →
            ∀ j' : Fin m, u.getD j'.1 0 ≤ (youngPhase L η D fwd bwd r u).ret.getD j'.1 0 := by
          intro r
          induction r with
          | zero => intro u _ _ j'; simp [youngPhase]
          | succ r ihr =>
            intro u hu hdu j'
            obtain ⟨hu1, hmu1, _, hdu1, _⟩ := hstep_ok hu hDpos hdu
            exact (hmu1 j').trans (ihr _ hu1 hdu1 j')
        have hd_x1 : D / 2 ≤ dOf x1 j := hdj.trans ((hd_mono (hmono_phase k x1 hInv1 hDle1)).2 j)
        have hd_x : D / 2 ≤ dOf x j := hd_x1.trans ((hd_mono hxmono1).2 j)
        have h1 : x1.getD j.1 0 = (1 + η) * x.getD j.1 0 := hxmul1 j hd_x
        have h2 := hpow2 j hdj
        rw [h1] at h2
        calc (1 + η) ^ (k + 1) * x.getD j.1 0
            = (1 + η) ^ k * ((1 + η) * x.getD j.1 0) := by rw [pow_succ]; ring
          _ ≤ (youngPhase L η D fwd bwd k x1).ret.getD j.1 0 := h2
      · simp only [youngPhase, TimeM.time_bind]
        change (youngStep L η D fwd bwd x).time + (youngPhase L η D fwd bwd k x1).time ≤ _
        have hmul : (k + 1) * (2 * B_mv + 2 * n + 2 * m + 2) + 1 =
            (2 * B_mv + 2 * n + 2 * m + 2) + (k * (2 * B_mv + 2 * n + 2 * m + 2) + 1) := by ring
        omega
  -- After `K` steps, EVERY `j` has `dOf x' j ≤ D / 2`!
  have hphase_halve : ∀ (D : ℝ) (x : List ℝ), Inv x → 0 < D → (∀ j : Fin m, dOf x j ≤ D) →
      let x' := (youngPhase L η D fwd bwd K x).ret
      Inv x' ∧ (∀ j : Fin m, dOf x' j ≤ D / 2) ∧
      (youngPhase L η D fwd bwd K x).time ≤ K * (2 * B_mv + 2 * n + 2 * m + 2) + 1 := by
    intro D x hInv hDpos hDle
    obtain ⟨hInv', _, hpow, ht⟩ := hphase_ok K D x hInv hDpos hDle
    refine ⟨hInv', fun j ↦ ?_, ht⟩
    by_contra hgt
    push Not at hgt
    have hge := hpow j hgt.le
    have hpow2m : (2 * (m : ℝ)) ≤ (1 + η) ^ K := by
      have hbern : (2 : ℝ) ≤ (1 + η) ^ (2 * L) := by
        have hb1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) (2 * L)
        have hmul : ((2 * L : ℕ) : ℝ) * η = 1 := by push_cast; linarith
        linarith
      have h2c : (2 * m : ℕ) ≤ 2 ^ (Nat.clog 2 (2 * m)) := Nat.le_pow_clog (by norm_num) (2 * m)
      have h1 : (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (Nat.clog 2 (2 * m)) := by exact_mod_cast h2c
      have h2 : (2 : ℝ) ^ (Nat.clog 2 (2 * m)) ≤ ((1 + η) ^ (2 * L)) ^ (Nat.clog 2 (2 * m)) :=
        pow_le_pow_left₀ (by norm_num) hbern _
      have h3 : ((1 + η) ^ (2 * L)) ^ (Nat.clog 2 (2 * m)) =
          (1 + η) ^ (2 * L * Nat.clog 2 (2 * m)) := by rw [← pow_mul]
      have h4 : (1 + η) ^ (2 * L * Nat.clog 2 (2 * m)) ≤ (1 + η) ^ K := by
        have hnn : 0 ≤ (1 + η) ^ (2 * L * Nat.clog 2 (2 * m)) :=
          pow_nonneg (by linarith) _
        have h1le : (1 : ℝ) ≤ 1 + η := by linarith
        dsimp only [K]
        rw [pow_succ]
        exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left h1le hnn)
      linarith
    have hx'ge1 : 1 ≤ (youngPhase L η D fwd bwd K x).ret.getD j.1 0 := by
      have hlb := hInv.2.1 j
      have h1 : 1 = (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by positivity
        field_simp [hmR.ne']
      have h2 : (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) ≤ (1 + η) ^ K * x.getD j.1 0 :=
        mul_le_mul hpow2m hlb (by positivity) (by positivity)
      linarith
    have hd0 : dOf (youngPhase L η D fwd bwd K x).ret j = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hij
      · have hcov1 : 1 ≤ covOf (youngPhase L η D fwd bwd K x).ret i := by
          have hsingle : (youngPhase L η D fwd bwd K x).ret.getD j.1 0 ≤
              covOf (youngPhase L η D fwd bwd K x).ret i := by
            have hterm : (youngPhase L η D fwd bwd K x).ret.getD j.1 0 =
                if mem i j then (youngPhase L η D fwd bwd K x).ret.getD j.1 0 else 0 := by
              simp [hij]
            rw [hterm]
            exact Finset.single_le_sum
              (f := fun j' ↦ if mem i j' then (youngPhase L η D fwd bwd K x).ret.getD j'.1 0 else 0)
              (fun j' _ ↦ by
                split_ifs
                · exact le_trans (by positivity) (hInv'.2.1 j')
                · exact le_rfl)
              (Finset.mem_univ j)
          linarith
        simp [yOf, show ¬ covOf (youngPhase L η D fwd bwd K x).ret i < 1 by linarith]
      · rfl
    linarith
  -- Outer loop induction over `p` halving phases!
  have houter_ok : ∀ (p : ℕ) (D : ℝ) (x : List ℝ), Inv x → 0 < D → (∀ j : Fin m, dOf x j ≤ D) →
      let x' := (youngOuter L K η fwd bwd p D x).ret
      Inv x' ∧ (∀ j : Fin m, dOf x' j ≤ D / (2 : ℝ) ^ p) ∧
      (youngOuter L K η fwd bwd p D x).time ≤
        p * (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) + 1 := by
    intro p
    induction p with
    | zero =>
      intro D x hInv _ hDle
      simp only [youngOuter, ret_tickRet, time_tickRet]
      exact ⟨hInv, by simpa using hDle, by omega⟩
    | succ p ih =>
      intro D x hInv hDpos hDle
      obtain ⟨hInv1, hD1, ht1⟩ := hphase_halve D x hInv hDpos hDle
      obtain ⟨hInv2, hD2, ht2⟩ := ih (D / 2) _ hInv1 (by positivity) hD1
      have hdiv : ∀ j : Fin m, (D / 2) / (2 : ℝ) ^ p = D / (2 : ℝ) ^ (p + 1) := fun _ ↦ by
        rw [pow_succ]; ring
      refine ⟨by simpa [youngOuter] using hInv2,
        fun j ↦ by simpa [youngOuter, hdiv j] using hD2 j, ?_⟩
      simp only [youngOuter, TimeM.time_bind]
      have hmul : (p + 1) * (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) + 1 =
          (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) +
          (p * (K * (2 * B_mv + 2 * n + 2 * m + 2) + 1) + 1) := by ring
      omega
  -- Verify initial invariant `Inv x₀` and `∀ j, dOf x₀ j ≤ n`!
  have hx0_len : x₀.length = m := List.length_replicate
  have hx0_get : ∀ j : Fin m, x₀.getD j.1 0 = 1 / (2 * (m : ℝ)) := fun j ↦ by
    rw [hgetD_eq hx0_len j]; simp [x₀]
  have hx0_sum : x₀.sum = 1 / 2 := by
    rw [hsum_getD hx0_len]
    simp_rw [hx0_get]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    field_simp [hmR.ne']
  have hy0_le1 : ∀ i : Fin n, yOf x₀ i ≤ 1 := fun i ↦ by
    dsimp only [yOf]
    split_ifs with hc
    · have hcov_nn : 0 ≤ covOf x₀ i :=
        Finset.sum_nonneg fun j _ ↦ by
          split_ifs
          · rw [hx0_get j]; positivity
          · exact le_rfl
      have hneg : -(L : ℝ) * covOf x₀ i ≤ 0 := by
        have := mul_nonneg hL_pos.le hcov_nn; linarith
      exact Real.exp_le_one_iff.mpr hneg
    · exact zero_le_one
  have hInv0 : Inv x₀ := by
    refine ⟨hx0_len, fun j ↦ (hx0_get j).ge, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [hx0_sum, sub_self, mul_zero, Real.exp_zero, mul_one]
      calc phiOf x₀ = ∑ i : Fin n, yOf x₀ i := rfl
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hy0_le1 i
        _ = (n : ℝ) := by simp
    · rw [hx0_sum]
      have hopt1 : (1 : ℝ) ≤ (optIdx.card : ℝ) := by exact_mod_cast hopt_pos
      linarith
  have hD0 : ∀ j : Fin m, dOf x₀ j ≤ (n : ℝ) := fun j ↦ by
    calc dOf x₀ j = ∑ i : Fin n, if mem i j then yOf x₀ i else 0 := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          split_ifs
          · exact hy0_le1 i
          · exact zero_le_one
      _ = (n : ℝ) := by simp
  obtain ⟨hInvF, hDF, htF⟩ := houter_ok P (n : ℝ) x₀ hInv0 (by positivity) hD0
  set xF := (youngOuter L K η fwd bwd P (n : ℝ) x₀).ret
  have hret_eq : (youngCoveringLP n m fwd bwd).ret = xF := by
    unfold youngCoveringLP
    have hnot : ¬ (n = 0 ∨ m = 0) := by omega
    simp only [hnot, ↓reduceIte]; rfl
  -- Show `∀ i, 1 ≤ covOf xF i` (hence `phiOf xF = 0` and `xF.sum ≤ 18 * optIdx.card`)!
  have hcovF : ∀ i : Fin n, 1 ≤ covOf xF i := by
    intro i
    by_contra hlt
    push Not at hlt
    obtain ⟨j, _, hij⟩ := hoptCov i
    have hy_gt : Real.exp (-(L : ℝ)) < yOf xF i := by
      simp only [yOf, hlt, ↓reduceIte]
      have hlt_mul : (L : ℝ) * covOf xF i < (L : ℝ) * 1 := mul_lt_mul_of_pos_left hlt hL_pos
      exact Real.exp_lt_exp.mpr (by linarith)
    have hd_ge : yOf xF i ≤ dOf xF j := by
      calc yOf xF i = if mem i j then yOf xF i else 0 := by simp [hij]
        _ ≤ ∑ i' : Fin n, if mem i' j then yOf xF i' else 0 :=
            Finset.single_le_sum (f := fun i' ↦ if mem i' j then yOf xF i' else 0)
              (fun i' _ ↦ by
                split_ifs
                · exact hy_nonneg xF i'
                · exact le_rfl) (Finset.mem_univ i)
    have hDFj : dOf xF j ≤ (n : ℝ) / (2 : ℝ) ^ P := hDF j
    have hsmall : (n : ℝ) / (2 : ℝ) ^ P < Real.exp (-(L : ℝ)) :=
      young_exp_small hn0 hL_ge4 (by omega)
    linarith
  have hphiF0 : phiOf xF = 0 := Finset.sum_eq_zero fun i _ ↦ by
    simp [yOf, show ¬ covOf xF i < 1 by linarith [hcovF i]]
  refine ⟨by rw [hret_eq]; exact hInvF.1, fun j ↦ ?_, fun i ↦ ?_,
    by rw [hret_eq]; exact hInvF.2.2.2 hphiF0, ?_⟩
  · simp only [hret_eq]
    rw [← hgetD_eq hInvF.1 j]
    exact le_trans (by positivity) (hInvF.2.1 j)
  · have := hcovF i
    dsimp only [covOf] at this
    refine this.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs
    · rw [hgetD_eq hInvF.1 j]; simp [hret_eq]
    · rfl
  · have htime_eq : (youngCoveringLP n m fwd bwd).time =
        (youngOuter L K η fwd bwd P (n : ℝ) x₀).time := by
      unfold youngCoveringLP
      have hnot : ¬ (n = 0 ∨ m = 0) := by omega
      simp only [hnot, ↓reduceIte]; rfl
    rw [htime_eq]
    exact htF.trans (young_time_arith n m B_mv)

end Papers.arxiv_2305_03985
