module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.Duality

/-!
# ERALM, Importance-Sampling Kernel Sparsification, S-ERALM, KLALM, and S-KLALM

Gauss–Seidel block prefix update operator, ERALM, shrinkage importance-sampling probabilities,
marginal weight scaling bounds, Poisson inclusion probabilities, sampled sparse kernels and
effective cost matrices, S-ERALM, KLALM, and S-KLALM algorithms, and zero-support inheritance.

## Main declarations

* `updatePrefix`: Gauss–Seidel block prefix update operator with `@[simp]` evaluation API.
* `IsEralmStep`, `IsEralmSeq`, `exists_isEralmSeq`, `IsEralmSeq.mem_polytope`: ERALM step relation,
  sequence predicate, feasibility preservation, and existence.
* `minMarginWeight`, `minMarginWeight_le_inv_card`, `minMarginWeight_ge_of_quasiUniform`,
  `samplingProb`, `samplingProb_ge_of_quasiUniform`, `inclusionProb`, `sampledKernel`,
  `effectiveCost`, `sampledKernel_eq_sparseGibbsKernel_effectiveCost`: minimum marginal weight and
  quasi-uniform `Θ(1 / (m n))` bounds, importance sampling probabilities, Poisson inclusion
  probabilities, sampled kernel, effective cost, and sparse Gibbs kernel equivalence.
* `IsSeralmStep`, `IsSeralmSeq`, `IsKlalmStep`, `IsKlalmSeq`, `IsSklalmStep`, `IsSklalmSeq`,
  `sklalm_zero_support_inheritance`: S-ERALM, KLALM, and S-KLALM step and sequence predicates,
  feasibility preservation, and zero-support inheritance.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 3.1: `updatePrefix`, `IsEralmStep`,
  `IsEralmSeq`, `exists_isEralmSeq`.
* Section 3.2: `minMarginWeight`, `samplingProb`, `inclusionProb`, `sampledKernel`,
  `effectiveCost`, `sampledKernel_eq_sparseGibbsKernel_effectiveCost`, `IsSeralmStep`,
  `IsSeralmSeq`.
* Section 3.3–3.4:
  `IsKlalmStep`, `IsKlalmSeq`, `IsSklalmStep`, `IsSklalmSeq`, `sklalm_zero_support_inheritance`.
* Section 4: `minMarginWeight_le_inv_card`,
  `minMarginWeight_ge_of_quasiUniform`, `samplingProb_ge_of_quasiUniform`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2306_16763

/-! ### Gauss–Seidel block prefix update and ERALM -/

section GaussSeidelAndEralm

variable {N : ℕ} {m n : Fin N → ℕ}

/-- Gauss–Seidel block prefix update `(X_{<k}^{(t+1)}, X_{\ge k}^{(t)})`: takes `Xnext j` when
`j.val < k` and `X j` when `k ≤ j.val`. -/
def updatePrefix (X Xnext : BlockMatrix m n) (k : ℕ) : BlockMatrix m n :=
  fun j ↦ if (j : ℕ) < k then Xnext j else X j

theorem updatePrefix_def (X Xnext : BlockMatrix m n) (k : ℕ) :
    updatePrefix X Xnext k = fun j : Fin N ↦ if (j : ℕ) < k then Xnext j else X j := rfl

@[simp, grind =]
theorem updatePrefix_zero (X Xnext : BlockMatrix m n) : updatePrefix X Xnext 0 = X := by
  funext j; change (if (j : ℕ) < 0 then Xnext j else X j) = X j; simp

@[simp, grind =]
theorem updatePrefix_all (X Xnext : BlockMatrix m n) : updatePrefix X Xnext N = Xnext := by
  funext j; change (if (j : ℕ) < N then Xnext j else X j) = Xnext j; simp [j.isLt]

@[simp, grind =]
theorem updatePrefix_apply_lt (X Xnext : BlockMatrix m n) {k : ℕ} {j : Fin N}
    (hj : (j : ℕ) < k) : updatePrefix X Xnext k j = Xnext j := by
  change (if (j : ℕ) < k then Xnext j else X j) = Xnext j; simp [hj]

@[simp, grind =]
theorem updatePrefix_apply_ge (X Xnext : BlockMatrix m n) {k : ℕ} {j : Fin N}
    (hj : k ≤ (j : ℕ)) : updatePrefix X Xnext k j = X j := by
  change (if (j : ℕ) < k then Xnext j else X j) = X j; simp [not_lt.2 hj]

/-- Advancing the prefix from `i.val` to `i.val + 1` leaves all blocks other than `i` unchanged. -/
theorem updatePrefix_succ_eq_of_ne (X Xnext : BlockMatrix m n) {i j : Fin N} (hji : j ≠ i) :
    updatePrefix X Xnext (i.val + 1) j = updatePrefix X Xnext i.val j := by
  have hne : (j : ℕ) ≠ i.val := Fin.val_ne_of_ne hji
  by_cases hlt : (j : ℕ) < i.val
  · rw [updatePrefix_apply_lt X Xnext (Nat.lt_succ_of_lt hlt), updatePrefix_apply_lt X Xnext hlt]
  · have hge : i.val + 1 ≤ (j : ℕ) := Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    rw [updatePrefix_apply_ge X Xnext hge, updatePrefix_apply_ge X Xnext (not_lt.1 hlt)]

/-- Feasibility preservation across `updatePrefix`. -/
theorem updatePrefix_mem_multiTransportPolytope {a : ∀ i, Fin (m i) → ℝ}
    {b : ∀ i, Fin (n i) → ℝ} {X Xnext : BlockMatrix m n}
    (hX : X ∈ multiTransportPolytope a b) (hXnext : Xnext ∈ multiTransportPolytope a b)
    (k : ℕ) : updatePrefix X Xnext k ∈ multiTransportPolytope a b := fun j ↦ by
  by_cases hjk : (j : ℕ) < k
  · rw [updatePrefix_apply_lt X Xnext hjk]; exact hXnext j
  · rw [updatePrefix_apply_ge X Xnext (not_lt.1 hjk)]; exact hX j

/-- One Gauss–Seidel step of ERALM: at each block `i`, `Xtilde i` minimizes the entropy-regularized
linearized subproblem at `(updatePrefix X Xnext i.val)` with parameter `lam i > 0`, and
`Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i` for `alpha i ∈ (0, 1]`. -/
def IsEralmStep (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lam alpha : Fin N → ℝ) (X Xtilde Xnext : BlockMatrix m n) : Prop :=
  (∀ i, 0 < lam i) ∧ (∀ i, 0 < alpha i ∧ alpha i ≤ 1) ∧
  (∀ i, Xtilde i ∈ transportPolytope (a i) (b i)) ∧
  (∀ i, IsMinOn (fun T ↦ matInner (grad i (updatePrefix X Xnext i.val)) T +
      lam i * negEntropy T) (transportPolytope (a i) (b i)) (Xtilde i)) ∧
  (∀ i, Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i)

theorem isEralmStep_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lam alpha : Fin N → ℝ) (X Xtilde Xnext : BlockMatrix m n) :
    IsEralmStep a b grad lam alpha X Xtilde Xnext =
      ((∀ i, 0 < lam i) ∧ (∀ i, 0 < alpha i ∧ alpha i ≤ 1) ∧
      (∀ i, Xtilde i ∈ transportPolytope (a i) (b i)) ∧
      (∀ i, IsMinOn (fun T ↦ matInner (grad i (updatePrefix X Xnext i.val)) T +
          lam i * negEntropy T) (transportPolytope (a i) (b i)) (Xtilde i)) ∧
      (∀ i, Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i)) := rfl

@[simp, grind =]
theorem isEralmStep_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : Fin N → ℝ} {X Xtilde Xnext : BlockMatrix m n} :
    IsEralmStep a b grad lam alpha X Xtilde Xnext ↔
      (∀ i, 0 < lam i) ∧ (∀ i, 0 < alpha i ∧ alpha i ≤ 1) ∧
      (∀ i, Xtilde i ∈ transportPolytope (a i) (b i)) ∧
      (∀ i, IsMinOn (fun T ↦ matInner (grad i (updatePrefix X Xnext i.val)) T +
          lam i * negEntropy T) (transportPolytope (a i) (b i)) (Xtilde i)) ∧
      (∀ i, Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i) := Iff.rfl

/-- Feasibility preservation for `IsEralmStep`: if `X` is feasible then `Xnext` is feasible. -/
theorem IsEralmStep.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : Fin N → ℝ} {X Xtilde Xnext : BlockMatrix m n}
    (hstep : IsEralmStep a b grad lam alpha X Xtilde Xnext)
    (hX : X ∈ multiTransportPolytope a b) : Xnext ∈ multiTransportPolytope a b := by
  intro i; rw [hstep.2.2.2.2 i]
  have ha := hstep.2.1 i
  exact convex_transportPolytope (a i) (b i) (hX i) (hstep.2.2.1 i)
    (sub_nonneg.2 ha.2) ha.1.le (sub_add_cancel 1 (alpha i))

/-- Existence of an exact ERALM step from any feasible `X`, positive `lam`, and `alpha ∈ (0, 1]`. -/
theorem exists_isEralmStep {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    {lam alpha : Fin N → ℝ} (hlam : ∀ i, 0 < lam i) (halpha : ∀ i, 0 < alpha i ∧ alpha i ≤ 1)
    {X : BlockMatrix m n} (hX : X ∈ multiTransportPolytope a b) :
    ∃ Xtilde Xnext : BlockMatrix m n, IsEralmStep a b grad lam alpha X Xtilde Xnext := by
  have hprefix : ∀ (k : ℕ), ∃ P : BlockMatrix m n × BlockMatrix m n,
      (∀ i : Fin N, (i : ℕ) < k →
        P.1 i ∈ transportPolytope (a i) (b i) ∧
        IsMinOn (fun T ↦ matInner (grad i (updatePrefix X P.2 i.val)) T +
          lam i * negEntropy T) (transportPolytope (a i) (b i)) (P.1 i) ∧
        P.2 i = (1 - alpha i) • X i + alpha i • P.1 i) ∧
      (∀ i : Fin N, k ≤ (i : ℕ) → P.2 i = X i) := by
    intro k
    induction k with
    | zero => exact ⟨(X, X), fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
    | succ k ih =>
      rcases ih with ⟨⟨Tprev, Xprev⟩, hlt, hge⟩
      by_cases hk : k < N
      · let ik : Fin N := ⟨k, hk⟩
        let Ck := grad ik (updatePrefix X Xprev ik.val)
        have hcont : Continuous (fun T : Matrix (Fin (m ik)) (Fin (n ik)) ℝ ↦
            matInner Ck T + lam ik * negEntropy T) :=
          (continuous_matInner_right Ck).add (continuous_const.mul continuous_negEntropy)
        obtain ⟨Tk, hTk_mem, hTk_min⟩ :=
          (isCompact_transportPolytope (a ik) (b ik)).exists_isMinOn ⟨X ik, hX ik⟩
            hcont.continuousOn
        let Tnext : BlockMatrix m n := Function.update Tprev ik Tk
        let Xnext : BlockMatrix m n := Function.update Xprev ik
          ((1 - alpha ik) • X ik + alpha ik • Tk)
        have hpref_all : ∀ l : Fin N, (l : ℕ) ≤ k →
            updatePrefix X Xnext l.val = updatePrefix X Xprev l.val := fun l hlk ↦ by
          funext s
          by_cases hsl : (s : ℕ) < l.val
          · have hs_ne : s ≠ ik := fun h ↦ by
              have : (s : ℕ) < k := lt_of_lt_of_le hsl hlk
              rw [h] at this; exact Nat.lt_irrefl _ this
            rw [updatePrefix_apply_lt X Xnext hsl, updatePrefix_apply_lt X Xprev hsl]
            exact Function.update_of_ne hs_ne _ Xprev
          · rw [updatePrefix_apply_ge X Xnext (not_lt.1 hsl),
              updatePrefix_apply_ge X Xprev (not_lt.1 hsl)]
        refine ⟨(Tnext, Xnext), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hjk_eq : j = ik
          · subst hjk_eq
            have hTnext : Tnext ik = Tk := Function.update_self ik Tk Tprev
            have hXnext : Xnext ik = (1 - alpha ik) • X ik + alpha ik • Tk :=
              Function.update_self ik _ Xprev
            have hmin' : IsMinOn (fun T ↦ matInner (grad ik (updatePrefix X Xnext ik.val)) T +
                lam ik * negEntropy T) (transportPolytope (a ik) (b ik)) (Tnext ik) := by
              rw [hTnext, hpref_all ik le_rfl]; exact hTk_min
            exact ⟨by dsimp; rw [hTnext]; exact hTk_mem, hmin',
              by dsimp; rw [hXnext, hTnext]⟩
          · have hj_lt_k : (j : ℕ) < k :=
              lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) (fun h ↦ hjk_eq (Fin.ext h))
            have hprev := hlt j hj_lt_k
            have hTnext : Tnext j = Tprev j := Function.update_of_ne hjk_eq Tk Tprev
            have hXnext : Xnext j = Xprev j := Function.update_of_ne hjk_eq _ Xprev
            refine ⟨by dsimp; rw [hTnext]; exact hprev.1, ?_,
              by dsimp; rw [hXnext, hTnext]; exact hprev.2.2⟩
            dsimp; rw [hTnext, hpref_all j hj_lt_k.le]; exact hprev.2.1
        · have hk_lt : k < (j : ℕ) := Nat.lt_of_succ_le hj
          have hj_ne : j ≠ ik := fun h ↦ by rw [h] at hk_lt; exact Nat.lt_irrefl _ hk_lt
          dsimp
          rw [show Xnext j = Xprev j from Function.update_of_ne hj_ne _ Xprev]
          exact hge j hk_lt.le
      · refine ⟨(Tprev, Xprev), fun j _ ↦ hlt j (lt_of_lt_of_le j.isLt (not_lt.1 hk)),
          fun j hj ↦ absurd (lt_of_lt_of_le j.isLt (not_lt.1 hk))
            (not_lt.2 (Nat.le_of_succ_le hj))⟩
  obtain ⟨⟨Xtilde, Xnext⟩, hlt, _⟩ := hprefix N
  exact ⟨Xtilde, Xnext, hlam, halpha, fun i ↦ (hlt i i.isLt).1,
    fun i ↦ (hlt i i.isLt).2.1, fun i ↦ (hlt i i.isLt).2.2⟩

/-- Full ERALM iterate sequence predicate over `t : ℕ`. -/
def IsEralmSeq (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lam alpha : ℕ → Fin N → ℝ) (X Xtilde : ℕ → BlockMatrix m n) : Prop :=
  X 0 ∈ multiTransportPolytope a b ∧
  ∀ t, IsEralmStep a b grad (lam t) (alpha t) (X t) (Xtilde t) (X (t + 1))

theorem isEralmSeq_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lam alpha : ℕ → Fin N → ℝ) (X Xtilde : ℕ → BlockMatrix m n) :
    IsEralmSeq a b grad lam alpha X Xtilde =
      (X 0 ∈ multiTransportPolytope a b ∧
      ∀ t, IsEralmStep a b grad (lam t) (alpha t) (X t) (Xtilde t) (X (t + 1))) := rfl

@[simp, grind =]
theorem isEralmSeq_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : ℕ → Fin N → ℝ} {X Xtilde : ℕ → BlockMatrix m n} :
    IsEralmSeq a b grad lam alpha X Xtilde ↔
      X 0 ∈ multiTransportPolytope a b ∧
      ∀ t, IsEralmStep a b grad (lam t) (alpha t) (X t) (Xtilde t) (X (t + 1)) := Iff.rfl

/-- Feasibility preservation along an entire ERALM sequence. -/
theorem IsEralmSeq.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : ℕ → Fin N → ℝ} {X Xtilde : ℕ → BlockMatrix m n}
    (hseq : IsEralmSeq a b grad lam alpha X Xtilde) (t : ℕ) :
    X t ∈ multiTransportPolytope a b := by
  induction t with
  | zero => exact hseq.1
  | succ t ih => exact (hseq.2 t).mem_polytope ih

/-- Existence of an exact ERALM sequence from any initial `X₀ ∈ multiTransportPolytope a b`. -/
theorem exists_isEralmSeq {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    {lam alpha : ℕ → Fin N → ℝ} (hlam : ∀ t i, 0 < lam t i)
    (halpha : ∀ t i, 0 < alpha t i ∧ alpha t i ≤ 1)
    {X₀ : BlockMatrix m n} (hX₀ : X₀ ∈ multiTransportPolytope a b) :
    ∃ X Xtilde : ℕ → BlockMatrix m n,
      X 0 = X₀ ∧ IsEralmSeq a b grad lam alpha X Xtilde := by
  let stepChoice : ∀ t (Y : BlockMatrix m n), Y ∈ multiTransportPolytope a b →
      {p : BlockMatrix m n × BlockMatrix m n //
        IsEralmStep a b grad (lam t) (alpha t) Y p.1 p.2 ∧
        p.2 ∈ multiTransportPolytope a b} := fun t Y hY ↦
    let ex := exists_isEralmStep grad (hlam t) (halpha t) hY
    let T := Classical.choose ex
    let Y' := Classical.choose (Classical.choose_spec ex)
    let hst := Classical.choose_spec (Classical.choose_spec ex)
    ⟨(T, Y'), hst, hst.mem_polytope hY⟩
  let seqMem : ℕ → {Y : BlockMatrix m n // Y ∈ multiTransportPolytope a b} :=
    Nat.rec ⟨X₀, hX₀⟩ fun t prev ↦
      ⟨(stepChoice t prev.1 prev.2).1.2, (stepChoice t prev.1 prev.2).2.2⟩
  let X : ℕ → BlockMatrix m n := fun t ↦ (seqMem t).1
  let Xtilde : ℕ → BlockMatrix m n := fun t ↦ (stepChoice t (seqMem t).1 (seqMem t).2).1.1
  refine ⟨X, Xtilde, rfl, hX₀, fun t ↦ ?_⟩
  change IsEralmStep a b grad (lam t) (alpha t) (seqMem t).1
    (stepChoice t (seqMem t).1 (seqMem t).2).1.1 (stepChoice t (seqMem t).1 (seqMem t).2).1.2
  exact (stepChoice t (seqMem t).1 (seqMem t).2).2.1

end GaussSeidelAndEralm

/-! ### Importance sampling, sampled kernels, effective cost, S-ERALM, KLALM, and S-KLALM -/

section SamplingAndVariants

variable {m n : ℕ}

/-- Minimum normalized square-root marginal weight `w_i = min_{j,k} √(a_j b_k) / ∑ √(a_j' b_k')`.
Returns `0` when the denominator vanishes or `m * n = 0`. -/
noncomputable def minMarginWeight (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  if h : 0 < m ∧ 0 < n then
    let den : ℝ := ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k)
    let minTerm : ℝ := Finset.univ.fold min (Real.sqrt (a ⟨0, h.1⟩ * b ⟨0, h.2⟩))
      (fun p : Fin m × Fin n ↦ Real.sqrt (a p.1 * b p.2))
    minTerm / den
  else 0

theorem minMarginWeight_def (a : Fin m → ℝ) (b : Fin n → ℝ) :
    minMarginWeight a b =
      if h : 0 < m ∧ 0 < n then
        let den : ℝ := ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k)
        let minTerm : ℝ := Finset.univ.fold min (Real.sqrt (a ⟨0, h.1⟩ * b ⟨0, h.2⟩))
          (fun p : Fin m × Fin n ↦ Real.sqrt (a p.1 * b p.2))
        minTerm / den
      else 0 := rfl

/-- Nonnegativity of `minMarginWeight`. -/
theorem minMarginWeight_nonneg (a : Fin m → ℝ) (b : Fin n → ℝ) : 0 ≤ minMarginWeight a b := by
  by_cases h : 0 < m ∧ 0 < n
  · simp only [minMarginWeight_def, h, and_self, ↓reduceDIte]
    have hden : 0 ≤ ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hmin : 0 ≤ Finset.univ.fold min (Real.sqrt (a ⟨0, h.1⟩ * b ⟨0, h.2⟩))
        (fun p : Fin m × Fin n ↦ Real.sqrt (a p.1 * b p.2)) :=
      (Finset.le_fold_min (0 : ℝ)).2 ⟨Real.sqrt_nonneg _, fun _ _ ↦ Real.sqrt_nonneg _⟩
    exact div_nonneg hmin hden
  · simp [minMarginWeight_def, h]

/-- Each normalized entry `√(a j * b k) / ∑ √(a j' * b k')` upper-bounds `minMarginWeight a b`. -/
theorem minMarginWeight_le_div {a : Fin m → ℝ} {b : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (j : Fin m) (k : Fin n) :
    minMarginWeight a b ≤ Real.sqrt (a j * b k) / ∑ j', ∑ k', Real.sqrt (a j' * b k') := by
  simp only [minMarginWeight_def, hm, hn, and_self, ↓reduceDIte]
  have hden : 0 ≤ ∑ j', ∑ k', Real.sqrt (a j' * b k') :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hmin : Finset.univ.fold min (Real.sqrt (a ⟨0, hm⟩ * b ⟨0, hn⟩))
      (fun p : Fin m × Fin n ↦ Real.sqrt (a p.1 * b p.2)) ≤ Real.sqrt (a j * b k) :=
    (Finset.fold_min_le (Real.sqrt (a j * b k))).2 (Or.inr ⟨(j, k), Finset.mem_univ _, le_rfl⟩)
  exact div_le_div_of_nonneg_right hmin hden

private lemma sum_sqrt_mul_pos {a : Fin m → ℝ} {b : Fin n → ℝ} {j₀ : Fin m} {k₀ : Fin n}
    (hj₀ : 0 < a j₀) (hk₀ : 0 < b k₀) :
    0 < ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k) := by
  have h0 : 0 < Real.sqrt (a j₀ * b k₀) := Real.sqrt_pos.2 (mul_pos hj₀ hk₀)
  have h1 : Real.sqrt (a j₀ * b k₀) ≤ ∑ k : Fin n, Real.sqrt (a j₀ * b k) :=
    Finset.single_le_sum (f := fun k : Fin n ↦ Real.sqrt (a j₀ * b k))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k₀)
  have h2 : ∑ k : Fin n, Real.sqrt (a j₀ * b k) ≤
      ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k) :=
    Finset.single_le_sum (f := fun j : Fin m ↦ ∑ k : Fin n, Real.sqrt (a j * b k))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le h0 (h1.trans h2)

/-- **Upper bound on `minMarginWeight`**: for marginals `a : Fin m → ℝ` and `b : Fin n → ℝ` with
at least one positive entry each (`∃ j, 0 < a j` and `∃ k, 0 < b k`, ensuring `m, n ≥ 1` and
`∑ j, ∑ k, √(a j * b k) > 0`), `minMarginWeight a b ≤ 1 / ((m : ℝ) * (n : ℝ))`. -/
theorem minMarginWeight_le_inv_card {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_pos : ∃ j, 0 < a j) (hb_pos : ∃ k, 0 < b k) :
    minMarginWeight a b ≤ 1 / ((m : ℝ) * (n : ℝ)) := by
  obtain ⟨j₀, hj₀⟩ := ha_pos
  obtain ⟨k₀, hk₀⟩ := hb_pos
  have hm : 0 < m := j₀.pos
  have hn : 0 < n := k₀.pos
  let den : ℝ := ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k)
  have hden_pos : 0 < den := sum_sqrt_mul_pos hj₀ hk₀
  have hterm : ∀ j : Fin m, ∀ k : Fin n, minMarginWeight a b * den ≤ Real.sqrt (a j * b k) :=
    fun j k ↦ (le_div_iff₀ hden_pos).1 (minMarginWeight_le_div hm hn j k)
  have hsum : (m : ℝ) * ((n : ℝ) * (minMarginWeight a b * den)) ≤ den :=
    calc (m : ℝ) * ((n : ℝ) * (minMarginWeight a b * den))
        = ∑ _j : Fin m, ∑ _k : Fin n, (minMarginWeight a b * den) := by simp
      _ ≤ ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm j k
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.2 hm) (Nat.cast_pos.2 hn))]
  refine le_of_mul_le_mul_right ?_ hden_pos
  calc (minMarginWeight a b * ((m : ℝ) * (n : ℝ))) * den
      = (m : ℝ) * ((n : ℝ) * (minMarginWeight a b * den)) := by ring
    _ ≤ 1 * den := by linarith

/-- **Quasi-uniform lower bound on `minMarginWeight`**: for nonempty positive marginals
`a : Fin m → ℝ`, `b : Fin n → ℝ` (`0 < m`, `0 < n`, `∀ j, 0 < a j`, `∀ k, 0 < b k`) satisfying
`a j ≤ q * a j'` and `b k ≤ q * b k'` (which automatically forces `1 ≤ q`),
`1 / (q * (m : ℝ) * (n : ℝ)) ≤ minMarginWeight a b`. -/
theorem minMarginWeight_ge_of_quasiUniform {a : Fin m → ℝ} {b : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (ha : ∀ j, 0 < a j) (hb : ∀ k, 0 < b k) {q : ℝ}
    (hqa : ∀ j j', a j ≤ q * a j') (hqb : ∀ k k', b k ≤ q * b k') :
    1 / (q * (m : ℝ) * (n : ℝ)) ≤ minMarginWeight a b := by
  let j₀ : Fin m := ⟨0, hm⟩
  let k₀ : Fin n := ⟨0, hn⟩
  have hq_pos : 0 < q := by
    have h0 := hqa j₀ j₀
    have ha0 := ha j₀
    by_contra hle; push Not at hle; nlinarith
  let den : ℝ := ∑ j' : Fin m, ∑ k' : Fin n, Real.sqrt (a j' * b k')
  have hden_pos : 0 < den := sum_sqrt_mul_pos (ha j₀) (hb k₀)
  have hqmn_pos : 0 < q * (m : ℝ) * (n : ℝ) :=
    mul_pos (mul_pos hq_pos (Nat.cast_pos.2 hm)) (Nat.cast_pos.2 hn)
  have hcell : ∀ j : Fin m, ∀ k : Fin n,
      den / (q * (m : ℝ) * (n : ℝ)) ≤ Real.sqrt (a j * b k) := fun j k ↦ by
    have hsq : ∀ j' : Fin m, ∀ k' : Fin n,
        Real.sqrt (a j' * b k') ≤ q * Real.sqrt (a j * b k) := fun j' k' ↦ by
      have hmul : a j' * b k' ≤ q ^ 2 * (a j * b k) :=
        calc a j' * b k' ≤ (q * a j) * (q * b k) :=
              mul_le_mul (hqa j' j) (hqb k' k) (hb k').le (mul_nonneg hq_pos.le (ha j).le)
          _ = q ^ 2 * (a j * b k) := by ring
      calc Real.sqrt (a j' * b k') ≤ Real.sqrt (q ^ 2 * (a j * b k)) := Real.sqrt_le_sqrt hmul
        _ = q * Real.sqrt (a j * b k) := by rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq_pos.le]
    have hden_le : den ≤ (q * (m : ℝ) * (n : ℝ)) * Real.sqrt (a j * b k) :=
      calc den ≤ ∑ _j' : Fin m, ∑ _k' : Fin n, (q * Real.sqrt (a j * b k)) :=
            Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun k' _ ↦ hsq j' k'
        _ = (q * (m : ℝ) * (n : ℝ)) * Real.sqrt (a j * b k) := by simp; ring
    exact (div_le_iff₀ hqmn_pos).2 (by linarith)
  simp only [minMarginWeight_def, hm, hn, and_self, ↓reduceDIte]
  have hmin : den / (q * (m : ℝ) * (n : ℝ)) ≤
      Finset.univ.fold min (Real.sqrt (a j₀ * b k₀))
        (fun p : Fin m × Fin n ↦ Real.sqrt (a p.1 * b p.2)) :=
    (Finset.le_fold_min _).2 ⟨hcell j₀ k₀, fun p _ ↦ hcell p.1 p.2⟩
  calc 1 / (q * (m : ℝ) * (n : ℝ))
      = (den / (q * (m : ℝ) * (n : ℝ))) / den := by
        rw [div_right_comm, div_self hden_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hmin hden_pos.le

/-- Shrinkage importance sampling probability `p_{jk}`:
`γ * (X j k / ∑ X) + (1 - γ) * (√(a_j b_k) / ∑ √(a_j' b_k'))`. -/
noncomputable def samplingProb (gamma : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (k : Fin n) : ℝ :=
  gamma * (X j k / ∑ j', ∑ k', X j' k') +
    (1 - gamma) * (Real.sqrt (a j * b k) / ∑ j', ∑ k', Real.sqrt (a j' * b k'))

theorem samplingProb_def (gamma : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    samplingProb gamma a b X j k =
      gamma * (X j k / ∑ j', ∑ k', X j' k') +
        (1 - gamma) * (Real.sqrt (a j * b k) / ∑ j', ∑ k', Real.sqrt (a j' * b k')) := rfl

/-- Nonnegativity of `samplingProb` when `0 ≤ gamma ≤ 1` and `X` is entrywise nonnegative. -/
theorem samplingProb_nonneg {gamma : ℝ} (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1)
    (a : Fin m → ℝ) (b : Fin n → ℝ) {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ j k, 0 ≤ X j k) (j : Fin m) (k : Fin n) :
    0 ≤ samplingProb gamma a b X j k := by
  rw [samplingProb_def]
  have hdenX : 0 ≤ ∑ j', ∑ k', X j' k' :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hX _ _
  have hdenAB : 0 ≤ ∑ j', ∑ k', Real.sqrt (a j' * b k') :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  exact add_nonneg (mul_nonneg hg0 (div_nonneg (hX j k) hdenX))
    (mul_nonneg (sub_nonneg.2 hg1) (div_nonneg (Real.sqrt_nonneg _) hdenAB))

/-- Normalization of `samplingProb` to unit sum when both marginal and iterate sums are positive. -/
theorem sum_samplingProb_eq_one (gamma : ℝ) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (ha_pos : 0 < ∑ j', ∑ k', Real.sqrt (a j' * b k'))
    {X : Matrix (Fin m) (Fin n) ℝ} (hX_pos : 0 < ∑ j', ∑ k', X j' k') :
    ∑ j, ∑ k, samplingProb gamma a b X j k = 1 := by
  simp only [samplingProb_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    div_self hX_pos.ne', div_self ha_pos.ne']
  ring

/-- Uniform entrywise lower bound `(1 - gamma) * minMarginWeight a b ≤ samplingProb gamma a b X j k`
from the shrinkage term. -/
theorem one_sub_gamma_mul_minMarginWeight_le_samplingProb {gamma : ℝ}
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) {a : Fin m → ℝ} {b : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ j k, 0 ≤ X j k) (j : Fin m) (k : Fin n) :
    (1 - gamma) * minMarginWeight a b ≤ samplingProb gamma a b X j k := by
  rw [samplingProb_def]
  have h1 : 0 ≤ gamma * (X j k / ∑ j', ∑ k', X j' k') :=
    mul_nonneg hg0 (div_nonneg (hX j k)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hX _ _))
  have h2 : (1 - gamma) * minMarginWeight a b ≤
      (1 - gamma) * (Real.sqrt (a j * b k) / ∑ j', ∑ k', Real.sqrt (a j' * b k')) :=
    mul_le_mul_of_nonneg_left (minMarginWeight_le_div hm hn j k) (sub_nonneg.2 hg1)
  linarith

/-- **Quasi-uniform lower bound on `samplingProb`**: under `0 ≤ gamma ≤ 1`, nonnegative `X`, and
quasi-uniform positive marginals `a, b` (`0 < m`, `0 < n`),
`(1 - gamma) / (q * (m : ℝ) * (n : ℝ)) ≤ samplingProb gamma a b X j k`. -/
theorem samplingProb_ge_of_quasiUniform {gamma : ℝ} (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : ∀ j, 0 < a j) (hb : ∀ k, 0 < b k) {q : ℝ}
    (hqa : ∀ j j', a j ≤ q * a j') (hqb : ∀ k k', b k ≤ q * b k')
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : ∀ j k, 0 ≤ X j k) (j : Fin m) (k : Fin n) :
    (1 - gamma) / (q * (m : ℝ) * (n : ℝ)) ≤ samplingProb gamma a b X j k :=
  calc (1 - gamma) / (q * (m : ℝ) * (n : ℝ))
      = (1 - gamma) * (1 / (q * (m : ℝ) * (n : ℝ))) := div_eq_mul_one_div _ _
    _ ≤ (1 - gamma) * minMarginWeight a b :=
        mul_le_mul_of_nonneg_left
          (minMarginWeight_ge_of_quasiUniform hm hn ha hb hqa hqb) (sub_nonneg.2 hg1)
    _ ≤ samplingProb gamma a b X j k :=
        one_sub_gamma_mul_minMarginWeight_le_samplingProb hg0 hg1 hm hn hX j k

/-- Capped Poisson inclusion probability `p*_{jk} = min 1 (n_s * p_{jk})`. -/
def inclusionProb (n_s : ℕ) (p : Fin m → Fin n → ℝ) (j : Fin m) (k : Fin n) : ℝ :=
  min 1 ((n_s : ℝ) * p j k)

theorem inclusionProb_def (n_s : ℕ) (p : Fin m → Fin n → ℝ) (j : Fin m) (k : Fin n) :
    inclusionProb n_s p j k = min 1 ((n_s : ℝ) * p j k) := rfl

/-- Nonnegativity of `inclusionProb` when `p` is entrywise nonnegative. -/
theorem inclusionProb_nonneg (n_s : ℕ) {p : Fin m → Fin n → ℝ}
    (hp : ∀ j k, 0 ≤ p j k) (j : Fin m) (k : Fin n) :
    0 ≤ inclusionProb n_s p j k :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n_s) (hp j k))

/-- Upper bound `inclusionProb n_s p j k ≤ 1`. -/
theorem inclusionProb_le_one (n_s : ℕ) (p : Fin m → Fin n → ℝ) (j : Fin m) (k : Fin n) :
    inclusionProb n_s p j k ≤ 1 := min_le_left _ _

/-- Expected sample count bound `∑ j, ∑ k, inclusionProb n_s p j k ≤ n_s` when `∑ p = 1`. -/
theorem sum_inclusionProb_le (n_s : ℕ) {p : Fin m → Fin n → ℝ}
    (hsum : ∑ j, ∑ k, p j k = 1) :
    ∑ j, ∑ k, inclusionProb n_s p j k ≤ n_s :=
  calc ∑ j, ∑ k, inclusionProb n_s p j k
      ≤ ∑ j, ∑ k, (n_s : ℝ) * p j k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ min_le_right _ _
    _ = (n_s : ℝ) * ∑ j, ∑ k, p j k := by simp_rw [← Finset.mul_sum]
    _ = (n_s : ℝ) := by rw [hsum, mul_one]

/-- Sampled sparse kernel `Ψ̂`: entry `(j, k)` is `Ψ j k / p* j k` when `(j, k) ∈ I` and `0`
otherwise. -/
noncomputable def sampledKernel (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (pStar : Fin m → Fin n → ℝ) (I : Finset (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ by
    classical exact if (j, k) ∈ I then Ψ j k / pStar j k else 0

theorem sampledKernel_def (Ψ : Matrix (Fin m) (Fin n) ℝ)
    (pStar : Fin m → Fin n → ℝ) (I : Finset (Fin m × Fin n)) :
    sampledKernel Ψ pStar I = Matrix.of (fun j k ↦ by
      classical exact if (j, k) ∈ I then Ψ j k / pStar j k else 0) := rfl

@[simp, grind =]
theorem sampledKernel_apply_of_mem {Ψ : Matrix (Fin m) (Fin n) ℝ}
    {pStar : Fin m → Fin n → ℝ} {I : Finset (Fin m × Fin n)} {j : Fin m} {k : Fin n}
    (h : (j, k) ∈ I) : sampledKernel Ψ pStar I j k = Ψ j k / pStar j k := by
  classical simp [sampledKernel_def, h]

@[simp, grind =]
theorem sampledKernel_apply_of_notMem {Ψ : Matrix (Fin m) (Fin n) ℝ}
    {pStar : Fin m → Fin n → ℝ} {I : Finset (Fin m × Fin n)} {j : Fin m} {k : Fin n}
    (h : (j, k) ∉ I) : sampledKernel Ψ pStar I j k = 0 := by
  classical simp [sampledKernel_def, h]

/-- Effective cost matrix `Ĉ`: `C j k + lam * log (p* j k)` for `(j, k) ∈ I`, and `C j k`
otherwise. -/
noncomputable def effectiveCost (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (pStar : Fin m → Fin n → ℝ) (I : Finset (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ by
    classical exact if (j, k) ∈ I then C j k + lam * Real.log (pStar j k) else C j k

theorem effectiveCost_def (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (pStar : Fin m → Fin n → ℝ) (I : Finset (Fin m × Fin n)) :
    effectiveCost C lam pStar I = Matrix.of (fun j k ↦ by
      classical exact if (j, k) ∈ I then C j k + lam * Real.log (pStar j k) else C j k) := rfl

@[simp, grind =]
theorem effectiveCost_apply_of_mem {C : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ}
    {pStar : Fin m → Fin n → ℝ} {I : Finset (Fin m × Fin n)} {j : Fin m} {k : Fin n}
    (h : (j, k) ∈ I) :
    effectiveCost C lam pStar I j k = C j k + lam * Real.log (pStar j k) := by
  classical simp [effectiveCost_def, h]

@[simp, grind =]
theorem effectiveCost_apply_of_notMem {C : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ}
    {pStar : Fin m → Fin n → ℝ} {I : Finset (Fin m × Fin n)} {j : Fin m} {k : Fin n}
    (h : (j, k) ∉ I) :
    effectiveCost C lam pStar I j k = C j k := by
  classical simp [effectiveCost_def, h]

/-- **Sampled-kernel / effective-cost correspondence**: when `lam ≠ 0` and `0 < p* j k` for
`(j, k) ∈ I`, `sampledKernel (gibbsKernel C lam) p* I =
Matrix.sparseGibbsKernel I lam (effectiveCost C lam p* I)`. -/
theorem sampledKernel_eq_sparseGibbsKernel_effectiveCost (C : Matrix (Fin m) (Fin n) ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (pStar : Fin m → Fin n → ℝ) (I : Finset (Fin m × Fin n))
    (hpStar : ∀ j k, (j, k) ∈ I → 0 < pStar j k) :
    sampledKernel (gibbsKernel C lam) pStar I =
      Matrix.sparseGibbsKernel I lam (effectiveCost C lam pStar I) := by
  ext j k
  by_cases hjk : (j, k) ∈ I
  · rw [sampledKernel_apply_of_mem hjk, Matrix.sparseGibbsKernel_apply_of_mem hjk,
      gibbsKernel_apply, effectiveCost_apply_of_mem hjk]
    have harg : -(C j k + lam * Real.log (pStar j k)) / lam =
        -C j k / lam - Real.log (pStar j k) := by field_simp [hlam]; ring
    rw [harg, Real.exp_sub, Real.exp_log (hpStar j k hjk)]
  · rw [sampledKernel_apply_of_notMem hjk, Matrix.sparseGibbsKernel_apply_of_notMem hjk]

end SamplingAndVariants

section MultiBlockVariants

variable {N : ℕ} {m n : Fin N → ℕ}

/-- One Gauss–Seidel step of S-ERALM over sparse sampled supports `I i` with effective cost. -/
def IsSeralmStep (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ) (lam alpha : Fin N → ℝ)
    (pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ) (I : ∀ i, Finset (Fin (m i) × Fin (n i)))
    (X Xtilde Xnext : BlockMatrix m n) : Prop :=
  (∀ i, 0 < lam i) ∧ (∀ i, 0 < alpha i ∧ alpha i ≤ 1) ∧
  (∀ i, Xtilde i ∈ Matrix.sparseTransportPolytope (I i) (a i) (b i)) ∧
  (∀ i, IsMinOn (fun T ↦ matInner (effectiveCost
        (grad i (updatePrefix X Xnext i.val)) (lam i) (pStar i) (I i)) T + lam i * negEntropy T)
    (Matrix.sparseTransportPolytope (I i) (a i) (b i)) (Xtilde i)) ∧
  (∀ i, Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i)

@[simp, grind =]
theorem isSeralmStep_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ} {lam alpha : Fin N → ℝ}
    {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ} {I : ∀ i, Finset (Fin (m i) × Fin (n i))}
    {X Xtilde Xnext : BlockMatrix m n} :
    IsSeralmStep a b grad lam alpha pStar I X Xtilde Xnext ↔
      (∀ i, 0 < lam i) ∧ (∀ i, 0 < alpha i ∧ alpha i ≤ 1) ∧
      (∀ i, Xtilde i ∈ Matrix.sparseTransportPolytope (I i) (a i) (b i)) ∧
      (∀ i, IsMinOn (fun T ↦ matInner (effectiveCost
            (grad i (updatePrefix X Xnext i.val)) (lam i) (pStar i) (I i)) T +
          lam i * negEntropy T)
        (Matrix.sparseTransportPolytope (I i) (a i) (b i)) (Xtilde i)) ∧
      (∀ i, Xnext i = (1 - alpha i) • X i + alpha i • Xtilde i) := Iff.rfl

/-- Full S-ERALM sequence predicate over `t : ℕ`. -/
def IsSeralmSeq (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (lam alpha : ℕ → Fin N → ℝ) (pStar : ℕ → ∀ i, Fin (m i) → Fin (n i) → ℝ)
    (I : ℕ → ∀ i, Finset (Fin (m i) × Fin (n i))) (X Xtilde : ℕ → BlockMatrix m n) : Prop :=
  X 0 ∈ multiTransportPolytope a b ∧
  ∀ t, IsSeralmStep a b grad (lam t) (alpha t) (pStar t) (I t) (X t) (Xtilde t) (X (t + 1))

@[simp, grind =]
theorem isSeralmSeq_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : ℕ → Fin N → ℝ} {pStar : ℕ → ∀ i, Fin (m i) → Fin (n i) → ℝ}
    {I : ℕ → ∀ i, Finset (Fin (m i) × Fin (n i))} {X Xtilde : ℕ → BlockMatrix m n} :
    IsSeralmSeq a b grad lam alpha pStar I X Xtilde ↔
      X 0 ∈ multiTransportPolytope a b ∧
      ∀ t, IsSeralmStep a b grad (lam t) (alpha t) (pStar t) (I t) (X t) (Xtilde t) (X (t + 1)) :=
  Iff.rfl

/-- Feasibility preservation for a single S-ERALM step. -/
theorem IsSeralmStep.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ} {lam alpha : Fin N → ℝ}
    {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ} {I : ∀ i, Finset (Fin (m i) × Fin (n i))}
    {X Xtilde Xnext : BlockMatrix m n}
    (hstep : IsSeralmStep a b grad lam alpha pStar I X Xtilde Xnext)
    (hX : X ∈ multiTransportPolytope a b) : Xnext ∈ multiTransportPolytope a b := by
  intro i; rw [hstep.2.2.2.2 i]
  have ha := hstep.2.1 i
  have hT := sparseTransportPolytope_subset_transportPolytope (I i) (a i) (b i) (hstep.2.2.1 i)
  exact convex_transportPolytope (a i) (b i) (hX i) hT
    (sub_nonneg.2 ha.2) ha.1.le (sub_add_cancel 1 (alpha i))

/-- Feasibility preservation along an entire S-ERALM sequence. -/
theorem IsSeralmSeq.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {lam alpha : ℕ → Fin N → ℝ} {pStar : ℕ → ∀ i, Fin (m i) → Fin (n i) → ℝ}
    {I : ℕ → ∀ i, Finset (Fin (m i) × Fin (n i))} {X Xtilde : ℕ → BlockMatrix m n}
    (hseq : IsSeralmSeq a b grad lam alpha pStar I X Xtilde) (t : ℕ) :
    X t ∈ multiTransportPolytope a b := by
  induction t with
  | zero => exact hseq.1
  | succ t ih => exact (hseq.2 t).mem_polytope ih

/-- One Gauss–Seidel step of KLALM with Kullback–Leibler proximal term `klDiv`. -/
def IsKlalmStep (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (mu : Fin N → ℝ) (X Xnext : BlockMatrix m n) : Prop :=
  (∀ i, 0 < mu i) ∧ (∀ i, Xnext i ∈ transportPolytope (a i) (b i)) ∧
  (∀ i, klDiv (Xnext i) (X i) ≠ ⊤) ∧
  (∀ i, ∀ T ∈ transportPolytope (a i) (b i), klDiv T (X i) ≠ ⊤ →
    matInner (grad i (updatePrefix X Xnext i.val)) (Xnext i) +
        mu i * (klDiv (Xnext i) (X i)).toReal ≤
      matInner (grad i (updatePrefix X Xnext i.val)) T + mu i * (klDiv T (X i)).toReal)

@[simp, grind =]
theorem isKlalmStep_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {mu : Fin N → ℝ} {X Xnext : BlockMatrix m n} :
    IsKlalmStep a b grad mu X Xnext ↔
      (∀ i, 0 < mu i) ∧ (∀ i, Xnext i ∈ transportPolytope (a i) (b i)) ∧
      (∀ i, klDiv (Xnext i) (X i) ≠ ⊤) ∧
      (∀ i, ∀ T ∈ transportPolytope (a i) (b i), klDiv T (X i) ≠ ⊤ →
        matInner (grad i (updatePrefix X Xnext i.val)) (Xnext i) +
            mu i * (klDiv (Xnext i) (X i)).toReal ≤
          matInner (grad i (updatePrefix X Xnext i.val)) T +
            mu i * (klDiv T (X i)).toReal) := Iff.rfl

/-- Full KLALM sequence predicate over `t : ℕ`. -/
def IsKlalmSeq (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (mu : ℕ → Fin N → ℝ) (X : ℕ → BlockMatrix m n) : Prop :=
  X 0 ∈ multiTransportPolytope a b ∧ ∀ t, IsKlalmStep a b grad (mu t) (X t) (X (t + 1))

@[simp, grind =]
theorem isKlalmSeq_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {mu : ℕ → Fin N → ℝ} {X : ℕ → BlockMatrix m n} :
    IsKlalmSeq a b grad mu X ↔
      X 0 ∈ multiTransportPolytope a b ∧ ∀ t, IsKlalmStep a b grad (mu t) (X t) (X (t + 1)) :=
  Iff.rfl

/-- Feasibility preservation along an entire KLALM sequence. -/
theorem IsKlalmSeq.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {mu : ℕ → Fin N → ℝ} {X : ℕ → BlockMatrix m n}
    (hseq : IsKlalmSeq a b grad mu X) (t : ℕ) : X t ∈ multiTransportPolytope a b := by
  induction t with
  | zero => exact hseq.1
  | succ t _ => exact (hseq.2 t).2.1

/-- One Gauss–Seidel step of S-KLALM: uses full support before `tHat` and fixed sampled support `I`
with effective cost for `t ≥ tHat`. -/
def IsSklalmStep (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ) (t tHat : ℕ) (mu : Fin N → ℝ)
    (pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ) (I : ∀ i, Finset (Fin (m i) × Fin (n i)))
    (X Xnext : BlockMatrix m n) : Prop :=
  let supp : ∀ i, Finset (Fin (m i) × Fin (n i)) := fun i ↦ if t < tHat then Finset.univ else I i
  let cost : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℝ := fun i ↦
    if t < tHat then grad i (updatePrefix X Xnext i.val)
    else effectiveCost (grad i (updatePrefix X Xnext i.val)) (mu i) (pStar i) (I i)
  (∀ i, 0 < mu i) ∧ (∀ i, Xnext i ∈ Matrix.sparseTransportPolytope (supp i) (a i) (b i)) ∧
  (∀ i, klDiv (Xnext i) (X i) ≠ ⊤) ∧
  (∀ i, ∀ T ∈ Matrix.sparseTransportPolytope (supp i) (a i) (b i), klDiv T (X i) ≠ ⊤ →
    matInner (cost i) (Xnext i) + mu i * (klDiv (Xnext i) (X i)).toReal ≤
      matInner (cost i) T + mu i * (klDiv T (X i)).toReal)

theorem isSklalmStep_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ) (t tHat : ℕ) (mu : Fin N → ℝ)
    (pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ) (I : ∀ i, Finset (Fin (m i) × Fin (n i)))
    (X Xnext : BlockMatrix m n) :
    IsSklalmStep a b grad t tHat mu pStar I X Xnext =
      (let supp : ∀ i, Finset (Fin (m i) × Fin (n i)) :=
        fun i ↦ if t < tHat then Finset.univ else I i
      let cost : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℝ := fun i ↦
        if t < tHat then grad i (updatePrefix X Xnext i.val)
        else effectiveCost (grad i (updatePrefix X Xnext i.val)) (mu i) (pStar i) (I i)
      (∀ i, 0 < mu i) ∧ (∀ i, Xnext i ∈ Matrix.sparseTransportPolytope (supp i) (a i) (b i)) ∧
      (∀ i, klDiv (Xnext i) (X i) ≠ ⊤) ∧
      (∀ i, ∀ T ∈ Matrix.sparseTransportPolytope (supp i) (a i) (b i), klDiv T (X i) ≠ ⊤ →
        matInner (cost i) (Xnext i) + mu i * (klDiv (Xnext i) (X i)).toReal ≤
          matInner (cost i) T + mu i * (klDiv T (X i)).toReal)) := rfl

/-- Full S-KLALM sequence predicate over `t : ℕ` (with critical sampling step `tHat`). -/
def IsSklalmSeq (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ)
    (tHat : ℕ) (mu : ℕ → Fin N → ℝ) (pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ)
    (I : ∀ i, Finset (Fin (m i) × Fin (n i))) (X : ℕ → BlockMatrix m n) : Prop :=
  X 0 ∈ multiTransportPolytope a b ∧
  ∀ t, IsSklalmStep a b grad t tHat (mu t) pStar I (X t) (X (t + 1))

@[simp, grind =]
theorem isSklalmSeq_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {tHat : ℕ} {mu : ℕ → Fin N → ℝ} {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ}
    {I : ∀ i, Finset (Fin (m i) × Fin (n i))} {X : ℕ → BlockMatrix m n} :
    IsSklalmSeq a b grad tHat mu pStar I X ↔
      X 0 ∈ multiTransportPolytope a b ∧
      ∀ t, IsSklalmStep a b grad t tHat (mu t) pStar I (X t) (X (t + 1)) := Iff.rfl

/-- Feasibility preservation along an entire S-KLALM sequence. -/
theorem IsSklalmSeq.mem_polytope {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {tHat : ℕ} {mu : ℕ → Fin N → ℝ} {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ}
    {I : ∀ i, Finset (Fin (m i) × Fin (n i))} {X : ℕ → BlockMatrix m n}
    (hseq : IsSklalmSeq a b grad tHat mu pStar I X) (t : ℕ) : X t ∈ multiTransportPolytope a b := by
  induction t with
  | zero => exact hseq.1
  | succ t _ =>
    exact fun i ↦ sparseTransportPolytope_subset_transportPolytope _ (a i) (b i)
      ((hseq.2 t).2.1 i)

/-- **Zero-support inheritance for S-KLALM / KLALM**: along any `IsSklalmSeq`, once
`X t i j k = 0` at iteration `t`, every subsequent iterate `X (t + d) i j k = 0` for all `d : ℕ`. -/
theorem sklalm_zero_support_inheritance {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    {tHat : ℕ} {mu : ℕ → Fin N → ℝ} {pStar : ∀ i, Fin (m i) → Fin (n i) → ℝ}
    {I : ∀ i, Finset (Fin (m i) × Fin (n i))} {X : ℕ → BlockMatrix m n}
    (hseq : IsSklalmSeq a b grad tHat mu pStar I X)
    {t : ℕ} {i : Fin N} {j : Fin (m i)} {k : Fin (n i)}
    (h0 : X t i j k = 0) (d : ℕ) : X (t + d) i j k = 0 := by
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have hmem := hseq.mem_polytope (t + d + 1) i
    have hfin := (hseq.2 (t + d)).2.2.1 i
    exact (klDiv_ne_top_iff (mem_transportPolytope_iff.1 hmem).1).1 hfin j k ih

end MultiBlockVariants

end Papers.arxiv_2306_16763
