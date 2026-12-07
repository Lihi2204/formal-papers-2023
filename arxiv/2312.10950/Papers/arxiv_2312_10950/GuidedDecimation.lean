module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v2), https://arxiv.org/abs/2312.10950v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10950.StabilizerCodes
public import Papers.arxiv_2312_10950.BeliefPropagation

import Mathlib.Tactic.FinCases

/-!
# Belief Propagation with Guided Decimation (BPGD) and Randomized BPGD (BPGD-rd)

Formalizes Sections 4.3 (`\label{subsec:BPGD_algo}`, Algorithm 1 `\label{alg:BPGD}`, Eqs. 35–36),
4.6 (Complexity Analysis), and 5 (`\label{sec:BPGD_rd}`, Algorithm 2 `\label{alg:BPGD_rd}`) of
Yao, Abu Laban, Häger, Graell i Amat, and Pfister (`arXiv:2312.10950v2`), under standard Lean
axioms on `CodingTheory.TannerGraph`, `QuantumCode`, and `bpRunFrom`.

## Source correspondence

* **Section 4.3 (`main.tex:846–974`, Alg. 1, Eqs. 35–36)**: `BPGDResult`, `bpgdArgmaxUndecimated`,
  `decimateLLR`, `bpgdLoop`, `bpgdRun` (threading `(μ, mV2C, decimated)` via `bpRunFrom`), and
  soundness/budget/monotonicity theorems. (Follows Eq. (36) strict `0 < m` matching
  `bpHardDecision`; Algs. 1–2 print `0 ≤ m` at the zero-bias tie boundary.)
* **Section 4.6 (`main.tex:1361–1398`, `1476–1515`)**: `bpgdWork` on
  `(TannerGraph.ofMatrix H1).edgeFinset.card`, `bpgdWork_le_of_maxVnDegree` ($O(RTn)$),
  `bpgdWork_le_quad_of_rounds_le` ($O(Tn^2)$), and `bpgdWork_le_roundsUsed_of_maxVnDegree`.
* **Section 5 (`main.tex:1399–1408`, `1519–1580`, Alg. 2)**: `bpgdMaxReliability`,
  `bpgdCandidatePool`, `bpgdRdLoop`, `bpgdRdRun`, CSS degenerate decoding success
  (`isSuccessfulDecoding_css_of_bpgdRun`, `isSuccessfulDecoding_css_of_bpgdRdRun`), and concrete
  witnesses on `steaneH1` and `starCheckMatrix 2` (including end-to-end `bpgdRun` convergence).
-/

public section
noncomputable section

open CodingTheory Finset Function Matrix QuantumCode Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2312_10950

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Decimation Primitives and Output State (Section 4.3) -/

section DecimationPrimitives

variable {n : ℕ}

/-- Output state of a BPGD or BPGD-rd decoding run on a block length-$n$ code. -/
structure BPGDResult (n : ℕ) where
  /-- Hard-decision error estimate on syndrome convergence, or `none` on non-convergence. -/
  estimate : Option (Fin n → ZMod 2)
  /-- Number of decimation rounds executed before termination. -/
  roundsUsed : ℕ
  /-- Total number of BP iterations executed across all rounds. -/
  bpItersUsed : ℕ
  /-- Number of variable nodes decimated during the run. -/
  decimatedCount : ℕ

/-- Selects a variable node $v^* \in V_u = \mathrm{Fin}\,n \setminus \mathrm{decimated}$
maximizing reliability $\gamma(v) = |m_v|$ (Alg. 1, line 8), or `none` when $V_u = \emptyset$. -/
def bpgdArgmaxUndecimated (post : Fin n → ℝ) (decimated : Finset (Fin n)) : Option (Fin n) :=
  if h : (Finset.univ \ decimated).Nonempty then
    some (Finset.exists_max_image (Finset.univ \ decimated) (bpReliability post) h).choose
  else none

theorem bpgdArgmaxUndecimated_def (post : Fin n → ℝ) (decimated : Finset (Fin n)) :
    bpgdArgmaxUndecimated post decimated =
      if h : (Finset.univ \ decimated).Nonempty then
        some (Finset.exists_max_image (Finset.univ \ decimated) (bpReliability post) h).choose
      else none := by rfl

theorem bpgdArgmaxUndecimated_eq_none_iff (post : Fin n → ℝ) (decimated : Finset (Fin n)) :
    bpgdArgmaxUndecimated post decimated = none ↔ Finset.univ \ decimated = ∅ := by
  rw [bpgdArgmaxUndecimated_def]; split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem bpgdArgmaxUndecimated_exists_of_nonempty (post : Fin n → ℝ) (decimated : Finset (Fin n))
    (h : (Finset.univ \ decimated).Nonempty) :
    ∃ v, bpgdArgmaxUndecimated post decimated = some v := by
  rw [bpgdArgmaxUndecimated_def]; split_ifs; exact ⟨_, rfl⟩

/-- Any variable selected by `bpgdArgmaxUndecimated` belongs to $V_u$. -/
theorem bpgdArgmaxUndecimated_mem {post : Fin n → ℝ} {decimated : Finset (Fin n)} {v : Fin n}
    (hv : bpgdArgmaxUndecimated post decimated = some v) : v ∈ Finset.univ \ decimated := by
  rw [bpgdArgmaxUndecimated_def] at hv; split_ifs at hv with h; cases hv
  exact (Finset.exists_max_image (Finset.univ \ decimated) (bpReliability post) h).choose_spec.1

/-- Any variable selected by `bpgdArgmaxUndecimated` maximizes `bpReliability post` over $V_u$. -/
theorem bpgdArgmaxUndecimated_maximal {post : Fin n → ℝ} {decimated : Finset (Fin n)} {v : Fin n}
    (hv : bpgdArgmaxUndecimated post decimated = some v) :
    ∀ w ∈ Finset.univ \ decimated, bpReliability post w ≤ bpReliability post v := by
  rw [bpgdArgmaxUndecimated_def] at hv; split_ifs at hv with h; cases hv
  exact (Finset.exists_max_image (Finset.univ \ decimated) (bpReliability post) h).choose_spec.2

/-- Decimation channel-LLR update (Eq. (36)): sets $\mu_v \leftarrow +K$ if $m_v > 0$ and
$\mu_v \leftarrow -K$ if $m_v \le 0$, leaving all other coordinates unchanged. -/
def decimateLLR (μ post : Fin n → ℝ) (K : ℝ) (v : Fin n) : Fin n → ℝ :=
  Function.update μ v (if 0 < post v then K else -K)

theorem decimateLLR_def (μ post : Fin n → ℝ) (K : ℝ) (v : Fin n) :
    decimateLLR μ post K v = Function.update μ v (if 0 < post v then K else -K) := by rfl

@[simp, grind =]
theorem decimateLLR_apply_self (μ post : Fin n → ℝ) (K : ℝ) (v : Fin n) :
    decimateLLR μ post K v v = if 0 < post v then K else -K := by simp [decimateLLR_def]

@[simp, grind =]
theorem decimateLLR_apply_ne (μ post : Fin n → ℝ) (K : ℝ) {v w : Fin n} (hw : w ≠ v) :
    decimateLLR μ post K v w = μ w := by simp [decimateLLR_def, hw]

theorem decimateLLR_self_of_bpHardDecision_zero (μ post : Fin n → ℝ) (K : ℝ) {v : Fin n}
    (h : bpHardDecision post v = 0) : decimateLLR μ post K v v = K := by
  simp [decimateLLR_apply_self, (bpHardDecision_eq_zero_iff post v).mp h]

theorem decimateLLR_self_of_bpHardDecision_one (μ post : Fin n → ℝ) (K : ℝ) {v : Fin n}
    (h : bpHardDecision post v = 1) : decimateLLR μ post K v v = -K := by
  simp [decimateLLR_apply_self, not_lt.mpr ((bpHardDecision_eq_one_iff post v).mp h)]

theorem abs_decimateLLR_self (μ post : Fin n → ℝ) {K : ℝ} (hK : 0 ≤ K) (v : Fin n) :
    |decimateLLR μ post K v v| = K := by
  rw [decimateLLR_apply_self]; split_ifs <;> simp [abs_of_nonneg hK]

end DecimationPrimitives

/-! ### 2. Shared Decimation Loop Engine and Algorithm 1 (Section 4.3) -/

section Algorithm1BPGD

variable {m n : ℕ} (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (sx : Fin m → ZMod 2) (K : ℝ) (T : ℕ)

private lemma card_sdiff_insert_add_one {α : Type*} [Fintype α] [DecidableEq α]
    {s : Finset α} {v : α} (hv : v ∈ Finset.univ \ s) :
    (Finset.univ \ insert v s).card + 1 = (Finset.univ \ s).card := by
  have heq : Finset.univ \ insert v s = (Finset.univ \ s).erase v := by ext x; simp
  rw [heq, Finset.card_erase_add_one hv]

private def bpgdCoreLoop (select : ℕ → (Fin n → ℝ) → Finset (Fin n) → Option (Fin n)) :
    ℕ → ℕ → (Fin n → ℝ) → (Fin n → Fin m → ℝ) → Finset (Fin n) → BPGDResult n
  | _, 0, _, _, _ => ⟨none, 0, 0, 0⟩
  | roundIdx, rem + 1, μ, mV2C, decimated =>
    let res := bpRunFrom H1 sx μ (some K) T mV2C
    match res.estimate with
    | some xHat => ⟨some xHat, 1, res.itersUsed, 0⟩
    | none =>
      match select roundIdx res.posterior decimated with
      | none => ⟨none, 1, res.itersUsed, 0⟩
      | some v =>
        let next := bpgdCoreLoop select (roundIdx + 1) rem
          (decimateLLR μ res.posterior K v) res.mV2C (insert v decimated)
        ⟨next.estimate, next.roundsUsed + 1, res.itersUsed + next.bpItersUsed,
          next.decimatedCount + 1⟩

private lemma bpgdCoreLoop_roundIdx_irrel (select : (Fin n → ℝ) → Finset (Fin n) → Option (Fin n))
    (r₁ r₂ rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ) (decimated : Finset (Fin n)) :
    bpgdCoreLoop H1 sx K T (fun _ ↦ select) r₁ rem μ mV2C decimated =
      bpgdCoreLoop H1 sx K T (fun _ ↦ select) r₂ rem μ mV2C decimated := by
  induction rem generalizing r₁ r₂ μ mV2C decimated with
  | zero => rfl
  | succ rem ih =>
    simp only [bpgdCoreLoop]
    cases (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
    | some _ => rfl
    | none =>
      cases select (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated with
      | none => rfl
      | some v => simp [ih (r₁ + 1) (r₂ + 1)]

private lemma bpgdCoreLoop_some_syndrome
    (select : ℕ → (Fin n → ℝ) → Finset (Fin n) → Option (Fin n)) (roundIdx rem : ℕ)
    (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ) (decimated : Finset (Fin n))
    {xHat : Fin n → ZMod 2}
    (h : (bpgdCoreLoop H1 sx K T select roundIdx rem μ mV2C decimated).estimate = some xHat) :
    classicalSyndrome H1 xHat = sx := by
  induction rem generalizing roundIdx μ mV2C decimated with
  | zero => simp [bpgdCoreLoop] at h
  | succ rem ih =>
    simp only [bpgdCoreLoop] at h
    cases hbp : (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
    | some y => rw [hbp] at h; cases h; exact bpRunFrom_some_syndrome H1 sx μ (some K) T mV2C hbp
    | none =>
      rw [hbp] at h
      cases hs : select roundIdx (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated with
      | none => rw [hs] at h; cases h
      | some v => rw [hs] at h; exact ih _ _ _ _ h

private lemma bpgdCoreLoop_bounds
    (select : ℕ → (Fin n → ℝ) → Finset (Fin n) → Option (Fin n))
    (hsel : ∀ r post dec v, select r post dec = some v → v ∈ Finset.univ \ dec)
    (roundIdx rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ) (decimated : Finset (Fin n)) :
    let out := bpgdCoreLoop H1 sx K T select roundIdx rem μ mV2C decimated
    out.roundsUsed ≤ rem ∧ out.decimatedCount ≤ min rem (Finset.univ \ decimated).card ∧
      out.decimatedCount ≤ out.roundsUsed ∧ out.bpItersUsed ≤ out.roundsUsed * T := by
  induction rem generalizing roundIdx μ mV2C decimated with
  | zero => simp [bpgdCoreLoop]
  | succ rem ih =>
    dsimp only; simp only [bpgdCoreLoop]
    have hit := bpRunFrom_itersUsed_le H1 sx μ (some K) T mV2C
    cases (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
    | some _ => exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.zero_le _, Nat.zero_le _, by simpa⟩
    | none =>
      cases hs : select roundIdx (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated with
      | none => exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.zero_le _, Nat.zero_le _, by simpa⟩
      | some v =>
        obtain ⟨hr, hd, hdr, hbp⟩ := ih (roundIdx + 1)
          (decimateLLR μ (bpRunFrom H1 sx μ (some K) T mV2C).posterior K v)
          (bpRunFrom H1 sx μ (some K) T mV2C).mV2C (insert v decimated)
        have hcard := card_sdiff_insert_add_one (hsel _ _ _ _ hs)
        refine ⟨Nat.succ_le_succ hr,
          le_min (Nat.succ_le_succ (le_trans hd (min_le_left _ _)))
            (hcard ▸ Nat.succ_le_succ (le_trans hd (min_le_right _ _))),
          Nat.succ_le_succ hdr, ?_⟩
        dsimp only; rw [Nat.add_mul, one_mul, Nat.add_comm]; exact Nat.add_le_add hbp hit

private lemma bpgdCoreLoop_eq_of_isSome_of_le
    (select : ℕ → (Fin n → ℝ) → Finset (Fin n) → Option (Fin n)) (roundIdx : ℕ)
    {rem rem' : ℕ} (hle : rem ≤ rem') (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) {xHat : Fin n → ZMod 2}
    (h : (bpgdCoreLoop H1 sx K T select roundIdx rem μ mV2C decimated).estimate = some xHat) :
    bpgdCoreLoop H1 sx K T select roundIdx rem' μ mV2C decimated =
      bpgdCoreLoop H1 sx K T select roundIdx rem μ mV2C decimated := by
  induction rem generalizing roundIdx rem' μ mV2C decimated with
  | zero => simp [bpgdCoreLoop] at h
  | succ rem ih =>
    cases rem' with
    | zero => omega
    | succ rem' =>
      simp only [bpgdCoreLoop] at h ⊢
      cases hbp : (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
      | some _ => rfl
      | none =>
        rw [hbp] at h
        cases hs : select roundIdx (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated with
        | none => rfl
        | some v =>
          rw [hs] at h
          simp [ih (roundIdx + 1) (Nat.le_of_succ_le_succ hle) _ _ _ h]

/-- Core recursive loop of BPGD (Algorithm 1), continuously threading `(μ, mV2C, decimated)` across
rounds via `bpRunFrom H1 sx μ (some K) T mV2C`. -/
def bpgdLoop (rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) : BPGDResult n :=
  bpgdCoreLoop H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated) 0 rem μ mV2C decimated

theorem bpgdLoop_zero (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ) (decimated : Finset (Fin n)) :
    bpgdLoop H1 sx K T 0 μ mV2C decimated = ⟨none, 0, 0, 0⟩ := by rfl

theorem bpgdLoop_succ (rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) :
    bpgdLoop H1 sx K T (rem + 1) μ mV2C decimated =
      let res := bpRunFrom H1 sx μ (some K) T mV2C
      match res.estimate with
      | some xHat => ⟨some xHat, 1, res.itersUsed, 0⟩
      | none =>
        match bpgdArgmaxUndecimated res.posterior decimated with
        | none => ⟨none, 1, res.itersUsed, 0⟩
        | some v =>
          let next := bpgdLoop H1 sx K T rem (decimateLLR μ res.posterior K v)
            res.mV2C (insert v decimated)
          ⟨next.estimate, next.roundsUsed + 1, res.itersUsed + next.bpItersUsed,
            next.decimatedCount + 1⟩ := by
  simp only [bpgdLoop, bpgdCoreLoop]
  cases (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
  | some _ => rfl
  | none =>
    cases bpgdArgmaxUndecimated (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated with
    | none => rfl
    | some _ => dsimp only; rw [bpgdCoreLoop_roundIdx_irrel H1 sx K T bpgdArgmaxUndecimated 1 0 rem]

/-- Algorithm 1 (`alg:BPGD`) with round limit `R`: initializes V2C messages once to
`bpInitVarToCheck μ` and continuously threads V2C messages across decimation rounds. -/
def bpgdRun (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) : BPGDResult n :=
  bpgdLoop H1 sx K T R μ (bpInitVarToCheck μ) ∅

theorem bpgdRun_def (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) :
    bpgdRun H1 sx μ K T R = bpgdLoop H1 sx K T R μ (bpInitVarToCheck μ) ∅ := by rfl

@[simp]
theorem bpgdRun_zero (μ : Fin n → ℝ) (K : ℝ) (T : ℕ) :
    (bpgdRun H1 sx μ K T 0).estimate = none := by rfl

/-- Syndrome soundness of BPGD: every converged estimate satisfies $H_1 \widehat{x} = s_x$. -/
theorem bpgdRun_some_syndrome (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) {xHat : Fin n → ZMod 2}
    (h : (bpgdRun H1 sx μ K T R).estimate = some xHat) : classicalSyndrome H1 xHat = sx :=
  bpgdCoreLoop_some_syndrome H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated) 0 R μ
    (bpInitVarToCheck μ) ∅ h

theorem bpgdRun_roundsUsed_le (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) :
    (bpgdRun H1 sx μ K T R).roundsUsed ≤ R :=
  (bpgdCoreLoop_bounds H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated)
    (fun _ _ _ _ hv ↦ bpgdArgmaxUndecimated_mem hv) 0 R μ (bpInitVarToCheck μ) ∅).1

theorem bpgdRun_decimatedCount_le (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) :
    (bpgdRun H1 sx μ K T R).decimatedCount ≤ min R n := by
  have h := (bpgdCoreLoop_bounds H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated)
    (fun _ _ _ _ hv ↦ bpgdArgmaxUndecimated_mem hv) 0 R μ (bpInitVarToCheck μ) ∅).2.1
  simpa [bpgdRun_def, bpgdLoop] using h

theorem bpgdRun_bpItersUsed_le (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) :
    (bpgdRun H1 sx μ K T R).bpItersUsed ≤ R * T :=
  have hb := bpgdCoreLoop_bounds H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated)
    (fun _ _ _ _ hv ↦ bpgdArgmaxUndecimated_mem hv) 0 R μ (bpInitVarToCheck μ) ∅
  le_trans hb.2.2.2 (Nat.mul_le_mul_right T hb.1)

/-- Round-limit monotonicity of BPGD (Section 4.6): increasing $R \le R'$ preserves every
converged decoding estimate. -/
theorem bpgdRun_mono_rounds (μ : Fin n → ℝ) (K : ℝ) (T : ℕ) {R R' : ℕ} (hR : R ≤ R')
    {xHat : Fin n → ZMod 2} (h : (bpgdRun H1 sx μ K T R).estimate = some xHat) :
    (bpgdRun H1 sx μ K T R').estimate = some xHat := by
  rw [bpgdRun_def, bpgdLoop,
    bpgdCoreLoop_eq_of_isSome_of_le H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated) 0 hR μ
      (bpInitVarToCheck μ) ∅ h]
  exact h

end Algorithm1BPGD

/-! ### 3. Tanner-Graph Edge-Count Complexity Analysis (Section 4.6) -/

section ComplexityAnalysis

variable {m n : ℕ} (H1 : Matrix (Fin m) (Fin n) (ZMod 2))

/-- Operation count of a BPGD or BPGD-rd run on parity-check matrix $H_1$: each BP iteration
traverses both directions of every Tanner-graph edge plus $n$ posterior/hard-decision updates,
and each decimation scans the $n$ variable nodes. -/
def bpgdWork (res : BPGDResult n) : ℕ :=
  res.bpItersUsed * (2 * (TannerGraph.ofMatrix H1).edgeFinset.card + n) + res.decimatedCount * n

theorem bpgdWork_def (res : BPGDResult n) :
    bpgdWork H1 res =
      res.bpItersUsed * (2 * (TannerGraph.ofMatrix H1).edgeFinset.card + n) +
        res.decimatedCount * n := by rfl

private lemma bpgdWork_le_of_bounds (res : BPGDResult n) {Δ R T : ℕ}
    (hΔ : ∀ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v ≤ Δ)
    (hit : res.bpItersUsed ≤ R * T) (hdec : res.decimatedCount ≤ R) :
    bpgdWork H1 res ≤ R * (T * (2 * Δ + 1) + 1) * n := by
  have hedge : (TannerGraph.ofMatrix H1).edgeFinset.card ≤ Δ * n := by
    rw [← TannerGraph.sum_vnDegree_eq_card_edgeFinset]
    calc ∑ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v
        ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ ↦ hΔ v
      _ = Δ * n := by simp [mul_comm]
  have hstep : 2 * (TannerGraph.ofMatrix H1).edgeFinset.card + n ≤ (2 * Δ + 1) * n := by
    calc 2 * (TannerGraph.ofMatrix H1).edgeFinset.card + n
        ≤ 2 * (Δ * n) + n := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hedge) n
      _ = (2 * Δ + 1) * n := by ring
  rw [bpgdWork_def]
  calc res.bpItersUsed * (2 * (TannerGraph.ofMatrix H1).edgeFinset.card + n) +
        res.decimatedCount * n
      ≤ (R * T) * ((2 * Δ + 1) * n) + R * n :=
        Nat.add_le_add (Nat.mul_le_mul hit hstep) (Nat.mul_le_mul_right n hdec)
    _ = R * (T * (2 * Δ + 1) + 1) * n := by ring

/-- Section 4.6 realized-round complexity bound $O(r T n)$ in terms of `roundsUsed`. -/
theorem bpgdWork_le_roundsUsed_of_maxVnDegree (sx : Fin m → ZMod 2) (μ : Fin n → ℝ) (K : ℝ)
    (T R : ℕ) {Δ : ℕ} (hΔ : ∀ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v ≤ Δ) :
    bpgdWork H1 (bpgdRun H1 sx μ K T R) ≤
      (bpgdRun H1 sx μ K T R).roundsUsed * (T * (2 * Δ + 1) + 1) * n :=
  have hb := bpgdCoreLoop_bounds H1 sx K T (fun _ ↦ bpgdArgmaxUndecimated)
    (fun _ _ _ _ hv ↦ bpgdArgmaxUndecimated_mem hv) 0 R μ (bpInitVarToCheck μ) ∅
  bpgdWork_le_of_bounds H1 (bpgdRun H1 sx μ K T R) hΔ hb.2.2.2 hb.2.2.1

/-- Section 4.6 round-limited complexity bound $O(R T n)$ for bounded-degree LDPC codes. -/
theorem bpgdWork_le_of_maxVnDegree (sx : Fin m → ZMod 2) (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ)
    {Δ : ℕ} (hΔ : ∀ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v ≤ Δ) :
    bpgdWork H1 (bpgdRun H1 sx μ K T R) ≤ R * (T * (2 * Δ + 1) + 1) * n :=
  bpgdWork_le_of_bounds H1 (bpgdRun H1 sx μ K T R) hΔ
    (bpgdRun_bpItersUsed_le H1 sx μ K T R)
    (le_trans (bpgdRun_decimatedCount_le H1 sx μ K T R) (min_le_left R n))

/-- Section 4.6 quadratic worst-case complexity bound $O(T n^2)$ when $R \le n$. -/
theorem bpgdWork_le_quad_of_rounds_le (sx : Fin m → ZMod 2) (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ)
    {Δ : ℕ} (hΔ : ∀ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v ≤ Δ) (hRn : R ≤ n) :
    bpgdWork H1 (bpgdRun H1 sx μ K T R) ≤ (T * (2 * Δ + 1) + 1) * n ^ 2 := by
  calc bpgdWork H1 (bpgdRun H1 sx μ K T R)
      ≤ R * (T * (2 * Δ + 1) + 1) * n := bpgdWork_le_of_maxVnDegree H1 sx μ K T R hΔ
    _ ≤ n * (T * (2 * Δ + 1) + 1) * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ hRn)
    _ = (T * (2 * Δ + 1) + 1) * n ^ 2 := by ring

end ComplexityAnalysis

/-! ### 4. Section 5: Randomized BPGD-rd (Algorithm 2) -/

section RandomizedBPGD

variable {m n : ℕ}

/-- Maximum reliability $\gamma_{\max} = \max_{v \in V_u} \gamma(v)$ over undecimated nodes $V_u$
(Algorithm 2, line 8), or $0$ when $V_u = \emptyset$. -/
def bpgdMaxReliability (post : Fin n → ℝ) (decimated : Finset (Fin n)) : ℝ :=
  if h : (Finset.univ \ decimated).Nonempty then
    ((Finset.univ \ decimated).image (bpReliability post)).max' (h.image _)
  else 0

theorem bpgdMaxReliability_def (post : Fin n → ℝ) (decimated : Finset (Fin n)) :
    bpgdMaxReliability post decimated =
      if h : (Finset.univ \ decimated).Nonempty then
        ((Finset.univ \ decimated).image (bpReliability post)).max' (h.image _)
      else 0 := by rfl

theorem bpReliability_le_bpgdMaxReliability (post : Fin n → ℝ) (decimated : Finset (Fin n))
    {v : Fin n} (hv : v ∈ Finset.univ \ decimated) :
    bpReliability post v ≤ bpgdMaxReliability post decimated := by
  rw [bpgdMaxReliability_def]; split_ifs with h
  · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)
  · exact absurd ⟨v, hv⟩ h

theorem bpgdMaxReliability_eq_of_argmax {post : Fin n → ℝ} {decimated : Finset (Fin n)} {v : Fin n}
    (hv : bpgdArgmaxUndecimated post decimated = some v) :
    bpgdMaxReliability post decimated = bpReliability post v := by
  have hmem := bpgdArgmaxUndecimated_mem hv
  refine le_antisymm ?_ (bpReliability_le_bpgdMaxReliability post decimated hmem)
  rw [bpgdMaxReliability_def]; split_ifs with h
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact bpgdArgmaxUndecimated_maximal hv w hw
  · exact absurd ⟨v, hmem⟩ h

/-- Candidate pool $P = \{v \in V_u \mid \gamma(v) \ge \gamma_{\max} - \gamma'\}$ (Alg. 2, l. 9). -/
def bpgdCandidatePool (post : Fin n → ℝ) (decimated : Finset (Fin n)) (gap : ℝ) : Finset (Fin n) :=
  (Finset.univ \ decimated).filter fun v ↦
    bpgdMaxReliability post decimated - gap ≤ bpReliability post v

theorem bpgdCandidatePool_def (post : Fin n → ℝ) (decimated : Finset (Fin n)) (gap : ℝ) :
    bpgdCandidatePool post decimated gap =
      (Finset.univ \ decimated).filter fun v ↦
        bpgdMaxReliability post decimated - gap ≤ bpReliability post v := by rfl

@[simp, grind =]
theorem mem_bpgdCandidatePool_iff (post : Fin n → ℝ) (decimated : Finset (Fin n)) (gap : ℝ)
    (v : Fin n) :
    v ∈ bpgdCandidatePool post decimated gap ↔
      v ∈ Finset.univ \ decimated ∧
        bpgdMaxReliability post decimated - gap ≤ bpReliability post v := by
  simp [bpgdCandidatePool_def]

theorem bpgdCandidatePool_subset_undecimated (post : Fin n → ℝ) (decimated : Finset (Fin n))
    (gap : ℝ) : bpgdCandidatePool post decimated gap ⊆ Finset.univ \ decimated :=
  Finset.filter_subset _ _

theorem bpgdArgmaxUndecimated_mem_candidatePool {post : Fin n → ℝ} {decimated : Finset (Fin n)}
    {gap : ℝ} (hgap : 0 ≤ gap) {v : Fin n}
    (hv : bpgdArgmaxUndecimated post decimated = some v) :
    v ∈ bpgdCandidatePool post decimated gap := by
  rw [mem_bpgdCandidatePool_iff, bpgdMaxReliability_eq_of_argmax hv]
  exact ⟨bpgdArgmaxUndecimated_mem hv, by linarith⟩

/-- Section 5 (`main.tex:1527–1528`): for $\gamma' \ge 0$ and nonempty $V_u$, $P$ is nonempty. -/
theorem bpgdCandidatePool_nonempty (post : Fin n → ℝ) (decimated : Finset (Fin n)) {gap : ℝ}
    (hgap : 0 ≤ gap) (hne : (Finset.univ \ decimated).Nonempty) :
    (bpgdCandidatePool post decimated gap).Nonempty := by
  obtain ⟨v, hv⟩ := bpgdArgmaxUndecimated_exists_of_nonempty post decimated hne
  exact ⟨v, bpgdArgmaxUndecimated_mem_candidatePool hgap hv⟩

theorem bpgdCandidatePool_mono (post : Fin n → ℝ) (decimated : Finset (Fin n)) {gap₁ gap₂ : ℝ}
    (hgap : gap₁ ≤ gap₂) :
    bpgdCandidatePool post decimated gap₁ ⊆ bpgdCandidatePool post decimated gap₂ := fun v hv ↦ by
  rw [mem_bpgdCandidatePool_iff] at hv ⊢; exact ⟨hv.1, by linarith⟩

theorem mem_bpgdCandidatePool_zero_iff (post : Fin n → ℝ) (decimated : Finset (Fin n)) (v : Fin n) :
    v ∈ bpgdCandidatePool post decimated 0 ↔
      v ∈ Finset.univ \ decimated ∧ bpReliability post v = bpgdMaxReliability post decimated := by
  rw [mem_bpgdCandidatePool_iff, sub_zero]
  exact ⟨fun ⟨hv, hge⟩ ↦ ⟨hv, le_antisymm (bpReliability_le_bpgdMaxReliability _ _ hv) hge⟩,
    fun ⟨hv, heq⟩ ↦ ⟨hv, heq.ge⟩⟩

theorem bpgdCandidatePool_eq_undecimated_of_max_le_gap (post : Fin n → ℝ)
    (decimated : Finset (Fin n)) {gap : ℝ} (hgap : bpgdMaxReliability post decimated ≤ gap) :
    bpgdCandidatePool post decimated gap = Finset.univ \ decimated := by
  ext v; rw [mem_bpgdCandidatePool_iff]
  exact ⟨And.left, fun hv ↦ ⟨hv, by linarith [bpReliability_nonneg post v]⟩⟩

private def bpgdRdSelect (gap : ℝ) (pick : ℕ → Finset (Fin n) → Option (Fin n))
    (roundIdx : ℕ) (post : Fin n → ℝ) (decimated : Finset (Fin n)) : Option (Fin n) :=
  let pool := bpgdCandidatePool post decimated gap
  match pick roundIdx pool with
  | none => none
  | some v => if v ∈ pool then some v else none

private lemma bpgdRdSelect_mem (gap : ℝ) (pick : ℕ → Finset (Fin n) → Option (Fin n))
    (roundIdx : ℕ) (post : Fin n → ℝ) (decimated : Finset (Fin n)) {v : Fin n}
    (hv : bpgdRdSelect gap pick roundIdx post decimated = some v) :
    v ∈ Finset.univ \ decimated := by
  simp only [bpgdRdSelect] at hv
  cases hp : pick roundIdx (bpgdCandidatePool post decimated gap) with
  | none => rw [hp] at hv; cases hv
  | some w =>
    rw [hp] at hv; dsimp only at hv; split_ifs at hv with hmem; cases hv
    exact bpgdCandidatePool_subset_undecimated post decimated gap hmem

section RdLoop

variable (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (sx : Fin m → ZMod 2)
variable (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) (gap : ℝ) (pick : ℕ → Finset (Fin n) → Option (Fin n))

/-- Core loop of randomized BPGD-rd (Algorithm 2), threading `(μ, mV2C, decimated)` via
`bpRunFrom` with round-indexed candidate selection `pick`. -/
def bpgdRdLoop (roundIdx rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) : BPGDResult n :=
  bpgdCoreLoop H1 sx K T (bpgdRdSelect gap pick) roundIdx rem μ mV2C decimated

theorem bpgdRdLoop_zero (roundIdx : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) :
    bpgdRdLoop H1 sx K T gap pick roundIdx 0 μ mV2C decimated = ⟨none, 0, 0, 0⟩ := by rfl

theorem bpgdRdLoop_succ (roundIdx rem : ℕ) (μ : Fin n → ℝ) (mV2C : Fin n → Fin m → ℝ)
    (decimated : Finset (Fin n)) :
    bpgdRdLoop H1 sx K T gap pick roundIdx (rem + 1) μ mV2C decimated =
      let res := bpRunFrom H1 sx μ (some K) T mV2C
      match res.estimate with
      | some xHat => ⟨some xHat, 1, res.itersUsed, 0⟩
      | none =>
        let pool := bpgdCandidatePool res.posterior decimated gap
        match pick roundIdx pool with
        | none => ⟨none, 1, res.itersUsed, 0⟩
        | some v =>
          if v ∈ pool then
            let next := bpgdRdLoop H1 sx K T gap pick (roundIdx + 1) rem
              (decimateLLR μ res.posterior K v) res.mV2C (insert v decimated)
            ⟨next.estimate, next.roundsUsed + 1, res.itersUsed + next.bpItersUsed,
              next.decimatedCount + 1⟩
          else ⟨none, 1, res.itersUsed, 0⟩ := by
  simp only [bpgdRdLoop, bpgdCoreLoop, bpgdRdSelect]
  cases (bpRunFrom H1 sx μ (some K) T mV2C).estimate with
  | some _ => rfl
  | none =>
    cases pick roundIdx
        (bpgdCandidatePool (bpRunFrom H1 sx μ (some K) T mV2C).posterior decimated gap) with
    | none => rfl
    | some _ => dsimp only; split_ifs <;> rfl

/-- Algorithm 2 (`alg:BPGD_rd`) with round limit `R`, reliability gap `gap`, and selection
schedule `pick`, initializing V2C messages once and threading them across rounds. -/
def bpgdRdRun : BPGDResult n :=
  bpgdRdLoop H1 sx K T gap pick 0 R μ (bpInitVarToCheck μ) ∅

theorem bpgdRdRun_def :
    bpgdRdRun H1 sx μ K T R gap pick =
      bpgdRdLoop H1 sx K T gap pick 0 R μ (bpInitVarToCheck μ) ∅ := by rfl

theorem bpgdRdRun_some_syndrome {xHat : Fin n → ZMod 2}
    (h : (bpgdRdRun H1 sx μ K T R gap pick).estimate = some xHat) :
    classicalSyndrome H1 xHat = sx :=
  bpgdCoreLoop_some_syndrome H1 sx K T (bpgdRdSelect gap pick) 0 R μ (bpInitVarToCheck μ) ∅ h

theorem bpgdRdRun_roundsUsed_le : (bpgdRdRun H1 sx μ K T R gap pick).roundsUsed ≤ R :=
  (bpgdCoreLoop_bounds H1 sx K T (bpgdRdSelect gap pick)
    (fun r post dec _ hv ↦ bpgdRdSelect_mem gap pick r post dec hv) 0 R μ
    (bpInitVarToCheck μ) ∅).1

theorem bpgdRdRun_decimatedCount_le :
    (bpgdRdRun H1 sx μ K T R gap pick).decimatedCount ≤ min R n := by
  have h := (bpgdCoreLoop_bounds H1 sx K T (bpgdRdSelect gap pick)
    (fun r post dec _ hv ↦ bpgdRdSelect_mem gap pick r post dec hv) 0 R μ
    (bpInitVarToCheck μ) ∅).2.1
  simpa [bpgdRdRun_def, bpgdRdLoop] using h

theorem bpgdRdRun_bpItersUsed_le : (bpgdRdRun H1 sx μ K T R gap pick).bpItersUsed ≤ R * T :=
  have hb := bpgdCoreLoop_bounds H1 sx K T (bpgdRdSelect gap pick)
    (fun r post dec _ hv ↦ bpgdRdSelect_mem gap pick r post dec hv) 0 R μ (bpInitVarToCheck μ) ∅
  le_trans hb.2.2.2 (Nat.mul_le_mul_right T hb.1)

theorem bpgdRdRun_mono_rounds {R' : ℕ} (hR : R ≤ R') {xHat : Fin n → ZMod 2}
    (h : (bpgdRdRun H1 sx μ K T R gap pick).estimate = some xHat) :
    (bpgdRdRun H1 sx μ K T R' gap pick).estimate = some xHat := by
  rw [bpgdRdRun_def, bpgdRdLoop,
    bpgdCoreLoop_eq_of_isSome_of_le H1 sx K T (bpgdRdSelect gap pick) 0 hR μ
      (bpInitVarToCheck μ) ∅ h]
  exact h

theorem bpgdWork_bpgdRdRun_le_of_maxVnDegree {Δ : ℕ}
    (hΔ : ∀ v : Fin n, (TannerGraph.ofMatrix H1).vnDegree v ≤ Δ) :
    bpgdWork H1 (bpgdRdRun H1 sx μ K T R gap pick) ≤ R * (T * (2 * Δ + 1) + 1) * n :=
  bpgdWork_le_of_bounds H1 (bpgdRdRun H1 sx μ K T R gap pick) hΔ
    (bpgdRdRun_bpItersUsed_le H1 sx μ K T R gap pick)
    (le_trans (bpgdRdRun_decimatedCount_le H1 sx μ K T R gap pick) (min_le_left R n))

end RdLoop
end RandomizedBPGD

/-! ### 5. CSS Degenerate Decoding Success and Concrete Non-Vacuity Witnesses -/

section DegenerateDecodingAndWitnesses

variable {m1 m2 n : ℕ}
variable (H1 : Matrix (Fin m1) (Fin n) (ZMod 2)) (G2 : Matrix (Fin m2) (Fin n) (ZMod 2))

private lemma pauliSyndrome_css_bitFlip_eq_of_classicalSyndrome
    {x xHat : Fin n → ZMod 2} (hsyn : classicalSyndrome H1 xHat = classicalSyndrome H1 x) :
    pauliSyndrome (cssHx H1 G2) (cssHz H1 G2) (xHat, 0) =
      pauliSyndrome (cssHx H1 G2) (cssHz H1 G2) (x, 0) := by
  ext (i | i)
  · simpa [pauliSyndrome_apply, symplecticPairing_def, classicalSyndrome_apply, Matrix.row,
      dotProduct] using congr_fun hsyn i
  · simp [pauliSyndrome_apply, symplecticPairing_def, Matrix.row, dotProduct]

private lemma isSuccessfulDecoding_css_of_syndrome
    {x xHat : Fin n → ZMod 2} (hsyn : classicalSyndrome H1 xHat = classicalSyndrome H1 x)
    (hdeg : xHat + x ∈ G2.generatedBy) :
    IsSuccessfulDecoding (cssHx H1 G2) (cssHz H1 G2) (x, 0) (some (xHat, 0)) := by
  rw [isSuccessfulDecoding_def]
  refine ⟨(xHat, 0), rfl, pauliSyndrome_css_bitFlip_eq_of_classicalSyndrome H1 G2 hsyn, ?_⟩
  rw [mem_stabilizerSubspace_css_iff]; exact ⟨hdeg, by simp⟩

/-- CSS degenerate decoding success for Algorithm 1 (BPGD). -/
theorem isSuccessfulDecoding_css_of_bpgdRun (x : Fin n → ZMod 2) (μ : Fin n → ℝ) (K : ℝ)
    (T R : ℕ) {xHat : Fin n → ZMod 2}
    (hconv : (bpgdRun H1 (classicalSyndrome H1 x) μ K T R).estimate = some xHat)
    (hdeg : xHat + x ∈ G2.generatedBy) :
    IsSuccessfulDecoding (cssHx H1 G2) (cssHz H1 G2) (x, 0) (some (xHat, 0)) :=
  isSuccessfulDecoding_css_of_syndrome H1 G2
    (bpgdRun_some_syndrome H1 (classicalSyndrome H1 x) μ K T R hconv) hdeg

/-- CSS degenerate decoding success for Algorithm 2 (BPGD-rd). -/
theorem isSuccessfulDecoding_css_of_bpgdRdRun (x : Fin n → ZMod 2) (μ : Fin n → ℝ) (K : ℝ)
    (T R : ℕ) (gap : ℝ) (pick : ℕ → Finset (Fin n) → Option (Fin n)) {xHat : Fin n → ZMod 2}
    (hconv : (bpgdRdRun H1 (classicalSyndrome H1 x) μ K T R gap pick).estimate = some xHat)
    (hdeg : xHat + x ∈ G2.generatedBy) :
    IsSuccessfulDecoding (cssHx H1 G2) (cssHz H1 G2) (x, 0) (some (xHat, 0)) :=
  isSuccessfulDecoding_css_of_syndrome H1 G2
    (bpgdRdRun_some_syndrome H1 (classicalSyndrome H1 x) μ K T R gap pick hconv) hdeg

/-- Section 5 degenerate-success classification for a distinct stabilizer-equivalent BPGD-rd
estimate `xHat ≠ x` with `xHat + x ∈ G2.generatedBy`. -/
theorem classifyDecodingOutcome_css_degenerateSuccess_of_bpgdRdRun (x : Fin n → ZMod 2)
    (μ : Fin n → ℝ) (K : ℝ) (T R : ℕ) (gap : ℝ) (pick : ℕ → Finset (Fin n) → Option (Fin n))
    {xHat : Fin n → ZMod 2}
    (hconv : (bpgdRdRun H1 (classicalSyndrome H1 x) μ K T R gap pick).estimate = some xHat)
    (hne : xHat ≠ x) (hdeg : xHat + x ∈ G2.generatedBy) :
    classifyDecodingOutcome (cssHx H1 G2) (cssHz H1 G2) (x, 0) (some (xHat, 0)) =
      DecodingOutcome.degenerateSuccess := by
  rw [classifyDecodingOutcome_eq_degenerateSuccess_iff]
  refine ⟨(xHat, 0), rfl,
    pauliSyndrome_css_bitFlip_eq_of_classicalSyndrome H1 G2
      (bpgdRdRun_some_syndrome H1 (classicalSyndrome H1 x) μ K T R gap pick hconv),
    fun heq ↦ hne (congrArg Prod.fst heq), ?_⟩
  rw [mem_stabilizerSubspace_css_iff]; exact ⟨hdeg, by simp⟩

/-- Concrete non-vacuity witness on the $[[7,1,3]]$ Steane CSS code (`steaneH1`,
$\mathrm{llr}_{\max} = 25$): for any $0 < p < 1/2$, one saturated BP step on the zero syndrome
yields exact hard decision `0`, syndrome match `0`, and exact Tanner-graph work
`res.bpItersUsed * 31 + res.decimatedCount * 7`. -/
theorem steaneH1_bpStep_zero_and_work_witness {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (res : BPGDResult 7) :
    let step := bpStepSaturated steaneH1 0 (fun _ ↦ channelLLR p) 25
      (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p))
    bpHardDecision step.2 = 0 ∧
      classicalSyndrome steaneH1 (bpHardDecision step.2) = 0 ∧
      bpgdWork steaneH1 res = res.bpItersUsed * 31 + res.decimatedCount * 7 := by
  dsimp only
  have hhd : bpHardDecision (bpStepSaturated steaneH1 0 (fun _ ↦ channelLLR p) 25
      (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p))).2 = 0 := by
    ext i
    rw [Pi.zero_apply, bpHardDecision_eq_zero_iff, bpStepSaturated_snd, bpPosteriorLLR_apply]
    have hμ : 0 < channelLLR p := channelLLR_pos_of_lt_half hp0 hp
    have hsum : 0 ≤ ∑ j ∈ (TannerGraph.ofMatrix steaneH1).checkNeighbors i,
        bpCheckToVar steaneH1 0 (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p)) j i := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [bpCheckToVar_apply]
      simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, one_mul, bpInitVarToCheck_apply,
        tanh_half_channelLLR hp0 (by linarith : p < 1)]
      exact mul_nonneg (by norm_num)
        (Real.artanh_nonneg (Finset.prod_nonneg fun _ _ ↦ by linarith))
    linarith
  exact ⟨hhd, by rw [hhd, classicalSyndrome_zero],
    by rw [bpgdWork_def, card_edgeFinset_steaneH1]⟩

/-- End-to-end Algorithm 1 convergence witness on the $[[7,1,3]]$ Steane code: for $0 < p < 1/2$,
$T \ge 1$, and $R \ge 1$, `bpgdRun steaneH1 0 (fun _ ↦ channelLLR p) 25 T R` converges in 1 round
and 1 BP iteration to `some 0` with exact Tanner-graph work `31`. -/
theorem steaneH1_bpgdRun_zero_converges {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    {T R : ℕ} (hT : 1 ≤ T) (hR : 1 ≤ R) :
    let res := bpgdRun steaneH1 0 (fun _ ↦ channelLLR p) 25 T R
    res.estimate = some 0 ∧ res.roundsUsed = 1 ∧ res.bpItersUsed = 1 ∧
      bpgdWork steaneH1 res = 31 := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le' hT
  obtain ⟨R', rfl⟩ := Nat.exists_eq_add_of_le' hR
  obtain ⟨hhd, hsyn, _⟩ := steaneH1_bpStep_zero_and_work_witness hp0 hp ⟨none, 0, 0, 0⟩
  have hbp : bpRunFrom steaneH1 0 (fun _ ↦ channelLLR p) (some 25) (T' + 1)
      (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p)) =
      ⟨some 0, (bpStepSaturated steaneH1 0 (fun _ ↦ channelLLR p) 25
        (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p))).1,
       (bpStepSaturated steaneH1 0 (fun _ ↦ channelLLR p) 25
        (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p))).2, 1⟩ := by
    simpa only [hhd] using bpRunFrom_succ_of_syndrome steaneH1 0 (fun _ ↦ channelLLR p)
      (some 25) T' (bpInitVarToCheck (m := 3) (fun _ ↦ channelLLR p))
      (by simpa only [bpStepSaturated_snd] using hsyn)
  dsimp only
  rw [bpgdRun_def, bpgdLoop_succ, hbp]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [bpgdWork_def, card_edgeFinset_steaneH1]; rfl

/-- Concrete Poulin–Chung two-qubit degenerate stabilizer witness (`starCheckMatrix 2`,
Section 5 `main.tex:1405`): on error $x = (1, 0)$ with syndrome $s_x = (1)$ and uniform LLR
$0 < c \le K$, one BP step stalls at posterior `0` with mismatched hard decision $(1, 1)$;
decimating qubit `0` via `decimateLLR` breaks symmetry so the next BP step converges to $(1, 0)$
with `IsSuccessfulDecoding`, while the stabilizer-equivalent estimate $(0, 1)$ achieves
`DecodingOutcome.degenerateSuccess`. -/
theorem poulinChung_twoQubit_decimation_witness {c K : ℝ} (hc : 0 < c) (hcK : c ≤ K) :
    let H := starCheckMatrix 2
    let x : Fin 2 → ZMod 2 := ![1, 0]
    let xDeg : Fin 2 → ZMod 2 := ![0, 1]
    let sx := classicalSyndrome H x
    let μ : Fin 2 → ℝ := fun _ ↦ c
    let step₁ := bpStepSaturated H sx μ K (bpInitVarToCheck (m := 1) μ)
    let μ' := decimateLLR μ step₁.2 K 0
    let step₂ := bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')
    classicalSyndrome H (bpHardDecision step₁.2) ≠ sx ∧
      bpHardDecision step₂.2 = x ∧ classicalSyndrome H (bpHardDecision step₂.2) = sx ∧
      IsSuccessfulDecoding (cssHx H H) (cssHz H H) (x, 0) (some (x, 0)) ∧
      classifyDecodingOutcome (cssHx H H) (cssHz H H) (x, 0) (some (xDeg, 0)) =
        DecodingOutcome.degenerateSuccess := by
  dsimp only
  let x : Fin 2 → ZMod 2 := ![1, 0]
  let xDeg : Fin 2 → ZMod 2 := ![0, 1]
  let sx := classicalSyndrome (starCheckMatrix 2) x
  let μ : Fin 2 → ℝ := fun _ ↦ c
  have hsx0 : sx 0 = 1 := by
    change classicalSyndrome (starCheckMatrix 2) ![1, 0] 0 = 1
    rw [classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two]; decide
  have hvn0 : (TannerGraph.ofMatrix (starCheckMatrix 2)).vnNeighbors 0 \
      ({0} : Finset (Fin 2)) = {1} := by rw [vnNeighbors_starCheckMatrix]; decide
  have hvn1 : (TannerGraph.ofMatrix (starCheckMatrix 2)).vnNeighbors 0 \
      ({1} : Finset (Fin 2)) = {0} := by rw [vnNeighbors_starCheckMatrix]; decide
  have hpost1 : (bpStepSaturated (starCheckMatrix 2) sx μ K
      (bpInitVarToCheck (m := 1) μ)).2 = 0 := by
    funext i; revert i; rw [Fin.forall_fin_two]
    constructor <;>
      · rw [bpStepSaturated_snd, bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix,
          Finset.sum_singleton, bpCheckToVar_apply, hsx0]
        first | rw [hvn0] | rw [hvn1]
        rw [Finset.prod_singleton, bpInitVarToCheck_apply, Real.artanh_tanh, zmod2_val_one]
        simp [μ]; ring
  have hhd1 : bpHardDecision (bpStepSaturated (starCheckMatrix 2) sx μ K
      (bpInitVarToCheck (m := 1) μ)).2 = ![1, 1] := by
    rw [hpost1]; funext i; fin_cases i <;> simp [bpHardDecision_apply]
  have hmis : classicalSyndrome (starCheckMatrix 2)
      (bpHardDecision (bpStepSaturated (starCheckMatrix 2) sx μ K
        (bpInitVarToCheck (m := 1) μ)).2) ≠ sx := fun heq ↦ by
    have h0 := congr_fun heq 0
    rw [hhd1, hsx0, classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two] at h0
    exact absurd h0 (by decide)
  let μ' := decimateLLR μ (bpStepSaturated (starCheckMatrix 2) sx μ K
    (bpInitVarToCheck (m := 1) μ)).2 K 0
  have hμ'0 : μ' 0 = -K := by change decimateLLR _ _ _ _ _ = _; rw [hpost1]; simp
  have hμ'1 : μ' 1 = c := by
    change decimateLLR _ _ _ _ _ = _
    rw [decimateLLR_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have hhd2 : bpHardDecision (bpStepSaturated (starCheckMatrix 2) sx μ' K
      (bpInitVarToCheck (m := 1) μ')).2 = x := by
    funext i; revert i; rw [Fin.forall_fin_two]
    constructor <;>
      · rw [bpHardDecision_apply, bpStepSaturated_snd, bpPosteriorLLR_apply,
          checkNeighbors_starCheckMatrix, Finset.sum_singleton, bpCheckToVar_apply, hsx0]
        first | rw [hvn0] | rw [hvn1]
        rw [Finset.prod_singleton, bpInitVarToCheck_apply, Real.artanh_tanh, hμ'0, hμ'1,
          zmod2_val_one]
        simp [x]; linarith
  have hdeg_syn : classicalSyndrome (starCheckMatrix 2) xDeg = sx := by
    funext j; fin_cases j
    change classicalSyndrome (starCheckMatrix 2) ![0, 1] 0 = sx 0
    rw [hsx0, classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two]; decide
  have hdeg_mem : xDeg + x ∈ (starCheckMatrix 2).generatedBy := by
    rw [Matrix.mem_generatedBy_iff]; refine ⟨fun _ ↦ 1, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, xDeg, x]
  refine ⟨hmis, hhd2, by rw [hhd2], ?_, ?_⟩
  · refine isSuccessfulDecoding_css_of_syndrome (starCheckMatrix 2) (starCheckMatrix 2) rfl ?_
    have hzero : x + x = 0 := by ext i; exact CharTwo.add_self_eq_zero (x i)
    rw [hzero]; exact Submodule.zero_mem _
  · rw [classifyDecodingOutcome_eq_degenerateSuccess_iff]
    refine ⟨(xDeg, 0), rfl,
      pauliSyndrome_css_bitFlip_eq_of_classicalSyndrome (starCheckMatrix 2) (starCheckMatrix 2)
        hdeg_syn,
      fun heq ↦ absurd (congr_fun (congrArg Prod.fst heq) 0) (by decide), ?_⟩
    rw [mem_stabilizerSubspace_css_iff]; exact ⟨hdeg_mem, by simp⟩

/-- End-to-end Algorithm 1 (`bpgdRun`) Poulin–Chung symmetry-breaking witness on `starCheckMatrix 2`
with $T = 2$ BP iterations per round and $R = 2$ rounds: for $0 < c \le K$ and error $x = (1, 0)$,
round 1 stalls at BP posterior `0` (not the raw prior `c > 0`), decimates a qubit to `-K` via
`decimateLLR`, threads the V2C messages into round 2, and converges on iteration 2 of round 2 to a
syndrome-matching stabilizer-equivalent estimate (`![1, 0]` or `![0, 1]`) achieving
`IsSuccessfulDecoding`. -/
theorem poulinChung_twoQubit_bpgdRun_witness {c K : ℝ} (hc : 0 < c) (hcK : c ≤ K) :
    let H := starCheckMatrix 2
    let x : Fin 2 → ZMod 2 := ![1, 0]
    let sx := classicalSyndrome H x
    let res := bpgdRun H sx (fun _ ↦ c) K 2 2
    ∃ xHat : Fin 2 → ZMod 2,
      res.estimate = some xHat ∧
        classicalSyndrome H xHat = sx ∧
        (xHat = ![1, 0] ∨ xHat = ![0, 1]) ∧
        IsSuccessfulDecoding (cssHx H H) (cssHz H H) (x, 0) (some (xHat, 0)) ∧
        res.roundsUsed = 2 ∧ res.decimatedCount = 1 ∧ res.bpItersUsed = 4 := by
  dsimp only
  let H := starCheckMatrix 2
  let x : Fin 2 → ZMod 2 := ![1, 0]
  let sx := classicalSyndrome H x
  let μ : Fin 2 → ℝ := fun _ ↦ c
  let m0 : Fin 2 → Fin 1 → ℝ := bpInitVarToCheck (m := 1) μ
  have hK : 0 ≤ K := le_trans hc.le hcK
  have hsx0 : sx 0 = 1 := by
    change classicalSyndrome (starCheckMatrix 2) ![1, 0] 0 = 1
    rw [classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two]; decide
  have hvn0 : (TannerGraph.ofMatrix H).vnNeighbors 0 \ ({0} : Finset (Fin 2)) = {1} := by
    rw [vnNeighbors_starCheckMatrix]; decide
  have hvn1 : (TannerGraph.ofMatrix H).vnNeighbors 0 \ ({1} : Finset (Fin 2)) = {0} := by
    rw [vnNeighbors_starCheckMatrix]; decide
  have hsat_c : saturateLLR K c = c := by
    rw [saturateLLR_def]; rw [min_eq_right hcK, max_eq_right (by linarith)]
  have hsat_negK : saturateLLR K (-K) = -K := by
    rw [saturateLLR_def]; rw [min_eq_right (by linarith), max_eq_right le_rfl]
  have hstep_fst : ∀ (μ' : Fin 2 → ℝ) (m : Fin 2 → Fin 1 → ℝ) (i : Fin 2) (j : Fin 1),
      (bpStepSaturated H sx μ' K m).1 i j = saturateLLR K (μ' i) := fun μ' m i j ↦ by
    fin_cases j
    rw [bpStepSaturated_fst, bpVarToCheck_apply, checkNeighbors_starCheckMatrix]
    simp
  have hm1 : (bpStepSaturated H sx μ K m0).1 = m0 := by
    funext i j; rw [hstep_fst]; dsimp only [m0]; rw [bpInitVarToCheck_apply]; exact hsat_c
  have hpost1 : (bpStepSaturated H sx μ K m0).2 = 0 := by
    funext i; revert i; rw [Fin.forall_fin_two]
    constructor <;>
      · rw [bpStepSaturated_snd, bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix,
          Finset.sum_singleton, bpCheckToVar_apply, hsx0]
        first | rw [hvn0] | rw [hvn1]
        rw [Finset.prod_singleton]; dsimp only [m0]
        rw [bpInitVarToCheck_apply, Real.artanh_tanh, zmod2_val_one]
        simp [μ]; ring
  have hmis_zero : classicalSyndrome H (bpHardDecision (0 : Fin 2 → ℝ)) ≠ sx := fun heq ↦ by
    have h0 := congr_fun heq 0
    have hhd : bpHardDecision (0 : Fin 2 → ℝ) = ![1, 1] := by
      funext i; fin_cases i <;> simp [bpHardDecision_apply]
    rw [hhd, hsx0, classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two] at h0
    exact absurd h0 (by decide)
  have hbp_r1 : bpRunFrom H sx μ (some K) 2 m0 = ⟨none, m0, 0, 2⟩ := by
    rw [bpRunFrom_succ_succ]; dsimp only
    rw [hpost1, hm1]; simp only [hmis_zero, ↓reduceIte]
    rw [bpRunFrom_one]; dsimp only
    rw [hpost1, hm1]; simp only [hmis_zero, ↓reduceIte]
  have hne : (Finset.univ \ (∅ : Finset (Fin 2))).Nonempty := ⟨0, by simp⟩
  obtain ⟨v, hv⟩ := bpgdArgmaxUndecimated_exists_of_nonempty (0 : Fin 2 → ℝ) ∅ hne
  let μ' := decimateLLR μ (0 : Fin 2 → ℝ) K v
  have hμ'_self : μ' v = -K := by simp [μ', decimateLLR_apply_self]
  have hμ'_ne : ∀ w : Fin 2, w ≠ v → μ' w = c := fun w hw ↦ by
    simp [μ', decimateLLR_apply_ne _ _ _ hw, μ]
  have hm2_1 : (bpStepSaturated H sx μ' K m0).1 = bpInitVarToCheck (m := 1) μ' := by
    funext i j; rw [hstep_fst, bpInitVarToCheck_apply]
    by_cases hi : i = v
    · subst hi; rw [hμ'_self, hsat_negK]
    · rw [hμ'_ne i hi, hsat_c]
  have hc2v_m0 : ∀ i : Fin 2, bpCheckToVar H sx m0 0 i = -c := by
    rw [Fin.forall_fin_two]; constructor <;>
      · rw [bpCheckToVar_apply, hsx0]
        first | rw [hvn0] | rw [hvn1]
        rw [Finset.prod_singleton]; dsimp only [m0]
        rw [bpInitVarToCheck_apply, Real.artanh_tanh, zmod2_val_one]
        simp [μ]; ring
  have hhd2_1 : bpHardDecision (bpStepSaturated H sx μ' K m0).2 = ![1, 1] := by
    funext i
    have hle : (bpStepSaturated H sx μ' K m0).2 i ≤ 0 := by
      rw [bpStepSaturated_snd, bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix,
        Finset.sum_singleton, hc2v_m0 i]
      by_cases hi : i = v
      · subst hi; rw [hμ'_self]; linarith
      · rw [hμ'_ne i hi]; linarith
    have h1 : bpHardDecision (bpStepSaturated H sx μ' K m0).2 i = 1 :=
      (bpHardDecision_eq_one_iff _ i).mpr hle
    fin_cases i <;> simpa using h1
  have hmis2_1 : classicalSyndrome H (bpHardDecision (bpStepSaturated H sx μ' K m0).2) ≠ sx := by
    intro heq
    have h0 := congr_fun heq 0
    rw [hhd2_1, hsx0, classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two] at h0
    exact absurd h0 (by decide)
  let xHat : Fin 2 → ZMod 2 := fun i ↦ if i = v then 1 else 0
  have hhd2_2 : bpHardDecision
      (bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')).2 = xHat := by
    funext i
    have hstep_eval : ∀ a b : Fin 2, (TannerGraph.ofMatrix H).vnNeighbors 0 \ {a} = {b} →
        (bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')).2 a = μ' a - μ' b := by
      intro a b hab
      rw [bpStepSaturated_snd, bpPosteriorLLR_apply, checkNeighbors_starCheckMatrix,
        Finset.sum_singleton, bpCheckToVar_apply, hsx0, hab, Finset.prod_singleton,
        bpInitVarToCheck_apply, Real.artanh_tanh, zmod2_val_one]
      ring
    have hpost_val : ∀ j : Fin 2,
        (bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')).2 j =
          if j = v then -K - c else c + K := by
      rw [Fin.forall_fin_two]; constructor
      · rw [hstep_eval 0 1 hvn0]
        by_cases hv0 : (0 : Fin 2) = v
        · have hv1 : (1 : Fin 2) ≠ v := by rw [← hv0]; decide
          simp only [hv0, ↓reduceIte]; rw [hμ'_self, hμ'_ne 1 hv1]
        · have hv1 : (1 : Fin 2) = v := by revert hv0; fin_cases v <;> simp
          simp only [hv0, ↓reduceIte]; rw [hv1, hμ'_self, hμ'_ne 0 hv0]; ring
      · rw [hstep_eval 1 0 hvn1]
        by_cases hv1 : (1 : Fin 2) = v
        · have hv0 : (0 : Fin 2) ≠ v := by rw [← hv1]; decide
          simp only [hv1, ↓reduceIte]; rw [hμ'_self, hμ'_ne 0 hv0]
        · have hv0 : (0 : Fin 2) = v := by revert hv1; fin_cases v <;> simp
          simp only [hv1, ↓reduceIte]; rw [hv0, hμ'_self, hμ'_ne 1 hv1]; ring
    rw [bpHardDecision_apply, hpost_val i]
    by_cases hi : i = v
    · simp only [hi, ↓reduceIte, xHat]
      have hneg : ¬ (0 < -K - c) := by linarith
      simp [hneg]
    · simp only [hi, ↓reduceIte, xHat]
      have hpos : 0 < c + K := by linarith
      simp [hpos]
  have hsyn_xHat : classicalSyndrome H xHat = sx := by
    funext j; revert j; rw [Fin.forall_fin_one]
    rw [hsx0, classicalSyndrome_starCheckMatrix_zero, Fin.sum_univ_two]
    fin_cases v <;> decide
  have hbp_r2 : bpRunFrom H sx μ' (some K) 2 m0 =
      ⟨some xHat,
        (bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')).1,
        (bpStepSaturated H sx μ' K (bpInitVarToCheck (m := 1) μ')).2, 2⟩ := by
    rw [bpRunFrom_succ_succ]; dsimp only
    simp only [hmis2_1, ↓reduceIte, hm2_1]
    rw [bpRunFrom_one]; dsimp only
    simp only [hhd2_2, hsyn_xHat, ↓reduceIte]
  have hloop1 : bpgdLoop H sx K 2 1 μ' m0 (insert v ∅) = ⟨some xHat, 1, 2, 0⟩ := by
    rw [bpgdLoop_succ, hbp_r2]
  have hres : bpgdRun H sx μ K 2 2 = ⟨some xHat, 2, 4, 1⟩ := by
    rw [bpgdRun_def, bpgdLoop_succ, hbp_r1]; dsimp only
    rw [hv]; dsimp only
    dsimp only [μ'] at hloop1
    rw [hloop1]; rfl
  have hxHat_cases : xHat = ![1, 0] ∨ xHat = ![0, 1] := by
    fin_cases v
    · left; funext i; fin_cases i <;> rfl
    · right; funext i; fin_cases i <;> rfl
  have hsucc : IsSuccessfulDecoding (cssHx H H) (cssHz H H) (x, 0) (some (xHat, 0)) := by
    refine isSuccessfulDecoding_css_of_syndrome H H hsyn_xHat ?_
    rcases hxHat_cases with heq | heq
    · rw [heq]
      have hzero : (![1, 0] : Fin 2 → ZMod 2) + x = 0 := by
        ext i; exact CharTwo.add_self_eq_zero (x i)
      rw [hzero]; exact Submodule.zero_mem _
    · rw [heq, Matrix.mem_generatedBy_iff]
      refine ⟨fun _ ↦ 1, ?_⟩
      ext i; fin_cases i <;> simp [H, Matrix.vecMul, dotProduct, x]
  refine ⟨xHat, ?_, hsyn_xHat, hxHat_cases, hsucc, ?_, ?_, ?_⟩
  · change (bpgdRun H sx μ K 2 2).estimate = some xHat; rw [hres]
  · change (bpgdRun H sx μ K 2 2).roundsUsed = 2; rw [hres]
  · change (bpgdRun H sx μ K 2 2).decimatedCount = 1; rw [hres]
  · change (bpgdRun H sx μ K 2 2).bpItersUsed = 4; rw [hres]

end DegenerateDecodingAndWitnesses

end Papers.arxiv_2312_10950
end
end
