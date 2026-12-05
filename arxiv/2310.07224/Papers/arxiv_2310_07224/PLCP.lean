module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v1),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07224.PLCPBtz

/-!
# Parametric-LCP Principal Pivoting Algorithm, Complexity, and Breakpoint Recovery

Parametric-LCP principal pivoting procedure (`plcpProj`), linear-time pivot bound (`O(n)` / at most
`n - 1` pivots and exactness `plcpProj = projTopKSumBall` on nonincreasing inputs), and Appendix C.1
breakpoint recovery (`breakK0` and `breakK1`) from Section 3.1 and Appendix C.1 of Jake Roth and
Ying Cui, *On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint*
(`arXiv:2310.07224v1`):

1. **Contiguous-basis pivoting loop (`plcpLoop`) and Algorithm 1 (`plcpProj`,
   `plcpProjWithMeta`)**: handles feasible inputs (`topKSum k x₀ ≤ r`), closed-form edge cases
   (`k = 1`, `k = n`), the `t = 0` immediate stop, and the Schur-complement contiguous-basis
   pivoting loop reconstructing the projection via `plcpBtzUpdate`.
2. **Proposition 1 (`plcpPivots_le`, `plcpProj_eq_projTopKSumBall_of_antitone`)**: proves that for
   all `1 ≤ k ≤ n`, `r : ℝ`, and nonincreasing `x₀`, Algorithm 1 terminates in at most `n - 1`
   pivots (hence at most `n` subproblems) and returns `projTopKSumBall hk hkn r x₀`.
3. **Appendix C.1 breakpoint recovery (`plcpBreak_bounds_and_eq_iff`,
   `exists_plcpBreak_strict_fin4`)**: proves `breakK0 ≤ ā` and `b̄ + 2 ≤ breakK1` (`0`-indexed
   terminating interval `[ā, b̄]`), exact equality if and only if the adjacent non-basic dual slacks
   are strictly positive, and a concrete `Fin 4` witness where `b̄ + 2 < breakK1` due to a
   pre-existing zero slack.

## Main declarations

- `plcpLoop`, `plcpProjWithMeta`, `plcpProj`, `plcpPivots`, `plcpPivots_le`,
  `plcpProj_eq_projTopKSumBall_of_antitone`.
- `plcpBreak_bounds_and_eq_iff`, `exists_plcpBreak_strict_fin4`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v1`):

- Section 3.1 (`\label{sec:plcp}`, Proposition 1):
  `plcpLoop`, `plcpProjWithMeta`, `plcpProj`, `plcpPivots`, `plcpPivots_le`,
  `plcpProj_eq_projTopKSumBall_of_antitone`.
- Appendix C.1 (`\label{apx:detail:plcp}`, `(k₀, k₁)` recovery at line 2092):
  `plcpBreak_bounds_and_eq_iff`, `exists_plcpBreak_strict_fin4`.

## Formalization Notes

- Statement discrepancy in `\label{alg:Btz}` (`topksum.tex`,
  lines 883 and 892): see `Papers.arxiv_2310_07224.PLCPBtz` (`plcpBtzUpdate_eq` and
  `exists_plcpBtzLiteral_counterexample_fin4`).
- Statement discrepancy in `\label{apx:detail:plcp}` (`topksum.tex`,
  line 2092): recovering `(k₀, k₁)` from the terminating contiguous basis `[\bar{a}, \bar{b}]`
  via `(\max\{\bar{a} - 1, 0\}, \min\{\bar{b} + 1, n\})` ($1$-indexed, i.e.,
  `(\bar{a}, \bar{b} + 2)` in $0$-indexing) or `(k - 1, k)` at `t = 0` yields inner bounds
  `breakK0 ≤ \bar{a}` and `\bar{b} + 2 ≤ breakK1`, with strict equality requiring positive
  adjacent non-basic slacks (`0 < w_{\bar{a} - 1}` when `0 < \bar{a}`, and `0 < w_{\bar{b} + 1}`
  when `\bar{b} + 1 < n - 1`), as demonstrated by `exists_plcpBreak_strict_fin4`.
- Formalization notes on `\label{alg:projection_maxksum_lcp}` and `\label{eq:plcp:minratiotest}`
  (`topksum.tex`, lines 840–842, 848, 1995–1999): line 848 writes
  `z_k` as shorthand for `z_k^0 = z_k(0)` (matching line 2015), and at an endpoint `a = 0` or
  `b = n - 2`, the absent neighbor ratio is omitted.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset Matrix

section AlgorithmAndComplexity

/-- Structural recursion for the parametric-LCP pivoting loop starting at contiguous basis
`[a, b]` containing `k - 1` (`0 ≤ a ≤ k - 1 ≤ b < n - 1`), storing `(z_a(0), z_k(0), z_b(0))` and
reconstructing `x̄` via `plcpBtzUpdate`. Terminates in at most `(n - 1) - (b - a + 1)` recursive
pivots. -/
noncomputable def plcpLoop {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (a b : ℕ) (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (za zk zb : ℝ) (pivots : ℕ) :
    ℕ × ℕ × ℕ × ℝ × EuclideanSpace ℝ (Fin n) :=
  let m := b - a + 1
  let kXi := k - 1 - a
  let mkk := ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)
  let mka := ((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1)
  let mkb := (0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)
  let s0 := ∑ i ∈ alphaIdx n k, x₀.ofLp i
  if ha : 0 < a then
    if hb1 : b + 1 < n - 1 then
      let qa := x₀.ofLp ⟨a - 1, by omega⟩ - x₀.ofLp ⟨a, by omega⟩
      let qb := x₀.ofLp ⟨b + 1, by omega⟩ - x₀.ofLp ⟨b + 2, by omega⟩
      let lamA := (qa - za) / mka
      let lamB := (qb - zb) / mkb
      let lam := min lamA lamB
      let bud := s0 - (k : ℝ) * lam + zk + mkk * lam
      if bud ≤ r then
        let lamBar := (s0 - r + zk) / ((k : ℝ) - mkk)
        (a, b, pivots, lamBar,
          plcpBtzUpdate a b kXi (hak.trans hkb) hb lamBar x₀ (x₀ - lamBar • topOnesVec n k))
      else
        let sigma := ((m : ℝ) + 2) / ((m : ℝ) + 1)
        let mab := ((m : ℝ) - (m - 1 : ℕ)) * (0 + 1) / ((m : ℝ) + 1)
        if lamA ≤ lamB then
          let za' := (za - qa) / sigma
          let zk' := zk + za' * mka
          let zb' := zb + za' * mab
          plcpLoop hk hkn r x₀ (a - 1) b (by omega) hkb hb za' zk' zb' (pivots + 1)
        else
          let zb' := (zb - qb) / sigma
          let za' := za + zb' * mab
          let zk' := zk + zb' * mkb
          plcpLoop hk hkn r x₀ a (b + 1) hak (by omega) hb1 za' zk' zb' (pivots + 1)
    else
      let qa := x₀.ofLp ⟨a - 1, by omega⟩ - x₀.ofLp ⟨a, by omega⟩
      let lam := (qa - za) / mka
      let bud := s0 - (k : ℝ) * lam + zk + mkk * lam
      if bud ≤ r then
        let lamBar := (s0 - r + zk) / ((k : ℝ) - mkk)
        (a, b, pivots, lamBar,
          plcpBtzUpdate a b kXi (hak.trans hkb) hb lamBar x₀ (x₀ - lamBar • topOnesVec n k))
      else
        let sigma := ((m : ℝ) + 2) / ((m : ℝ) + 1)
        let mab := ((m : ℝ) - (m - 1 : ℕ)) * (0 + 1) / ((m : ℝ) + 1)
        let za' := (za - qa) / sigma
        let zk' := zk + za' * mka
        let zb' := zb + za' * mab
        plcpLoop hk hkn r x₀ (a - 1) b (by omega) hkb hb za' zk' zb' (pivots + 1)
  else
    if hb1 : b + 1 < n - 1 then
      let qb := x₀.ofLp ⟨b + 1, by omega⟩ - x₀.ofLp ⟨b + 2, by omega⟩
      let lam := (qb - zb) / mkb
      let bud := s0 - (k : ℝ) * lam + zk + mkk * lam
      if bud ≤ r then
        let lamBar := (s0 - r + zk) / ((k : ℝ) - mkk)
        (a, b, pivots, lamBar,
          plcpBtzUpdate a b kXi (hak.trans hkb) hb lamBar x₀ (x₀ - lamBar • topOnesVec n k))
      else
        let sigma := ((m : ℝ) + 2) / ((m : ℝ) + 1)
        let mab := ((m : ℝ) - (m - 1 : ℕ)) * (0 + 1) / ((m : ℝ) + 1)
        let zb' := (zb - qb) / sigma
        let za' := za + zb' * mab
        let zk' := zk + zb' * mkb
        plcpLoop hk hkn r x₀ a (b + 1) hak (by omega) hb1 za' zk' zb' (pivots + 1)
    else
      let lamBar := (s0 - r + zk) / ((k : ℝ) - mkk)
      (a, b, pivots, lamBar,
        plcpBtzUpdate a b kXi (hak.trans hkb) hb lamBar x₀ (x₀ - lamBar • topOnesVec n k))
termination_by (n - 1) - (b - a + 1)
decreasing_by
  · omega
  · omega
  · omega
  · omega

/-- Output tuple `(a, b, pivots, x)` of the parametric-LCP pivoting procedure (`plcpProjWithMeta`)
on `1 ≤ k ≤ n`. -/
noncomputable def plcpProjWithMeta {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ × ℕ × ℕ × EuclideanSpace ℝ (Fin n) :=
  if topKSum k x₀ ≤ r then (k - 1, k - 1, 0, x₀)
  else if k = 1 then (0, 0, 0, WithLp.toLp 2 (fun i ↦ min (x₀.ofLp i) r))
  else if _hn : k = n then
    (k - 1, k - 1, 0, x₀ - (((∑ i : Fin n, x₀.ofLp i) - r) / (n : ℝ)) • onesVec n)
  else
    let s0 := ∑ i ∈ alphaIdx n k, x₀.ofLp i
    let qk := x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩
    if s0 - (k : ℝ) * qk ≤ r then
      let lamBar := (s0 - r) / (k : ℝ)
      (k - 1, k - 1, 0, x₀ - lamBar • topOnesVec n k)
    else
      let res := plcpLoop hk (by omega) r x₀ (k - 1) (k - 1) (le_refl _) (le_refl _)
        (by omega) (-qk / 2) (-qk / 2) (-qk / 2) 1
      (res.1, res.2.1, res.2.2.1, res.2.2.2.2)

/-- Parametric-LCP principal pivoting projection (`plcpProj`) onto `topKSumBall n k r` for sorted
inputs. -/
noncomputable def plcpProj {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (plcpProjWithMeta hk hkn r x₀).2.2.2

theorem plcpProj_def {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpProj hk hkn r x₀ = (plcpProjWithMeta hk hkn r x₀).2.2.2 := rfl

/-- Number of parametric-LCP pivots executed by `plcpProj`. -/
noncomputable def plcpPivots {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (plcpProjWithMeta hk hkn r x₀).2.2.1

theorem plcpPivots_def {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpPivots hk hkn r x₀ = (plcpProjWithMeta hk hkn r x₀).2.2.1 := rfl

private lemma plcpStepLeft_spec {n a b k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (ha : 0 < a)
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {lamCur lam : ℝ} (hlam_ge : lamCur ≤ lam)
    (hlam_eq : lam = plcpMinRatioLeft a b k ha hak hkb hb x₀)
    (hlam_le : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam)
    (hzCur : ∀ i : Fin (b - a + 1), 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lamCur x₀ i) :
    (∀ i : Fin (b - (a - 1) + 1), 0 ≤ plcpBasisDualSub (a - 1) b k (by omega) hb lam x₀ i) ∧
      Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
        (plcpBasisDual (a - 1) b k (by omega) hb lam x₀) ∧
      plcpBasisPrimalBudget (a - 1) b k (by omega) hkb hb x₀ lam =
        plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := by
  have hab := hak.trans hkb
  set m := b - a + 1
  set kXi := k - 1 - a
  have hm_pos : 0 < m := by omega
  have hdual_eq : plcpBasisDual (a - 1) b k (by omega) hb lam x₀ =
      plcpBasisDual a b k hab hb lam x₀ := funext fun j ↦ by
    have h0_eq : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ +
        lam * ((1 / plcpSchurSigma m) * tridiagInv m ⟨kXi, by omega⟩ ⟨0, hm_pos⟩) = 0 := by
      rw [plcpSchurLeft_a ha hab hb x₀, hlam_eq, plcpMinRatioLeft_def]
      have hmka_ne := (tridiagInv_pos (⟨kXi, by omega⟩ : Fin m) ⟨0, hm_pos⟩).ne'
      have hsig_ne : (plcpSchurSigma m) ≠ 0 := by rw [plcpSchurSigma_def]; positivity
      change (plcpZeroDualSub a b hab hb x₀ ⟨0, hm_pos⟩ -
            (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩) / plcpSchurSigma m +
          ((diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩ -
              plcpZeroDualSub a b hab hb x₀ ⟨0, hm_pos⟩) /
            tridiagInv m ⟨kXi, by omega⟩ ⟨0, hm_pos⟩ *
            ((1 / plcpSchurSigma m) * tridiagInv m ⟨kXi, by omega⟩ ⟨0, hm_pos⟩) = 0
      field_simp; ring
    have h0 : plcpBasisDualSub (a - 1) b k (by omega) hb lam x₀ ⟨0, by omega⟩ = 0 := by
      rw [plcpBasisDualSub_eq_zero_add (by omega) hkb hb lam x₀ ⟨0, by omega⟩]
      have ht := tridiagInv_left_step_ratio m hm_pos ⟨k - 1 - (a - 1), by omega⟩
      rw [dite_eq_right (by dsimp; omega)] at ht
      have ht' : tridiagInv (m + 1) ⟨k - 1 - (a - 1), by omega⟩ ⟨0, Nat.succ_pos m⟩ =
          (1 / plcpSchurSigma m) * tridiagInv m ⟨kXi, by omega⟩ ⟨0, hm_pos⟩ := by
        simpa [show k - 1 - (a - 1) - 1 = kXi by dsimp [kXi]; omega] using ht
      have hsym : tridiagInv (b - (a - 1) + 1) ⟨0, by omega⟩ ⟨k - 1 - (a - 1), by omega⟩ =
          tridiagInv (m + 1) ⟨k - 1 - (a - 1), by omega⟩ ⟨0, Nat.succ_pos m⟩ := by
        rw [(isSymm_tridiagInv (b - (a - 1) + 1)).apply]
        simp [tridiagInv_apply, show b - (a - 1) + 1 = m + 1 by dsimp [m]; omega]
      rw [hsym, ht']; exact h0_eq
    rw [plcpBasisDual_apply, plcpBasisDual_apply]
    by_cases hj : a ≤ j.1 ∧ j.1 ≤ b
    · rw [dite_eq_left (by omega : a - 1 ≤ j.1 ∧ j.1 ≤ b), dite_eq_left hj,
        plcpBasisDualSub_eq_zero_add (by omega) hkb hb lam,
        plcpBasisDualSub_eq_zero_add hak hkb hb lam]
      have hz_step := (plcpSchurLeft_entry ha hab hb x₀ ⟨j.1 - a, by omega⟩).2
      have hidx_eq : (⟨j.1 - a + 1, by omega⟩ : Fin (b - (a - 1) + 1)) =
          ⟨j.1 - (a - 1), by omega⟩ := by ext; dsimp; omega
      rw [hidx_eq] at hz_step
      have hinv_step := tridiagInv_left_recurrence m hm_pos ⟨j.1 - a, by omega⟩ ⟨kXi, by omega⟩
      have h1 : tridiagInv (b - (a - 1) + 1) ⟨j.1 - (a - 1), by omega⟩
            ⟨k - 1 - (a - 1), by omega⟩ =
          tridiagInv (m + 1) ⟨(j.1 - a) + 1, by omega⟩ ⟨kXi + 1, by omega⟩ := by
        simp [tridiagInv_apply, show b - (a - 1) + 1 = m + 1 by dsimp [m]; omega,
          show j.1 - (a - 1) = (j.1 - a) + 1 by omega,
          show k - 1 - (a - 1) = kXi + 1 by dsimp [kXi]; omega]
      have hsymm : tridiagInv m ⟨0, hm_pos⟩ ⟨kXi, by omega⟩ =
          tridiagInv m ⟨kXi, by omega⟩ ⟨0, hm_pos⟩ := (isSymm_tridiagInv m).apply _ _
      rw [hz_step, h1, hinv_step, hsymm]
      linear_combination tridiagInv m ⟨j.1 - a, by omega⟩ ⟨0, hm_pos⟩ * h0_eq
    · by_cases hja : j.1 = a - 1
      · rw [dite_eq_left (by omega : a - 1 ≤ j.1 ∧ j.1 ≤ b), dite_eq_right hj,
          show (⟨j.1 - (a - 1), by omega⟩ : Fin (b - (a - 1) + 1)) = ⟨0, by omega⟩ by
            ext; dsimp; omega, h0]
      · rw [dite_eq_right (by omega : ¬ (a - 1 ≤ j.1 ∧ j.1 ≤ b)), dite_eq_right hj]
  have hlcp := isLCPSolution_plcpBasisDual_between hkn hak hkb hb hx₀ hlam_ge (Or.inl hlam_le)
    hzCur
  have hlcp' : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual (a - 1) b k (by omega) hb lam x₀) := by
    rwa [hdual_eq]
  refine ⟨fun i ↦ ?_, hlcp', ?_⟩
  · have hi_nn := hlcp'.1 (plcpContigEmb (a - 1) b (by omega) hb i)
    rw [plcpBasisDual_apply, dite_eq_left (by dsimp; omega)] at hi_nn
    refine le_trans hi_nn (le_of_eq ?_)
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← inner_topOnesVec_plcpBasisPrimal hk hkn (by omega) hkb hb,
      ← inner_topOnesVec_plcpBasisPrimal hk hkn hak hkb hb, hdual_eq]

private lemma plcpStepRight_spec {n a b k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb1 : b + 1 < n - 1) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : Antitone x₀.ofLp) {lamCur lam : ℝ} (hlam_ge : lamCur ≤ lam)
    (hlam_eq : lam = plcpMinRatioRight a b k hak hkb hb1 x₀)
    (hlam_le : lam ≤ plcpNextLambda a b k hak hkb (by omega) x₀ lam)
    (hzCur : ∀ i : Fin (b - a + 1),
      0 ≤ plcpBasisDualSub a b k (hak.trans hkb) (by omega) lamCur x₀ i) :
    (∀ i : Fin (b + 1 - a + 1), 0 ≤ plcpBasisDualSub a (b + 1) k (by omega) hb1 lam x₀ i) ∧
      Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
        (plcpBasisDual a (b + 1) k (by omega) hb1 lam x₀) ∧
      plcpBasisPrimalBudget a (b + 1) k hak (by omega) hb1 x₀ lam =
        plcpBasisPrimalBudget a b k hak hkb (by omega) x₀ lam := by
  have hab := hak.trans hkb
  set m := b - a + 1
  set kXi := k - 1 - a
  have hm_pos : 0 < m := by omega
  have hdual_eq : plcpBasisDual a (b + 1) k (by omega) hb1 lam x₀ =
      plcpBasisDual a b k hab (by omega) lam x₀ := funext fun j ↦ by
    have h0_eq : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ +
        lam * ((1 / plcpSchurSigma m) * tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩) = 0 := by
      rw [plcpSchurRight_b hab hb1 x₀, hlam_eq, plcpMinRatioRight_def]
      have hmkb_ne := (tridiagInv_pos (⟨kXi, by omega⟩ : Fin m) ⟨b - a, by omega⟩).ne'
      have hsig_ne : (plcpSchurSigma m) ≠ 0 := by rw [plcpSchurSigma_def]; positivity
      change (plcpZeroDualSub a b hab (by omega) x₀ ⟨b - a, by omega⟩ -
            (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩) / plcpSchurSigma m +
          ((diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩ -
              plcpZeroDualSub a b hab (by omega) x₀ ⟨b - a, by omega⟩) /
            tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩ *
            ((1 / plcpSchurSigma m) * tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩) = 0
      field_simp; ring
    have hlast_0 :
        plcpBasisDualSub a (b + 1) k (by omega) hb1 lam x₀ ⟨b + 1 - a, by omega⟩ = 0 := by
      rw [plcpBasisDualSub_eq_zero_add (by omega) (by omega) hb1 lam x₀ ⟨b + 1 - a, by omega⟩]
      have ht := tridiagInv_right_step_ratio m hm_pos ⟨kXi, by omega⟩
      rw [dite_eq_right (by dsimp [kXi]; omega)] at ht
      have ht' : tridiagInv (m + 1) ⟨kXi, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ =
          (1 / plcpSchurSigma m) *
            tridiagInv m ⟨kXi, by omega⟩ ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ := by
        simpa using ht
      have hsym : tridiagInv (b + 1 - a + 1) ⟨b + 1 - a, by omega⟩ ⟨kXi, by omega⟩ =
          tridiagInv (m + 1) ⟨kXi, by omega⟩ ⟨m, Nat.lt_succ_self m⟩ := by
        rw [(isSymm_tridiagInv (b + 1 - a + 1)).apply]
        simp [tridiagInv_apply, show b + 1 - a = m by dsimp [m]; omega]
      have hsym' : tridiagInv m ⟨kXi, by omega⟩ ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ =
          tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩ := by simp [m]
      rw [hsym, ht', hsym']; exact h0_eq
    rw [plcpBasisDual_apply, plcpBasisDual_apply]
    by_cases hj : a ≤ j.1 ∧ j.1 ≤ b
    · rw [dite_eq_left (by omega : a ≤ j.1 ∧ j.1 ≤ b + 1), dite_eq_left hj,
        plcpBasisDualSub_eq_zero_add hak (by omega) hb1 lam,
        plcpBasisDualSub_eq_zero_add hak hkb (by omega) lam]
      have hz_step := (plcpSchurRight_entry hab hb1 x₀ ⟨j.1 - a, by omega⟩).2
      have hinv_step := tridiagInv_right_recurrence m hm_pos ⟨j.1 - a, by omega⟩ ⟨kXi, by omega⟩
      have h1 : tridiagInv (b + 1 - a + 1) ⟨j.1 - a, by omega⟩ ⟨kXi, by omega⟩ =
          tridiagInv (m + 1) ⟨j.1 - a, by omega⟩ ⟨kXi, by omega⟩ := by
        simp [tridiagInv_apply, show b + 1 - a + 1 = m + 1 by dsimp [m]; omega]
      have hm1 : (⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ : Fin m) = ⟨b - a, by omega⟩ := by
        ext; dsimp [m]
      have hsymm : tridiagInv m ⟨b - a, by omega⟩ ⟨kXi, by omega⟩ =
          tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩ := (isSymm_tridiagInv m).apply _ _
      rw [hm1] at hinv_step; rw [hz_step, h1, hinv_step, hsymm]
      linear_combination tridiagInv m ⟨j.1 - a, by omega⟩ ⟨b - a, by omega⟩ * h0_eq
    · by_cases hjb : j.1 = b + 1
      · rw [dite_eq_left (by omega : a ≤ j.1 ∧ j.1 ≤ b + 1), dite_eq_right hj,
          show (⟨j.1 - a, by omega⟩ : Fin (b + 1 - a + 1)) = ⟨b + 1 - a, by omega⟩ by
            ext; dsimp; omega, hlast_0]
      · rw [dite_eq_right (by omega : ¬ (a ≤ j.1 ∧ j.1 ≤ b + 1)), dite_eq_right hj]
  have hlcp := isLCPSolution_plcpBasisDual_between hkn hak hkb (by omega) hx₀ hlam_ge
    (Or.inl hlam_le) hzCur
  have hlcp' : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual a (b + 1) k (by omega) hb1 lam x₀) := by
    rwa [hdual_eq]
  refine ⟨fun i ↦ ?_, hlcp', ?_⟩
  · have hi_nn := hlcp'.1 (plcpContigEmb a (b + 1) (by omega) hb1 i)
    rw [plcpBasisDual_apply, dite_eq_left (by dsimp; omega)] at hi_nn
    refine le_trans hi_nn (le_of_eq ?_)
    congr 1; exact Fin.ext (by dsimp; omega)
  · rw [← inner_topOnesVec_plcpBasisPrimal hk hkn hak (by omega) hb1,
      ← inner_topOnesVec_plcpBasisPrimal hk hkn hak hkb (by omega), hdual_eq]

private lemma plcpLoop_spec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : Antitone x₀.ofLp) (a b : ℕ) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb : b < n - 1) (za zk zb lamCur : ℝ) (pivots : ℕ)
    (hza : za = plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨0, by omega⟩)
    (hzk : zk = plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨k - 1 - a, by omega⟩)
    (hzb : zb = plcpZeroDualSub a b (hak.trans hkb) hb x₀ ⟨b - a, by omega⟩)
    (hlamCur : 0 ≤ lamCur)
    (hbudCur : r < plcpBasisPrimalBudget a b k hak hkb hb x₀ lamCur)
    (hzCur : ∀ i : Fin (b - a + 1), 0 ≤ plcpBasisDualSub a b k (hak.trans hkb) hb lamCur x₀ i)
    (hlcpCur : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lamCur • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual a b k (hak.trans hkb) hb lamCur x₀))
    (hpiv : pivots = b - a + 1) :
    let res := plcpLoop hk hkn r x₀ a b hak hkb hb za zk zb pivots
    ∃ (hak' : res.1 ≤ k - 1) (hkb' : k - 1 ≤ res.2.1) (hb' : res.2.1 < n - 1),
      res.2.2.1 ≤ n - 1 ∧
      0 ≤ res.2.2.2.1 ∧
      Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - res.2.2.2.1 • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
        (plcpBasisDual res.1 res.2.1 k (hak'.trans hkb') hb' res.2.2.2.1 x₀) ∧
      res.2.2.2.2 =
        x₀ - res.2.2.2.1 • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ
            plcpBasisDual res.1 res.2.1 k (hak'.trans hkb') hb' res.2.2.2.1 x₀) ∧
      inner ℝ (topOnesVec n k) res.2.2.2.2 = r ∧
      res.2.2.2.2 = projTopKSumBall hk hkn.le r x₀ := by
  have hab := hak.trans hkb
  set m := b - a + 1
  set kXi := k - 1 - a
  have hmka_eq : ((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1) =
      tridiagInv m ⟨kXi, by omega⟩ ⟨0, by omega⟩ := by rw [tridiagInv_apply]; simp [kXi]
  have hmkb_eq : (0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) =
      tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩ := by
    rw [tridiagInv_apply, max_eq_right (Nat.cast_le.mpr (by dsimp [kXi]; omega)),
      min_eq_left (Nat.cast_le.mpr (by dsimp [kXi]; omega))]
    have hm_sub : (m : ℝ) - ((b - a : ℕ) : ℝ) = 1 := by
      rw [show (m : ℝ) = ((b - a : ℕ) : ℝ) + 1 by dsimp [m]; push_cast; ring]; ring
    rw [hm_sub]; ring
  have hmkk_eq : ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) =
      tridiagInv m ⟨kXi, by omega⟩ ⟨kXi, by omega⟩ := by rw [tridiagInv_apply, max_self, min_self]
  have hmab_eq : ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (0 + 1) / ((m : ℝ) + 1) =
      tridiagInv m ⟨b - a, by omega⟩ ⟨0, by omega⟩ := by
    rw [tridiagInv_apply]
    have h0le : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_zero, max_eq_left h0le, min_eq_right h0le]
    dsimp [m]
  have hbud_eq : ∀ lam : ℝ,
      (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam + zk +
          ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) * lam =
        plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := fun lam ↦ by
    rw [plcpBasisPrimalBudget_def, hzk, hmkk_eq]
  have hfinish : ∀ lamBar : ℝ,
      lamBar = plcpBasisRoot a b k hak hkb hb r x₀ → 0 ≤ lamBar →
      (lamBar ≤ plcpNextLambda a b k hak hkb hb x₀ lamBar ∨ (a = 0 ∧ b + 1 = n - 1)) →
      let x := plcpBtzUpdate a b kXi hab hb lamBar x₀ (x₀ - lamBar • topOnesVec n k)
      ∃ (hak' : a ≤ k - 1) (hkb' : k - 1 ≤ b) (hb' : b < n - 1),
        pivots ≤ n - 1 ∧ 0 ≤ lamBar ∧
        Complementarity.IsLCPSolution (plcpMatrix n)
          (diffMatrix n *ᵥ x₀.ofLp - lamBar • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
          (plcpBasisDual a b k (hak'.trans hkb') hb' lamBar x₀) ∧
        x = x₀ - lamBar • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ
            plcpBasisDual a b k (hak'.trans hkb') hb' lamBar x₀) ∧
        inner ℝ (topOnesVec n k) x = r ∧ x = projTopKSumBall hk hkn.le r x₀ := by
    intro lamBar hlamBar hlamBar_nn hlamBar_le
    have hlamBar_ge : lamCur ≤ lamBar := by
      have hroot := plcpBasisRoot_mem_Ioc hk hak hkb hb hbudCur
        (by rw [plcpBasisPrimalBudget_plcpBasisRoot hk hak hkb hb r x₀])
      linarith [hlamBar, hroot.1]
    have hlcp := isLCPSolution_plcpBasisDual_between hkn hak hkb hb hx₀ hlamBar_ge hlamBar_le
      hzCur
    have hx_eq := plcpBtzUpdate_eq hak hkb hb lamBar x₀ (x₀ - lamBar • topOnesVec n k)
    have hbud_eq_r : inner ℝ (topOnesVec n k)
        (x₀ - lamBar • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k hab hb lamBar x₀)) = r := by
      rw [inner_topOnesVec_plcpBasisPrimal hk hkn hak hkb hb x₀ lamBar, hlamBar,
        plcpBasisPrimalBudget_plcpBasisRoot hk hak hkb hb r x₀]
    exact ⟨hak, hkb, hb, by omega, hlamBar_nn, hlcp, hx_eq, by rw [hx_eq, hbud_eq_r],
      hx_eq.trans (plcpPrimal_eq_projTopKSumBall_of_antitone hk hkn hlamBar_nn hx₀ hlcp hbud_eq_r)⟩
  have hlam_ge_cur : ∀ lam : ℝ,
      lam = plcpNextLambda a b k hak hkb hb x₀ lamCur → lamCur ≤ lam := fun lam hlam_eq ↦ by
    have hqa : ∀ ha : 0 < a, lamCur ≤ plcpMinRatioLeft a b k ha hak hkb hb x₀ := fun ha ↦ by
      have hw : 0 ≤ (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lamCur x₀ +
          (diffMatrix n *ᵥ x₀.ofLp -
            lamCur • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) ⟨a - 1, by omega⟩ :=
        hlcpCur.2.1 ⟨a - 1, by omega⟩
      rw [plcpSlack_plcpBasisDual_of_notMem hak hkb hb lamCur x₀ (by dsimp; omega),
        ite_eq_left (by dsimp; omega), plcpBasisDualSub_eq_zero_add hak hkb hb lamCur] at hw
      rw [plcpMinRatioLeft_def,
        le_div_iff₀ (tridiagInv_pos (⟨k - 1 - a, by omega⟩ : Fin m) ⟨0, by omega⟩)]
      have hsym : tridiagInv m ⟨0, by omega⟩ ⟨kXi, by omega⟩ =
          tridiagInv m ⟨kXi, by omega⟩ ⟨0, by omega⟩ := (isSymm_tridiagInv m).apply _ _
      rw [hsym] at hw; linarith
    have hqb : ∀ hb1 : b + 1 < n - 1, lamCur ≤ plcpMinRatioRight a b k hak hkb hb1 x₀ :=
      fun hb1 ↦ by
        have hw : 0 ≤ (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lamCur x₀ +
            (diffMatrix n *ᵥ x₀.ofLp -
              lamCur • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) ⟨b + 1, hb1⟩ :=
          hlcpCur.2.1 ⟨b + 1, hb1⟩
        rw [plcpSlack_plcpBasisDual_of_notMem hak hkb hb lamCur x₀ (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_left rfl,
          plcpBasisDualSub_eq_zero_add hak hkb hb lamCur] at hw
        rw [plcpMinRatioRight_def,
          le_div_iff₀ (tridiagInv_pos (⟨k - 1 - a, by omega⟩ : Fin m) ⟨b - a, by omega⟩)]
        have hsym : tridiagInv m ⟨b - a, by omega⟩ ⟨kXi, by omega⟩ =
            tridiagInv m ⟨kXi, by omega⟩ ⟨b - a, by omega⟩ := (isSymm_tridiagInv m).apply _ _
        rw [hsym] at hw; linarith
    rw [hlam_eq, plcpNextLambda_def]
    split_ifs with ha hb1 hb1'
    · exact le_min (hqa ha) (hqb hb1)
    · exact hqa ha
    · exact hqb hb1'
    · exact le_rfl
  rw [plcpLoop]
  by_cases ha : 0 < a
  · by_cases hb1 : b + 1 < n - 1
    · rw [dite_eq_left ha, dite_eq_left hb1]; dsimp only
      set qa := x₀.ofLp ⟨a - 1, by omega⟩ - x₀.ofLp ⟨a, by omega⟩
      set qb := x₀.ofLp ⟨b + 1, by omega⟩ - x₀.ofLp ⟨b + 2, by omega⟩
      have hqa_eq : qa = (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩ := by
        rw [diffMatrix_mulVec_apply]; simp [qa, show a - 1 + 1 = a by omega]
      have hqb_eq : qb = (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩ := by
        rw [diffMatrix_mulVec_apply]
      set lamA := (qa - za) / (((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1))
      set lamB := (qb - zb) / ((0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1))
      have hlamA_eq : lamA = plcpMinRatioLeft a b k ha hak hkb hb x₀ := by
        rw [plcpMinRatioLeft_def, ← hqa_eq, ← hza, ← hmka_eq]
      have hlamB_eq : lamB = plcpMinRatioRight a b k hak hkb hb1 x₀ := by
        rw [plcpMinRatioRight_def, ← hqb_eq, ← hzb, ← hmkb_eq]
      set lam := min lamA lamB
      have hlam_eq : lam = plcpNextLambda a b k hak hkb hb x₀ lamCur := by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_left hb1, ← hlamA_eq, ← hlamB_eq]
      have hlam_ge : lamCur ≤ lam := hlam_ge_cur lam hlam_eq
      have hlam_nn : 0 ≤ lam := hlamCur.trans hlam_ge
      have hlam_self : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam := by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_left hb1, ← hlamA_eq, ← hlamB_eq]
      have hlam_at : ∀ y : ℝ, lam ≤ plcpNextLambda a b k hak hkb hb x₀ y := fun y ↦ by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_left hb1, ← hlamA_eq, ← hlamB_eq]
      by_cases hbud : (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam + zk +
          ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) * lam ≤ r
      · rw [ite_eq_left hbud]
        have hroot := plcpBasisRoot_mem_Ioc hk hak hkb hb hbudCur (by rwa [← hbud_eq lam])
        rw [show ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r + zk) /
              ((k : ℝ) - ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) =
            plcpBasisRoot a b k hak hkb hb r x₀ from by rw [plcpBasisRoot_def, hzk, hmkk_eq]]
        exact hfinish (plcpBasisRoot a b k hak hkb hb r x₀) rfl (hlamCur.trans hroot.1.le)
          (Or.inl (hroot.2.trans (hlam_at _)))
      · rw [ite_eq_right hbud]
        have hbud_gt : r < plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := by
          rw [← hbud_eq lam]; exact lt_of_not_ge hbud
        have hsig : ((m : ℝ) + 2) / ((m : ℝ) + 1) = plcpSchurSigma m := rfl
        by_cases hleAB : lamA ≤ lamB
        · rw [ite_eq_left hleAB]
          have hza' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ =
              (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
            rw [plcpSchurLeft_a ha hab hb x₀, hza, hqa_eq, hsig]
          have hzk' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨k - 1 - (a - 1), by omega⟩ =
              zk + (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
                (((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1)) := by
            rw [plcpSchurLeft_k ha hak hkb hb x₀, ← hza', hzk, hmka_eq,
              (isSymm_tridiagInv m).apply, mul_comm]
          have hzb' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨b - (a - 1), by omega⟩ =
              zb + (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
                (((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (0 + 1) / ((m : ℝ) + 1)) := by
            rw [plcpSchurLeft_b ha hab hb x₀, ← hza', hzb, hmab_eq, mul_comm]
          obtain ⟨hz_next, hlcp_next, hbud_eq_next⟩ := plcpStepLeft_spec hk hkn ha hak hkb hb hx₀
            hlam_ge ((min_eq_left hleAB).trans hlamA_eq) hlam_self hzCur
          exact plcpLoop_spec hk hkn r x₀ hx₀ (a - 1) b (by omega) hkb hb _ _ _ lam (pivots + 1)
            hza'.symm hzk'.symm hzb'.symm hlam_nn (hbud_eq_next.symm ▸ hbud_gt) hz_next hlcp_next
            (by omega)
        · rw [ite_eq_right hleAB]
          have hzb' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ =
              (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
            rw [plcpSchurRight_b hab hb1 x₀, hzb, hqb_eq, hsig]
          have hza' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨0, by omega⟩ =
              za + (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
                (((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (0 + 1) / ((m : ℝ) + 1)) := by
            rw [plcpSchurRight_a hab hb1 x₀, ← hzb', hza, hmab_eq, (isSymm_tridiagInv m).apply,
              mul_comm]
          have hzk' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨k - 1 - a, by omega⟩ =
              zk + (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
                ((0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) := by
            rw [plcpSchurRight_k hak hkb hb1 x₀, ← hzb', hzk, hmkb_eq, mul_comm]
          obtain ⟨hz_next, hlcp_next, hbud_eq_next⟩ := plcpStepRight_spec hk hkn hak hkb hb1 hx₀
            hlam_ge ((min_eq_right (le_of_not_ge hleAB)).trans hlamB_eq) hlam_self hzCur
          exact plcpLoop_spec hk hkn r x₀ hx₀ a (b + 1) hak (by omega) hb1 _ _ _ lam (pivots + 1)
            hza'.symm hzk'.symm hzb'.symm hlam_nn (hbud_eq_next.symm ▸ hbud_gt) hz_next hlcp_next
            (by omega)
    · rw [dite_eq_left ha, dite_eq_right hb1]; dsimp only
      set qa := x₀.ofLp ⟨a - 1, by omega⟩ - x₀.ofLp ⟨a, by omega⟩
      have hqa_eq : qa = (diffMatrix n *ᵥ x₀.ofLp) ⟨a - 1, by omega⟩ := by
        rw [diffMatrix_mulVec_apply]; simp [qa, show a - 1 + 1 = a by omega]
      set lam := (qa - za) / (((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1))
      have hlam_eq : lam = plcpNextLambda a b k hak hkb hb x₀ lamCur := by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_right hb1, plcpMinRatioLeft_def,
          ← hqa_eq, ← hza, ← hmka_eq]
      have hlam_ge : lamCur ≤ lam := hlam_ge_cur lam hlam_eq
      have hlam_nn : 0 ≤ lam := hlamCur.trans hlam_ge
      have hlam_self : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam := by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_right hb1, plcpMinRatioLeft_def,
          ← hqa_eq, ← hza, ← hmka_eq]
      have hlam_at : ∀ y : ℝ, lam ≤ plcpNextLambda a b k hak hkb hb x₀ y := fun y ↦ by
        rw [plcpNextLambda_def, dite_eq_left ha, dite_eq_right hb1, plcpMinRatioLeft_def,
          ← hqa_eq, ← hza, ← hmka_eq]
      by_cases hbud : (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam + zk +
          ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) * lam ≤ r
      · rw [ite_eq_left hbud]
        have hroot := plcpBasisRoot_mem_Ioc hk hak hkb hb hbudCur (by rwa [← hbud_eq lam])
        rw [show ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r + zk) /
              ((k : ℝ) - ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) =
            plcpBasisRoot a b k hak hkb hb r x₀ from by rw [plcpBasisRoot_def, hzk, hmkk_eq]]
        exact hfinish (plcpBasisRoot a b k hak hkb hb r x₀) rfl (hlamCur.trans hroot.1.le)
          (Or.inl (hroot.2.trans (hlam_at _)))
      · rw [ite_eq_right hbud]
        have hbud_gt : r < plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := by
          rw [← hbud_eq lam]; exact lt_of_not_ge hbud
        have hsig : ((m : ℝ) + 2) / ((m : ℝ) + 1) = plcpSchurSigma m := rfl
        have hza' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨0, by omega⟩ =
            (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
          rw [plcpSchurLeft_a ha hab hb x₀, hza, hqa_eq, hsig]
        have hzk' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨k - 1 - (a - 1), by omega⟩ =
            zk + (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
              (((m : ℝ) - (kXi : ℝ)) * 1 / ((m : ℝ) + 1)) := by
          rw [plcpSchurLeft_k ha hak hkb hb x₀, ← hza', hzk, hmka_eq,
            (isSymm_tridiagInv m).apply, mul_comm]
        have hzb' : plcpZeroDualSub (a - 1) b (by omega) hb x₀ ⟨b - (a - 1), by omega⟩ =
            zb + (za - qa) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
              (((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (0 + 1) / ((m : ℝ) + 1)) := by
          rw [plcpSchurLeft_b ha hab hb x₀, ← hza', hzb, hmab_eq, mul_comm]
        obtain ⟨hz_next, hlcp_next, hbud_eq_next⟩ := plcpStepLeft_spec hk hkn ha hak hkb hb hx₀
          hlam_ge (by rw [plcpMinRatioLeft_def, ← hqa_eq, ← hza, ← hmka_eq]) hlam_self hzCur
        exact plcpLoop_spec hk hkn r x₀ hx₀ (a - 1) b (by omega) hkb hb _ _ _ lam (pivots + 1)
          hza'.symm hzk'.symm hzb'.symm hlam_nn (hbud_eq_next.symm ▸ hbud_gt) hz_next hlcp_next
          (by omega)
  · rw [dite_eq_right ha]
    have ha0 : a = 0 := by omega
    by_cases hb1 : b + 1 < n - 1
    · rw [dite_eq_left hb1]; dsimp only
      set qb := x₀.ofLp ⟨b + 1, by omega⟩ - x₀.ofLp ⟨b + 2, by omega⟩
      have hqb_eq : qb = (diffMatrix n *ᵥ x₀.ofLp) ⟨b + 1, hb1⟩ := by
        rw [diffMatrix_mulVec_apply]
      set lam := (qb - zb) / ((0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1))
      have hlam_eq : lam = plcpNextLambda a b k hak hkb hb x₀ lamCur := by
        rw [plcpNextLambda_def, dite_eq_right ha, dite_eq_left hb1, plcpMinRatioRight_def,
          ← hqb_eq, ← hzb, ← hmkb_eq]
      have hlam_ge : lamCur ≤ lam := hlam_ge_cur lam hlam_eq
      have hlam_nn : 0 ≤ lam := hlamCur.trans hlam_ge
      have hlam_self : lam ≤ plcpNextLambda a b k hak hkb hb x₀ lam := by
        rw [plcpNextLambda_def, dite_eq_right ha, dite_eq_left hb1, plcpMinRatioRight_def,
          ← hqb_eq, ← hzb, ← hmkb_eq]
      have hlam_at : ∀ y : ℝ, lam ≤ plcpNextLambda a b k hak hkb hb x₀ y := fun y ↦ by
        rw [plcpNextLambda_def, dite_eq_right ha, dite_eq_left hb1, plcpMinRatioRight_def,
          ← hqb_eq, ← hzb, ← hmkb_eq]
      by_cases hbud : (∑ i ∈ alphaIdx n k, x₀.ofLp i) - (k : ℝ) * lam + zk +
          ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1) * lam ≤ r
      · rw [ite_eq_left hbud]
        have hroot := plcpBasisRoot_mem_Ioc hk hak hkb hb hbudCur (by rwa [← hbud_eq lam])
        rw [show ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r + zk) /
              ((k : ℝ) - ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) =
            plcpBasisRoot a b k hak hkb hb r x₀ from by rw [plcpBasisRoot_def, hzk, hmkk_eq]]
        exact hfinish (plcpBasisRoot a b k hak hkb hb r x₀) rfl (hlamCur.trans hroot.1.le)
          (Or.inl (hroot.2.trans (hlam_at _)))
      · rw [ite_eq_right hbud]
        have hbud_gt : r < plcpBasisPrimalBudget a b k hak hkb hb x₀ lam := by
          rw [← hbud_eq lam]; exact lt_of_not_ge hbud
        have hsig : ((m : ℝ) + 2) / ((m : ℝ) + 1) = plcpSchurSigma m := rfl
        have hzb' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨b + 1 - a, by omega⟩ =
            (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
          rw [plcpSchurRight_b hab hb1 x₀, hzb, hqb_eq, hsig]
        have hza' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨0, by omega⟩ =
            za + (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
              (((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (0 + 1) / ((m : ℝ) + 1)) := by
          rw [plcpSchurRight_a hab hb1 x₀, ← hzb', hza, hmab_eq, (isSymm_tridiagInv m).apply,
            mul_comm]
        have hzk' : plcpZeroDualSub a (b + 1) (by omega) hb1 x₀ ⟨k - 1 - a, by omega⟩ =
            zk + (zb - qb) / (((m : ℝ) + 2) / ((m : ℝ) + 1)) *
              ((0 + 1 : ℝ) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) := by
          rw [plcpSchurRight_k hak hkb hb1 x₀, ← hzb', hzk, hmkb_eq, mul_comm]
        obtain ⟨hz_next, hlcp_next, hbud_eq_next⟩ := plcpStepRight_spec hk hkn hak hkb hb1 hx₀
          hlam_ge (by rw [plcpMinRatioRight_def, ← hqb_eq, ← hzb, ← hmkb_eq]) hlam_self hzCur
        exact plcpLoop_spec hk hkn r x₀ hx₀ a (b + 1) hak (by omega) hb1 _ _ _ lam (pivots + 1)
          hza'.symm hzk'.symm hzb'.symm hlam_nn (hbud_eq_next.symm ▸ hbud_gt) hz_next hlcp_next
          (by omega)
    · rw [dite_eq_right hb1]
      rw [show ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r + zk) /
            ((k : ℝ) - ((m : ℝ) - (kXi : ℝ)) * ((kXi : ℝ) + 1) / ((m : ℝ) + 1)) =
          plcpBasisRoot a b k hak hkb hb r x₀ from by rw [plcpBasisRoot_def, hzk, hmkk_eq]]
      have hden_pos : 0 < (k : ℝ) - tridiagInv m ⟨kXi, by omega⟩ ⟨kXi, by omega⟩ :=
        sub_pos.mpr (tridiagInv_diag_lt_k hk hak hkb)
      have hroot_ge : lamCur < plcpBasisRoot a b k hak hkb hb r x₀ := by
        have hbud := hbudCur
        rw [plcpBasisPrimalBudget_def] at hbud
        rw [plcpBasisRoot_def, lt_div_iff₀ hden_pos]; linarith
      exact hfinish (plcpBasisRoot a b k hak hkb hb r x₀) rfl (hlamCur.trans hroot_ge.le)
        (Or.inr ⟨ha0, by omega⟩)

private lemma plcpInit_spec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (r : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    (h0 : ¬ (∑ i ∈ alphaIdx n k, x₀.ofLp i) -
      (k : ℝ) * (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) ≤ r) :
    let qk := x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩
    let res := plcpLoop hk hkn r x₀ (k - 1) (k - 1) (le_refl _) (le_refl _)
      (by omega) (-qk / 2) (-qk / 2) (-qk / 2) 1
    ∃ (hak' : res.1 ≤ k - 1) (hkb' : k - 1 ≤ res.2.1) (hb' : res.2.1 < n - 1),
      res.2.2.1 ≤ n - 1 ∧
      0 ≤ res.2.2.2.1 ∧
      Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - res.2.2.2.1 • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
        (plcpBasisDual res.1 res.2.1 k (hak'.trans hkb') hb' res.2.2.2.1 x₀) ∧
      res.2.2.2.2 =
        x₀ - res.2.2.2.1 • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ
            plcpBasisDual res.1 res.2.1 k (hak'.trans hkb') hb' res.2.2.2.1 x₀) ∧
      inner ℝ (topOnesVec n k) res.2.2.2.2 = r ∧
      res.2.2.2.2 = projTopKSumBall hk hkn.le r x₀ := by
  have hq_nn : 0 ≤ x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩ :=
    sub_nonneg.mpr (hx₀ (Fin.le_def.mpr (by dsimp; omega)))
  have hza : -(x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) / 2 =
      plcpZeroDualSub (k - 1) (k - 1) (le_refl _) (by omega) x₀ ⟨0, by omega⟩ := by
    rw [plcpZeroDualSub_def, Pi.neg_apply, mulVec, dotProduct]
    have h1 : ∀ f : Fin (k - 1 - (k - 1) + 1) → ℝ, (∑ i, f i) = f ⟨0, by omega⟩ := fun f ↦ by
      rw [← sum_singleton (f := f) ⟨0, by omega⟩]
      refine sum_congr (by
        ext i; simp only [mem_univ, mem_singleton, true_iff]; exact Fin.ext (by omega))
        fun _ _ ↦ rfl
    rw [h1]
    have hsub : (k - 1 - (k - 1) : ℕ) = 0 := Nat.sub_self (k - 1)
    let p0 : Fin (k - 1 - (k - 1) + 1) := ⟨0, by omega⟩
    have htr : tridiagInv (k - 1 - (k - 1) + 1) ⟨0, by omega⟩ p0 = 1 / 2 := by
      rw [tridiagInv_apply]
      simp only [p0, hsub, Nat.cast_zero, max_self, min_self]
      norm_num
    have hd : (diffMatrix n *ᵥ x₀.ofLp)
        (plcpContigEmb (n := n) (k - 1) (k - 1) (le_refl _) (by omega) p0) =
        x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩ := by
      rw [diffMatrix_mulVec_apply]
      have hce : (plcpContigEmb (n := n) (k - 1) (k - 1) (le_refl _) (by omega) p0).1 = k - 1 := by
        simp [plcpContigEmb_val, p0]
      exact congrArg₂ (· - ·) (congrArg x₀.ofLp (Fin.ext hce))
        (congrArg x₀.ofLp (Fin.ext (by dsimp only; omega)))
    change -(x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) / 2 =
      -(tridiagInv (k - 1 - (k - 1) + 1) ⟨0, by omega⟩ p0 *
        (diffMatrix n *ᵥ x₀.ofLp)
          (plcpContigEmb (n := n) (k - 1) (k - 1) (le_refl _) (by omega) p0))
    rw [htr, hd]
    ring
  have hzk : -(x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) / 2 =
      plcpZeroDualSub (k - 1) (k - 1) (le_refl _) (by omega) x₀ ⟨k - 1 - (k - 1), by omega⟩ := by
    simpa [Nat.sub_self] using hza
  have hz_eq : plcpBasisDualSub (k - 1) (k - 1) k (le_refl _) (by omega)
      (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) x₀ ⟨0, by omega⟩ = 0 := by
    rw [plcpBasisDualSub_eq_zero_add (le_refl _) (le_refl _) (by omega), ← hza, tridiagInv_apply]
    simp; ring
  have hbud1 : r < plcpBasisPrimalBudget (k - 1) (k - 1) k (le_refl _) (le_refl _) (by omega) x₀
      (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) := by
    rw [plcpBasisPrimalBudget_def, ← hzk]
    have htri : tridiagInv (k - 1 - (k - 1) + 1) ⟨k - 1 - (k - 1), by omega⟩
        ⟨k - 1 - (k - 1), by omega⟩ = 1 / 2 := by
      rw [tridiagInv_apply]; simp; norm_num
    rw [htri]; linarith [not_le.mp h0]
  have hzero_dual : plcpBasisDual (k - 1) (k - 1) k (le_refl _) (by omega)
      (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) x₀ = 0 := funext fun j ↦ by
    rw [plcpBasisDual_apply]
    split_ifs with hj
    · have hj_eq : (⟨j.1 - (k - 1), by omega⟩ : Fin (k - 1 - (k - 1) + 1)) =
          ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj_eq, hz_eq]; rfl
    · rfl
  have hlcp1 : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) •
        (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual (k - 1) (k - 1) k (le_refl _) (by omega)
        (x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩) x₀) := by
    rw [hzero_dual, Complementarity.isLCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_, fun _ ↦ by simp⟩
    rw [Pi.add_apply, mulVec_zero, Pi.zero_apply, zero_add, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hik : i = ⟨k - 1, by omega⟩
    · rw [hik, Pi.single_eq_same, mul_one, diffMatrix_mulVec_apply]
      have h1 : (⟨(⟨k - 1, by omega⟩ : Fin (n - 1)).1, by omega⟩ : Fin n) =
          ⟨k - 1, by omega⟩ := rfl
      have h2 : (⟨(⟨k - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) =
          ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, sub_self]
    · rw [Pi.single_eq_of_ne hik, mul_zero, sub_zero]
      exact antitone_iff_diffMatrix_mulVec_nonneg.mp hx₀ i
  exact plcpLoop_spec hk hkn r x₀ hx₀ (k - 1) (k - 1) (le_refl _) (le_refl _)
    (by omega) _ _ _ _ 1 hza hzk hzk hq_nn hbud1 (fun i ↦ by
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi, hz_eq]) hlcp1 (by omega)

/-- Linear-time pivot bound: for all `1 ≤ k ≤ n`, `r : ℝ`, and nonincreasing
`x₀ : EuclideanSpace ℝ (Fin n)`, `plcpProj` terminates after at most `n - 1` pivots
(`plcpPivots ≤ n - 1`, corresponding to at most `n` subproblems). -/
theorem plcpPivots_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : Antitone x₀.ofLp) :
    plcpPivots hk hkn r x₀ ≤ n - 1 := by
  rw [plcpPivots_def, plcpProjWithMeta]
  split_ifs with hfeas _h1 _hn
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · dsimp only
    split_ifs with h0
    · exact Nat.zero_le _
    · rcases plcpInit_spec hk (by omega) r hx₀ h0 with ⟨_, _, _, hpiv, _⟩
      exact hpiv

/-- Projection exactness of `plcpProj`: for all `1 ≤ k ≤ n`, `r : ℝ`, and nonincreasing
`x₀ : EuclideanSpace ℝ (Fin n)`, `plcpProj` returns `projTopKSumBall hk hkn r x₀`. -/
theorem plcpProj_eq_projTopKSumBall_of_antitone {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : Antitone x₀.ofLp) :
    plcpProj hk hkn r x₀ = projTopKSumBall hk hkn r x₀ := by
  rw [plcpProj_def, plcpProjWithMeta]
  split_ifs with hfeas h1 hn
  · exact (projTopKSumBall_eq_self hk hkn hfeas).symm
  · subst h1; exact (projTopKSumBall_one hkn r x₀).symm
  · subst hn; exact (projTopKSumBall_full_of_lt hk (not_le.mp hfeas)).symm
  · dsimp only
    split_ifs with h0
    · have hkn_lt : k < n := by omega
      set lamBar := ((∑ i ∈ alphaIdx n k, x₀.ofLp i) - r) / (k : ℝ)
      have hlam_nn : 0 ≤ lamBar := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hs0 : topKSum k x₀ = ∑ i ∈ alphaIdx n k, x₀.ofLp i := by
          rw [topKSum_of_antitone hx₀ k, alphaIdx_def, sum_filter]
        exact div_nonneg (by linarith [not_le.mp hfeas]) hk_pos.le
      have hlcp : Complementarity.IsLCPSolution (plcpMatrix n)
          (diffMatrix n *ᵥ x₀.ofLp - lamBar • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
          0 := by
        rw [Complementarity.isLCPSolution_iff]
        refine ⟨fun _ ↦ le_rfl, fun i ↦ ?_, fun _ ↦ by simp⟩
        rw [Pi.add_apply, mulVec_zero, Pi.zero_apply, zero_add, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        by_cases hik : i = ⟨k - 1, by omega⟩
        · rw [hik, Pi.single_eq_same, mul_one, diffMatrix_mulVec_apply]
          have hlam_le : lamBar ≤ x₀.ofLp ⟨k - 1, by omega⟩ - x₀.ofLp ⟨k, by omega⟩ := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            rw [div_le_iff₀ hk_pos]; linarith
          have h1 : (⟨(⟨k - 1, by omega⟩ : Fin (n - 1)).1, by omega⟩ : Fin n) =
              ⟨k - 1, by omega⟩ := rfl
          have h2 : (⟨(⟨k - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) =
              ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2]
          linarith
        · rw [Pi.single_eq_of_ne hik, mul_zero, sub_zero]
          exact antitone_iff_diffMatrix_mulVec_nonneg.mp hx₀ i
      have hbud : inner ℝ (topOnesVec n k)
          (x₀ - lamBar • topOnesVec n k +
            WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ (0 : Fin (n - 1) → ℝ))) = r := by
        rw [mulVec_zero]
        have hzero : (WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := rfl
        rw [hzero, add_zero, inner_sub_right, real_inner_smul_right,
          inner_topOnesVec_self hkn, inner_topOnesVec_left, ← sum_filter, ← alphaIdx_def]
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
        dsimp only [lamBar]; field_simp; ring
      have hproj := plcpPrimal_eq_projTopKSumBall_of_antitone hk hkn_lt hlam_nn hx₀ hlcp hbud
      have hz0 : x₀ - lamBar • topOnesVec n k +
          WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ (0 : Fin (n - 1) → ℝ)) =
          x₀ - lamBar • topOnesVec n k := by
        rw [mulVec_zero]; exact add_zero _
      exact hz0.symm.trans hproj
    · rcases plcpInit_spec hk (by omega) r hx₀ h0 with ⟨_, _, _, _, _, _, _, _, hproj⟩
      exact hproj

/-- Breakpoint bounds and strict-slack equality condition (`breakK0` and `breakK1`): whenever
`1 ≤ k < n` and `z = plcpBasisDual a b k ... lam x₀` solves `LCP(plcpMatrix n, D x₀ - lam e_{k-1})`
with `xbar = x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)`, one has
`breakK0 k hk hkn.le xbar ≤ a` and `b + 2 ≤ breakK1 k hk hkn.le xbar`, with exact equalities
`a = breakK0` and `b + 2 = breakK1` if and only if the adjacent non-basic dual slacks are
strictly positive (`0 < w_{a - 1}` when `0 < a`, and `0 < w_{b + 1}` when `b + 1 < n - 1`). -/
theorem plcpBreak_bounds_and_eq_iff {n a b k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hak : a ≤ k - 1)
    (hkb : k - 1 ≤ b) (hb : b < n - 1) {lam : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hz : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
      (plcpBasisDual a b k (hak.trans hkb) hb lam x₀)) :
    let xbar := x₀ - lam • topOnesVec n k +
      WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀)
    breakK0 k hk hkn.le xbar ≤ a ∧ b + 2 ≤ breakK1 k hk hkn.le xbar ∧
      ((∀ ha : 0 < a, 0 < (plcpMatrix n *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀ +
        (diffMatrix n *ᵥ x₀.ofLp -
          lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) ⟨a - 1, by omega⟩) ↔
          breakK0 k hk hkn.le xbar = a) ∧
      ((∀ hb1 : b + 1 < n - 1, 0 < (plcpMatrix n *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀ +
        (diffMatrix n *ᵥ x₀.ofLp -
          lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) ⟨b + 1, hb1⟩) ↔
          breakK1 k hk hkn.le xbar = b + 2) := by
  dsimp only
  have hab := hak.trans hkb
  set z := plcpBasisDual a b k hab hb lam x₀
  set w : Fin (n - 1) → ℝ :=
    plcpMatrix n *ᵥ z +
      (diffMatrix n *ᵥ x₀.ofLp - lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))
  set xbar := x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)
  have hDx_eq : diffMatrix n *ᵥ xbar.ofLp = w := by
    rw [show w = plcpMatrix n *ᵥ z + (diffMatrix n *ᵥ x₀.ofLp -
        lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ)) from rfl]
    rw [plcpMatrix_def, ← mulVec_mulVec, ← diffMatrix_mulVec_topOnesVec hk hkn]
    ext i; simp only [xbar, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, mulVec_add,
      mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply]; ring
  have hxbar_anti : Antitone xbar.ofLp := by
    rw [antitone_iff_diffMatrix_mulVec_nonneg, hDx_eq]; exact hz.2.1
  have hsort : sortedVec xbar = xbar := sortedVec_eq_self_of_antitone hxbar_anti
  have hbn : b + 1 < n := by omega
  have hflat : ∀ (j₁ j₂ : Fin n), a ≤ j₁.1 → j₁.1 ≤ j₂.1 → j₂.1 ≤ b + 1 →
      xbar.ofLp j₁ = xbar.ofLp j₂ := by
    intro j₁ j₂ hj₁ h12 hj₂
    suffices hstep : ∀ (d : ℕ) (hd : a + d ≤ b + 1),
        xbar.ofLp ⟨a + d, hd.trans_lt hbn⟩ = xbar.ofLp ⟨a, by omega⟩ by
      have h1 := hstep (j₁.1 - a) (by omega)
      have h2 := hstep (j₂.1 - a) (by omega)
      have hj₁_eq : (⟨a + (j₁.1 - a), (by omega : a + (j₁.1 - a) ≤ b + 1).trans_lt hbn⟩ : Fin n) =
          j₁ := by ext; dsimp; omega
      have hj₂_eq : (⟨a + (j₂.1 - a), (by omega : a + (j₂.1 - a) ≤ b + 1).trans_lt hbn⟩ : Fin n) =
          j₂ := by ext; dsimp; omega
      rw [hj₁_eq] at h1; rw [hj₂_eq] at h2; linarith
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hw0 : w ⟨a + d, by omega⟩ = 0 :=
        plcpSlack_plcpBasisDual_of_mem hak hkb hb lam x₀ (by dsimp; omega)
      rw [← hDx_eq, diffMatrix_mulVec_apply] at hw0
      have h1 : (⟨a + d, by omega⟩ : Fin n) = ⟨a + d, (by omega : a + d ≤ b + 1).trans_lt hbn⟩ :=
        rfl
      have h2 : (⟨a + d + 1, by omega⟩ : Fin n) = ⟨a + (d + 1), hd.trans_lt hbn⟩ := rfl
      rw [h1, h2] at hw0; linarith
  have hk_mem : xbar.ofLp ⟨k - 1, by omega⟩ = kthSortedVal k hk hkn.le xbar := by
    rw [kthSortedVal_def, hsort]
  have hleft_eq : ∀ j : Fin n, a ≤ j.1 → j.1 ≤ b + 1 →
      xbar.ofLp j = kthSortedVal k hk hkn.le xbar := fun j hja hjb ↦ by
    rcases le_total j.1 (k - 1) with hjk | hkj
    · have hk_le : (⟨k - 1, by omega⟩ : Fin n).1 ≤ b + 1 := by dsimp; omega
      have hjk' : j ≤ ⟨k - 1, by omega⟩ := Fin.le_def.mpr hjk
      linarith [hflat j ⟨k - 1, by omega⟩ hja hjk hk_le]
    · linarith [hflat ⟨k - 1, by omega⟩ j (by omega) hkj hjb]
  have ha_lt : a < n := by omega
  have hK0_le : breakK0 k hk hkn.le xbar ≤ a := by
    by_contra hgt; push Not at hgt
    have hlt := (lt_breakK0_iff k hk hkn.le xbar ⟨a, ha_lt⟩).mp hgt
    rw [hsort, hleft_eq ⟨a, ha_lt⟩ (le_refl a) (by dsimp; omega)] at hlt
    exact lt_irrefl _ hlt
  have hb1_lt : b + 1 < n := by omega
  have hK1_ge : b + 2 ≤ breakK1 k hk hkn.le xbar := by
    by_contra hlt; push Not at hlt
    have hge : breakK1 k hk hkn.le xbar ≤ (⟨b + 1, hb1_lt⟩ : Fin n).1 := by dsimp; omega
    have hlt_val := (breakK1_le_iff k hk hkn.le xbar ⟨b + 1, hb1_lt⟩).mp hge
    rw [hsort, hleft_eq ⟨b + 1, hb1_lt⟩ (by dsimp; omega) (le_refl (b + 1))] at hlt_val
    exact lt_irrefl _ hlt_val
  refine ⟨hK0_le, hK1_ge, ⟨fun hpos ↦ ?_, fun heq ha ↦ ?_⟩, ⟨fun hpos ↦ ?_, fun heq hb1 ↦ ?_⟩⟩
  · by_cases ha : 0 < a
    · have hwa : 0 < w ⟨a - 1, by omega⟩ := hpos ha
      rw [← hDx_eq, diffMatrix_mulVec_apply] at hwa
      have hlt_val : kthSortedVal k hk hkn.le xbar < xbar.ofLp ⟨a - 1, by omega⟩ := by
        have ha_eq : xbar.ofLp ⟨a, ha_lt⟩ = kthSortedVal k hk hkn.le xbar :=
          hleft_eq ⟨a, ha_lt⟩ (le_refl a) (by dsimp; omega)
        have ha1_eq : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha_lt⟩ := by ext; dsimp; omega
        rw [ha1_eq, ha_eq] at hwa; linarith
      have hcard : a ≤ breakK0 k hk hkn.le xbar := by
        have hsub : alphaIdx n a ⊆
            univ.filter (fun i : Fin n ↦ kthSortedVal k hk hkn.le xbar < (sortedVec xbar).ofLp i) :=
            fun i hi ↦ by
          rw [mem_alphaIdx_iff] at hi
          simp only [mem_filter, mem_univ, true_and, hsort]
          exact hlt_val.trans_le (hxbar_anti (Fin.le_def.mpr (by dsimp; omega)))
        have hc := card_le_card hsub
        rwa [card_alphaIdx ha_lt.le, ← breakK0_def] at hc
      exact le_antisymm hK0_le hcard
    · have ha0 : a = 0 := by omega
      have hle0 : breakK0 k hk hkn.le xbar ≤ 0 := ha0 ▸ hK0_le
      exact le_antisymm hK0_le (by omega)
  · have hlt := (lt_breakK0_iff k hk hkn.le xbar ⟨a - 1, by omega⟩).mp (by rw [heq]; dsimp; omega)
    rw [hsort, ← hleft_eq ⟨a, ha_lt⟩ (le_refl a) (by dsimp; omega)] at hlt
    change 0 < w ⟨a - 1, by omega⟩
    rw [← hDx_eq, diffMatrix_mulVec_apply]
    have ha1_eq : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha_lt⟩ := by ext; dsimp; omega
    rw [ha1_eq]; linarith
  · by_cases hb1 : b + 1 < n - 1
    · have hwb : 0 < w ⟨b + 1, hb1⟩ := hpos hb1
      rw [← hDx_eq, diffMatrix_mulVec_apply] at hwb
      have hb2_lt : b + 2 < n := by omega
      have hlt_val : xbar.ofLp ⟨b + 2, hb2_lt⟩ < kthSortedVal k hk hkn.le xbar := by
        have hb_eq : xbar.ofLp ⟨b + 1, hb1_lt⟩ = kthSortedVal k hk hkn.le xbar :=
          hleft_eq ⟨b + 1, hb1_lt⟩ (by dsimp; omega) (le_refl (b + 1))
        have h1 : (⟨b + 1, by omega⟩ : Fin n) = ⟨b + 1, hb1_lt⟩ := rfl
        have h2 : (⟨b + 1 + 1, by omega⟩ : Fin n) = ⟨b + 2, hb2_lt⟩ := rfl
        rw [h1, h2, hb_eq] at hwb; linarith
      have hge :=
        (breakK1_le_iff k hk hkn.le xbar ⟨b + 2, hb2_lt⟩).mpr (by rw [hsort]; exact hlt_val)
      exact le_antisymm hge hK1_ge
    · have hle : breakK1 k hk hkn.le xbar ≤ n := breakK1_le k hk hkn.le xbar
      have hn_eq : b + 2 = n := by omega
      exact le_antisymm (hn_eq ▸ hle) hK1_ge
  · have hb2_lt : b + 2 < n := by omega
    have hge : breakK1 k hk hkn.le xbar ≤ (⟨b + 2, hb2_lt⟩ : Fin n).1 := by rw [heq]
    have hlt := (breakK1_le_iff k hk hkn.le xbar ⟨b + 2, hb2_lt⟩).mp hge
    rw [hsort, ← hleft_eq ⟨b + 1, hb1_lt⟩ (by dsimp; omega) (le_refl (b + 1))] at hlt
    change 0 < w ⟨b + 1, hb1⟩
    rw [← hDx_eq, diffMatrix_mulVec_apply]
    have h1 : (⟨b + 1, by omega⟩ : Fin n) = ⟨b + 1, hb1_lt⟩ := rfl
    have h2 : (⟨b + 1 + 1, by omega⟩ : Fin n) = ⟨b + 2, hb2_lt⟩ := rfl
    rw [h1, h2]; linarith

/-- Concrete `Fin 4` witness (`k = 2`, `r = 4`, `x₀ = (4, 2, 1, 0)`) showing that when
`plcpProjWithMeta` terminates at `pivots = 0` (`res.1 = 1`, `res.2.1 = 1`, `lamBar = q_k = 1`), the
endpoint formula `(k - 1, k) = (1, 2)` misses the tie `xbar 1 = xbar 2 = 1`: `2 < breakK1 = 3`
(`breakK1 ≠ 2`). -/
theorem exists_plcpBreak_strict_fin4 :
    ∃ x₀ : EuclideanSpace ℝ (Fin 4),
      Antitone x₀.ofLp ∧
        let res := plcpProjWithMeta (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) 4 x₀
        res.1 = 1 ∧ res.2.1 = 1 ∧ res.2.2.1 = 0 ∧
          2 < breakK1 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) res.2.2.2 := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 2, 1, 0]
  have hx₀_anti : Antitone x₀.ofLp := by
    rw [antitone_iff_diffMatrix_mulVec_nonneg]; intro i; rw [Pi.zero_apply, diffMatrix_mulVec_apply]
    fin_cases i <;> norm_num [x₀]
  have hk_top : topKSum 2 x₀ = 6 := by
    rw [topKSum_of_antitone hx₀_anti 2, Fin.sum_univ_four]; norm_num [x₀]
  let xbar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![3, 1, 1, 0]
  have hmeta : plcpProjWithMeta (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) 4 x₀ =
      (1, 1, 0, xbar) := by
    rw [plcpProjWithMeta]
    have hnot : ¬ topKSum 2 x₀ ≤ 4 := by linarith
    have hs0 : ∑ i ∈ alphaIdx 4 2, x₀.ofLp i = 6 := by
      rw [alphaIdx_def, sum_filter, Fin.sum_univ_four]; norm_num [x₀]
    have h0 : (∑ i ∈ alphaIdx 4 2, x₀.ofLp i) -
        ((2 : ℕ) : ℝ) * (x₀.ofLp ⟨2 - 1, by decide⟩ - x₀.ofLp ⟨2, by decide⟩) ≤ 4 := by
      rw [hs0]; norm_num [x₀]
    simp only [hnot, ↓reduceIte, show ¬ (2 : ℕ) = 1 by decide, show ¬ (2 : ℕ) = 4 by decide,
      ↓reduceDIte, h0]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    ext idx
    simp only [hs0, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      topOnesVec_ofLp_apply]
    fin_cases idx <;> norm_num [x₀, xbar]
  have hxbar_anti : Antitone xbar.ofLp := by
    rw [antitone_iff_diffMatrix_mulVec_nonneg]; intro i; rw [Pi.zero_apply, diffMatrix_mulVec_apply]
    fin_cases i <;> norm_num [xbar]
  have hsort : sortedVec xbar = xbar := sortedVec_eq_self_of_antitone hxbar_anti
  have hbrk : breakK1 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) xbar = 3 := by
    have heq := (eq_breakK0_and_eq_breakK1_of_order_structure (by decide : 1 ≤ 2)
      (by decide : 2 ≤ 4) xbar (k₀ := 1) (k₁ := 3) (θ := 1) (by decide) (by decide) (by decide)
      (fun i hi ↦ by
        rw [mem_alphaIdx_iff] at hi; rw [hsort]
        fin_cases i
        · norm_num [xbar]
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide))
      (fun i hi ↦ by
        rw [mem_betaIdx_iff] at hi; rw [hsort]
        fin_cases i
        · exact absurd hi (by decide)
        · norm_num [xbar]
        · norm_num [xbar]
        · exact absurd hi (by decide))
      (fun i hi ↦ by
        rw [mem_gammaIdx_iff] at hi; rw [hsort]
        fin_cases i
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · norm_num [xbar])).2.2
    exact heq.symm
  refine ⟨x₀, hx₀_anti, by simp [hmeta], by simp [hmeta], by simp [hmeta], ?_⟩
  rw [hmeta]; dsimp only; omega

end AlgorithmAndComplexity

end Papers.arxiv_2310_07224
