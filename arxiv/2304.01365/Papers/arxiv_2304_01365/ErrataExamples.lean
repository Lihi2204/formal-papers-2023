module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01365.OptimalScheme
import Mathlib.Tactic

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2304.01365v1`

This module formalizes concrete Lean counterexamples on genuine `Thresholds`, `Burst`, and
measurement-matrix carriers verifying the three statement discrepancies documented in
`README.md#formalization-notes` for `arXiv:2304.01365v1`:

1. **Theorem 1 (`sec_limits.tex`, lines 3–10)**:
   - `errata_LB_fix_counterexample`: without $2\ell \le n$, on $n = 7, \ell = 5, s = 2,
     \underline{\eta} = (1, 2)$, the $1 \times 7$ matrix $[1, 1, 0, 0, 0, 0, 0]$ solves
     $B(7, 5, (1, 2))$, so $m^*_{B(7, 5, (1, 2))} \le 1 < 2 = \max(\lceil \log_3 3 \rceil,
     \lceil 5/4 \rceil)$.
   - `errata_LB_variable_counterexample`: without $2 \le n$, on $n = 1, \ell = 1, s = 1,
     \underline{\eta} = (1)$, the empty $0 \times 1$ matrix solves $B(1, \le 1, (1))$, so
     $m^*_{B(1, \le 1, (1))} = 0 < 1 = \max(\lceil \log_2 1 \rceil, \lceil 1/1 \rceil)$.
2. **Lemma 1 (`sec_results.tex`, lines 37–47), Lemma 2 (`sec_results.tex`, lines 72–74), and
   Theorem 2 (`sec_results.tex`, lines 11–13)**:
   - `errata_repeat_lemma_counterexample`: without $\eta_s \le \ell$, on $n = 25, \ell = 3,
     s = 2, \underline{\eta} = (1, 4), c = 1, i = 8$, the quantized outcome of $\mathbf{m}(1)$
     is $1 \ne 2 = \mathrm{pairedGrayDigit}(3, \lfloor 8/4 \rfloor)$.
   - `errata_rec_lemma_counterexample`: without $\eta_\ell \le \ell$, for $s = \ell = 3, n = 20,
     \underline{\eta} = (1, 2, 4), h = 1, i = 12$, the $(0, 12)$ entry of the outcome matrix of
     $\mathbf{M}[1]^\infty$ is $2 \ne 3$.
   - `errata_General_Sketch_counterexample`: without $\eta_s \le \ell$, on $n = 25, \ell = 3,
     s = 2, \underline{\eta} = (1, 4)$, no $2 \times 25$ binary matrix (in particular not
     $\mathbf{K}$ of height $\lceil \log_3 \lceil 23/3 \rceil \rceil = 2$) can distinguish all
     bursts at distance $> 4$.
3. **Theorem 4 (`sec_results.tex`, lines 20–23)**:
   - `errata_Optimal_SQGT_scheme_counterexample`: for $h = 1, s = 2, \underline{\eta} = (1, 3),
     c = 10, \ell = 21, n = 42$, the matrix
     $[\mathbf{K}^\intercal, \mathbf{R}^\intercal]^\intercal$ has height
     $1 + 10 = 11 > 2 \cdot 4 = 8$, exceeding twice Theorem 1's lower bound (whereas the sharp
     finite-$h$ factor is $2 + 4/2^h = 4$).
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### 1. Theorem 1 Boundary Regimes (`sec_limits.tex`, lines 3–10) -/

/-- Valid threshold sequence $\underline{\eta} = (1, 2)$ for $s = 2$ and $n = 7$. -/
def errataThresholds7 : Thresholds 2 7 where
  η i := if i.1 = 0 then 1 else 2
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- $1 \times 7$ binary measurement matrix $[1, 1, 0, 0, 0, 0, 0]$. -/
def errataMatrix1x7 : Fin 1 → Fin 7 → ℕ :=
  fun _ j ↦ if j.1 < 2 then 1 else 0

/-- Counterexample to Theorem 1 when $2\ell > n$: for $n = 7, \ell = 5, s = 2,
\underline{\eta} = (1, 2)$, `errataMatrix1x7` solves $B(7, 5, (1, 2))$ in $1$ measurement,
whereas $\max(\lceil \log_3(7 - 5 + 1) \rceil, \lceil 5 / (2 \cdot 2) \rceil) = 2$. -/
theorem errata_LB_fix_counterexample :
    SolvesFixedBurst 7 5 errataThresholds7 errataMatrix1x7 ∧
    minMeasFixed 7 5 errataThresholds7 ≤ 1 ∧
    1 < max (Nat.clog (2 + 1) (7 - 5 + 1))
      ((5 + 2 * errataThresholds7.η ⟨2 - 1, by decide⟩ - 1) /
        (2 * errataThresholds7.η ⟨2 - 1, by decide⟩)) := by
  have hsol : SolvesFixedBurst 7 5 errataThresholds7 errataMatrix1x7 := by
    refine ⟨?_, ?_⟩
    · intro r j
      fin_cases r; fin_cases j <;> decide
    · intro i j hi hj hij
      have hi2 : i ≤ 2 := by omega
      have hj2 : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide
  have hclog : Nat.clog 3 3 = 1 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide)))
  have hmax :
      max (Nat.clog (2 + 1) (7 - 5 + 1))
        ((5 + 2 * errataThresholds7.η ⟨2 - 1, by decide⟩ - 1) /
          (2 * errataThresholds7.η ⟨2 - 1, by decide⟩)) = 2 := by
    change max (Nat.clog 3 3) ((5 + 2 * 2 - 1) / (2 * 2)) = 2
    rw [hclog]; decide
  exact ⟨hsol, minMeasFixed_le_of_solves hsol, by omega⟩

/-- Valid threshold sequence $\underline{\eta} = (1)$ for $s = 1$ and $n = 1$. -/
def errataThresholds1 : Thresholds 1 1 where
  η _ := 1
  pos _ := Nat.one_pos
  strictMono i j hij := by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  le_n _ := le_rfl

/-- Empty $0 \times 1$ binary measurement matrix. -/
def errataMatrix0x1 : Fin 0 → Fin 1 → ℕ :=
  fun r ↦ Fin.elim0 r

/-- Counterexample to Theorem 1 when $n = 1$: for $n = 1, \ell = 1,
$s = 1, \underline{\eta} = (1)$, there is only one burst in $\{0\}$, so `errataMatrix0x1` solves
$B(1, \le 1, (1))$ in $0$ measurements, whereas
$\max(\lceil \log_2 1 \rceil, \lceil 1/1 \rceil) = 1$. -/
theorem errata_LB_variable_counterexample :
    SolvesBoundedBurst 1 1 errataThresholds1 errataMatrix0x1 ∧
    minMeasBounded 1 1 errataThresholds1 = 0 ∧
    0 < max (Nat.clog 2 1)
      ((1 + errataThresholds1.η ⟨1 - 1, by decide⟩ - 1) /
        errataThresholds1.η ⟨1 - 1, by decide⟩) := by
  have hsol : SolvesBoundedBurst 1 1 errataThresholds1 errataMatrix0x1 := by
    refine ⟨fun r ↦ Fin.elim0 r, fun b₁ b₂ _ _ hne _ ↦ hne ?_⟩
    have hh1 := b₁.head_le_tail; have ht1 := b₁.tail_lt
    have hh2 := b₂.head_le_tail; have ht2 := b₂.tail_lt
    ext <;> omega
  have hmax :
      max (Nat.clog 2 1)
        ((1 + errataThresholds1.η ⟨1 - 1, by decide⟩ - 1) /
          errataThresholds1.η ⟨1 - 1, by decide⟩) = 1 := by
    change max (Nat.clog 2 1) ((1 + 1 - 1) / 1) = 1
    simp
  exact ⟨hsol, Nat.eq_zero_of_le_zero (minMeasBounded_le_of_solves hsol), by omega⟩

/-! ### 2. Lemma 1, Lemma 2, and Theorem 2 When $\eta_s > \ell$ (`sec_results.tex`, lines 11–74) -/

/-- Valid threshold sequence $\underline{\eta} = (1, 4)$ for $s = 2$ and $n = 25$ (with
$\eta_2 = 4 > 3 = \ell$). -/
def errataThresholds25 : Thresholds 2 25 where
  η i := if i.1 = 0 then 1 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Counterexample to Lemma 1 when $\eta_s > \ell$: for $n = 25, \ell = 3,
s = 2, \underline{\eta} = (1, 4), c = 1$, and burst head $i = 8$, the quantized measurement outcome
is $1 \ne 2 = \mathrm{pairedGrayDigit}(3, \lfloor 8 / 4 \rfloor)$. -/
theorem errata_repeat_lemma_counterexample :
    measOutcome errataThresholds25 (repeatMeas 25 1 3 errataThresholds25)
      (fixedBurstVec 25 3 8) 0 = 1 ∧
    pairedGrayDigit (2 + 1) (8 / (1 * 3 + 1)) = 2 := by
  constructor <;> decide

/-- Valid threshold sequence $\underline{\eta} = (1, 2, 4)$ for $s = \ell = 3$ and $n = 20$ (with
$\eta_3 = 4 > 3 = \ell$). -/
def errataThresholds20 : Thresholds 3 20 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Counterexample to Lemma 2 when $s = \ell$ and $\eta_\ell > \ell$: for
$n = 20, s = \ell = 3, \underline{\eta} = (1, 2, 4), h = 1$, and burst head $i = 12$, row $0$ of
the outcome matrix of $\mathbf{M}[1]^\infty$ equals $2 \ne 3$. -/
theorem errata_rec_lemma_counterexample :
    outcomeMatrix 20 3 errataThresholds20 (recMeas 20 3 errataThresholds20 1) 0 ⟨12, by decide⟩ =
      2 ∧
    periodicCols (20 - 3 + 1) (kronOnes (3 + 1) (pairedGrayCode (3 + 1) 1)) 0 ⟨12, by decide⟩ =
      3 := by
  constructor <;> decide

/-- Counterexample to Theorem 2 when $\eta_s > \ell$: for $n = 25,
\ell = 3, s = 2, \underline{\eta} = (1, 4)$, the prescribed height is
$\lceil \log_3 \lceil (25 - 3 + 1)/3 \rceil \rceil = 2$, and **no** $2 \times 25$ matrix (in
particular not `generalSketchMatrix 25 3 errataThresholds25 2`) can distinguish all length-$3$
bursts at distance $> 4$, because every outcome lies in $\{0, 1\}^2$ ($4$ values) while the $5$
bursts at heads $0, 5, 10, 15, 20$ have pairwise distance $\ge 5 > 4$. -/
theorem errata_General_Sketch_counterexample :
    Nat.clog (2 + 1) (((25 - 3 + 1) + 3 - 1) / 3) = 2 ∧
    ∀ M : Fin 2 → Fin 25 → ℕ, ¬ DistinguishesBurstsGt (3 + 1) 25 3 errataThresholds25 M := by
  have hclog : Nat.clog (2 + 1) (((25 - 3 + 1) + 3 - 1) / 3) = 2 := by
    change Nat.clog 3 8 = 2
    exact le_antisymm ((Nat.clog_le_iff_le_pow (by omega)).mpr (by omega))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)))
  refine ⟨hclog, fun M hDist ↦ ?_⟩
  have hlt2 : ∀ (r : Fin 2) (i : ℕ), i + 3 ≤ 25 →
      measOutcome errataThresholds25 M (fixedBurstVec 25 3 i) r < 2 := by
    intro r i hi
    have hle3 : measApply M (fixedBurstVec 25 3 i) r ≤ 3 := by
      have h1 : measApply M (fixedBurstVec 25 3 i) r ≤ ∑ j : Fin 25, fixedBurstVec 25 3 i j :=
        measDot_le_sum_right (M r) (fixedBurstVec 25 3 i) (hDist.1.le_one r)
      have h2 : ∑ j : Fin 25, fixedBurstVec 25 3 i j = 3 := by
        rw [← fixedBurst_toVec 25 3 i (by omega) hi]
        exact (sum_toVec (fixedBurst 25 3 i (by omega) hi)).trans (by simp only [fixedBurst_length])
      omega
    have hq : errataThresholds25.quantize (measApply M (fixedBurstVec 25 3 i) r) ≤ 1 := by
      have hne2 : errataThresholds25.quantize (measApply M (fixedBurstVec 25 3 i) r) ≠ 2 := by
        intro hEq2
        have hge4 := (errataThresholds25.quantize_eq_s_iff (by omega) _).mp hEq2
        have hη : errataThresholds25.η ⟨2 - 1, by omega⟩ = 4 := rfl
        rw [hη] at hge4
        omega
      have hle2 := errataThresholds25.quantize_le (measApply M (fixedBurstVec 25 3 i) r)
      omega
    exact Nat.lt_succ_of_le hq
  let r0 : Fin 2 := 0
  let r1 : Fin 2 := 1
  let f : Fin 5 → Fin 4 := fun k ↦
    ⟨2 * measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k.1)) r0 +
      measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k.1)) r1, by
      have h0 := hlt2 r0 (5 * k.1) (by have := k.2; omega)
      have h1 := hlt2 r1 (5 * k.1) (by have := k.2; omega)
      omega⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ hEq
    by_contra hne
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    have h0 := hlt2 r0 (5 * k₁.1) (by have := k₁.2; omega)
    have h1 := hlt2 r1 (5 * k₁.1) (by have := k₁.2; omega)
    have h0' := hlt2 r0 (5 * k₂.1) (by have := k₂.2; omega)
    have h1' := hlt2 r1 (5 * k₂.1) (by have := k₂.2; omega)
    have hfval := congrArg Fin.val hEq
    dsimp only [f] at hfval
    have hout0 : measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₁.1)) r0 =
        measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₂.1)) r0 := by omega
    have hout1 : measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₁.1)) r1 =
        measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₂.1)) r1 := by omega
    have hout : measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₁.1)) =
        measOutcome errataThresholds25 M (fixedBurstVec 25 3 (5 * k₂.1)) := by
      ext r
      fin_cases r
      · exact hout0
      · exact hout1
    have hdist : 3 + 1 < burstDist (5 * k₁.1) (5 * k₂.1) := by
      rw [burstDist_def]
      omega
    exact hDist.2 (5 * k₁.1) (5 * k₂.1) (by have := k₁.2; omega) (by have := k₂.2; omega)
      hdist hout
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-! ### 3. Theorem 4 Finite-$h$ Approximation Constant (`sec_results.tex`, lines 20–23) -/

/-- Valid threshold sequence $\underline{\eta} = (1, 3)$ for $s = 2$ and $n = 42$ (matching
$h = 1$, $\eta_2 = 2^{1 - 1} + 2 = 3$). -/
def errataThresholds42 : Thresholds 2 42 where
  η i := if i.1 = 0 then 1 else 3
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Counterexample to the literal factor-$2$ height claim in Theorem 4 for finite $h \ge 1$: for
$h = 1, s = 2, \underline{\eta} = (1, 3),
c = 10, \ell = 21, n = 42$, all hypotheses of Theorems 1–4 hold ($c > 2(h + 1) = 4$,
$2\ell = 42 \le n$), `optimalSQGTMatrix` has height $h_{\mathbf{K}} + c = 1 + 10 = 11$, and
Theorem 1's lower bound is $\max(\lceil \log_3 22 \rceil, \lceil 21 / 6 \rceil) = 4$, so
$11 > 2 \cdot 4 = 8$ (whereas the sharp finite-$h$ bound $(2 + 4/2^h) \cdot 4 = 16$ holds). -/
theorem errata_Optimal_SQGT_scheme_counterexample :
    let ℓ := 10 * 2 ^ 1 + 1
    let ηs := errataThresholds42.η ⟨2 - 1, by decide⟩
    let hK := Nat.clog (2 + 1) (((42 - ℓ + 1) + ℓ - 1) / ℓ)
    let lb := max (Nat.clog (2 + 1) (42 - ℓ + 1)) ((ℓ + 2 * ηs - 1) / (2 * ηs))
    SolvesFixedBurst 42 ℓ errataThresholds42 (optimalSQGTMatrix 42 2 10 1 errataThresholds42) ∧
    hK + 10 = 11 ∧
    lb = 4 ∧
    2 * lb < hK + 10 := by
  dsimp only
  have hT4 := theorem_Optimal_SQGT_scheme (n := 42) (c := 10) (h := 1) errataThresholds42
    (by decide) (by decide) (by decide) rfl (by decide)
  have hclog2 : Nat.clog 3 2 = 1 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide)))
  have hclog22 : Nat.clog 3 22 = 3 :=
    le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr (by decide)))
  have hhK :
      Nat.clog (2 + 1) (((42 - (10 * 2 ^ 1 + 1) + 1) + (10 * 2 ^ 1 + 1) - 1) /
        (10 * 2 ^ 1 + 1)) = 1 := by
    change Nat.clog 3 2 = 1; exact hclog2
  have hlb :
      max (Nat.clog (2 + 1) (42 - (10 * 2 ^ 1 + 1) + 1))
        (((10 * 2 ^ 1 + 1) + 2 * errataThresholds42.η ⟨2 - 1, by decide⟩ - 1) /
          (2 * errataThresholds42.η ⟨2 - 1, by decide⟩)) = 4 := by
    change max (Nat.clog 3 22) ((21 + 2 * 3 - 1) / (2 * 3)) = 4
    rw [hclog22]; decide
  exact ⟨hT4.1, by omega, hlb, by omega⟩

attribute [nolint defsWithUnderscore] errataThresholds7 errataMatrix1x7 errataThresholds1
  errataMatrix0x1 errataThresholds25 errataThresholds20 errataThresholds42

end Papers.arxiv_2304_01365
