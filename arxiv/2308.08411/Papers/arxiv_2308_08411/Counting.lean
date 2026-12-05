module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Deng, Andrea R. Nahmod, Haitian Yue,
   "The probabilistic scaling paradigm", arXiv:2308.08411, https://arxiv.org/abs/2308.08411.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08411.LatticeBounds
public import Papers.arxiv_2308_08411.NlsUnrestricted
public import Papers.arxiv_2308_08411.WaveDiffCounting
public import Papers.arxiv_2308_08411.WaveDiffTwoDim
public import Papers.arxiv_2308_08411.WaveSumCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dispersion Relations and Lattice-Point Counting Estimates

Formalization of Section 3.1.2 (`\label{sec:counting}`, Lemma `\label{counting:wave}` and Lemma
`\label{counting:nls}`) of Yu Deng, Andrea R. Nahmod, and Haitian Yue, *The Probabilistic
Scaling Paradigm*, `arXiv:2308.08411`, together with their exact correspondence to the second-order
resonance counting exponents used in Sections 2.2.2–2.2.3 and 3.1.1.

## Main declarations

* **Wave equation lattice counting estimates (Lemma 3.1, `\label{counting:wave}`)**:
  `Papers.«arxiv-2308.08411».wave_counting_diff` (part 1, $d \ge 3$, proved unconditionally),
  `Papers.«arxiv-2308.08411».wave_counting_sum` (part 2, $d \ge 3$, proved unconditionally),
  `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim_general` (part 3, $d = 2$, sharp universal
  $\min(A, N)^{-1/2} N^2$ bound for all $A, N \ge 1$),
  `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim_of_le` and
  `Papers.«arxiv-2308.08411».wave_counting_diff_two_dim` (part 3, $d = 2$, $O(N^{3/2})$ for
  $|a| \ge N / 2$ and $|a| \sim N$),
  `Papers.«arxiv-2308.08411».not_wave_counting_diff_two_dim_all_A` (counterexample at $A = 1$,
  $a = (1, 0)$ showing $O(N^{3/2})$ fails without a lower bound on $A$),
  `Papers.«arxiv-2308.08411».wave_counting_one_dim` (part 4, $d = 1$, proved unconditionally),
  `Papers.«arxiv-2308.08411».lemma_3_1_wave_counting`,
  `Papers.«arxiv-2308.08411».waveCountingEstimate_implies_one_dim`,
  `Papers.«arxiv-2308.08411».waveCountingEstimate_matches_exponents`.
* **Schrödinger equation lattice counting estimates (Lemma 3.2, `\label{counting:nls}`)**:
  `Papers.«arxiv-2308.08411».nls_counting_diff` (part 1, proved unconditionally),
  `Papers.«arxiv-2308.08411».nls_counting_sum_one_dim` ($d = 1$ bound, proved unconditionally),
  `Papers.«arxiv-2308.08411».nls_counting_sum_unrestricted` (part 2, $d \ge 2$, unrestricted $a$),
  `Papers.«arxiv-2308.08411».nls_counting_sum` (part 2, $d \ge 2$, relative shift $|a| \le C_a N$),
  `Papers.«arxiv-2308.08411».lemma_3_2_nls_counting`,
  `Papers.«arxiv-2308.08411».nlsCounting_matches_exponents`.

## Source correspondence

* Section 3.1.2, Lemma 3.1 (`\label{counting:wave}`, `\eqref{counting:eq1}`–`\eqref{counting:eq3}`):
  `wave_counting_diff`, `wave_counting_sum`, `wave_counting_diff_two_dim_general`,
  `wave_counting_diff_two_dim_of_le`, `wave_counting_diff_two_dim`,
  `not_wave_counting_diff_two_dim_all_A`, `wave_counting_one_dim`, `lemma_3_1_wave_counting`,
  `waveCountingEstimate_implies_one_dim`, `waveCountingEstimate_matches_exponents`.
* Section 3.1.2, Lemma 3.2 (`\label{counting:nls}`, `\eqref{counting:eq4}`):
  `nlsDiffCount`, `nlsSumCount`, `nls_counting_diff`, `nls_counting_sum_one_dim`,
  `nls_counting_sum_unrestricted`, `nls_counting_sum`, `lemma_3_2_nls_counting`,
  `nlsCounting_matches_exponents`.

## Formalization notes

* Lemma 3.1(3) (`ProbabilisticScaling_Kenig-revision.tex:389, 397-400`, `arXiv:2308.08411v1`)
  writes `# {n ∈ ℤ² : |n| ~ N, |⟨a + n⟩ - ⟨n⟩ - m| ≤ 1} ≲ N^{3/2}` under the standing header
  `|a| ~ A`. Without restricting $A \gtrsim N$, this bound fails at $A = 1$, $a = (1, 0)$, $m = 0$,
  where the count is at least $(1/4) N^2$ (`waveDiffCount_two_dim_unit_shift_ge`,
  `not_wave_counting_diff_two_dim_all_A`). The sharp universal bound for all $A, N \ge 1$ and
  $|a| \sim A$ is $C \min(A, N)^{-1/2} N^2$ (`wave_counting_diff_two_dim_general`), which yields
  $C N^{3/2}$ for all $|a| \ge N / 2$ (`wave_counting_diff_two_dim_of_le`,
  `wave_counting_diff_two_dim`).
-/

@[expose] public section

namespace Papers.arxiv_2308_08411

/-! ### Lemma 3.1(4): One-Dimensional Wave Lattice Counting Bound -/

/-- Lemma 3.1(4) (`\label{counting:wave}`, `\eqref{counting:eq3}` in $d = 1$): for any dyadic
scale $N \ge 1$, $a \in \mathbb{Z}^1$, and $m \in \mathbb{Z}$, the number of lattice points
$n \in \mathbb{Z}$ with $|n| \sim N$ and $|\langle a + n \rangle - \langle n \rangle - m| \le 1$
is bounded by $7 N \lesssim N$. -/
theorem wave_counting_one_dim {N : ℝ} (hN : 1 ≤ N) (a : Fin 1 → ℤ) (m : ℤ) :
    (waveDiffCount 1 N a m : ℝ) ≤ 7 * N := by
  classical
  have hsub : waveDiffCount 1 N a m ≤ (dyadicShell 1 N).card := Finset.card_filter_le _ _
  have hcast : (waveDiffCount 1 N a m : ℝ) ≤ ((dyadicShell 1 N).card : ℝ) := by
    exact_mod_cast hsub
  simpa using hcast.trans (card_dyadicShell_le hN)

/-! ### Lemma 3.2(1): Schrödinger Difference Phase Lattice Counting Bound -/

/-- Lemma 3.2(1) (`\label{counting:nls}`, `\eqref{counting:eq4}` part 1): for any $d \ge 1$,
dyadic scale $N \ge 1$, nonzero frequency shift $a \in \mathbb{Z}^d \setminus \{0\}$, and
$m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ \big||a + n|^2 - |n|^2 - m\big| \le 1\}
  \le 3 \cdot 7^{d - 1} N^{d - 1} \lesssim N^{d - 1}.$$ -/
theorem nls_counting_diff {d : ℕ} {N : ℝ} (hN : 1 ≤ N) {a : Fin d → ℤ}
    (ha : a ≠ 0) (m : ℤ) :
    (nlsDiffCount d N a m : ℝ) ≤ (3 * (7 : ℝ) ^ (d - 1)) * N ^ (d - 1) := by
  classical
  obtain ⟨i₀, hai₀⟩ : ∃ i₀ : Fin d, a i₀ ≠ 0 := Function.ne_iff.mp ha
  let S := (dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1
  let B := Nat.ceil (2 * N)
  let RestType := {j : Fin d // j ≠ i₀} → ℤ
  let proj : (Fin d → ℤ) → RestType := fun n j ↦ n j.1
  let restCube : Finset RestType :=
    Fintype.piFinset fun (_ : {j : Fin d // j ≠ i₀}) ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hcard_rest : (restCube.card : ℝ) ≤ (7 * N) ^ (d - 1) := by
    have hcard_sub : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
      simp [Fintype.card_subtype_compl]
    have hcard_nat : restCube.card = (2 * B + 1) ^ (d - 1) := by
      dsimp [restCube]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_sub, Int.card_Icc]
      congr 1; omega
    have hceil : (B : ℝ) ≤ 2 * N + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hbase : ((2 * B + 1 : ℕ) : ℝ) ≤ 7 * N := by push_cast; linarith
    calc (restCube.card : ℝ)
        = ((2 * B + 1 : ℕ) : ℝ) ^ (d - 1) := by exact_mod_cast hcard_nat
      _ ≤ (7 * N) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hbase (d - 1)
  have himg_sub : S.image proj ⊆ restCube := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    have hn_shell : n ∈ dyadicShell d N := (Finset.mem_filter.mp hn).1
    have hn_cube : n ∈ latticeCube d B := (Finset.mem_filter.mp hn_shell).1
    dsimp [restCube]
    rw [Fintype.mem_piFinset]
    intro j
    exact Fintype.mem_piFinset.mp hn_cube j.1
  have hfiber : ∀ y ∈ S.image proj, (S.filter fun n ↦ proj n = y).card ≤ 3 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n₀, hn₀, rfl⟩
    let cand : Finset (Fin d → ℤ) :=
      {Function.update n₀ i₀ (n₀ i₀ - 1), n₀, Function.update n₀ i₀ (n₀ i₀ + 1)}
    have hsub_cand : S.filter (fun n ↦ proj n = proj n₀) ⊆ cand := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hproj⟩
      have hcond₀ : |‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2 - (m : ℝ)| ≤ 1 :=
        (Finset.mem_filter.mp hn₀).2
      have hcond : |‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1 :=
        (Finset.mem_filter.mp hnS).2
      have hdiff_real :
          |(‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2) -
            (‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2)| ≤ 2 := by
        have htri := abs_sub_le
          (‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2 - (m : ℝ)) 0
          (‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2 - (m : ℝ))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        have hsimp :
            (‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2 - (m : ℝ)) -
              (‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2 - (m : ℝ)) =
            (‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2) -
              (‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2) := by ring
        rw [← hsimp]
        linarith
      have hsum_eq :
          (‖toEuclid (a + n)‖ ^ 2 - ‖toEuclid n‖ ^ 2) -
            (‖toEuclid (a + n₀)‖ ^ 2 - ‖toEuclid n₀‖ ^ 2) =
          2 * (a i₀ : ℝ) * ((n i₀ : ℝ) - (n₀ i₀ : ℝ)) := by
        simp only [norm_toEuclid_sq, Pi.add_apply, Int.cast_add]
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ((a i : ℝ) + (n i : ℝ)) ^ 2)
              (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ (n i : ℝ) ^ 2)
              (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ ((a i : ℝ) + (n₀ i : ℝ)) ^ 2)
              (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ (n₀ i : ℝ) ^ 2)
              (Finset.mem_univ i₀)]
        have hrest_sum1 :
            ∑ i ∈ Finset.univ.erase i₀, ((a i : ℝ) + (n i : ℝ)) ^ 2 =
              ∑ i ∈ Finset.univ.erase i₀, ((a i : ℝ) + (n₀ i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hjeq : n j = n₀ j := congrFun hproj ⟨j, hne⟩
          rw [hjeq]
        have hrest_sum2 :
            ∑ i ∈ Finset.univ.erase i₀, (n i : ℝ) ^ 2 =
              ∑ i ∈ Finset.univ.erase i₀, (n₀ i : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hjeq : n j = n₀ j := congrFun hproj ⟨j, hne⟩
          rw [hjeq]
        rw [hrest_sum1, hrest_sum2]
        ring
      rw [hsum_eq, abs_mul, abs_mul, Nat.abs_ofNat] at hdiff_real
      have ha_ge : (1 : ℝ) ≤ |(a i₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |a i₀| := Int.one_le_abs hai₀
        exact_mod_cast this
      have hn_le : |(n i₀ : ℝ) - (n₀ i₀ : ℝ)| ≤ 1 := by
        nlinarith [abs_nonneg ((n i₀ : ℝ) - (n₀ i₀ : ℝ))]
      have hn_int : |n i₀ - n₀ i₀| ≤ 1 := by exact_mod_cast hn_le
      have hcases : n i₀ = n₀ i₀ - 1 ∨ n i₀ = n₀ i₀ ∨ n i₀ = n₀ i₀ + 1 := by
        rw [abs_le] at hn_int
        omega
      simp only [cand, Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h1 | h0 | h2
      · left; ext j; by_cases hj : j = i₀
        · subst hj; simp [h1]
        · simp only [Function.update_of_ne hj]; exact congrFun hproj ⟨j, hj⟩
      · right; left; ext j; by_cases hj : j = i₀
        · subst hj; exact h0
        · exact congrFun hproj ⟨j, hj⟩
      · right; right; ext j; by_cases hj : j = i₀
        · subst hj; simp [h2]
        · simp only [Function.update_of_ne hj]; exact congrFun hproj ⟨j, hj⟩
    exact (Finset.card_le_card hsub_cand).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _)))
  have hcard_S : S.card ≤ (S.image proj).card * 3 := by
    rw [mul_comm]
    exact Finset.card_le_mul_card_image S 3 hfiber
  have hcard_S_real : (S.card : ℝ) ≤ (restCube.card : ℝ) * 3 := by
    have h1 : S.card ≤ restCube.card * 3 :=
      hcard_S.trans (Nat.mul_le_mul_right 3 (Finset.card_le_card himg_sub))
    exact_mod_cast h1
  calc (nlsDiffCount d N a m : ℝ)
      = (S.card : ℝ) := rfl
    _ ≤ (restCube.card : ℝ) * 3 := hcard_S_real
    _ ≤ (7 * N) ^ (d - 1) * 3 := mul_le_mul_of_nonneg_right hcard_rest (by norm_num)
    _ = (3 * (7 : ℝ) ^ (d - 1)) * N ^ (d - 1) := by
          rw [mul_pow]; ring

/-! ### Lemma 3.2(2): Schrödinger Sum Phase Lattice Counting Bound -/

/-- One-dimensional ($d = 1$) bound for the Schrödinger sum phase: at most $10$ integers $n$
satisfy $\big|(a + n)^2 + n^2 - m\big| \le 1$, since $2((a + n)^2 + n^2) = (2 n + a)^2 + a^2$. -/
theorem nls_counting_sum_one_dim (N : ℝ) (a : Fin 1 → ℤ) (m : ℤ) :
    nlsSumCount 1 N a m ≤ 10 := by
  classical
  let S := (dyadicShell 1 N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1
  let f : (Fin 1 → ℤ) → ℤ := fun n ↦ 2 * n 0 + a 0
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ h
    ext i; fin_cases i
    dsimp [f] at h
    have h0 : n₁ 0 = n₂ 0 := by omega
    exact h0
  let Mset := Finset.Icc (2 * m - (a 0) ^ 2 - 2) (2 * m - (a 0) ^ 2 + 2)
  let fiberOf : ℤ → Finset ℤ := fun M ↦ (Finset.Icc (-M - 1) (M + 1)).filter fun w ↦ w ^ 2 = M
  have himg_sub : S.image f ⊆ Mset.biUnion fiberOf := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨n, hn, rfl⟩
    have hcond : |‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1 :=
      (Finset.mem_filter.mp hn).2
    have hnorm : ‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 =
        (((a 0 + n 0) ^ 2 + (n 0) ^ 2 : ℤ) : ℝ) := by
      simp [norm_toEuclid_sq]
    rw [hnorm] at hcond
    have hint : |(a 0 + n 0) ^ 2 + (n 0) ^ 2 - m| ≤ 1 := by exact_mod_cast hcond
    have h2 : 2 * ((a 0 + n 0) ^ 2 + (n 0) ^ 2) = (f n) ^ 2 + (a 0) ^ 2 := by
      dsimp [f]; ring
    rw [abs_le] at hint
    refine Finset.mem_biUnion.mpr ⟨(f n) ^ 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [fiberOf, Finset.mem_filter, Finset.mem_Icc, and_true]
    have hle : |f n| ≤ (f n) ^ 2 := by
      by_cases hz : f n = 0
      · simp [hz]
      · have h1 : 1 ≤ |f n| := Int.one_le_abs hz
        rw [← sq_abs]
        nlinarith [abs_nonneg (f n)]
    rw [abs_le] at hle
    omega
  have hfiber_M : ∀ M ∈ Mset, (fiberOf M).card ≤ 2 := by
    intro M _
    by_cases hM : ∃ w₀ : ℤ, w₀ ^ 2 = M
    · rcases hM with ⟨w₀, rfl⟩
      have hsub : fiberOf (w₀ ^ 2) ⊆ {w₀, -w₀} := by
        intro w hw
        have heq : w ^ 2 = w₀ ^ 2 := (Finset.mem_filter.mp hw).2
        have hfac : (w - w₀) * (w + w₀) = 0 := by nlinarith
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; omega
        · right; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have hempty : fiberOf M = ∅ := by
        ext w; simp only [fiberOf, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hw; exact hM ⟨w, hw⟩
      rw [hempty]; simp
  calc nlsSumCount 1 N a m
      = S.card := rfl
    _ = (S.image f).card := (Finset.card_image_of_injective S hf_inj).symm
    _ ≤ (Mset.biUnion fiberOf).card := Finset.card_le_card himg_sub
    _ ≤ ∑ M ∈ Mset, (fiberOf M).card := Finset.card_biUnion_le
    _ ≤ ∑ _M ∈ Mset, 2 := Finset.sum_le_sum hfiber_M
    _ = Mset.card * 2 := by simp
    _ ≤ 10 := by
          have hMcard : Mset.card ≤ 5 := by simp [Mset]; omega
          omega

/-- Lemma 3.2(2) (`\label{counting:nls}`, `\eqref{counting:eq4}` part 2): for every dimension
$d \ge 2$, every $\varepsilon > 0$, and every relative shift scale $C_a > 0$, there exists
$C > 0$ such that for all $N \ge 1$, $a \in \mathbb{Z}^d$ with $|a| \le C_a N$, and
$m \in \mathbb{Z}$,
$$\#\{n \in \mathbb{Z}^d : |n| \sim N,\ \big||a + n|^2 + |n|^2 - m\big| \le 1\}
  \le C N^{d - 2 + \varepsilon}.$$ -/
theorem nls_counting_sum {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {C_a : ℝ} (hCa : 0 < C_a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ, ‖toEuclid a‖ ≤ C_a * N →
      ∀ m : ℤ, (nlsSumCount d N a m : ℝ) ≤ C * N ^ ((d : ℝ) - 2 + ε) := by
  classical
  obtain ⟨Cδ, hCδ_pos, hdiv_bound⟩ := nat_divisors_card_le_rpow (show 0 < ε / 4 by linarith)
  let K : ℝ := 4 + C_a
  have hK_pos : 0 < K := by positivity
  let R : ℝ := (d : ℝ) * K ^ 2
  have hR_ge : 1 ≤ R := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hK4 : (4 : ℝ) ≤ K := by dsimp [K]; linarith
    dsimp [R]
    nlinarith
  let C_pair : ℝ := max 1 (4 * Cδ ^ 2 * R ^ (ε / 2))
  have hC_pair_pos : 0 < C_pair := by positivity
  let C_rest : ℝ := (2 * K + 3) ^ (d - 2)
  have hC_rest_pos : 0 < C_rest := by positivity
  refine ⟨5 * C_rest * C_pair, by positivity, fun N hN a ha m ↦ ?_⟩
  let S := (dyadicShell d N).filter fun n ↦
    |‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 - (m : ℝ)| ≤ 1
  let wMap : (Fin d → ℤ) → (Fin d → ℤ) := fun n i ↦ 2 * n i + a i
  have hw_inj : Function.Injective wMap := by
    intro n₁ n₂ h
    ext i
    have hi := congrFun h i
    dsimp [wMap] at hi
    omega
  let normSqInt : (Fin d → ℤ) → ℤ := fun v ↦ ∑ i : Fin d, v i ^ 2
  let Mset := Finset.Icc (2 * m - normSqInt a - 2) (2 * m - normSqInt a + 2)
  let Bw := Nat.ceil (K * N)
  let RestType := Fin (d - 2) → ℤ
  let restProj : (Fin d → ℤ) → RestType := fun w k ↦ w ⟨k.1 + 2, by omega⟩
  let restCube : Finset RestType := latticeCube (d - 2) Bw
  have hrest_card : (restCube.card : ℝ) ≤ C_rest * N ^ (d - 2) := by
    have hcard_nat : restCube.card = (2 * Bw + 1) ^ (d - 2) := card_latticeCube (d - 2) Bw
    have hceil : (Bw : ℝ) ≤ K * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hbase : ((2 * Bw + 1 : ℕ) : ℝ) ≤ (2 * K + 3) * N := by
      push_cast; nlinarith
    calc (restCube.card : ℝ)
        = ((2 * Bw + 1 : ℕ) : ℝ) ^ (d - 2) := by exact_mod_cast hcard_nat
      _ ≤ ((2 * K + 3) * N) ^ (d - 2) := pow_le_pow_left₀ (by positivity) hbase (d - 2)
      _ = C_rest * N ^ (d - 2) := by dsimp [C_rest]; rw [mul_pow]
  have hw_props : ∀ n ∈ S,
      normSqInt (wMap n) ∈ Mset ∧
        restProj (wMap n) ∈ restCube ∧
        (normSqInt (wMap n) : ℝ) ≤ R * N ^ 2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_shell, hcond⟩
    have hn_bounds := (mem_dyadicShell_iff.mp hn_shell)
    have hnorm_sum : ‖toEuclid (a + n)‖ ^ 2 + ‖toEuclid n‖ ^ 2 =
        ((normSqInt (a + n) + normSqInt n : ℤ) : ℝ) := by
      simp only [norm_toEuclid_sq, normSqInt, Pi.add_apply, Int.cast_add, Int.cast_sum,
        Int.cast_pow]
    rw [hnorm_sum] at hcond
    have hint : |normSqInt (a + n) + normSqInt n - m| ≤ 1 := by exact_mod_cast hcond
    have h2 : 2 * (normSqInt (a + n) + normSqInt n) =
        normSqInt (wMap n) + normSqInt a := by
      simp only [normSqInt, wMap, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [abs_le] at hint
    have hM_mem : normSqInt (wMap n) ∈ Mset :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hw_coord : ∀ i : Fin d, |(wMap n i : ℝ)| ≤ K * N := by
      intro i
      have hni : |(n i : ℝ)| ≤ ‖toEuclid n‖ := by
        simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid n) i
      have hai : |(a i : ℝ)| ≤ ‖toEuclid a‖ := by
        simpa [toEuclid_apply] using PiLp.norm_apply_le (toEuclid a) i
      dsimp [wMap, K]
      push_cast
      have htri : |2 * (n i : ℝ) + (a i : ℝ)| ≤ 2 * |(n i : ℝ)| + |(a i : ℝ)| := by
        calc |2 * (n i : ℝ) + (a i : ℝ)| ≤ |2 * (n i : ℝ)| + |(a i : ℝ)| := abs_add_le _ _
          _ = 2 * |(n i : ℝ)| + |(a i : ℝ)| := by rw [abs_mul, Nat.abs_ofNat]
      linarith [hn_bounds.2]
    have hrest_mem : restProj (wMap n) ∈ restCube := by
      dsimp [restCube]
      rw [latticeCube_def, Fintype.mem_piFinset]
      intro k
      rw [Finset.mem_Icc]
      have hci := hw_coord ⟨k.1 + 2, by omega⟩
      have hceil : K * N ≤ (Bw : ℤ) := by exact_mod_cast Nat.le_ceil (K * N)
      have habs : |(wMap n ⟨k.1 + 2, by omega⟩ : ℝ)| ≤ (Bw : ℤ) := hci.trans hceil
      rw [abs_le] at habs
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    have hsq_bound : (normSqInt (wMap n) : ℝ) ≤ R * N ^ 2 := by
      have hcast : (normSqInt (wMap n) : ℝ) = ∑ i : Fin d, (wMap n i : ℝ) ^ 2 := by
        simp [normSqInt]
      rw [hcast]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), (wMap n i : ℝ) ^ 2 ≤ (K * N) ^ 2 := by
        intro i _
        have hci := hw_coord i
        nlinarith [abs_nonneg (wMap n i : ℝ), sq_abs (wMap n i : ℝ)]
      calc ∑ i : Fin d, (wMap n i : ℝ) ^ 2
          ≤ ∑ _i : Fin d, (K * N) ^ 2 := Finset.sum_le_sum hterm
        _ = (d : ℝ) * (K * N) ^ 2 := by simp
        _ = R * N ^ 2 := by dsimp [R]; ring
    exact ⟨hM_mem, hrest_mem, hsq_bound⟩
  let tag : (Fin d → ℤ) → ℤ × RestType := fun w ↦ (normSqInt w, restProj w)
  let tagSpace : Finset (ℤ × RestType) := Mset ×ˢ restCube
  have himg_tag : (S.image wMap).image tag ⊆ tagSpace := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨n, hn, rfl⟩
    have hnp := hw_props n hn
    exact Finset.mem_product.mpr ⟨hnp.1, hnp.2.1⟩
  have hfiber_tag : ∀ p ∈ (S.image wMap).image tag,
      (((S.image wMap).filter fun w ↦ tag w = p).card : ℝ) ≤ C_pair * N ^ ε := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w₀, hw₀, rfl⟩
    rcases Finset.mem_image.mp hw₀ with ⟨n₀, hn₀, rfl⟩
    have hM_bound := (hw_props n₀ hn₀).2.2
    let M' : ℤ := normSqInt (wMap n₀) - ∑ k : Fin (d - 2), (restProj (wMap n₀) k) ^ 2
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hsplit_norm : ∀ w : Fin d → ℤ,
        normSqInt w = w i0 ^ 2 + w i1 ^ 2 + ∑ k : Fin (d - 2), (restProj w k) ^ 2 := by
      intro w
      let e : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
        (finSumFinEquiv.trans (finCongr (by omega : 2 + (d - 2) = d)))
      have hsum := Equiv.sum_comp e (fun i ↦ w i ^ 2)
      rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hsum
      have he0 : e (Sum.inl 0) = i0 := Fin.ext rfl
      have he1 : e (Sum.inl 1) = i1 := Fin.ext rfl
      have her : ∀ k : Fin (d - 2), e (Sum.inr k) = ⟨k.1 + 2, by omega⟩ :=
        fun k ↦ Fin.ext (by simp [e, finSumFinEquiv]; omega)
      simp only [he0, he1, her] at hsum
      simpa [normSqInt, restProj] using hsum.symm
    have hM'_nonneg : 0 ≤ M' := by
      have hs0 := hsplit_norm (wMap n₀)
      dsimp [M']
      nlinarith [sq_nonneg (wMap n₀ i0), sq_nonneg (wMap n₀ i1)]
    have hM'_le : (M' : ℝ) ≤ R * N ^ 2 := by
      have hsub_le : M' ≤ normSqInt (wMap n₀) := by
        dsimp [M']
        have hsum_nn : 0 ≤ ∑ k : Fin (d - 2), (restProj (wMap n₀) k) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        linarith
      exact (Int.cast_le.mpr hsub_le).trans hM_bound
    let Mnat : ℕ := Int.toNat M'
    have hMnat_cast : (Mnat : ℤ) = M' := Int.toNat_of_nonneg hM'_nonneg
    let pairEmb : (Fin d → ℤ) → ℤ × ℤ := fun w ↦ (w i0, w i1)
    have hpair_inj : Set.InjOn pairEmb ((S.image wMap).filter fun w ↦ tag w = tag (wMap n₀)) := by
      intro w₁ hw₁ w₂ hw₂ hpeq
      have ht₁ := (Finset.mem_filter.mp hw₁).2
      have ht₂ := (Finset.mem_filter.mp hw₂).2
      have hrest_eq : restProj w₁ = restProj w₂ := (Prod.mk.inj (ht₁.trans ht₂.symm)).2
      ext j
      rcases lt_trichotomy j.1 1 with hj0 | hj1 | hj2
      · have hj_eq : j = i0 := Fin.ext (by dsimp [i0]; omega)
        subst hj_eq; exact (Prod.mk.inj hpeq).1
      · have hj_eq : j = i1 := Fin.ext hj1
        subst hj_eq; exact (Prod.mk.inj hpeq).2
      · have hj_eq : j = ⟨(j.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        exact congrFun hrest_eq ⟨j.1 - 2, by omega⟩
    let pairBox :=
      (Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ) ×ˢ Finset.Icc (-(Mnat : ℤ)) (Mnat : ℤ)).filter
        fun q ↦ q.1 ^ 2 + q.2 ^ 2 = (Mnat : ℤ)
    have hpair_sub :
        ((S.image wMap).filter fun w ↦ tag w = tag (wMap n₀)).image pairEmb ⊆ pairBox := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      have htw : tag w = tag (wMap n₀) := (Finset.mem_filter.mp hw).2
      have hnorm_eq : normSqInt w = normSqInt (wMap n₀) := (Prod.mk.inj htw).1
      have hrest_eq : restProj w = restProj (wMap n₀) := (Prod.mk.inj htw).2
      have hsum_w := hsplit_norm w
      have hq_eq : w i0 ^ 2 + w i1 ^ 2 = (Mnat : ℤ) := by
        rw [hMnat_cast]; dsimp [M']; rw [← hnorm_eq, ← hrest_eq]; linarith
      have hw0_abs : |w i0| ≤ (Mnat : ℤ) := by
        have hsq : w i0 ^ 2 ≤ (Mnat : ℤ) := by nlinarith [sq_nonneg (w i1)]
        have habs_le : |w i0| ≤ |w i0| ^ 2 := by
          by_cases h0 : w i0 = 0
          · simp [h0]
          · have h1 : 1 ≤ |w i0| := Int.one_le_abs h0
            nlinarith
        rw [sq_abs] at habs_le
        linarith
      have hw1_abs : |w i1| ≤ (Mnat : ℤ) := by
        have hsq : w i1 ^ 2 ≤ (Mnat : ℤ) := by nlinarith [sq_nonneg (w i0)]
        have habs_le : |w i1| ≤ |w i1| ^ 2 := by
          by_cases h0 : w i1 = 0
          · simp [h0]
          · have h1 : 1 ≤ |w i1| := Int.one_le_abs h0
            nlinarith
        rw [sq_abs] at habs_le
        linarith
      rw [abs_le] at hw0_abs hw1_abs
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hw0_abs, Finset.mem_Icc.mpr hw1_abs⟩, hq_eq⟩
    have hfiber_le_box :
        ((S.image wMap).filter fun w ↦ tag w = tag (wMap n₀)).card ≤ pairBox.card := by
      rw [← Finset.card_image_of_injOn hpair_inj]
      exact Finset.card_le_card hpair_sub
    by_cases hMnat0 : Mnat = 0
    · have hbox0 : pairBox.card ≤ 1 := by
        have hsub0 : pairBox ⊆ {(0, 0)} := by
          intro q hq
          have hq_eq : q.1 ^ 2 + q.2 ^ 2 = 0 := by
            simpa [hMnat0] using (Finset.mem_filter.mp hq).2
          simp only [Finset.mem_singleton, Prod.ext_iff]
          constructor <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
        exact (Finset.card_le_card hsub0).trans (by simp)
      have h1_le_pair : (1 : ℝ) ≤ C_pair := le_max_left _ _
      have h1_le_N : (1 : ℝ) ≤ N ^ ε := Real.one_le_rpow hN hε.le
      have hcard_le1 : (((S.image wMap).filter fun w ↦ tag w = tag (wMap n₀)).card : ℝ) ≤ 1 := by
        exact_mod_cast hfiber_le_box.trans hbox0
      nlinarith
    · have hMnat_pos : 1 ≤ Mnat := Nat.pos_of_ne_zero hMnat0
      have hbox_div : (pairBox.card : ℝ) ≤ 4 * ((Mnat.divisors.card : ℝ)) ^ 2 := by
        exact_mod_cast card_sq_add_sq_eq_le hMnat_pos
      have hdiv_rpow := hdiv_bound Mnat hMnat_pos
      have hMnat_real : (Mnat : ℝ) ≤ R * N ^ 2 := by
        have : ((Mnat : ℤ) : ℝ) ≤ R * N ^ 2 := by rw [hMnat_cast]; exact hM'_le
        simpa using this
      have hrpow_step : ((Mnat : ℝ) ^ (ε / 4)) ^ 2 ≤ R ^ (ε / 2) * N ^ ε := by
        rw [← Real.rpow_natCast ((Mnat : ℝ) ^ (ε / 4)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg Mnat)]
        have hexp : ε / 4 * (2 : ℕ) = ε / 2 := by push_cast; ring
        rw [hexp]
        calc (Mnat : ℝ) ^ (ε / 2)
            ≤ (R * N ^ 2) ^ (ε / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg Mnat) hMnat_real (by linarith)
          _ = R ^ (ε / 2) * (N ^ 2) ^ (ε / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = R ^ (ε / 2) * N ^ ε := by
              congr 1
              rw [← Real.rpow_natCast N 2, ← Real.rpow_mul (by linarith)]
              congr 1; push_cast; ring
      have hbox_bound : (pairBox.card : ℝ) ≤ C_pair * N ^ ε := by
        calc (pairBox.card : ℝ)
            ≤ 4 * ((Mnat.divisors.card : ℝ)) ^ 2 := hbox_div
          _ ≤ 4 * (Cδ * (Mnat : ℝ) ^ (ε / 4)) ^ 2 := by gcongr
          _ = 4 * Cδ ^ 2 * ((Mnat : ℝ) ^ (ε / 4)) ^ 2 := by ring
          _ ≤ 4 * Cδ ^ 2 * (R ^ (ε / 2) * N ^ ε) := by gcongr
          _ = (4 * Cδ ^ 2 * R ^ (ε / 2)) * N ^ ε := by ring
          _ ≤ C_pair * N ^ ε := by
              gcongr
              exact le_max_right _ _
      exact (Nat.cast_le.mpr hfiber_le_box).trans hbox_bound
  have hS_eq : (nlsSumCount d N a m : ℝ) = ((S.image wMap).card : ℝ) := by
    have hcard_eq : S.card = (S.image wMap).card := (Finset.card_image_of_injOn hw_inj.injOn).symm
    exact_mod_cast hcard_eq
  have hdecomp :
      ((S.image wMap).card : ℝ) ≤ (((S.image wMap).image tag).card : ℝ) * (C_pair * N ^ ε) := by
    have hsum_eq :
        (S.image wMap).card =
          ∑ p ∈ (S.image wMap).image tag, ((S.image wMap).filter fun w ↦ tag w = p).card :=
      Finset.card_eq_sum_card_image tag (S.image wMap)
    rw [hsum_eq, Nat.cast_sum]
    calc ∑ p ∈ (S.image wMap).image tag,
            (((S.image wMap).filter fun w ↦ tag w = p).card : ℝ)
        ≤ ∑ _p ∈ (S.image wMap).image tag, (C_pair * N ^ ε) := Finset.sum_le_sum hfiber_tag
      _ = (((S.image wMap).image tag).card : ℝ) * (C_pair * N ^ ε) := by simp
  have htag_card : (((S.image wMap).image tag).card : ℝ) ≤ 5 * (C_rest * N ^ (d - 2)) := by
    have hsub : ((S.image wMap).image tag).card ≤ tagSpace.card := Finset.card_le_card himg_tag
    have hprod : (tagSpace.card : ℝ) = (Mset.card : ℝ) * (restCube.card : ℝ) := by
      simp [tagSpace, Finset.card_product]
    have hM5 : (Mset.card : ℝ) ≤ 5 := by
      have : Mset.card ≤ 5 := by simp [Mset]; omega
      exact_mod_cast this
    calc (((S.image wMap).image tag).card : ℝ)
        ≤ (tagSpace.card : ℝ) := by exact_mod_cast hsub
      _ = (Mset.card : ℝ) * (restCube.card : ℝ) := hprod
      _ ≤ 5 * (C_rest * N ^ (d - 2)) :=
          mul_le_mul hM5 hrest_card (Nat.cast_nonneg _) (by norm_num)
  have hrpow_combine : N ^ (d - 2) * N ^ ε = N ^ ((d : ℝ) - 2 + ε) := by
    have hN_pos : 0 < N := by linarith
    rw [← Real.rpow_natCast N (d - 2), ← Real.rpow_add hN_pos, Nat.cast_sub hd]
    push_cast; ring_nf
  calc (nlsSumCount d N a m : ℝ)
      = ((S.image wMap).card : ℝ) := hS_eq
    _ ≤ (((S.image wMap).image tag).card : ℝ) * (C_pair * N ^ ε) := hdecomp
    _ ≤ (5 * (C_rest * N ^ (d - 2))) * (C_pair * N ^ ε) :=
          mul_le_mul_of_nonneg_right htag_card (by positivity)
    _ = (5 * C_rest * C_pair) * (N ^ (d - 2) * N ^ ε) := by ring
    _ = (5 * C_rest * C_pair) * N ^ ((d : ℝ) - 2 + ε) := by rw [hrpow_combine]

/-! ### Full Proved Theorems for Lemma 3.1 and Lemma 3.2 and Exponent Correspondence -/

/-- Complete unconditional proof of Lemma 3.1 (`\label{counting:wave}`, `\eqref{counting:eq1}`–
`\eqref{counting:eq3}`) for the nonlinear wave equation on $\mathbb{Z}^d$ under standard Lean
axioms:
1. For $d \ge 3$ and $|a| \sim A$ ($A, N \ge 1$), `waveDiffCount d N a m ≤ C * (min A N)⁻¹ * N ^ d`.
2. For $d \ge 3$ and any $a \in \mathbb{Z}^d$ ($N \ge 1$), `waveSumCount d N a m ≤ C * N ^ (d - 1)`.
3. For $d = 2$ and $|a| \sim A$ ($A, N \ge 1$), the sharp universal bound
   `waveDiffCount 2 N a m ≤ C * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2`, together with its
   $O(N^{3/2})$ consequence whenever $|a| \ge N / 2$ (and in particular $|a| \sim N$).
4. For $d = 1$ and any $a \in \mathbb{Z}^1$ ($N \ge 1$), `waveDiffCount 1 N a m ≤ C * N`. -/
theorem lemma_3_1_wave_counting :
    (∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ A N : ℝ, 1 ≤ A → 1 ≤ N →
      ∀ a : Fin d → ℤ, A / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * A →
        ∀ m : ℤ, (waveDiffCount d N a m : ℝ) ≤ C * (min A N)⁻¹ * N ^ d) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ,
      ∀ m : ℤ, (waveSumCount d N a m : ℝ) ≤ C * N ^ (d - 1)) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ A N : ℝ, 1 ≤ A → 1 ≤ N → ∀ a : Fin 2 → ℤ,
        A / 2 ≤ ‖toEuclid a‖ → ‖toEuclid a‖ ≤ 2 * A →
          ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * (min A N) ^ (-(1 : ℝ) / 2) * N ^ 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin 2 → ℤ,
        N / 2 ≤ ‖toEuclid a‖ →
          ∀ m : ℤ, (waveDiffCount 2 N a m : ℝ) ≤ C * N ^ ((3 : ℝ) / 2))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin 1 → ℤ,
      ∀ m : ℤ, (waveDiffCount 1 N a m : ℝ) ≤ C * N) :=
  ⟨fun _ hd ↦ wave_counting_diff hd,
   fun _ hd ↦ wave_counting_sum hd,
   ⟨wave_counting_diff_two_dim_general, wave_counting_diff_two_dim_of_le⟩,
   ⟨7, by norm_num, fun _ hN a m ↦ wave_counting_one_dim hN a m⟩⟩

/-- The unconditional one-dimensional wave lattice counting bound `wave_counting_one_dim`
establishes the fourth branch of Lemma 3.1 (`\label{counting:wave}`). -/
theorem waveCountingEstimate_implies_one_dim :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin 1 → ℤ,
      ∀ m : ℤ, (waveDiffCount 1 N a m : ℝ) ≤ C * N :=
  ⟨7, by norm_num, fun _ hN a m ↦ wave_counting_one_dim hN a m⟩

/-- Correspondence between the lattice counting exponents in Lemma 3.1 (`\label{counting:wave}`)
and the wave scaling exponents `waveCountExp` (in high-high-to-high interactions $A \sim N$,
Section 2.2.2) and `waveHhlCountExp` (in high-high-to-low interactions $A \sim 1$,
Section 3.1.1). -/
theorem waveCountingEstimate_matches_exponents (d : ℕ) (hd : 3 ≤ d) :
    ((d : ℝ) - 1 = waveCountExp d 2) ∧
      ((d : ℝ) = waveHhlCountExp d 2 true) ∧
      ((1 : ℝ) = waveCountExp 1 2) ∧
      ((3 / 2 : ℝ) = waveCountExp 2 2) := by
  have hd1 : d ≠ 1 := by omega
  have hd2 : d ≠ 2 := by omega
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp only [waveCountExp_def, hd1, hd2, and_false, ↓reduceIte, Nat.cast_ofNat]
    ring
  · simp [waveHhlCountExp_def]

/-- Complete unconditional proof of Lemma 3.2 (`\label{counting:nls}`, `\eqref{counting:eq4}`)
for the nonlinear Schrödinger equation on $\mathbb{Z}^d$ under standard Lean axioms, without
any size restriction on $a \in \mathbb{Z}^d$:
1. For any $d \ge 1$ and $a \in \mathbb{Z}^d \setminus \{0\}$,
   `nlsDiffCount d N a m ≤ C * N ^ (d - 1)`.
2. For $d = 1$ and any $a \in \mathbb{Z}^1$, `nlsSumCount 1 N a m ≤ 10`; and for any $d \ge 2$,
   $\varepsilon > 0$, and unrestricted $a \in \mathbb{Z}^d$,
   `nlsSumCount d N a m ≤ C * N ^ ((d : ℝ) - 2 + ε)`. -/
theorem lemma_3_2_nls_counting :
    (∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ, a ≠ 0 →
      ∀ m : ℤ, (nlsDiffCount d N a m : ℝ) ≤ C * N ^ (d - 1)) ∧
    (∀ N : ℝ, ∀ a : Fin 1 → ℤ, ∀ m : ℤ, nlsSumCount 1 N a m ≤ 10) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : Fin d → ℤ,
        ∀ m : ℤ, (nlsSumCount d N a m : ℝ) ≤ C * N ^ ((d : ℝ) - 2 + ε)) :=
  ⟨fun d ↦ ⟨3 * (7 : ℝ) ^ (d - 1), by positivity,
     fun _ hN _ ha m ↦ nls_counting_diff hN ha m⟩,
   nls_counting_sum_one_dim,
   fun _ hd _ hε ↦ nls_counting_sum_unrestricted hd hε⟩

/-- Correspondence between the lattice counting exponents in Lemma 3.2 (`\label{counting:nls}`)
and the Schrödinger scaling exponents `nlsCountExp` (Section 2.2.3) and `nlsHhlCountExp`
(Section 3.1.1). -/
theorem nlsCounting_matches_exponents (d : ℕ) :
    ((d : ℝ) + ((d : ℝ) - 2) = nlsCountExp d 2) ∧
      ((d : ℝ) - 1 = nlsHhlCountExp d 2 true) ∧
      ((d : ℝ) - 2 = nlsHhlCountExp d 2 false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [nlsCountExp_def, Nat.cast_ofNat]; ring
  · simp [nlsHhlCountExp_def]
  · simp only [nlsHhlCountExp_def, Bool.false_eq_true, and_false, ↓reduceIte, Nat.cast_ofNat]; ring

end Papers.arxiv_2308_08411

end
