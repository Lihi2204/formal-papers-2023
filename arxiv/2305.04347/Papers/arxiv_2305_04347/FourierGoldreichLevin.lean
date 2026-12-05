module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Devroye, A. Mulgund, R. Shekhar, Gy.
   Turán, M. Žefran, Y. Zhou, "Interpreting Training Aspects of Deep-Learned Error-Correcting
   Codes", arXiv:2305.04347 (v1), https://arxiv.org/abs/2305.04347. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.GoldreichLevin

/-!
# Walsh–Fourier Analysis, Goldreich–Levin Recovery, and Exact TurboAE Spectra

Walsh–Fourier representations of Boolean and pseudo-Boolean constituent encoders on
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, best affine / signed-parity approximation in
Hamming distance, polynomial-time Goldreich–Levin heavy-Fourier recovery and prefix-bucket
identities, uniqueness of Fourier coefficients exceeding $1/2$, Parseval unit-power
parameterization and flat-spectrum bent functions, exact Fourier spectra, best affine
approximations, and Goldreich–Levin threshold recovery for all three window-$5$ TurboAE-binary
constituent blocks, and ambient length-$n$ / length-$100$ sliding-window junta recovery without
prior support knowledge. This module depends only on standard Lean axioms.

## Main declarations

- `boolToSign`, `eq_fourierCoeff_of_walsh_sum`, `unique_walsh_fourier_representation`,
  `signedParity`, `isBoolValued_signedParity`, `cubeDisagreeProb_signedParity`,
  `min_cubeDisagreeProb_signedParity`, `min_cubeDisagreeProb_signedParity_le_iff`: $\pm 1$ bit
  encoding, unique Walsh–Fourier expansion, and equivalence between minimum affine Hamming
  disagreement and maximum $|\widehat{f}(S)|$.
- `goldreich_levin_heavy_fourier`, `goldreich_levin_exact_list_of_spectral_gap`,
  `gl_prefix_bucket_recursion`, `gl_prefix_bucket_twoCopy_estimator`,
  `abs_fourierCoeff_add_le_one_of_ne`, `at_most_one_fourierCoeff_gt_half`: Goldreich–Levin
  polynomial-time and query-bounded list recovery, exact support recovery across spectral gaps,
  prefix-bucket splitting and two-copy estimator identities, and uniqueness above $1/2$.
- `walshParamFun`, `avg_power_eq_sum_fourierCoeff_sq`, `unit_avg_power_iff_sum_fourierCoeff_sq`,
  `bentFourBool`, `bentFour`, `abs_fourierCoeff_bentFour`, `bentFive`,
  `abs_fourierCoeff_bentFive`, `bentFive_ne_signedParity`: Parseval unit-power parameterization
  and $4$- and $5$-variable bent functions $x_1 x_2 \oplus x_3 x_4$.
- `turboAEBlock1Bool`, `turboAEBlock1`, `turboAEBlock2Bool`, `turboAEBlock2`,
  `turboAEBlock3Bool`, `turboAEBlock3`, `fourierCoeff_turboAEBlock1`,
  `cubeDisagreeProb_turboAEBlock1_best`, `goldreich_levin_turboAEBlock1`,
  `fourierCoeff_turboAEBlock2`, `cubeDisagreeProb_turboAEBlock2_best`,
  `goldreich_levin_turboAEBlock2`, `fourierCoeff_turboAEBlock3`,
  `turboAEBlock3_best_affine_iff`, `goldreich_levin_turboAEBlock3`: exact spectra, best affine
  approximations, and Goldreich–Levin recovery at $\gamma_1 = 4/5$, $\gamma_2 = 9/10$, and
  $\gamma_3 = 9/20$.
- `embedWindow`, `fourierCoeff_embedWindow`, `interiorWindow100`,
  `goldreich_levin_embedWindow_turboAEBlocks`,
  `goldreich_levin_interiorWindow100_turboAEBlocks`: window-junta embedding into $\mathrm{Fin}\,n$
  (and $\mathrm{Fin}\,100$ non-boundary coordinates) and exact Goldreich–Levin support recovery on
  all $n$ inputs without prior window knowledge.

## Source correspondence

- `ISIT2023-arxiv.tex` (`arXiv:2305.04347v1`):
  - Section III, lines 402–404: `boolToSign`, `eq_fourierCoeff_of_walsh_sum`,
    `unique_walsh_fourier_representation`, `signedParity`, `isBoolValued_signedParity`,
    `cubeDisagreeProb_signedParity`, `min_cubeDisagreeProb_signedParity`,
    `min_cubeDisagreeProb_signedParity_le_iff`.
  - Section III `\label{th:gl}` (Theorem 1, lines 419–423), Appendix B `\label{gl}` (Algorithm 1,
    lines 506, 1210–1228), and Footnote 1 (line 1240): `goldreich_levin_heavy_fourier`,
    `goldreich_levin_exact_list_of_spectral_gap`, `gl_prefix_bucket_recursion`,
    `gl_prefix_bucket_twoCopy_estimator`, `abs_fourierCoeff_add_le_one_of_ne`,
    `at_most_one_fourierCoeff_gt_half`.
  - Section III line 425 and Section IV-B lines 624–635, 677: `walshParamFun`,
    `fourierCoeff_walshParamFun`, `avg_power_eq_sum_fourierCoeff_sq`,
    `unit_avg_power_iff_sum_fourierCoeff_sq`, `bentFourBool`, `bentFour`,
    `isBoolValued_bentFour`, `abs_fourierCoeff_bentFour`,
    `abs_fourierCoeff_bentFour_eq_two_rpow`, `bentFive`, `isBoolValued_bentFive`,
    `abs_fourierCoeff_bentFive`, `bentFive_ne_signedParity`.
  - Section III lines 433–438, `\label{table:gltable}` (Fig. 2, lines 535–540,
    `ISIT_2023/gl_table.pdf`), Appendix A `\label{table:bestLinearApprox}` (Table I,
    lines 1121–1145), `\label{table:exact}` (Table II, lines 1148–1168), and Appendix B line 1243:
    `turboAEBlock1Bool`, `turboAEBlock1`, `turboAEBlock1Coeff`, `fourierCoeff_turboAEBlock1`,
    `fourierCoeff_turboAEBlock1_univ`, `abs_fourierCoeff_turboAEBlock1_le_of_ne_univ`,
    `cubeDisagreeProb_turboAEBlock1_best`, `cubeDisagreeProb_turboAEBlock1_strict_min`,
    `goldreich_levin_turboAEBlock1`, `turboAEBlock2Bool`, `turboAEBlock2`,
    `fourierCoeff_turboAEBlock2`, `cubeDisagreeProb_turboAEBlock2_best`,
    `cubeDisagreeProb_turboAEBlock2_strict_min`, `goldreich_levin_turboAEBlock2`,
    `turboAEBlock3Bool`, `turboAEBlock3`, `fourierCoeff_turboAEBlock3`,
    `card_turboAEBlock3_abs_fourierCoeff_eq_half`, `turboAEBlock3_best_affine_iff`,
    `goldreich_levin_turboAEBlock3`, `embedWindow`, `fourierCoeff_embedWindow`,
    `interiorWindow100`, `goldreich_levin_embedWindow_turboAEBlocks`,
    `goldreich_levin_interiorWindow100_turboAEBlocks`.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_04347

open scoped BigOperators BooleanFunction ENNReal
open BooleanFunction MeasureTheory

/-! ### Sign Encoding, Unique Walsh–Fourier Expansion, and Signed Parity Approximation -/

/-- Multiplicative $\pm 1$ encoding of Boolean bits (`false` $\mapsto +1$, `true` $\mapsto -1$). -/
def boolToSign (b : Bool) : ℝ := CommunicationComplexity.boolSign b

lemma boolToSign_def (b : Bool) : boolToSign b = CommunicationComplexity.boolSign b := by rfl

@[simp] lemma boolToSign_false : boolToSign false = 1 := CommunicationComplexity.boolSign_false
@[simp] lemma boolToSign_true : boolToSign true = -1 := CommunicationComplexity.boolSign_true
@[simp] lemma boolToSign_not (b : Bool) : boolToSign (!b) = -boolToSign b :=
  CommunicationComplexity.boolSign_not b
@[simp] lemma boolToSign_xor (a b : Bool) : boolToSign (a ^^ b) = boolToSign a * boolToSign b := by
  cases a <;> cases b <;> simp [boolToSign_def]
@[simp] lemma boolToSign_mul_self (b : Bool) : boolToSign b * boolToSign b = 1 :=
  CommunicationComplexity.boolSign_mul_self b
@[simp] lemma boolToSign_sq (b : Bool) : boolToSign b ^ 2 = 1 :=
  CommunicationComplexity.boolSign_sq b
@[simp] lemma abs_boolToSign (b : Bool) : |boolToSign b| = 1 :=
  CommunicationComplexity.abs_boolSign b

/-- Multilinear polynomial expansion of Boolean conjunction under `boolToSign`. -/
theorem boolToSign_and (a b : Bool) :
    boolToSign (a && b) = (1 + boolToSign a + boolToSign b - boolToSign a * boolToSign b) / 2 := by
  cases a <;> cases b <;> norm_num

/-- Composing any Boolean function with `boolToSign` yields a $\{+1, -1\}$-valued function. -/
theorem isBoolValued_boolToSign_comp {ι : Type*} (g : (ι → Bool) → Bool) :
    IsBoolValued (fun x ↦ boolToSign (g x)) := fun x ↦ by
  dsimp only; rw [boolToSign_def]; exact CommunicationComplexity.boolSign_eq_one_or_neg_one (g x)

/-- Uniqueness of Walsh–Fourier coefficients: if $f(x) = \sum_{S} c(S)\,\chi_S(x)$ holds for all
$x \in \mathrm{Fin}\,n \to \mathrm{Bool}$, then $c(S) = \widehat{f}(S)$ for every $S$. -/
theorem eq_fourierCoeff_of_walsh_sum {n : ℕ} {f : (Fin n → Bool) → ℝ} {c : Finset (Fin n) → ℝ}
    (h : ∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), c S * walshChar S x) :
    ∀ S : Finset (Fin n), c S = fourierCoeff f S := fun S ↦ by
  rw [funext h, fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
    (fun hm ↦ absurd (Finset.mem_univ S) hm)]
  simp

/-- Every pseudo-Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ admits a
unique expansion in the Walsh character basis $\{\chi_S : S \subseteq \mathrm{Fin}\,n\}$. -/
theorem unique_walsh_fourier_representation (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x) ∧
    (∀ c : Finset (Fin n) → ℝ,
      (∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), c S * walshChar S x) →
        c = fourierCoeff f) :=
  ⟨fourier_inversion f, fun _ hc ↦ funext (eq_fourierCoeff_of_walsh_sum hc)⟩

/-- Signed parity (affine Boolean) function $\mathrm{sgn} \cdot \chi_S(x)$, encoding the
$\mathbb{F}_2$-affine function $\mathrm{sgn} \oplus \bigoplus_{i \in S} x_i$ in $\{+1, -1\}$. -/
def signedParity {n : ℕ} (sgn : Bool) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  boolToSign sgn * walshChar S x

lemma signedParity_def {n : ℕ} (sgn : Bool) (S : Finset (Fin n)) (x : Fin n → Bool) :
    signedParity sgn S x = boolToSign sgn * walshChar S x := by rfl

@[simp] lemma signedParity_false {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    signedParity false S x = walshChar S x := by simp [signedParity_def]

@[simp] lemma signedParity_true {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    signedParity true S x = -walshChar S x := by simp [signedParity_def]

/-- Every signed parity function takes values in $\{+1, -1\}$. -/
theorem isBoolValued_signedParity {n : ℕ} (sgn : Bool) (S : Finset (Fin n)) :
    IsBoolValued (signedParity sgn S) := by
  cases sgn
  · simpa only [funext (signedParity_false S)] using isBoolValued_walshChar S
  · intro x; rw [signedParity_true]
    rcases walshChar_eq_one_or_neg_one S x with h | h <;>
      [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

/-- Walsh–Fourier spectrum of `signedParity sgn S`, supported on the single subset $S$. -/
theorem fourierCoeff_signedParity {n : ℕ} (sgn : Bool) (S T : Finset (Fin n)) :
    fourierCoeff (signedParity sgn S) T = if S = T then boolToSign sgn else 0 := by
  rw [funext (signedParity_def sgn S), fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs <;> ring

/-- Normalized Hamming disagreement between a Boolean-valued $f$ and `signedParity sgn S`. -/
theorem cubeDisagreeProb_signedParity {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (sgn : Bool) (S : Finset (Fin n)) :
    cubeDisagreeProb f (signedParity sgn S) = (1 - boolToSign sgn * fourierCoeff f S) / 2 := by
  rw [hf.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner (isBoolValued_signedParity sgn S),
    funext (signedParity_def sgn S), cubeInner_smul_right, ← fourierCoeff_def]

/-- Minimizing Hamming disagreement over the two signs on $S$ yields
$(1 - |\widehat{f}(S)|) / 2$. -/
theorem min_cubeDisagreeProb_signedParity {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (S : Finset (Fin n)) :
    min (cubeDisagreeProb f (signedParity false S))
      (cubeDisagreeProb f (signedParity true S)) = (1 - |fourierCoeff f S|) / 2 := by
  rw [cubeDisagreeProb_signedParity hf, cubeDisagreeProb_signedParity hf,
    boolToSign_false, boolToSign_true, one_mul, neg_one_mul]
  rcases le_total 0 (fourierCoeff f S) with hnn | hnp
  · rw [abs_of_nonneg hnn, min_eq_left (by linarith)]
  · rw [abs_of_nonpos hnp, min_eq_right (by linarith)]

/-- Lower bound $(1 - |\widehat{f}(S)|) / 2 \le
\Pr[f \ne \mathrm{signedParity}\,\mathrm{sgn}\,S]$. -/
theorem one_sub_abs_fourierCoeff_div_two_le_cubeDisagreeProb {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (sgn : Bool) (S : Finset (Fin n)) :
    (1 - |fourierCoeff f S|) / 2 ≤ cubeDisagreeProb f (signedParity sgn S) := by
  rw [← min_cubeDisagreeProb_signedParity hf S]
  cases sgn <;> [exact min_le_left _ _; exact min_le_right _ _]

/-- Subset $S$ achieves at least as good an affine Hamming approximation as $T$ if and only if
$|\widehat{f}(T)| \le |\widehat{f}(S)|$. -/
theorem min_cubeDisagreeProb_signedParity_le_iff {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) (S T : Finset (Fin n)) :
    min (cubeDisagreeProb f (signedParity false S))
        (cubeDisagreeProb f (signedParity true S)) ≤
      min (cubeDisagreeProb f (signedParity false T))
        (cubeDisagreeProb f (signedParity true T)) ↔
      |fourierCoeff f T| ≤ |fourierCoeff f S| := by
  rw [min_cubeDisagreeProb_signedParity hf S, min_cubeDisagreeProb_signedParity hf T]
  constructor <;> intro h <;> linarith

/-! ### Goldreich–Levin Heavy-Fourier Recovery, Prefix Buckets, and Uniqueness Above $1/2$ -/

/-- Goldreich–Levin heavy-Fourier recovery: `goldreichLevinProbAlg n` runs in strict polynomial
time in $n + \lceil 1 / \gamma \rceil + \lceil \log(1 / \delta) \rceil$, makes polynomially
bounded queries, and for Boolean-valued $f$ and $\gamma, \delta > 0$ outputs with probability
$\ge 1 - \delta$ a list $L$ containing all $\gamma$-heavy subsets, only $(\gamma / 2)$-heavy
subsets, with $|L| \le 4 / \gamma^2$. -/
theorem goldreich_levin_heavy_fourier (n : ℕ) {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Computability.RunsInStrictPolyTime
      (fun x : ((Fin n → Bool) → ℝ) × ℝ × ℝ ↦
        n + Nat.ceil (1 / x.2.1) + Nat.ceil (Real.log (1 / x.2.2)))
      (goldreichLevinProbAlg n) ∧
    (∀ tape : ℕ → (Fin n → Bool),
      let cγ := Nat.ceil (1 / γ)
      let cδ := Nat.ceil (Real.log (1 / δ))
      (goldreichLevinOracleAlg n γ δ tape).queries f ≤
        16 * n * cγ ^ 2 * (32 * cγ ^ 4 * (16 * n * cγ ^ 2 + 2 + cδ) + 1)) ∧
    ENNReal.ofReal (1 - δ) ≤
      glTapeMeasure n {tape |
        let L := (goldreichLevinOracleAlg n γ δ tape).run f
        (∀ S : Finset (Fin n), γ ≤ |fourierCoeff f S| → S ∈ L) ∧
        (∀ S ∈ L, γ / 2 ≤ |fourierCoeff f S|) ∧
        ((L.card : ℝ) ≤ 4 / γ ^ 2)} :=
  ⟨goldreichLevinProbAlg_runsInStrictPolyTime n,
    fun tape ↦ goldreichLevinOracleAlg_queries_le n γ δ tape f,
    (goldreichLevin_spec n hf hγ hδ).2⟩

/-- Exact support recovery under a spectral gap: if every $S \in H$ satisfies
$|\widehat{f}(S)| \ge \gamma$ and every $S \notin H$ satisfies $|\widehat{f}(S)| < \gamma / 2$,
Goldreich–Levin outputs $L = H$ with probability at least $1 - \delta$. -/
theorem goldreich_levin_exact_list_of_spectral_gap {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) {H : Finset (Finset (Fin n))} {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hheavy : ∀ S ∈ H, γ ≤ |fourierCoeff f S|) (hlight : ∀ S ∉ H, |fourierCoeff f S| < γ / 2) :
    ENNReal.ofReal (1 - δ) ≤
      glTapeMeasure n {tape | (goldreichLevinOracleAlg n γ δ tape).run f = H} := by
  refine ((goldreichLevin_spec n hf hγ hδ).2).trans
    (measure_mono fun tape ⟨hcomp, hsound, _⟩ ↦ ?_)
  ext S; refine ⟨fun hSL ↦ ?_, fun hSH ↦ hcomp S (hheavy S hSH)⟩
  by_contra hnotH; exact not_lt_of_ge (hsound S hSL) (hlight S hnotH)

/-- Prefix-bucket tree identities for Boolean-valued $f$: root weight $1$, binary bucket splitting
$W_k(f, U) = W_{k+1}(f, U_0) + W_{k+1}(f, U_1)$, and leaf identity
$W_n(f, S) = \widehat{f}(S)^2$. -/
theorem gl_prefix_bucket_recursion (n : ℕ) {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    prefixBucketWeight n f 0 (Nat.zero_le n) ∅ = 1 ∧
    (∀ (k : ℕ) (hk : k + 1 ≤ n) (U : Finset (Fin k)),
      prefixBucketWeight n f k (Nat.le_of_succ_le hk) U =
        prefixBucketWeight n f (k + 1) hk (extendPrefix0 k U) +
          prefixBucketWeight n f (k + 1) hk (extendPrefix1 k U)) ∧
    (∀ S : Finset (Fin n), prefixBucketWeight n f n le_rfl S = fourierCoeff f S ^ 2) :=
  ⟨(prefixBucketWeight_zero n f (Nat.zero_le n) ∅).trans hf.cubeExpect_sq,
    fun k hk U ↦ prefixBucketWeight_split n k hk f U, prefixBucketWeight_self n f le_rfl⟩

/-- Two-copy expectation estimator identity for prefix-bucket Fourier weights $W_k(f, U)$, with
unit-square $\{+1, -1\}$ samples for Boolean-valued $f$. -/
theorem gl_prefix_bucket_twoCopy_estimator (n k : ℕ) (hk : k ≤ n)
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) (U : Finset (Fin k)) :
    prefixBucketWeight n f k hk U =
      cubeExpect (fun ω : Fin k → Bool ↦
        cubeExpect (fun ω' : Fin k → Bool ↦
          cubeExpect (fun z : Fin (n - k) → Bool ↦
            f (prefixJoin n k hk ω z) * walshChar U ω *
              f (prefixJoin n k hk ω' z) * walshChar U ω'))) ∧
    (∀ (ω ω' : Fin k → Bool) (z : Fin (n - k) → Bool),
      (f (prefixJoin n k hk ω z) * walshChar U ω *
        f (prefixJoin n k hk ω' z) * walshChar U ω') ^ 2 = 1) := by
  refine ⟨prefixBucketWeight_eq_cubeExpect_twoCopy n k hk f U, fun ω ω' z ↦ ?_⟩
  calc (f (prefixJoin n k hk ω z) * walshChar U ω *
          f (prefixJoin n k hk ω' z) * walshChar U ω') ^ 2
      = f (prefixJoin n k hk ω z) ^ 2 * walshChar U ω ^ 2 *
          f (prefixJoin n k hk ω' z) ^ 2 * walshChar U ω' ^ 2 := by ring
    _ = 1 := by simp [hf.sq_eq_one]

/-- Pairwise Fourier magnitude bound for Boolean-valued functions: for distinct subsets
$S_1 \ne S_2$, $|\widehat{f}(S_1)| + |\widehat{f}(S_2)| \le 1$. -/
theorem abs_fourierCoeff_add_le_one_of_ne {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) {S₁ S₂ : Finset (Fin n)} (hne : S₁ ≠ S₂) :
    |fourierCoeff f S₁| + |fourierCoeff f S₂| ≤ 1 := by
  let s₁ : Bool := decide (fourierCoeff f S₁ < 0)
  let s₂ : Bool := decide (fourierCoeff f S₂ < 0)
  have hd : ∀ (S : Finset (Fin n)),
      cubeDisagreeProb f (signedParity (decide (fourierCoeff f S < 0)) S) =
        (1 - |fourierCoeff f S|) / 2 := fun S ↦ by
    rw [cubeDisagreeProb_signedParity hf]
    by_cases hlt : fourierCoeff f S < 0
    · simp only [hlt, decide_true, boolToSign_true, abs_of_neg hlt]; ring
    · simp only [hlt, decide_false, boolToSign_false, abs_of_nonneg (not_lt.mp hlt), one_mul]
  have horth : cubeInner (signedParity s₁ S₁) (signedParity s₂ S₂) = 0 := by
    rw [funext (signedParity_def s₁ S₁), funext (signedParity_def s₂ S₂),
      cubeInner_smul_left, cubeInner_smul_right, cubeInner_walshChar, ite_eq_right hne,
      mul_zero, mul_zero]
  have hd₁₂ : cubeDisagreeProb (signedParity s₁ S₁) (signedParity s₂ S₂) = 1 / 2 := by
    rw [(isBoolValued_signedParity s₁ S₁).cubeDisagreeProb_eq_half_sub_half_mul_cubeInner
      (isBoolValued_signedParity s₂ S₂), horth]; norm_num
  have htri := cubeDisagreeProb_triangle (signedParity s₁ S₁) f (signedParity s₂ S₂)
  rw [cubeDisagreeProb_comm (signedParity s₁ S₁) f, hd₁₂, hd S₁, hd S₂] at htri
  linarith

/-- Any Boolean-valued function on $\mathrm{Fin}\,n \to \mathrm{Bool}$ has at most one subset $S$
with $|\widehat{f}(S)| > 1 / 2$. -/
theorem at_most_one_fourierCoeff_gt_half (n : ℕ) {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) :
    (∀ S₁ S₂ : Finset (Fin n),
      (1 / 2 : ℝ) < |fourierCoeff f S₁| → (1 / 2 : ℝ) < |fourierCoeff f S₂| → S₁ = S₂) ∧
    (Finset.univ.filter (fun S : Finset (Fin n) ↦ (1 / 2 : ℝ) < |fourierCoeff f S|)).card ≤ 1 :=
  ⟨fun _ _ h₁ h₂ ↦ eq_of_half_lt_abs_fourierCoeff hf h₁ h₂,
    card_filter_half_lt_abs_fourierCoeff_le_one hf⟩

/-! ### Parseval Power Parameterization and $4$- / $5$-Variable Bent Constituents -/

/-- Pseudo-Boolean constituent $f_\Theta(x) := \sum_{S} \Theta(S)\,\chi_S(x)$ parameterized by its
Walsh–Fourier coefficient vector $\Theta$. -/
def walshParamFun {n : ℕ} (Θ : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), Θ S * walshChar S x

lemma walshParamFun_def {n : ℕ} (Θ : Finset (Fin n) → ℝ) (x : Fin n → Bool) :
    walshParamFun Θ x = ∑ S : Finset (Fin n), Θ S * walshChar S x := by rfl

/-- Walsh–Fourier coefficients of `walshParamFun Θ` recover $\Theta$. -/
@[simp]
theorem fourierCoeff_walshParamFun {n : ℕ} (Θ : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (walshParamFun Θ) S = Θ S :=
  (eq_fourierCoeff_of_walsh_sum (fun x ↦ walshParamFun_def Θ x) S).symm

/-- Parseval average-power identity $\mathbb{E}_x[f(x)^2] = \sum_{S} \widehat{f}(S)^2$ and
$\mathbb{E}_x[f_\Theta(x)^2] = \sum_S \Theta(S)^2$. -/
theorem avg_power_eq_sum_fourierCoeff_sq {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (Θ : Finset (Fin n) → ℝ) :
    cubeExpect (fun x ↦ f x ^ 2) = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 ∧
    cubeExpect (fun x ↦ walshParamFun Θ x ^ 2) = ∑ S : Finset (Fin n), Θ S ^ 2 := by
  refine ⟨parseval f, ?_⟩
  rw [parseval]; simp_rw [fourierCoeff_walshParamFun]

/-- Unit average output power $\mathbb{E}_x[f(x)^2] = 1$ holds if and only if
$\sum_{S \subseteq \mathrm{Fin}\,n} \widehat{f}(S)^2 = 1$. -/
theorem unit_avg_power_iff_sum_fourierCoeff_sq {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    cubeExpect (fun x ↦ f x ^ 2) = 1 ↔ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = 1 := by
  rw [parseval]

private lemma sum_fintype_eq {α M : Type*} {inst₁ inst₂ : Fintype α} [AddCommMonoid M]
    (f : α → M) : (@Finset.univ α inst₁).sum f = (@Finset.univ α inst₂).sum f := by
  cases Subsingleton.elim inst₁ inst₂; rfl

private lemma cubeExpect_fin_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    cubeExpect g = (∑ x : Fin n → Bool, g x) / (2 : ℝ) ^ n := by
  rw [cubeExpect_def, Fintype.card_fin]; congr 1; exact sum_fintype_eq g

private lemma walshChar_eq_prod_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = ∏ i : Fin n, (if i ∈ S then boolToSign (x i) else 1) := by
  rw [walshChar_def]; simp_rw [← boolToSign_def]
  rw [Finset.prod_ite_mem Finset.univ S (fun i ↦ boolToSign (x i)), Finset.univ_inter]

private lemma walshChar_fin5 (S : Finset (Fin 5)) (u : Fin 5 → Bool) :
    walshChar S u =
      (if (0 : Fin 5) ∈ S then boolToSign (u 0) else 1) *
      (if (1 : Fin 5) ∈ S then boolToSign (u 1) else 1) *
      (if (2 : Fin 5) ∈ S then boolToSign (u 2) else 1) *
      (if (3 : Fin 5) ∈ S then boolToSign (u 3) else 1) *
      (if (4 : Fin 5) ∈ S then boolToSign (u 4) else 1) := by
  rw [walshChar_eq_prod_ite, Fin.prod_univ_five]

private def fin4PairEquiv : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 4 → Bool) where
  toFun pq := ![pq.1.1, pq.1.2, pq.2.1, pq.2.2]
  invFun x := ((x 0, x 1), (x 2, x 3))
  left_inv pq := by rcases pq with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

private lemma sum_bool_pair_and (c0 c1 : Bool) :
    (∑ p : Bool × Bool, boolToSign (p.1 && p.2) *
      (if c0 then boolToSign p.1 else 1) * (if c1 then boolToSign p.2 else 1)) =
      if c0 && c1 then -2 else 2 := by
  rw [Fintype.sum_prod_type]; cases c0 <;> cases c1 <;> simp <;> norm_num

/-- Four-variable Boolean bent function $x_0 x_1 \oplus x_2 x_3$ on $\mathrm{Fin}\,4 \to
\mathrm{Bool}$ ($x_1 x_2 \oplus x_3 x_4$ in $1$-indexed coordinates). -/
def bentFourBool (x : Fin 4 → Bool) : Bool := (x 0 && x 1) ^^ (x 2 && x 3)

lemma bentFourBool_def (x : Fin 4 → Bool) : bentFourBool x = ((x 0 && x 1) ^^ (x 2 && x 3)) := by
  rfl

/-- $\{+1, -1\}$-encoding of the $4$-variable bent function $x_0 x_1 \oplus x_2 x_3$. -/
def bentFour (x : Fin 4 → Bool) : ℝ := boolToSign (bentFourBool x)

lemma bentFour_def (x : Fin 4 → Bool) : bentFour x = boolToSign (bentFourBool x) := by rfl

/-- `bentFour` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_bentFour : IsBoolValued bentFour := isBoolValued_boolToSign_comp bentFourBool

/-- Every Walsh–Fourier coefficient of `bentFour` has magnitude $1 / 4$. -/
theorem abs_fourierCoeff_bentFour (S : Finset (Fin 4)) : |fourierCoeff bentFour S| = 1 / 4 := by
  have hsum : (∑ x : Fin 4 → Bool, bentFour x * walshChar S x) =
      (if decide ((0 : Fin 4) ∈ S) && decide ((1 : Fin 4) ∈ S) then -2 else 2) *
        (if decide ((2 : Fin 4) ∈ S) && decide ((3 : Fin 4) ∈ S) then -2 else 2) := by
    rw [← Fintype.sum_equiv fin4PairEquiv _ (fun x ↦ bentFour x * walshChar S x) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hpt : ∀ p q : Bool × Bool,
        bentFour (fin4PairEquiv (p, q)) * walshChar S (fin4PairEquiv (p, q)) =
          (boolToSign (p.1 && p.2) * (if decide ((0 : Fin 4) ∈ S) then boolToSign p.1 else 1) *
              (if decide ((1 : Fin 4) ∈ S) then boolToSign p.2 else 1)) *
            (boolToSign (q.1 && q.2) * (if decide ((2 : Fin 4) ∈ S) then boolToSign q.1 else 1) *
              (if decide ((3 : Fin 4) ∈ S) then boolToSign q.2 else 1)) := fun p q ↦ by
      rw [bentFour_def, bentFourBool_def, walshChar_eq_prod_ite, Fin.prod_univ_four]
      simp only [show fin4PairEquiv (p, q) 0 = p.1 from rfl,
        show fin4PairEquiv (p, q) 1 = p.2 from rfl, show fin4PairEquiv (p, q) 2 = q.1 from rfl,
        show fin4PairEquiv (p, q) 3 = q.2 from rfl, boolToSign_xor, decide_eq_true_eq]
      ring
    simp_rw [hpt, ← Finset.sum_mul_sum]; rw [sum_bool_pair_and, sum_bool_pair_and]
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_fin_eq_sum, hsum]; split_ifs <;> norm_num

/-- Flat-spectrum scaling of `bentFour` matching $2^{-n/2}$ at $n = 4$. -/
theorem abs_fourierCoeff_bentFour_eq_two_rpow (S : Finset (Fin 4)) :
    |fourierCoeff bentFour S| = (2 : ℝ) ^ (-(4 : ℝ) / 2) := by
  rw [abs_fourierCoeff_bentFour, show (-(4 : ℝ) / 2) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
  norm_num

/-- Five-variable bent constituent `bentFive` embedding $x_0 x_1 \oplus x_2 x_3$ on
$\mathrm{Fin}\,5 \to \mathrm{Bool}$. -/
def bentFive (x : Fin 5 → Bool) : ℝ := boolToSign ((x 0 && x 1) ^^ (x 2 && x 3))

lemma bentFive_def (x : Fin 5 → Bool) :
    bentFive x = boolToSign ((x 0 && x 1) ^^ (x 2 && x 3)) := by rfl

/-- `bentFive` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_bentFive : IsBoolValued bentFive :=
  isBoolValued_boolToSign_comp (fun x : Fin 5 → Bool ↦ (x 0 && x 1) ^^ (x 2 && x 3))

private def fin5BentEquiv : (((Bool × Bool) × (Bool × Bool)) × Bool) ≃ (Fin 5 → Bool) where
  toFun pqr := ![pqr.1.1.1, pqr.1.1.2, pqr.1.2.1, pqr.1.2.2, pqr.2]
  invFun x := (((x 0, x 1), (x 2, x 3)), x 4)
  left_inv pqr := by rcases pqr with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, b4⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Exact Walsh–Fourier magnitude spectrum of `bentFive`: $0$ if $4 \in S$, and $1 / 4$
otherwise. -/
theorem abs_fourierCoeff_bentFive (S : Finset (Fin 5)) :
    |fourierCoeff bentFive S| = if (4 : Fin 5) ∈ S then 0 else 1 / 4 := by
  have hsum : (∑ x : Fin 5 → Bool, bentFive x * walshChar S x) =
      ((if decide ((0 : Fin 5) ∈ S) && decide ((1 : Fin 5) ∈ S) then -2 else 2) *
        (if decide ((2 : Fin 5) ∈ S) && decide ((3 : Fin 5) ∈ S) then -2 else 2)) *
        (if (4 : Fin 5) ∈ S then 0 else 2) := by
    rw [← Fintype.sum_equiv fin5BentEquiv _ (fun x ↦ bentFive x * walshChar S x) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    conv_lhs => arg 2; ext pq; rw [Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
    have hsplit : ∀ b4 : Bool,
        (∑ pq : (Bool × Bool) × (Bool × Bool),
          bentFive (fin5BentEquiv (pq, b4)) * walshChar S (fin5BentEquiv (pq, b4))) =
        ((if decide ((0 : Fin 5) ∈ S) && decide ((1 : Fin 5) ∈ S) then -2 else 2) *
          (if decide ((2 : Fin 5) ∈ S) && decide ((3 : Fin 5) ∈ S) then -2 else 2)) *
          (if (4 : Fin 5) ∈ S then boolToSign b4 else 1) := fun b4 ↦ by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ p q : Bool × Bool,
          bentFive (fin5BentEquiv ((p, q), b4)) * walshChar S (fin5BentEquiv ((p, q), b4)) =
            ((boolToSign (p.1 && p.2) * (if decide ((0 : Fin 5) ∈ S) then boolToSign p.1 else 1) *
                (if decide ((1 : Fin 5) ∈ S) then boolToSign p.2 else 1)) *
              (boolToSign (q.1 && q.2) *
                (if decide ((2 : Fin 5) ∈ S) then boolToSign q.1 else 1) *
                (if decide ((3 : Fin 5) ∈ S) then boolToSign q.2 else 1))) *
              (if (4 : Fin 5) ∈ S then boolToSign b4 else 1) := fun p q ↦ by
        rw [bentFive_def, walshChar_fin5]
        simp only [show fin5BentEquiv ((p, q), b4) 0 = p.1 from rfl,
          show fin5BentEquiv ((p, q), b4) 1 = p.2 from rfl,
          show fin5BentEquiv ((p, q), b4) 2 = q.1 from rfl,
          show fin5BentEquiv ((p, q), b4) 3 = q.2 from rfl,
          show fin5BentEquiv ((p, q), b4) 4 = b4 from rfl, boolToSign_xor, decide_eq_true_eq]
        ring
      simp_rw [hpt, ← Finset.sum_mul]; congr 1
      rw [← Finset.sum_mul_sum, sum_bool_pair_and, sum_bool_pair_and]
    rw [hsplit true, hsplit false, boolToSign_true, boolToSign_false]
    by_cases h4 : (4 : Fin 5) ∈ S <;> simp only [h4, ↓reduceIte] <;> ring
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_fin_eq_sum, hsum]
  by_cases h4 : (4 : Fin 5) ∈ S
  · simp [h4]
  · simp only [h4, ↓reduceIte]; split_ifs <;> norm_num

/-- `bentFive` is distinct from every signed parity function on
$\mathrm{Fin}\,5 \to \mathrm{Bool}$. -/
theorem bentFive_ne_signedParity (sgn : Bool) (S : Finset (Fin 5)) :
    bentFive ≠ signedParity sgn S := fun h ↦ by
  have h1 : |fourierCoeff bentFive S| = 1 := by
    rw [h, fourierCoeff_signedParity, ite_eq_left rfl, abs_boolToSign]
  rw [abs_fourierCoeff_bentFive] at h1; split_ifs at h1 <;> norm_num at h1

/-! ### Exact Window-$5$ TurboAE-Binary Constituents, Best Affine Approximations & GL Thresholds -/

/-- Exact Boolean expression for TurboAE-binary Block 1 on $(u_0, u_1, u_2, u_3, u_4)$:
$1 \oplus u_1 \oplus \bar{u}_2 \oplus u_3 \oplus \bar{u}_4 \oplus u_5 \oplus
\bar{u}_2 u_3 \bar{u}_4 \oplus u_1 \bar{u}_2 u_3 \bar{u}_4 u_5$. -/
def turboAEBlock1Bool (u : Fin 5 → Bool) : Bool :=
  true ^^ u 0 ^^ (!u 1) ^^ u 2 ^^ (!u 3) ^^ u 4 ^^
    ((!u 1) && u 2 && (!u 3)) ^^ (u 0 && (!u 1) && u 2 && (!u 3) && u 4)

lemma turboAEBlock1Bool_def (u : Fin 5 → Bool) :
    turboAEBlock1Bool u = (true ^^ u 0 ^^ (!u 1) ^^ u 2 ^^ (!u 3) ^^ u 4 ^^
      ((!u 1) && u 2 && (!u 3)) ^^ (u 0 && (!u 1) && u 2 && (!u 3) && u 4)) := by rfl

/-- $\{+1, -1\}$-encoding of TurboAE-binary Block 1. -/
def turboAEBlock1 (u : Fin 5 → Bool) : ℝ := boolToSign (turboAEBlock1Bool u)

lemma turboAEBlock1_def (u : Fin 5 → Bool) :
    turboAEBlock1 u = boolToSign (turboAEBlock1Bool u) := by rfl

/-- `turboAEBlock1` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_turboAEBlock1 : IsBoolValued turboAEBlock1 :=
  isBoolValued_boolToSign_comp turboAEBlock1Bool

/-- Exact Boolean expression for TurboAE-binary Block 2: $u_1 \oplus u_3 \oplus u_4 \oplus u_5$. -/
def turboAEBlock2Bool (u : Fin 5 → Bool) : Bool := u 0 ^^ u 2 ^^ u 3 ^^ u 4

lemma turboAEBlock2Bool_def (u : Fin 5 → Bool) :
    turboAEBlock2Bool u = (u 0 ^^ u 2 ^^ u 3 ^^ u 4) := by rfl

/-- $\{+1, -1\}$-encoding of TurboAE-binary Block 2. -/
def turboAEBlock2 (u : Fin 5 → Bool) : ℝ := boolToSign (turboAEBlock2Bool u)

lemma turboAEBlock2_def (u : Fin 5 → Bool) :
    turboAEBlock2 u = boolToSign (turboAEBlock2Bool u) := by rfl

/-- `turboAEBlock2` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_turboAEBlock2 : IsBoolValued turboAEBlock2 :=
  isBoolValued_boolToSign_comp turboAEBlock2Bool

/-- Exact Boolean expression for TurboAE-binary Block 3:
$u_1 \oplus u_2 \oplus u_4 \oplus \bar{u}_3 \bar{u}_5$. -/
def turboAEBlock3Bool (u : Fin 5 → Bool) : Bool := u 0 ^^ u 1 ^^ u 3 ^^ ((!u 2) && (!u 4))

lemma turboAEBlock3Bool_def (u : Fin 5 → Bool) :
    turboAEBlock3Bool u = (u 0 ^^ u 1 ^^ u 3 ^^ ((!u 2) && (!u 4))) := by rfl

/-- $\{+1, -1\}$-encoding of TurboAE-binary Block 3. -/
def turboAEBlock3 (u : Fin 5 → Bool) : ℝ := boolToSign (turboAEBlock3Bool u)

lemma turboAEBlock3_def (u : Fin 5 → Bool) :
    turboAEBlock3 u = boolToSign (turboAEBlock3Bool u) := by rfl

/-- `turboAEBlock3` takes values in $\{+1, -1\}$. -/
theorem isBoolValued_turboAEBlock3 : IsBoolValued turboAEBlock3 :=
  isBoolValued_boolToSign_comp turboAEBlock3Bool

/-- Closed-form Walsh–Fourier coefficient table of `turboAEBlock1` on $\mathrm{Fin}\,5$. -/
def turboAEBlock1Coeff (S : Finset (Fin 5)) : ℝ :=
  if S = Finset.univ then -13 / 16
  else (if (2 : Fin 5) ∈ S then (1 : ℝ) else -1) *
    (if (0 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then 3 / 16
     else if (0 : Fin 5) ∉ S ∧ (4 : Fin 5) ∉ S then -1 / 16 else 1 / 16)

lemma turboAEBlock1Coeff_def (S : Finset (Fin 5)) :
    turboAEBlock1Coeff S =
      if S = Finset.univ then -13 / 16
      else (if (2 : Fin 5) ∈ S then (1 : ℝ) else -1) *
        (if (0 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S then 3 / 16
         else if (0 : Fin 5) ∉ S ∧ (4 : Fin 5) ∉ S then -1 / 16 else 1 / 16) := by rfl

private lemma turboAEBlock1_eq_decomp (u : Fin 5 → Bool) :
    turboAEBlock1 u = -walshChar Finset.univ u - (1 / 16 : ℝ) *
      ((-1 + boolToSign (u 0) + boolToSign (u 4) + 3 * boolToSign (u 0) * boolToSign (u 4)) *
        (1 + boolToSign (u 1)) * (1 - boolToSign (u 2)) * (1 + boolToSign (u 3))) := by
  rw [turboAEBlock1_def, turboAEBlock1Bool_def, walshChar_fin5]
  simp only [Finset.mem_univ, ↓reduceIte]
  generalize u 0 = b0, u 1 = b1, u 2 = b2, u 3 = b3, u 4 = b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp <;> norm_num

private def fin5Block1Equiv : ((Bool × Bool) × Bool × Bool × Bool) ≃ (Fin 5 → Bool) where
  toFun p := ![p.1.1, p.2.1, p.2.2.1, p.2.2.2, p.1.2]
  invFun u := ((u 0, u 4), u 1, u 2, u 3)
  left_inv p := by rcases p with ⟨⟨b0, b4⟩, b1, b2, b3⟩; rfl
  right_inv u := by ext i; fin_cases i <;> rfl

/-- Exact Walsh–Fourier spectrum of `turboAEBlock1` across all $32$ subsets of $\mathrm{Fin}\,5$. -/
theorem fourierCoeff_turboAEBlock1 (S : Finset (Fin 5)) :
    fourierCoeff turboAEBlock1 S = turboAEBlock1Coeff S := by
  let r : (Fin 5 → Bool) → ℝ := fun u ↦
    (-1 + boolToSign (u 0) + boolToSign (u 4) + 3 * boolToSign (u 0) * boolToSign (u 4)) *
      (1 + boolToSign (u 1)) * (1 - boolToSign (u 2)) * (1 + boolToSign (u 3))
  have hr_sum : (∑ u : Fin 5 → Bool, r u * walshChar S u) =
      (if decide ((0 : Fin 5) ∈ S) && decide ((4 : Fin 5) ∈ S) then 12
       else if !decide ((0 : Fin 5) ∈ S) && !decide ((4 : Fin 5) ∈ S) then -4 else 4) *
        (if decide ((2 : Fin 5) ∈ S) then -8 else 8) := by
    rw [← Fintype.sum_equiv fin5Block1Equiv _ (fun u ↦ r u * walshChar S u) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hpt : ∀ (p : Bool × Bool) (q : Bool × Bool × Bool),
        r (fin5Block1Equiv (p, q)) * walshChar S (fin5Block1Equiv (p, q)) =
          ((-1 + boolToSign p.1 + boolToSign p.2 + 3 * boolToSign p.1 * boolToSign p.2) *
              (if decide ((0 : Fin 5) ∈ S) then boolToSign p.1 else 1) *
              (if decide ((4 : Fin 5) ∈ S) then boolToSign p.2 else 1)) *
            ((1 + boolToSign q.1) * (if decide ((1 : Fin 5) ∈ S) then boolToSign q.1 else 1) *
              (1 - boolToSign q.2.1) * (if decide ((2 : Fin 5) ∈ S) then boolToSign q.2.1 else 1) *
              (1 + boolToSign q.2.2) *
              (if decide ((3 : Fin 5) ∈ S) then boolToSign q.2.2 else 1)) := fun p q ↦ by
      rw [walshChar_fin5]
      simp only [r, show fin5Block1Equiv (p, q) 0 = p.1 from rfl,
        show fin5Block1Equiv (p, q) 1 = q.1 from rfl,
        show fin5Block1Equiv (p, q) 2 = q.2.1 from rfl,
        show fin5Block1Equiv (p, q) 3 = q.2.2 from rfl,
        show fin5Block1Equiv (p, q) 4 = p.2 from rfl, decide_eq_true_eq]
      ring
    simp_rw [hpt, ← Finset.sum_mul_sum]; congr 1
    · rw [Fintype.sum_prod_type]
      generalize decide ((0 : Fin 5) ∈ S) = c0, decide ((4 : Fin 5) ∈ S) = c4
      cases c0 <;> cases c4 <;> simp <;> norm_num
    · rw [Fintype.sum_prod_type]; conv_lhs => arg 2; ext b1; rw [Fintype.sum_prod_type]
      generalize decide ((1 : Fin 5) ∈ S) = c1, decide ((2 : Fin 5) ∈ S) = c2,
        decide ((3 : Fin 5) ∈ S) = c3
      cases c1 <;> cases c2 <;> cases c3 <;> simp <;> norm_num
  rw [funext turboAEBlock1_eq_decomp, fourierCoeff_sub, fourierCoeff_neg, fourierCoeff_walshChar,
    fourierCoeff_smul, fourierCoeff_def, cubeInner_def, cubeExpect_fin_eq_sum, hr_sum,
    turboAEBlock1Coeff_def]
  by_cases huniv : S = Finset.univ
  · subst huniv; simp; norm_num
  · simp only [huniv, Ne.symm huniv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    split_ifs <;> norm_num

/-- Dominant full-window Fourier coefficient $\widehat{f}_1(\mathrm{univ}) = -13 / 16$. -/
theorem fourierCoeff_turboAEBlock1_univ :
    fourierCoeff turboAEBlock1 Finset.univ = -13 / 16 := by
  rw [fourierCoeff_turboAEBlock1, turboAEBlock1Coeff_def, ite_eq_left rfl]

/-- Every non-full subset $S \ne \mathrm{univ}$ of `turboAEBlock1` has
$|\widehat{f}_1(S)| \le 3 / 16$. -/
theorem abs_fourierCoeff_turboAEBlock1_le_of_ne_univ (S : Finset (Fin 5)) (hS : S ≠ Finset.univ) :
    |fourierCoeff turboAEBlock1 S| ≤ 3 / 16 := by
  have hsum := abs_fourierCoeff_add_le_one_of_ne isBoolValued_turboAEBlock1 hS.symm
  rw [fourierCoeff_turboAEBlock1_univ] at hsum; norm_num at hsum; linarith

/-- `signedParity true Finset.univ` achieves Hamming disagreement $3 / 32$ with `turboAEBlock1`. -/
theorem cubeDisagreeProb_turboAEBlock1_best :
    cubeDisagreeProb turboAEBlock1 (signedParity true Finset.univ) = 3 / 32 := by
  rw [cubeDisagreeProb_signedParity isBoolValued_turboAEBlock1, fourierCoeff_turboAEBlock1_univ]
  norm_num

/-- Strict uniqueness of the best affine approximation for `turboAEBlock1`: every other
$(\mathrm{sgn}, S) \ne (\mathrm{true}, \mathrm{univ})$ has disagreement $\ge 13 / 32 > 3 / 32$. -/
theorem cubeDisagreeProb_turboAEBlock1_strict_min (sgn : Bool) (S : Finset (Fin 5))
    (hne : (sgn, S) ≠ (true, Finset.univ)) :
    (13 / 32 : ℝ) ≤ cubeDisagreeProb turboAEBlock1 (signedParity sgn S) ∧
    cubeDisagreeProb turboAEBlock1 (signedParity true Finset.univ) <
      cubeDisagreeProb turboAEBlock1 (signedParity sgn S) := by
  have hge : (13 / 32 : ℝ) ≤ cubeDisagreeProb turboAEBlock1 (signedParity sgn S) := by
    by_cases hS : S = Finset.univ
    · subst hS; cases sgn
      · rw [cubeDisagreeProb_signedParity isBoolValued_turboAEBlock1,
          fourierCoeff_turboAEBlock1_univ]; norm_num
      · exact absurd rfl hne
    · linarith [abs_fourierCoeff_turboAEBlock1_le_of_ne_univ S hS,
        one_sub_abs_fourierCoeff_div_two_le_cubeDisagreeProb isBoolValued_turboAEBlock1 sgn S]
  exact ⟨hge, by rw [cubeDisagreeProb_turboAEBlock1_best]; linarith⟩

/-- At threshold $\gamma_1 = 4 / 5$, Goldreich–Levin recovers $L = \{\mathrm{univ}\}$ (hence
$\mathrm{univ} \in L$) for `turboAEBlock1` with probability at least $1 - \delta$. -/
theorem goldreich_levin_turboAEBlock1 {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 5 {tape |
      (goldreichLevinOracleAlg 5 (4 / 5) δ tape).run turboAEBlock1 = {Finset.univ}} ∧
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 5 {tape |
      Finset.univ ∈ (goldreichLevinOracleAlg 5 (4 / 5) δ tape).run turboAEBlock1} := by
  have hexact : ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 5 {tape |
      (goldreichLevinOracleAlg 5 (4 / 5) δ tape).run turboAEBlock1 = {Finset.univ}} := by
    refine goldreich_levin_exact_list_of_spectral_gap isBoolValued_turboAEBlock1
      (by norm_num : (0 : ℝ) < 4 / 5) hδ (fun S hS ↦ ?_) (fun S hS ↦ ?_)
    · rw [Finset.mem_singleton.mp hS, fourierCoeff_turboAEBlock1_univ]; norm_num
    · linarith [abs_fourierCoeff_turboAEBlock1_le_of_ne_univ S (Finset.notMem_singleton.mp hS)]
  refine ⟨hexact, hexact.trans (measure_mono fun tape h ↦ ?_)⟩
  rw [Set.mem_ofPred_eq] at h ⊢; rw [h]; exact Finset.mem_singleton_self _

private lemma turboAEBlock2_eq_walshChar (u : Fin 5 → Bool) :
    turboAEBlock2 u = walshChar ({0, 2, 3, 4} : Finset (Fin 5)) u := by
  rw [turboAEBlock2_def, turboAEBlock2Bool_def]
  simp [walshChar_fin5, boolToSign_xor]
  ring

/-- Exact Walsh–Fourier spectrum of `turboAEBlock2`: $1$ at $\{0, 2, 3, 4\}$ and $0$ elsewhere. -/
theorem fourierCoeff_turboAEBlock2 :
    fourierCoeff turboAEBlock2 ({0, 2, 3, 4} : Finset (Fin 5)) = 1 ∧
    ∀ S : Finset (Fin 5), S ≠ {0, 2, 3, 4} → fourierCoeff turboAEBlock2 S = 0 := by
  rw [funext turboAEBlock2_eq_walshChar]
  exact ⟨by rw [fourierCoeff_walshChar, ite_eq_left rfl],
    fun S hS ↦ by rw [fourierCoeff_walshChar, ite_eq_right hS.symm]⟩

/-- `signedParity false {0, 2, 3, 4}` achieves zero Hamming disagreement with `turboAEBlock2`. -/
theorem cubeDisagreeProb_turboAEBlock2_best :
    cubeDisagreeProb turboAEBlock2 (signedParity false {0, 2, 3, 4}) = 0 := by
  rw [cubeDisagreeProb_signedParity isBoolValued_turboAEBlock2, fourierCoeff_turboAEBlock2.1]
  norm_num

/-- Every other $(\mathrm{sgn}, S) \ne (\mathrm{false}, \{0, 2, 3, 4\})$ has Hamming disagreement
at least $1 / 2$ with `turboAEBlock2`. -/
theorem cubeDisagreeProb_turboAEBlock2_strict_min (sgn : Bool) (S : Finset (Fin 5))
    (hne : (sgn, S) ≠ (false, {0, 2, 3, 4})) :
    (1 / 2 : ℝ) ≤ cubeDisagreeProb turboAEBlock2 (signedParity sgn S) := by
  rw [cubeDisagreeProb_signedParity isBoolValued_turboAEBlock2]
  by_cases hS : S = {0, 2, 3, 4}
  · subst hS; cases sgn
    · exact absurd rfl hne
    · rw [fourierCoeff_turboAEBlock2.1]; norm_num
  · rw [fourierCoeff_turboAEBlock2.2 S hS]; norm_num

/-- At threshold $\gamma_2 = 9 / 10$, Goldreich–Levin outputs $L = \{\{0, 2, 3, 4\}\}$ for
`turboAEBlock2` with probability at least $1 - \delta$. -/
theorem goldreich_levin_turboAEBlock2 {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 5 {tape |
      (goldreichLevinOracleAlg 5 (9 / 10) δ tape).run turboAEBlock2 = {{0, 2, 3, 4}}} := by
  refine goldreich_levin_exact_list_of_spectral_gap isBoolValued_turboAEBlock2
    (by norm_num : (0 : ℝ) < 9 / 10) hδ (fun S hS ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_singleton.mp hS, fourierCoeff_turboAEBlock2.1]; norm_num
  · rw [fourierCoeff_turboAEBlock2.2 S (Finset.notMem_singleton.mp hS)]; norm_num

private lemma turboAEBlock3_eq_walsh_sum (u : Fin 5 → Bool) :
    turboAEBlock3 u =
      (1 / 2 : ℝ) * walshChar {0, 1, 3} u - (1 / 2 : ℝ) * walshChar {0, 1, 2, 3} u -
        (1 / 2 : ℝ) * walshChar {0, 1, 3, 4} u - (1 / 2 : ℝ) * walshChar {0, 1, 2, 3, 4} u := by
  rw [turboAEBlock3_def, turboAEBlock3Bool_def]
  simp [walshChar_fin5, boolToSign_xor, boolToSign_and, boolToSign_not]
  ring

/-- Exact Walsh–Fourier spectrum of `turboAEBlock3`: $+1 / 2$ on $\{0, 1, 3\}$, $-1 / 2$ on
$\{0, 1, 2, 3\}$, $\{0, 1, 3, 4\}$, and $\{0, 1, 2, 3, 4\}$, and $0$ on all other $28$ subsets. -/
theorem fourierCoeff_turboAEBlock3 (S : Finset (Fin 5)) :
    fourierCoeff turboAEBlock3 S =
      if S = {0, 1, 3} then 1 / 2
      else if S = {0, 1, 2, 3} ∨ S = {0, 1, 3, 4} ∨ S = {0, 1, 2, 3, 4} then -1 / 2
      else 0 := by
  rw [funext turboAEBlock3_eq_walsh_sum, fourierCoeff_sub, fourierCoeff_sub, fourierCoeff_sub]
  simp only [fourierCoeff_smul, fourierCoeff_walshChar]
  by_cases hs1 : S = {0, 1, 3}
  · subst hs1
    simp only [show ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {0, 1, 3} by decide,
      show ({0, 1, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 3} by decide,
      show ({0, 1, 2, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 3} by decide, ↓reduceIte]
    norm_num
  · by_cases hs2 : S = {0, 1, 2, 3}
    · subst hs2
      simp only [show ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 2, 3} by decide,
        show ({0, 1, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 2, 3} by decide,
        show ({0, 1, 2, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 2, 3} by decide,
        hs1, true_or, ↓reduceIte]
      norm_num
    · by_cases hs3 : S = {0, 1, 3, 4}
      · subst hs3
        simp only [show ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 3, 4} by decide,
          show ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {0, 1, 3, 4} by decide,
          show ({0, 1, 2, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 3, 4} by decide, hs1, hs2, true_or,
          false_or, ↓reduceIte]
        norm_num
      · by_cases hs4 : S = {0, 1, 2, 3, 4}
        · subst hs4
          simp only [show ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 2, 3, 4} by decide,
            show ({0, 1, 2, 3} : Finset (Fin 5)) ≠ {0, 1, 2, 3, 4} by decide,
            show ({0, 1, 3, 4} : Finset (Fin 5)) ≠ {0, 1, 2, 3, 4} by decide, hs1, hs2, hs3,
            or_true, ↓reduceIte]
          norm_num
        · simp only [Ne.symm hs1, Ne.symm hs2, Ne.symm hs3, Ne.symm hs4, hs1, hs2, hs3, hs4,
            or_false, ↓reduceIte]
          norm_num

/-- Sharpness of strict $> 1 / 2$ for Fourier uniqueness: `turboAEBlock3` attains
$|\widehat{f}_3(S)| = 1 / 2$ on exactly four distinct subsets. -/
theorem card_turboAEBlock3_abs_fourierCoeff_eq_half :
    Finset.univ.filter (fun S : Finset (Fin 5) ↦ |fourierCoeff turboAEBlock3 S| = 1 / 2) =
      {{0, 1, 3}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}} ∧
    (Finset.univ.filter (fun S : Finset (Fin 5) ↦ |fourierCoeff turboAEBlock3 S| = 1 / 2)).card =
      4 := by
  have hset : Finset.univ.filter
      (fun S : Finset (Fin 5) ↦ |fourierCoeff turboAEBlock3 S| = 1 / 2) =
      {{0, 1, 3}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, fourierCoeff_turboAEBlock3]
    by_cases hs1 : S = {0, 1, 3}
    · subst hs1; norm_num
    · by_cases hs234 : S = {0, 1, 2, 3} ∨ S = {0, 1, 3, 4} ∨ S = {0, 1, 2, 3, 4}
      · simp only [hs1, hs234, ↓reduceIte, false_or]; norm_num
      · simp only [hs1, hs234, ↓reduceIte, false_or]; norm_num
  exact ⟨hset, by rw [hset]; decide⟩

/-- Exact characterization of the four tied best affine approximations of `turboAEBlock3`, each
achieving Hamming disagreement $1 / 4$, while every other $(\mathrm{sgn}, S)$ has disagreement
$\ge 1 / 2$. -/
theorem turboAEBlock3_best_affine_iff (sgn : Bool) (S : Finset (Fin 5)) :
    (cubeDisagreeProb turboAEBlock3 (signedParity sgn S) = 1 / 4 ↔
      (sgn = false ∧ S = {0, 1, 3}) ∨ (sgn = true ∧ S = {0, 1, 2, 3}) ∨
      (sgn = true ∧ S = {0, 1, 3, 4}) ∨ (sgn = true ∧ S = {0, 1, 2, 3, 4})) ∧
    (¬((sgn = false ∧ S = {0, 1, 3}) ∨ (sgn = true ∧ S = {0, 1, 2, 3}) ∨
       (sgn = true ∧ S = {0, 1, 3, 4}) ∨ (sgn = true ∧ S = {0, 1, 2, 3, 4})) →
      (1 / 2 : ℝ) ≤ cubeDisagreeProb turboAEBlock3 (signedParity sgn S)) := by
  rw [cubeDisagreeProb_signedParity isBoolValued_turboAEBlock3, fourierCoeff_turboAEBlock3]
  have h12 : ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 2, 3} := by decide
  have h13 : ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 3, 4} := by decide
  have h14 : ({0, 1, 3} : Finset (Fin 5)) ≠ {0, 1, 2, 3, 4} := by decide
  by_cases hs1 : S = {0, 1, 3}
  · subst hs1; cases sgn <;> simp [h12, h13, h14] <;> norm_num
  · by_cases hs234 : S = {0, 1, 2, 3} ∨ S = {0, 1, 3, 4} ∨ S = {0, 1, 2, 3, 4}
    · cases sgn <;> simp [hs1, hs234] <;> norm_num
    · rcases not_or.mp hs234 with ⟨hs2, hs34⟩
      rcases not_or.mp hs34 with ⟨hs3, hs4⟩
      cases sgn <;> simp [hs1, hs2, hs3, hs4]

/-- At threshold $\gamma_3 = 9 / 20$, Goldreich–Levin outputs the exact $4$-element list
$\{\{0, 1, 3\}, \{0, 1, 2, 3\}, \{0, 1, 3, 4\}, \{0, 1, 2, 3, 4\}\}$ for `turboAEBlock3` with
probability at least $1 - \delta$. -/
theorem goldreich_levin_turboAEBlock3 {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 5 {tape |
      (goldreichLevinOracleAlg 5 (9 / 20) δ tape).run turboAEBlock3 =
        {{0, 1, 3}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}}} := by
  refine goldreich_levin_exact_list_of_spectral_gap isBoolValued_turboAEBlock3
    (by norm_num : (0 : ℝ) < 9 / 20) hδ (fun S hS ↦ ?_) (fun S hS ↦ ?_)
  · rw [← card_turboAEBlock3_abs_fourierCoeff_eq_half.1] at hS
    rw [(Finset.mem_filter.mp hS).2]; norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rcases hS with ⟨hs1, hs2, hs3, hs4⟩
    rw [fourierCoeff_turboAEBlock3]; simp only [hs1, hs2, hs3, hs4, or_self, ↓reduceIte]; norm_num

/-! ### Window-Junta Embedding and Ambient Length-$n$ / Length-$100$ GL Recovery -/

/-- Embedding a $k$-variable function $g : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to \mathbb{R}$
into $(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ along a coordinate window
$e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$. -/
def embedWindow {k n : ℕ} (e : Fin k ↪ Fin n) (g : (Fin k → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  g (fun j ↦ x (e j))

theorem embedWindow_def {k n : ℕ} (e : Fin k ↪ Fin n) (g : (Fin k → Bool) → ℝ) :
    embedWindow e g = fun x ↦ g (fun j ↦ x (e j)) := by rfl

@[simp]
theorem embedWindow_apply {k n : ℕ} (e : Fin k ↪ Fin n) (g : (Fin k → Bool) → ℝ)
    (x : Fin n → Bool) :
    embedWindow e g x = g (fun j ↦ x (e j)) := by rfl

/-- Window embedding preserves $\{+1, -1\}$-valuedness. -/
theorem isBoolValued_embedWindow {k n : ℕ} (e : Fin k ↪ Fin n) {g : (Fin k → Bool) → ℝ}
    (hg : IsBoolValued g) : IsBoolValued (embedWindow e g) := fun x ↦ hg (fun j ↦ x (e j))

/-- Walsh–Fourier spectrum of `embedWindow e g`: preserves every Fourier coefficient along
`Finset.map e` and vanishes on every subset not contained in `Finset.univ.map e`. -/
theorem fourierCoeff_embedWindow {k n : ℕ} (e : Fin k ↪ Fin n) (g : (Fin k → Bool) → ℝ) :
    (∀ S : Finset (Fin k), fourierCoeff (embedWindow e g) (S.map e) = fourierCoeff g S) ∧
    (∀ T : Finset (Fin n), ¬(T ⊆ Finset.univ.map e) →
      fourierCoeff (embedWindow e g) T = 0) := by
  have hexp : embedWindow e g =
      fun x ↦ ∑ S : Finset (Fin k), fourierCoeff g S * walshChar (S.map e) x := by
    funext x; rw [embedWindow_apply, fourier_inversion g]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [walshChar_def, walshChar_def, Finset.prod_map]
  have hcoeff : ∀ T : Finset (Fin n), fourierCoeff (embedWindow e g) T =
      ∑ S : Finset (Fin k), fourierCoeff g S * (if S.map e = T then 1 else 0) := fun T ↦ by
    rw [hexp, fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  refine ⟨fun S ↦ ?_, fun T hT ↦ ?_⟩
  · rw [hcoeff (S.map e), Finset.sum_eq_single S]
    · simp
    · intro U _ hUS
      have hne : U.map e ≠ S.map e := fun h ↦ hUS (by ext j; simpa using congrArg (e j ∈ ·) h)
      simp [hne]
    · exact fun hm ↦ absurd (Finset.mem_univ S) hm
  · rw [hcoeff T]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : S.map e ≠ T := fun h ↦
      hT (h ▸ Finset.map_subset_map.mpr (Finset.subset_univ S))
    simp [hne]

/-- Five-coordinate sliding window $\mathrm{Fin}\,5 \hookrightarrow \mathrm{Fin}\,100$ for
non-boundary output index $i$ ($2 \le i$ and $i + 2 < 100$), mapping $0, 1, 2, 3, 4$ to
$i + 2, i + 1, i, i - 1, i - 2$. -/
def interiorWindow100 (i : Fin 100) (hi1 : 2 ≤ i.val) (hi2 : i.val + 2 < 100) :
    Fin 5 ↪ Fin 100 where
  toFun j := ⟨i.val + 2 - j.val, by omega⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hval : i.val + 2 - j₁.val = i.val + 2 - j₂.val := congrArg Fin.val h
    omega)

theorem interiorWindow100_def (i : Fin 100) (hi1 : 2 ≤ i.val) (hi2 : i.val + 2 < 100)
    (j : Fin 5) :
    interiorWindow100 i hi1 hi2 j = ⟨i.val + 2 - j.val, by omega⟩ := by rfl

@[simp]
theorem coe_interiorWindow100 (i : Fin 100) (hi1 : 2 ≤ i.val) (hi2 : i.val + 2 < 100)
    (j : Fin 5) :
    (interiorWindow100 i hi1 hi2 j).val = i.val + 2 - j.val := by rfl

private lemma goldreich_levin_embedWindow_of_spectral_gap {k n : ℕ} (e : Fin k ↪ Fin n)
    {f : (Fin k → Bool) → ℝ} (hf : IsBoolValued f) {H : Finset (Finset (Fin k))} {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hheavy : ∀ S ∈ H, γ ≤ |fourierCoeff f S|)
    (hlight : ∀ S ∉ H, |fourierCoeff f S| < γ / 2) :
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure n {tape |
      (goldreichLevinOracleAlg n γ δ tape).run (embedWindow e f) =
        H.image (Finset.map e)} := by
  refine goldreich_levin_exact_list_of_spectral_gap (isBoolValued_embedWindow e hf) hγ hδ
    (fun T hT ↦ ?_) (fun T hT ↦ ?_)
  · rcases Finset.mem_image.mp hT with ⟨S, hSH, rfl⟩
    rw [(fourierCoeff_embedWindow e f).1 S]; exact hheavy S hSH
  · by_cases hsub : T ⊆ Finset.univ.map e
    · let S : Finset (Fin k) := Finset.univ.filter (fun j ↦ e j ∈ T)
      have hST : S.map e = T := by
        ext y; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hy⟩ ↦ hy ▸ hj,
          fun hy ↦ let ⟨j, _, hj⟩ := Finset.mem_map.mp (hsub hy); ⟨j, hj.symm ▸ hy, hj⟩⟩
      have hnotS : S ∉ H := fun hSH ↦ hT (hST ▸ Finset.mem_image_of_mem (Finset.map e) hSH)
      rw [← hST, (fourierCoeff_embedWindow e f).1 S]; exact hlight S hnotS
    · rw [(fourierCoeff_embedWindow e f).2 T hsub, abs_zero]; linarith

/-- Running `goldreichLevinOracleAlg n` on all $n$ input bits without prior window knowledge at
thresholds $4 / 5$, $9 / 10$, and $9 / 20$ recovers the exact mapped Fourier support lists of all
three window-embedded TurboAE-binary constituent blocks with probability at least $1 - \delta$. -/
theorem goldreich_levin_embedWindow_turboAEBlocks (n : ℕ) (e : Fin 5 ↪ Fin n)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure n {tape |
      (goldreichLevinOracleAlg n (4 / 5) δ tape).run (embedWindow e turboAEBlock1) =
        {Finset.univ.map e}} ∧
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure n {tape |
      (goldreichLevinOracleAlg n (9 / 10) δ tape).run (embedWindow e turboAEBlock2) =
        {({0, 2, 3, 4} : Finset (Fin 5)).map e}} ∧
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure n {tape |
      (goldreichLevinOracleAlg n (9 / 20) δ tape).run (embedWindow e turboAEBlock3) =
        {({0, 1, 3} : Finset (Fin 5)).map e, ({0, 1, 2, 3} : Finset (Fin 5)).map e,
         ({0, 1, 3, 4} : Finset (Fin 5)).map e,
         ({0, 1, 2, 3, 4} : Finset (Fin 5)).map e}} := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Finset.image_singleton] using
      goldreich_levin_embedWindow_of_spectral_gap e isBoolValued_turboAEBlock1
        (H := {Finset.univ}) (by norm_num : (0 : ℝ) < 4 / 5) hδ
        (fun S hS ↦ by rw [Finset.mem_singleton.mp hS, fourierCoeff_turboAEBlock1_univ]; norm_num)
        (fun S hS ↦ by
          linarith [abs_fourierCoeff_turboAEBlock1_le_of_ne_univ S (Finset.notMem_singleton.mp hS)])
  · simpa only [Finset.image_singleton] using
      goldreich_levin_embedWindow_of_spectral_gap e isBoolValued_turboAEBlock2
        (H := {{0, 2, 3, 4}}) (by norm_num : (0 : ℝ) < 9 / 10) hδ
        (fun S hS ↦ by rw [Finset.mem_singleton.mp hS, fourierCoeff_turboAEBlock2.1]; norm_num)
        (fun S hS ↦ by
          rw [fourierCoeff_turboAEBlock2.2 S (Finset.notMem_singleton.mp hS)]; norm_num)
  · simpa only [Finset.image_insert, Finset.image_singleton] using
      goldreich_levin_embedWindow_of_spectral_gap e isBoolValued_turboAEBlock3
        (H := {{0, 1, 3}, {0, 1, 2, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}})
        (by norm_num : (0 : ℝ) < 9 / 20) hδ
        (fun S hS ↦ by
          rw [← card_turboAEBlock3_abs_fourierCoeff_eq_half.1] at hS
          rw [(Finset.mem_filter.mp hS).2]; norm_num)
        (fun S hS ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
          rcases hS with ⟨hs1, hs2, hs3, hs4⟩
          rw [fourierCoeff_turboAEBlock3]
          simp only [hs1, hs2, hs3, hs4, or_self, ↓reduceIte]; norm_num)

/-- Specialization to $n = 100$ along `interiorWindow100 i hi1 hi2` for any non-boundary output bit
$i \in \{2, \dots, 97\}$. -/
theorem goldreich_levin_interiorWindow100_turboAEBlocks (i : Fin 100) (hi1 : 2 ≤ i.val)
    (hi2 : i.val + 2 < 100) {δ : ℝ} (hδ : 0 < δ) :
    let e := interiorWindow100 i hi1 hi2
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 100 {tape |
      (goldreichLevinOracleAlg 100 (4 / 5) δ tape).run (embedWindow e turboAEBlock1) =
        {Finset.univ.map e}} ∧
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 100 {tape |
      (goldreichLevinOracleAlg 100 (9 / 10) δ tape).run (embedWindow e turboAEBlock2) =
        {({0, 2, 3, 4} : Finset (Fin 5)).map e}} ∧
    ENNReal.ofReal (1 - δ) ≤ glTapeMeasure 100 {tape |
      (goldreichLevinOracleAlg 100 (9 / 20) δ tape).run (embedWindow e turboAEBlock3) =
        {({0, 1, 3} : Finset (Fin 5)).map e, ({0, 1, 2, 3} : Finset (Fin 5)).map e,
         ({0, 1, 3, 4} : Finset (Fin 5)).map e,
         ({0, 1, 2, 3, 4} : Finset (Fin 5)).map e}} :=
  goldreich_levin_embedWindow_turboAEBlocks 100 (interiorWindow100 i hi1 hi2) hδ

end Papers.arxiv_2305_04347
end
