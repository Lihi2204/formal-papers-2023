module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.ConstrainedErrorCorrection
public import Papers.arxiv_2307_00221.SSARunLength

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GC-$(s, \delta)$-Locally Balanced DNA Codes with Multiple Constraints and Error Correction

This module formalizes Section V (`\label{sec-5}`, lines 384–457) of
`main.tex` using standard Lean axioms:

1. **Lemma 6**:
   `partitionConcatCode`, `card_partitionConcatCode`,
   `isGCPartitionBalancedCode_partitionConcatCode`, and
   `exists_isGCPartitionBalancedCode_of_isGCGloballyBalancedCode`, transforming any
   GC-$\varepsilon$-globally balanced DNA code $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^{s_0}$
   into a GC-$(s_0, \varepsilon)$-partition balanced DNA code
   $\mathcal{C}' = \mathcal{C}^t \subseteq \Sigma_{\mathrm{DNA}}^{s_0 t}$ of cardinality
   $|\mathcal{C}'| = |\mathcal{C}|^t$.
2. **Lemma 7**:
   `localBalanceDelta`, `le_localBalanceDelta`, `localBalanceDelta_pos`,
   `localBalanceDelta_lt_half`, `IsGCPartitionBalanced.isGCLocallyBalanced`, and
   `isGCLocallyBalancedCode_of_isGCPartitionBalancedCode`, proving that for $0 < \varepsilon < 0.5$,
   $s_0 \mid n$, and $2 s_0 < s \le n$, every GC-$(s_0, \varepsilon)$-partition balanced DNA
   sequence (or code) of length $n$ is GC-$(s, \delta)$-locally balanced with
   $\delta = \frac{(s_0 - 1)(1 - 2\varepsilon)}{s} + \varepsilon < 0.5$.
3. **Construction IV and Remark 3**:
   `codeLocal`, `codeLocal_nonempty`, `card_codeLocal`, `codeRate_codeLocal`,
   `isSSACode_codeLocal`, `isRunLengthLimitedCode_codeLocal`,
   `isGCLocallyBalancedCode_codeLocal`, `three_le_hammingDist_of_mem_codeLocal`, and the
   quaternary VT intersection theorems `vtIntersectDNACode_codeLocal_single_edit_unique`,
   `exists_constructionIV_vtIntersectDNACode`, and `exists_constructionIV_code`.
4. **Intended-domain non-vacuity witnesses**:
   Joint inhabitation of the paper's constrained DNA code regimes across Sections III–V
   (`constructionICode_benchmark_nonempty_and_constrained`,
   `sectionV_intended_domain_nonvacuity`, and `constructionIV_end_to_end_nonvacuity`).

## Main declarations

* `Papers.arxiv_2307_00221.partitionConcatCode`,
  `Papers.arxiv_2307_00221.card_partitionConcatCode`,
  `Papers.arxiv_2307_00221.isGCPartitionBalancedCode_partitionConcatCode`,
  `Papers.arxiv_2307_00221.exists_isGCPartitionBalancedCode_of_isGCGloballyBalancedCode`
* `Papers.arxiv_2307_00221.localBalanceDelta`,
  `Papers.arxiv_2307_00221.localBalanceDelta_lt_half`,
  `Papers.arxiv_2307_00221.IsGCPartitionBalanced.isGCLocallyBalanced`,
  `Papers.arxiv_2307_00221.isGCLocallyBalancedCode_of_isGCPartitionBalancedCode`
* `Papers.arxiv_2307_00221.codeLocal`,
  `Papers.arxiv_2307_00221.codeLocal_nonempty`,
  `Papers.arxiv_2307_00221.card_codeLocal`,
  `Papers.arxiv_2307_00221.codeRate_codeLocal`,
  `Papers.arxiv_2307_00221.isSSACode_codeLocal`,
  `Papers.arxiv_2307_00221.isRunLengthLimitedCode_codeLocal`,
  `Papers.arxiv_2307_00221.isGCLocallyBalancedCode_codeLocal`,
  `Papers.arxiv_2307_00221.three_le_hammingDist_of_mem_codeLocal`,
  `Papers.arxiv_2307_00221.vtIntersectDNACode_codeLocal_single_edit_unique`,
  `Papers.arxiv_2307_00221.exists_constructionIV_vtIntersectDNACode`,
  `Papers.arxiv_2307_00221.exists_constructionIV_code`
* `Papers.arxiv_2307_00221.constructionICode_benchmark_nonempty_and_constrained`,
  `Papers.arxiv_2307_00221.sectionV_intended_domain_nonvacuity`,
  `Papers.arxiv_2307_00221.constructionIV_end_to_end_nonvacuity`

## Source correspondence

* Section V (`\label{sec-5}`, lines 384–457): Lemma 6, Lemma 7, Construction IV, and Remark 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Lemma 6: Converting Globally Balanced Codes to Partition Balanced Codes -/

/-- The $t$-fold block-concatenation code
$\mathcal{C}' = \{(\bm{c}_1, \dots, \bm{c}_t) : \bm{c}_i \in \mathcal{C}\} \subseteq
\Sigma_{\mathrm{DNA}}^{s_0 t}$ of Lemma 6. -/
def partitionConcatCode {s₀ : ℕ} (t : ℕ) (C : Finset (Fin s₀ → DNABase)) :
    Finset (Fin (s₀ * t) → DNABase) :=
  (Fintype.piFinset (fun _ : Fin t ↦ C)).image concatBlocks

theorem partitionConcatCode_def {s₀ : ℕ} (t : ℕ) (C : Finset (Fin s₀ → DNABase)) :
    partitionConcatCode t C = (Fintype.piFinset (fun _ : Fin t ↦ C)).image concatBlocks := by rfl

@[simp, grind =] theorem mem_partitionConcatCode {s₀ t : ℕ} {C : Finset (Fin s₀ → DNABase)}
    {w : Fin (s₀ * t) → DNABase} :
    w ∈ partitionConcatCode t C ↔
      ∃ B : Fin t → Fin s₀ → DNABase, (∀ i : Fin t, B i ∈ C) ∧ concatBlocks B = w := by
  simp [partitionConcatCode_def, Fintype.mem_piFinset]

/-- Lemma 6 (cardinality): $|\mathcal{C}'| = |\mathcal{C}|^t$. -/
@[simp, grind =] theorem card_partitionConcatCode {s₀ : ℕ} (t : ℕ)
    (C : Finset (Fin s₀ → DNABase)) :
    (partitionConcatCode t C).card = C.card ^ t := by
  rw [partitionConcatCode_def, Finset.card_image_of_injective _ concatBlocks_injective,
    Fintype.card_piFinset_const]

/-- The code rate of the $t$-fold block concatenation $\mathcal{C}' \subseteq
\Sigma_{\mathrm{DNA}}^{s_0 t}$ ($0 < s_0$, $0 < t$) equals the code rate of $\mathcal{C}$. -/
theorem codeRate_partitionConcatCode {s₀ t : ℕ} (hs₀ : 0 < s₀) (ht : 0 < t)
    (C : Finset (Fin s₀ → DNABase)) :
    codeRate (s₀ * t) (partitionConcatCode t C) = codeRate s₀ C := by
  have hs₀_real : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs₀
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [codeRate_def, codeRate_def, card_partitionConcatCode, Nat.cast_pow, Real.logb_pow,
    Nat.cast_mul]
  rw [mul_comm (s₀ : ℝ) (t : ℝ), mul_div_mul_left _ _ ht_real.ne']

/-- Lemma 6 (partition balance): if $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^{s_0}$ ($0 < s_0$)
is GC-$\varepsilon$-globally balanced, then `partitionConcatCode t C` is
GC-$(s_0, \varepsilon)$-partition balanced. -/
theorem isGCPartitionBalancedCode_partitionConcatCode {s₀ : ℕ} (t : ℕ) {ε : ℝ} (hs₀ : 0 < s₀)
    {C : Finset (Fin s₀ → DNABase)}
    (hC : IsGCGloballyBalancedCode ε (C : Set (Fin s₀ → DNABase))) :
    IsGCPartitionBalancedCode s₀ ε
      (partitionConcatCode t C : Set (Fin (s₀ * t) → DNABase)) := by
  rw [isGCPartitionBalancedCode_def]
  rw [isGCGloballyBalancedCode_def] at hC
  intro w hw
  obtain ⟨B, hB, rfl⟩ := mem_partitionConcatCode.mp hw
  exact isGCPartitionBalanced_concatBlocks hs₀ fun i ↦ hC (B i) (hB i)

/-- **Lemma 6**: for any GC-$\varepsilon$-globally balanced DNA code
$\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^{s_0}$ with $0 < s_0$ and any $t \in \mathbb{N}$,
there exists a GC-$(s_0, \varepsilon)$-partition balanced DNA code
$\mathcal{C}' \subseteq \Sigma_{\mathrm{DNA}}^{s_0 t}$ with $|\mathcal{C}'| = |\mathcal{C}|^t$. -/
theorem exists_isGCPartitionBalancedCode_of_isGCGloballyBalancedCode {s₀ : ℕ} (t : ℕ) {ε : ℝ}
    (hs₀ : 0 < s₀) (C : Finset (Fin s₀ → DNABase))
    (hC : IsGCGloballyBalancedCode ε (C : Set (Fin s₀ → DNABase))) :
    ∃ C' : Finset (Fin (s₀ * t) → DNABase),
      IsGCPartitionBalancedCode s₀ ε (C' : Set (Fin (s₀ * t) → DNABase)) ∧
        C'.card = C.card ^ t :=
  ⟨partitionConcatCode t C, isGCPartitionBalancedCode_partitionConcatCode t hs₀ hC,
    card_partitionConcatCode t C⟩

/-! ### Lemma 7: Transforming Partition Balanced Codes into Locally Balanced Codes -/

/-- The local GC-balance tolerance
$\delta(s_0, s, \varepsilon) = \frac{(s_0 - 1)(1 - 2\varepsilon)}{s} + \varepsilon$ of Lemma 7. -/
noncomputable def localBalanceDelta (s₀ s : ℕ) (ε : ℝ) : ℝ :=
  (((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε

theorem localBalanceDelta_def (s₀ s : ℕ) (ε : ℝ) :
    localBalanceDelta s₀ s ε = (((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε := by rfl

/-- Congruence of `gcWeight (subword x p k h)` under equalities of offset and length. -/
theorem gcWeight_subword_congr {n : ℕ} (x : Fin n → DNABase) {p₁ p₂ k₁ k₂ : ℕ}
    (hp : p₁ = p₂) (hk : k₁ = k₂) (h₁ : p₁ + k₁ ≤ n) (h₂ : p₂ + k₂ ≤ n) :
    gcWeight (subword x p₁ k₁ h₁) = gcWeight (subword x p₂ k₂ h₂) := by
  subst hp; subst hk; rfl

/-- Additivity of `gcWeight` across adjacent contiguous subwords of lengths $a$ and $b$. -/
theorem gcWeight_subword_add {n : ℕ} (x : Fin n → DNABase) (p a b : ℕ) (h : p + (a + b) ≤ n) :
    gcWeight (subword x p (a + b) h) =
      gcWeight (subword x p a (by omega)) + gcWeight (subword x (p + a) b (by omega)) := by
  rw [gcWeight_eq_sum, gcWeight_eq_sum, gcWeight_eq_sum, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [subword_apply, Fin.val_castAdd]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [subword_apply, Fin.val_natAdd]
    exact congrArg (fun idx ↦ if isGCBase (x idx) = true then 1 else 0)
      (Fin.ext (by dsimp; omega))

/-- For any DNA word $\bm{w} \in \Sigma_{\mathrm{DNA}}^m$, $0 \le \mathrm{wt}_{\mathrm{GC}}(\bm{w})
\le m$. -/
theorem gcWeight_le_length {m : ℕ} (w : Fin m → DNABase) : gcWeight w ≤ m :=
  gcWeight_le m w

private lemma gcWeight_subword_mul_bounds_of_isGCPartitionBalanced {n s₀ : ℕ} {ε : ℝ}
    {x : Fin n → DNABase} (hpart : IsGCPartitionBalanced s₀ ε x) (hs₀_pos : 0 < s₀)
    (q t : ℕ) (hqt : q * s₀ + t * s₀ ≤ n) :
    (0.5 - ε) * ((t * s₀ : ℕ) : ℝ) ≤ (gcWeight (subword x (q * s₀) (t * s₀) hqt) : ℝ) ∧
      (gcWeight (subword x (q * s₀) (t * s₀) hqt) : ℝ) ≤ (0.5 + ε) * ((t * s₀ : ℕ) : ℝ) := by
  rw [isGCPartitionBalanced_def] at hpart
  obtain ⟨_, hs₀_dvd, hseg⟩ := hpart
  have hs₀_real : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs₀_pos
  induction t with
  | zero =>
    have h0 : gcWeight (subword x (q * s₀) (0 * s₀) hqt) = 0 := by
      have hcard := gcWeight_le_length (subword x (q * s₀) (0 * s₀) hqt)
      omega
    simp [h0]
  | succ t ih =>
    have hqt' : q * s₀ + (t * s₀ + s₀) ≤ n := by
      have : (t + 1) * s₀ = t * s₀ + s₀ := Nat.succ_mul t s₀
      omega
    have hsplit : gcWeight (subword x (q * s₀) ((t + 1) * s₀) hqt) =
        gcWeight (subword x (q * s₀) (t * s₀) (by omega)) +
          gcWeight (subword x (q * s₀ + t * s₀) s₀ (by omega)) := by
      rw [gcWeight_subword_congr x rfl (Nat.succ_mul t s₀) hqt hqt', gcWeight_subword_add]
    have hlt_div : q + t < n / s₀ := by
      have h1 : (q + t + 1) * s₀ ≤ (n / s₀) * s₀ := by
        rw [Nat.div_mul_cancel hs₀_dvd]
        calc (q + t + 1) * s₀ = q * s₀ + (t + 1) * s₀ := by ring
          _ ≤ n := hqt
      exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h1 hs₀_pos)
    have hseg_eq : subword x (q * s₀ + t * s₀) s₀ (by omega) =
        partitionSegment x ⟨q + t, hlt_div⟩ hs₀_dvd := by
      funext j; simp only [subword_apply, partitionSegment_apply]
      exact congrArg x (Fin.ext (by dsimp; ring))
    have hseg_bal := hseg hs₀_dvd ⟨q + t, hlt_div⟩
    rw [isGCGloballyBalanced_def, ← hseg_eq, abs_le] at hseg_bal
    have hseg_low : (0.5 - ε) * (s₀ : ℝ) ≤
        (gcWeight (subword x (q * s₀ + t * s₀) s₀ (by omega)) : ℝ) := by
      have h1 : 0.5 - ε ≤
          (gcWeight (subword x (q * s₀ + t * s₀) s₀ (by omega)) : ℝ) / (s₀ : ℝ) := by
        linarith [hseg_bal.1]
      exact (le_div_iff₀ hs₀_real).mp h1
    have hseg_high : (gcWeight (subword x (q * s₀ + t * s₀) s₀ (by omega)) : ℝ) ≤
        (0.5 + ε) * (s₀ : ℝ) := by
      have h1 : (gcWeight (subword x (q * s₀ + t * s₀) s₀ (by omega)) : ℝ) / (s₀ : ℝ) ≤
          0.5 + ε := by
        linarith [hseg_bal.2]
      exact (div_le_iff₀ hs₀_real).mp h1
    obtain ⟨ih_low, ih_high⟩ := ih (by omega)
    rw [hsplit, Nat.cast_add]
    have hcast : (((t + 1) * s₀ : ℕ) : ℝ) = ((t * s₀ : ℕ) : ℝ) + (s₀ : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact ⟨by linarith, by linarith⟩

/-- For $0 < s_0$, $0 < s$, and $\varepsilon \le 0.5$,
$\varepsilon \le \mathrm{localBalanceDelta}(s_0, s, \varepsilon)$. -/
theorem le_localBalanceDelta {s₀ s : ℕ} {ε : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) (hε_half : ε ≤ 0.5) :
    ε ≤ localBalanceDelta s₀ s ε := by
  rw [localBalanceDelta_def, le_add_iff_nonneg_left]
  have hs₀1 : (0 : ℝ) ≤ (s₀ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
    linarith
  have h12 : (0 : ℝ) ≤ 1 - 2 * ε := by linarith
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  exact div_nonneg (mul_nonneg hs₀1 h12) hs_real.le

/-- For $0 < s_0$, $0 < s$, and $0 < \varepsilon \le 0.5$,
$0 < \mathrm{localBalanceDelta}(s_0, s, \varepsilon)$. -/
theorem localBalanceDelta_pos {s₀ s : ℕ} {ε : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) (hε_pos : 0 < ε)
    (hε_half : ε ≤ 0.5) : 0 < localBalanceDelta s₀ s ε :=
  hε_pos.trans_le (le_localBalanceDelta hs₀ hs hε_half)

/-- For $0 < s_0$, $2 s_0 < s$, and $\varepsilon < 0.5$, Lemma 7's local GC-balance tolerance
satisfies $\delta = \frac{(s_0 - 1)(1 - 2\varepsilon)}{s} + \varepsilon < 0.5$. -/
theorem localBalanceDelta_lt_half {s₀ s : ℕ} {ε : ℝ} (hs₀ : 0 < s₀) (h2s₀ : 2 * s₀ < s)
    (hε_half : ε < 0.5) : localBalanceDelta s₀ s ε < 0.5 := by
  rw [localBalanceDelta_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.mpr (lt_trans (Nat.mul_pos (by decide) hs₀) h2s₀)
  have h12 : (0 : ℝ) < 1 - 2 * ε := by linarith
  have h2s₀_r : 2 * ((s₀ : ℝ) - 1) < (s : ℝ) := by
    have h1 : (2 * s₀ : ℝ) < (s : ℝ) := by exact_mod_cast h2s₀
    linarith
  have hdiv : (((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) < (1 - 2 * ε) / 2 := by
    rw [div_lt_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- **Lemma 7 (`\label{lemma-local}`, sequence level)**: let $\varepsilon < 0.5$ and
$n, s, s_0 \in \mathbb{N}$ with $s_0 \mid n$ and $2 s_0 < s \le n$. Every
GC-$(s_0, \varepsilon)$-partition balanced sequence $\bm{x} \in \Sigma_{\mathrm{DNA}}^n$ is
GC-$(s, \delta)$-locally balanced with
$\delta = \frac{(s_0 - 1)(1 - 2\varepsilon)}{s} + \varepsilon$. -/
theorem IsGCPartitionBalanced.isGCLocallyBalanced {n s s₀ : ℕ} {ε : ℝ}
    {x : Fin n → DNABase} (hε_half : ε < 0.5)
    (h2s₀ : 2 * s₀ < s) (hsn : s ≤ n) (hpart : IsGCPartitionBalanced s₀ ε x) :
    IsGCLocallyBalanced s (localBalanceDelta s₀ s ε) x := by
  obtain ⟨hs₀_pos, _, _⟩ := (isGCPartitionBalanced_def s₀ ε x).mp hpart
  have hs_pos : 0 < s := by omega
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  rw [isGCLocallyBalanced_def]
  refine ⟨hs_pos, hsn, fun j hj ↦ ?_⟩
  let a : ℕ := if j % s₀ = 0 then 0 else s₀ - j % s₀
  let q : ℕ := if j % s₀ = 0 then j / s₀ else j / s₀ + 1
  have ha_lt : a < s₀ := by
    dsimp [a]; split_ifs with hmod
    · exact hs₀_pos
    · have := Nat.mod_lt j hs₀_pos; omega
  have hja : j + a = q * s₀ := by
    dsimp [a, q]; split_ifs with hmod
    · have hdiv := Nat.div_add_mod j s₀; rw [hmod, add_zero, mul_comm] at hdiv; omega
    · have hdiv := Nat.div_add_mod j s₀; have hlt := Nat.mod_lt j hs₀_pos
      have hmul : (j / s₀ + 1) * s₀ = s₀ * (j / s₀) + s₀ := by ring
      omega
  let t : ℕ := (s - a) / s₀
  let b : ℕ := (s - a) % s₀
  have hb_lt : b < s₀ := Nat.mod_lt (s - a) hs₀_pos
  have hts₀_b : t * s₀ + b = s - a := by
    dsimp [t, b]; rw [mul_comm, Nat.div_add_mod]
  have hs_decomp : a + (t * s₀ + b) = s := by omega
  have h_decomp_sub :
      gcWeight (subword x j s hj) =
        gcWeight (subword x j a (by omega)) +
          gcWeight (subword x (q * s₀) (t * s₀) (by omega)) +
          gcWeight (subword x (q * s₀ + t * s₀) b (by omega)) := by
    have h0 := gcWeight_subword_congr x rfl hs_decomp.symm hj (by omega)
    have hsplit1 := gcWeight_subword_add x j a (t * s₀ + b) (by omega)
    have hsplit2 := gcWeight_subword_add x (j + a) (t * s₀) b (by omega)
    have h1 := gcWeight_subword_congr x hja rfl (by omega)
      (show q * s₀ + t * s₀ ≤ n by omega)
    have h2 := gcWeight_subword_congr x (show j + a + t * s₀ = q * s₀ + t * s₀ by omega) rfl
      (by omega) (show q * s₀ + t * s₀ + b ≤ n by omega)
    omega
  obtain ⟨hmid_low, hmid_high⟩ :=
    gcWeight_subword_mul_bounds_of_isGCPartitionBalanced hpart hs₀_pos q t (by omega)
  have hpre_le : (gcWeight (subword x j a (by omega)) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast gcWeight_le_length (subword x j a (by omega))
  have hsuf_le : (gcWeight (subword x (q * s₀ + t * s₀) b (by omega)) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast gcWeight_le_length (subword x (q * s₀ + t * s₀) b (by omega))
  have hpre_nonneg : (0 : ℝ) ≤ (gcWeight (subword x j a (by omega)) : ℝ) := Nat.cast_nonneg _
  have hsuf_nonneg : (0 : ℝ) ≤ (gcWeight (subword x (q * s₀ + t * s₀) b (by omega)) : ℝ) :=
    Nat.cast_nonneg _
  have hab_le_nat : a + b ≤ 2 * (s₀ - 1) := by omega
  have hab_le : (a : ℝ) + (b : ℝ) ≤ 2 * ((s₀ : ℝ) - 1) := by
    have h1 : ((a + b : ℕ) : ℝ) ≤ ((2 * (s₀ - 1) : ℕ) : ℝ) := by exact_mod_cast hab_le_nat
    have hs₀1 : ((s₀ - 1 : ℕ) : ℝ) = (s₀ : ℝ) - 1 := by
      rw [Nat.cast_sub hs₀_pos, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hs₀1] at h1
    exact h1
  have hab_nonneg : (0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by positivity
  have hts₀_real : ((t * s₀ : ℕ) : ℝ) = (s : ℝ) - ((a : ℝ) + (b : ℝ)) := by
    have h1 : (a : ℝ) + (((t * s₀ : ℕ) : ℝ) + (b : ℝ)) = (s : ℝ) := by
      exact_mod_cast hs_decomp
    linarith
  have hw_eq : (gcWeight (subword x j s hj) : ℝ) =
      (gcWeight (subword x j a (by omega)) : ℝ) +
        (gcWeight (subword x (q * s₀) (t * s₀) (by omega)) : ℝ) +
        (gcWeight (subword x (q * s₀ + t * s₀) b (by omega)) : ℝ) := by
    exact_mod_cast h_decomp_sub
  rw [isGCGloballyBalanced_def, localBalanceDelta_def, abs_le]
  have hlow_mul : (0.5 - ((((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε)) * (s : ℝ) ≤
      (gcWeight (subword x j s hj) : ℝ) := by
    have hlhs : (0.5 - ((((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε)) * (s : ℝ) =
        (0.5 - ε) * ((s : ℝ) - 2 * ((s₀ : ℝ) - 1)) := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hs_real.ne']; ring
    have hstep : (0.5 - ε) * ((s : ℝ) - 2 * ((s₀ : ℝ) - 1)) ≤
        (0.5 - ε) * ((t * s₀ : ℕ) : ℝ) := by
      rw [hts₀_real]; nlinarith
    linarith
  have hhigh_mul : (gcWeight (subword x j s hj) : ℝ) ≤
      (0.5 + ((((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε)) * (s : ℝ) := by
    have hrhs : (0.5 + ((((s₀ : ℝ) - 1) * (1 - 2 * ε)) / (s : ℝ) + ε)) * (s : ℝ) =
        (0.5 + ε) * (s : ℝ) + (1 - 2 * ε) * ((s₀ : ℝ) - 1) := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hs_real.ne']; ring
    have hstep : (0.5 + ε) * ((t * s₀ : ℕ) : ℝ) + ((a : ℝ) + (b : ℝ)) ≤
        (0.5 + ε) * (s : ℝ) + (1 - 2 * ε) * ((s₀ : ℝ) - 1) := by
      rw [hts₀_real]; nlinarith
    linarith
  constructor
  · have hdiv := (le_div_iff₀ hs_real).mpr hlow_mul; linarith
  · have hdiv := (div_le_iff₀ hs_real).mpr hhigh_mul; linarith

/-- **Lemma 7 (`\label{lemma-local}`, code level)**: if $\varepsilon < 0.5$, $s_0 \mid n$,
$2 s_0 < s \le n$, and $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^n$ is a
GC-$(s_0, \varepsilon)$-partition balanced code, then $\mathcal{C}$ is a
GC-$(s, \delta)$-locally balanced code with
$\delta = \frac{(s_0 - 1)(1 - 2\varepsilon)}{s} + \varepsilon$. -/
theorem isGCLocallyBalancedCode_of_isGCPartitionBalancedCode {n s s₀ : ℕ} {ε : ℝ}
    {C : Set (Fin n → DNABase)} (hε_half : ε < 0.5)
    (h2s₀ : 2 * s₀ < s) (hsn : s ≤ n) (hC : IsGCPartitionBalancedCode s₀ ε C) :
    IsGCLocallyBalancedCode s (localBalanceDelta s₀ s ε) C := by
  rw [isGCLocallyBalancedCode_def]
  rw [isGCPartitionBalancedCode_def] at hC
  exact fun x hx ↦ (hC x hx).isGCLocallyBalanced hε_half h2s₀ hsn

/-! ### Construction IV: GC-$(s, \delta)$-Locally Balanced Codes with Single-Edit Correction -/

/-- The GC-$(s, \delta)$-locally balanced DNA code
$\mathcal{C}_{\mathrm{local}} = \mathcal{C}_e^{t_{\mathrm{rep}}} \subseteq
\Sigma_{\mathrm{DNA}}^{((n+4)t) \cdot t_{\mathrm{rep}}}$ of Construction IV. -/
noncomputable def codeLocal {F : Type*} [Field F] [Fintype F] (r n t t_rep : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) : Finset (Fin (((n + 4) * t) * t_rep) → DNABase) :=
  partitionConcatCode t_rep (codeCe r n t eIdx π)

theorem codeLocal_def {F : Type*} [Field F] [Fintype F] (r n t t_rep : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) :
    codeLocal r n t t_rep eIdx π = partitionConcatCode t_rep (codeCe r n t eIdx π) := by rfl

/-- For all parameters, $\mathcal{C}_{\mathrm{local}}$ is nonempty. -/
theorem codeLocal_nonempty {F : Type*} [Field F] [Fintype F] (r n t t_rep : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) : (codeLocal r n t t_rep eIdx π).Nonempty := by
  rw [codeLocal_def, ← Finset.card_pos, card_partitionConcatCode]
  exact pow_pos (codeCe_nonempty r n t eIdx π).card_pos t_rep

/-- Cardinality of $\mathcal{C}_{\mathrm{local}}$:
$|\mathcal{C}_{\mathrm{local}}| = |\mathcal{C}_e|^{t_{\mathrm{rep}}} =
|F|^{(t - r) t_{\mathrm{rep}}}$ when $\pi$ is injective. -/
theorem card_codeLocal {F : Type*} [Field F] [Fintype F] (r n t t_rep : ℕ)
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π) :
    (codeLocal r n t t_rep eIdx π).card = ((Fintype.card F) ^ (t - r)) ^ t_rep := by
  rw [codeLocal_def, card_partitionConcatCode, card_codeCe r n t eIdx hπ_inj]

/-- Code rate of $\mathcal{C}_{\mathrm{local}}$: for $0 < t$ and $0 < t_{\mathrm{rep}}$,
$\mathrm{rate}(\mathcal{C}_{\mathrm{local}}) = \mathrm{rate}(\mathcal{C}_e)$. -/
theorem codeRate_codeLocal {F : Type*} [Field F] [Fintype F] {r n t t_rep : ℕ}
    (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    (π : F → Fin (n + 4) → DNABase) (ht : 0 < t) (ht_rep : 0 < t_rep) :
    codeRate (((n + 4) * t) * t_rep) (codeLocal r n t t_rep eIdx π) =
      codeRate ((n + 4) * t) (codeCe r n t eIdx π) := by
  rw [codeLocal_def]
  exact codeRate_partitionConcatCode (Nat.mul_pos (by omega) ht) ht_rep _

/-- Every codeword in $\mathcal{C}_{\mathrm{local}}$ satisfies `IsExtendedConstrainedWord ℓ ε`
under the Construction II/IV hypotheses. -/
theorem isExtendedConstrainedWord_of_mem_codeLocal {F : Type*} [Field F] [Fintype F]
    {r n t t_rep ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t)
    (ht_rep : 0 < t_rep) (hℓ : 2 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn)
    {w : Fin (((n + 4) * t) * t_rep) → DNABase} (hw : w ∈ codeLocal r n t t_rep eIdx π) :
    IsExtendedConstrainedWord ℓ ε w := by
  rw [codeLocal_def] at hw
  obtain ⟨B, hB, rfl⟩ := mem_partitionConcatCode.mp hw
  exact isExtendedConstrainedWord_concatBlocks ht_rep hℓ fun i ↦
    isExtendedConstrainedWord_of_mem_codeCe eIdx ht hℓ
      (fun a ↦ isExtendedConstrainedWord_of_mem_extendedSet hn (by omega) hε hε_half hn2 hn_log
        (hπ a))
      (hB i)

/-- Construction IV ($3$-SSA): $\mathcal{C}_{\mathrm{local}}$ is a $3$-SSA DNA code. -/
theorem isSSACode_codeLocal {F : Type*} [Field F] [Fintype F]
    {r n t t_rep ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t)
    (ht_rep : 0 < t_rep) (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsSSACode 3 (codeLocal r n t t_rep eIdx π : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) := by
  rw [isSSACode_def]
  exact fun _ hw ↦
    (isExtendedConstrainedWord_of_mem_codeLocal hn ht ht_rep (by omega) hε hε_half hn2 hn_log hπ
      hw).isSSA

/-- Construction IV ($\ell$-RLL): $\mathcal{C}_{\mathrm{local}}$ is an $\ell$-run-length limited
DNA code. -/
theorem isRunLengthLimitedCode_codeLocal {F : Type*} [Field F] [Fintype F]
    {r n t t_rep ℓ : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t)
    (ht_rep : 0 < t_rep) (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsRunLengthLimitedCode ℓ
      (codeLocal r n t t_rep eIdx π : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) := by
  rw [isRunLengthLimitedCode_def]
  exact fun _ hw ↦
    (isExtendedConstrainedWord_of_mem_codeLocal hn ht ht_rep (by omega) hε hε_half hn2 hn_log hπ
      hw).isRunLengthLimited

/-- Construction IV (local GC balance): for $2 ((n + 4) t) < s \le ((n + 4) t) t_{\mathrm{rep}}$
and $0 < \varepsilon < 0.5$, $\mathcal{C}_{\mathrm{local}}$ is a
GC-$(s, \delta)$-locally balanced DNA code with
$\delta = \mathrm{localBalanceDelta}((n + 4) t, s, \varepsilon)$. -/
theorem isGCLocallyBalancedCode_codeLocal {F : Type*} [Field F] [Fintype F]
    {r n t t_rep ℓ s : ℕ} {ε : ℝ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t)
    (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (h2s₀ : 2 * ((n + 4) * t) < s) (hsn : s ≤ ((n + 4) * t) * t_rep)
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) :
    IsGCLocallyBalancedCode s (localBalanceDelta ((n + 4) * t) s ε)
      (codeLocal r n t t_rep eIdx π : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) := by
  rw [codeLocal_def]
  exact isGCLocallyBalancedCode_of_isGCPartitionBalancedCode hε_half h2s₀ hsn
    (isGCPartitionBalancedCode_partitionConcatCode t_rep (Nat.mul_pos (by omega) ht)
      (isGCGloballyBalancedCode_codeCe hn ht hℓ hε hε_half hn2 hn_log hπ))

/-- For any two block families $B_1, B_2 : \mathrm{Fin}\,t \to \mathrm{Fin}\,m \to \alpha$ and any
block index $q \in \mathrm{Fin}\,t$, the nucleotide Hamming distance on block $q$ is bounded above
by the total Hamming distance of `concatBlocks B₁` and `concatBlocks B₂`. -/
theorem hammingDist_block_le_hammingDist_concatBlocks {t m : ℕ} {α : Type*} [DecidableEq α]
    (B₁ B₂ : Fin t → Fin m → α) (q : Fin t) :
    hammingDist (B₁ q) (B₂ q) ≤ hammingDist (concatBlocks B₁) (concatBlocks B₂) := by
  let f : Fin m → Fin (m * t) := fun r ↦ ⟨q.val * m + r.val, by
    calc q.val * m + r.val < q.val * m + m := Nat.add_lt_add_left r.isLt _
      _ = (q.val + 1) * m := by ring
      _ ≤ t * m := Nat.mul_le_mul_right m q.isLt
      _ = m * t := mul_comm t m⟩
  refine Finset.card_le_card_of_injOn f (fun r hr ↦ ?_) (fun r₁ _ r₂ _ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [f]; rw [concatBlocks_apply_mul_add, concatBlocks_apply_mul_add]; exact hr.2
  · have hval := congrArg Fin.val heq; dsimp [f] at hval; exact Fin.ext (by omega)

/-- If every pair of distinct codewords in $C \subseteq \Sigma_{\mathrm{DNA}}^{s_0}$ has Hamming
distance at least $d$, then every pair of distinct codewords in `partitionConcatCode t C` also has
Hamming distance at least $d$. -/
theorem le_hammingDist_of_mem_partitionConcatCode {s₀ t d : ℕ} {C : Finset (Fin s₀ → DNABase)}
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ hammingDist c₁ c₂)
    {w₁ w₂ : Fin (s₀ * t) → DNABase}
    (hw₁ : w₁ ∈ partitionConcatCode t C) (hw₂ : w₂ ∈ partitionConcatCode t C) (hne : w₁ ≠ w₂) :
    d ≤ hammingDist w₁ w₂ := by
  obtain ⟨B₁, hB₁, rfl⟩ := mem_partitionConcatCode.mp hw₁
  obtain ⟨B₂, hB₂, rfl⟩ := mem_partitionConcatCode.mp hw₂
  have hex : ∃ q : Fin t, B₁ q ≠ B₂ q := by
    by_contra! hall; exact hne (congrArg concatBlocks (funext hall))
  obtain ⟨q, hq_ne⟩ := hex
  exact (hd (B₁ q) (hB₁ q) (B₂ q) (hB₂ q) hq_ne).trans
    (hammingDist_block_le_hammingDist_concatBlocks B₁ B₂ q)

/-- Construction IV (minimum Hamming distance $\ge 3$): when $\pi$ is injective, any two distinct
codewords in $\mathcal{C}_{\mathrm{local}}$ have Hamming distance at least $3$. -/
theorem three_le_hammingDist_of_mem_codeLocal {F : Type*} [Field F] [Fintype F]
    {r n t t_rep : ℕ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    {w₁ w₂ : Fin (((n + 4) * t) * t_rep) → DNABase}
    (hw₁ : w₁ ∈ codeLocal r n t t_rep eIdx π) (hw₂ : w₂ ∈ codeLocal r n t t_rep eIdx π)
    (hne : w₁ ≠ w₂) : 3 ≤ hammingDist w₁ w₂ := by
  rw [codeLocal_def] at hw₁ hw₂
  exact le_hammingDist_of_mem_partitionConcatCode
    (fun _ hc₁ _ hc₂ hc_ne ↦ three_le_hammingDist_of_mem_codeCe hπ_inj hc₁ hc₂ hc_ne)
    hw₁ hw₂ hne

/-- Construction IV (single-edit-error correction): when $\pi$ is injective, for any
$(a, b) \in \mathbb{Z}_N \times \mathbb{Z}_4$ ($N = ((n + 4) t) t_{\mathrm{rep}}$),
$\mathcal{C}_{a,b} = \mathcal{C}_{\mathrm{local}} \cap \mathrm{T}_{a,b}(N; 4)$ corrects any single
edit error (deletion, insertion, or substitution). -/
theorem vtIntersectDNACode_codeLocal_single_edit_unique {F : Type*} [Field F] [Fintype F]
    {r n t t_rep : ℕ} {eIdx : Fin t ≃ Projectivization F (Fin r → F)}
    {π : F → Fin (n + 4) → DNABase} (hπ_inj : Function.Injective π)
    (a : ZMod (((n + 4) * t) * t_rep)) (b : ZMod 4)
    {c₁ c₂ : Fin (((n + 4) * t) * t_rep) → DNABase}
    (hc₁ : c₁ ∈ vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a b)
    (hc₂ : c₂ ∈ vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a b)
    (w : List DNABase)
    (hed₁ : List.editDist (List.ofFn c₁) w ≤ 1)
    (hed₂ : List.editDist (List.ofFn c₂) w ≤ 1) : c₁ = c₂ :=
  vtIntersectDNACode_single_edit_unique
    (fun _ hw₁ _ hw₂ hne ↦ three_le_hammingDist_of_mem_codeLocal hπ_inj hw₁ hw₂ hne)
    a b hc₁ hc₂ w hed₁ hed₂

/-- **Construction IV VT-intersection theorem**: under the hypotheses of Construction IV
($3 \le \ell$, $0 < \varepsilon < 0.5$, $2 \le n$, $(1/\varepsilon^2)\log_e n < n$, $0 < t$,
$0 < t_{\mathrm{rep}}$, $2 ((n + 4) t) < s \le ((n + 4) t) t_{\mathrm{rep}}$, and $\pi : F \to S$
injective), setting $s_0 = (n + 4) t$ and $N = s_0 t_{\mathrm{rep}}$, there exist VT parameters
$(a_0, b_0) \in \mathbb{Z}_N \times \mathbb{Z}_4$ such that the DNA code
$\mathcal{C}_{a_0, b_0} = \mathcal{C}_{\mathrm{local}} \cap \mathrm{T}_{a_0, b_0}(N; 4)$ satisfies:
1. $3$-SSA (`IsSSACode 3`),
2. $\ell$-run-length limit (`IsRunLengthLimitedCode ℓ`),
3. GC-$(s, \delta)$-local balance (`IsGCLocallyBalancedCode s (localBalanceDelta s₀ s ε)`),
4. single-edit-error correction (any received word is within Levenshtein edit distance $1$ of at
   most one codeword),
5. cardinality bound $|\mathcal{C}_e|^{t_{\mathrm{rep}}} \le 4 N\,|\mathcal{C}_{a_0, b_0}|$, and
6. rate lower bound $\mathrm{rate}(\mathcal{C}_e) - \frac{2 + \log_2 N}{N} \le
   \mathrm{rate}(\mathcal{C}_{a_0, b_0})$. -/
theorem exists_constructionIV_vtIntersectDNACode {F : Type*} [Field F] [Fintype F]
    {r n t t_rep ℓ s : ℕ} {ε : ℝ} (eIdx : Fin t ≃ Projectivization F (Fin r → F))
    {π : F → Fin (n + 4) → DNABase} (hn : 0 < n) (ht : 0 < t)
    (ht_rep : 0 < t_rep) (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ))
    (h2s₀ : 2 * ((n + 4) * t) < s) (hsn : s ≤ ((n + 4) * t) * t_rep)
    (hπ : ∀ a : F, π a ∈ extendedSet ℓ ε n hn) (hπ_inj : Function.Injective π) :
    ∃ (a₀ : ZMod (((n + 4) * t) * t_rep)) (b₀ : ZMod 4),
      let C_ab := vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀ b₀
      IsSSACode 3 (C_ab : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) ∧
        IsRunLengthLimitedCode ℓ (C_ab : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) ∧
        IsGCLocallyBalancedCode s (localBalanceDelta ((n + 4) * t) s ε)
          (C_ab : Set (Fin (((n + 4) * t) * t_rep) → DNABase)) ∧
        (∀ c₁ ∈ C_ab, ∀ c₂ ∈ C_ab, ∀ w : List DNABase,
          List.editDist (List.ofFn c₁) w ≤ 1 → List.editDist (List.ofFn c₂) w ≤ 1 → c₁ = c₂) ∧
        (codeCe r n t eIdx π).card ^ t_rep ≤ (4 * (((n + 4) * t) * t_rep)) * C_ab.card ∧
        codeRate ((n + 4) * t) (codeCe r n t eIdx π) -
          (2 + Real.logb 2 ((((n + 4) * t) * t_rep : ℕ) : ℝ)) /
            ((((n + 4) * t) * t_rep : ℕ) : ℝ) ≤
          codeRate (((n + 4) * t) * t_rep) C_ab := by
  have hN : 0 < ((n + 4) * t) * t_rep := Nat.mul_pos (Nat.mul_pos (by omega) ht) ht_rep
  have hClocal_ne : (codeLocal r n t t_rep eIdx π).Nonempty :=
    codeLocal_nonempty r n t t_rep eIdx π
  obtain ⟨a₀', b₀', hcard_le, _⟩ :=
    exists_le_mul_card_vtIntersectDNACode hN (codeLocal r n t t_rep eIdx π)
  refine ⟨a₀', b₀', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSSACode_def]; intro c hc
    exact (isSSACode_def 3 _).mp
      (isSSACode_codeLocal hn ht ht_rep hℓ hε hε_half hn2 hn_log hπ)
      c (vtIntersectDNACode_subset _ a₀' b₀' hc)
  · rw [isRunLengthLimitedCode_def]; intro c hc
    exact (isRunLengthLimitedCode_def ℓ _).mp
      (isRunLengthLimitedCode_codeLocal hn ht ht_rep hℓ hε hε_half hn2 hn_log hπ)
      c (vtIntersectDNACode_subset _ a₀' b₀' hc)
  · rw [isGCLocallyBalancedCode_def]; intro c hc
    exact (isGCLocallyBalancedCode_def s _ _).mp
      (isGCLocallyBalancedCode_codeLocal hn ht hℓ hε hε_half hn2 hn_log h2s₀ hsn hπ)
      c (vtIntersectDNACode_subset _ a₀' b₀' hc)
  · intro c₁ hc₁ c₂ hc₂ w hed₁ hed₂
    exact vtIntersectDNACode_codeLocal_single_edit_unique hπ_inj a₀' b₀' hc₁ hc₂ w hed₁ hed₂
  · simpa [codeLocal_def, card_partitionConcatCode] using hcard_le
  · have hC_pos : 0 < (codeLocal r n t t_rep eIdx π).card := hClocal_ne.card_pos
    have hvt_pos :
        0 < (vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀' b₀').card := by
      by_contra h0
      have h0' : (vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀' b₀').card = 0 := by omega
      rw [h0', mul_zero] at hcard_le; omega
    have hlog_le : Real.logb 2 ((codeLocal r n t t_rep eIdx π).card : ℝ) ≤
        Real.logb 2 (((4 * (((n + 4) * t) * t_rep)) *
          (vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀' b₀').card : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hC_pos)
        (by exact_mod_cast hcard_le)
    have hlog_split :
        Real.logb 2 (((4 * (((n + 4) * t) * t_rep)) *
          (vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀' b₀').card : ℕ) : ℝ) =
        2 + Real.logb 2 ((((n + 4) * t) * t_rep : ℕ) : ℝ) +
          Real.logb 2 ((vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀' b₀').card : ℝ) := by
      push_cast
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) (by positivity)]
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_ofNat, mul_one]
      rw [hlog4]
    rw [hlog_split] at hlog_le
    rw [← codeRate_codeLocal eIdx π ht ht_rep, codeRate_def, codeRate_def, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Construction IV unified existence theorem**: given only the paper's parameters
$(F, \ell, n, r, t_{\mathrm{rep}}, s, \varepsilon)$ with $3 \le \ell$, $0 < \varepsilon < 0.5$,
$2 \le n$, $(1/\varepsilon^2)\log_e n < n$, $0 < r$, $|F| \le |S|$, $0 < t_{\mathrm{rep}}$, and
$2 s_0 < s \le s_0 t_{\mathrm{rep}}$ where $t = \frac{|F|^r - 1}{|F| - 1}$, $s_0 = (n + 4) t$,
and $N = s_0 t_{\mathrm{rep}}$, there exist `eIdx`, `π`, and VT parameters
$(a_0, b_0) \in \mathbb{Z}_N \times \mathbb{Z}_4$ such that
$\mathcal{C}_{a_0, b_0} = \mathcal{C}_{\mathrm{local}} \cap \mathrm{T}_{a_0, b_0}(N; 4)$ is
nonempty, $3$-SSA, $\ell$-run-length limited, GC-$(s, \delta)$-locally balanced with
$\delta = \mathrm{localBalanceDelta}(s_0, s, \varepsilon) < 0.5$, single-edit-error correcting,
satisfies $|F|^{(t - r) t_{\mathrm{rep}}} \le 4 N\,|\mathcal{C}_{a_0, b_0}|$, and satisfies
$\mathrm{rate}(\mathcal{C}_e) - \frac{2 + \log_2 N}{N} \le \mathrm{rate}(\mathcal{C}_{a_0, b_0})$.
-/
theorem exists_constructionIV_code {F : Type*} [Field F] [Fintype F]
    {ℓ n r t_rep s : ℕ} {ε : ℝ}
    (hℓ : 3 ≤ ℓ) (hε : 0 < ε) (hε_half : ε < 0.5) (hn2 : 2 ≤ n)
    (hn_log : (1 / ε ^ 2) * Real.log (n : ℝ) < (n : ℝ)) (hr : 0 < r)
    (hcard : Fintype.card F ≤ (extendedSet ℓ ε n (by omega)).card)
    (ht_rep : 0 < t_rep)
    (h2s₀ : 2 * ((n + 4) * (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1))) < s)
    (hsn : s ≤ ((n + 4) * (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1))) * t_rep) :
    let t := ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)
    let s₀ := (n + 4) * t
    let N := s₀ * t_rep
    ∃ (eIdx : Fin t ≃ Projectivization F (Fin r → F))
      (π : F → Fin (n + 4) → DNABase) (a₀ : ZMod N) (b₀ : ZMod 4),
      let C_ab := vtIntersectDNACode (codeLocal r n t t_rep eIdx π) a₀ b₀
      C_ab.Nonempty ∧
      IsSSACode 3 (C_ab : Set (Fin N → DNABase)) ∧
      IsRunLengthLimitedCode ℓ (C_ab : Set (Fin N → DNABase)) ∧
      IsGCLocallyBalancedCode s (localBalanceDelta s₀ s ε) (C_ab : Set (Fin N → DNABase)) ∧
      localBalanceDelta s₀ s ε < 0.5 ∧
      (∀ c₁ ∈ C_ab, ∀ c₂ ∈ C_ab, ∀ w : List DNABase,
        List.editDist (List.ofFn c₁) w ≤ 1 → List.editDist (List.ofFn c₂) w ≤ 1 → c₁ = c₂) ∧
      (Fintype.card F) ^ ((t - r) * t_rep) ≤ (4 * N) * C_ab.card ∧
      codeRate s₀ (codeCe r n t eIdx π) - (2 + Real.logb 2 (N : ℝ)) / (N : ℝ) ≤
        codeRate N C_ab := by
  dsimp only
  obtain ⟨eIdx, π, hπ_inj, hπ, -, -, -, -, -, hcard_Ce, -⟩ :=
    exists_constructionII_codeCe hℓ hε hε_half hn2 hn_log hr hcard
  have hv : (fun _ : Fin r ↦ (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hr⟩)
  have ht : 0 < ((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) :=
    (eIdx.symm (Projectivization.mk F (fun _ : Fin r ↦ (1 : F)) hv)).pos
  have hs₀ : 0 < (n + 4) * (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1)) :=
    Nat.mul_pos (by omega) ht
  obtain ⟨a₀, b₀, hSSA, hRLL, hLoc, hed, hcard_pow, hrate⟩ :=
    exists_constructionIV_vtIntersectDNACode eIdx (by omega) ht ht_rep hℓ hε hε_half hn2 hn_log
      h2s₀ hsn hπ hπ_inj
  have hcard_ab :
      (Fintype.card F) ^
          ((((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) - r) * t_rep) ≤
        (4 * (((n + 4) * (((Fintype.card F) ^ r - 1) / (Fintype.card F - 1))) * t_rep)) *
          (vtIntersectDNACode (codeLocal r n _ t_rep eIdx π) a₀ b₀).card := by
    rw [pow_mul, ← hcard_Ce]; exact hcard_pow
  have hne : (vtIntersectDNACode (codeLocal r n _ t_rep eIdx π) a₀ b₀).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : 0 < (Fintype.card F) ^
        ((((Fintype.card F) ^ r - 1) / (Fintype.card F - 1) - r) * t_rep) :=
      pow_pos Fintype.card_pos _
    by_contra h0
    have h0' : (vtIntersectDNACode (codeLocal r n _ t_rep eIdx π) a₀ b₀).card = 0 := by omega
    rw [h0', mul_zero] at hcard_ab; omega
  exact ⟨eIdx, π, a₀, b₀, hne, hSSA, hRLL, hLoc,
    localBalanceDelta_lt_half hs₀ h2s₀ hε_half, hed, hcard_ab, hrate⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity witness for Construction I (Section III):
for $(m, \ell, n, t) = (3, 4, 11, 1)$ (the paper's Remark 1 benchmark regime),
`constructionICode 3 4 11 1` is a nonempty DNA code of length $13$ that is simultaneously $3$-SSA
and $4$-run-length limited. -/
theorem constructionICode_benchmark_nonempty_and_constrained :
    (constructionICode 3 4 11 1 (by omega)).Nonempty ∧
      IsSSACode 3
        (constructionICode 3 4 11 1 (by omega) : Set (Fin ((11 + 2) * 1) → DNABase)) ∧
      IsRunLengthLimitedCode 4
        (constructionICode 3 4 11 1 (by omega) : Set (Fin ((11 + 2) * 1) → DNABase)) := by
  refine ⟨?_, isSSACode_constructionICode (m := 3) (ℓ := 4) (n := 11) (t := 1) (by omega),
    isRunLengthLimitedCode_constructionICode (m := 3) (ℓ := 4) (n := 11) (t := 1)
      (by omega) (by omega) (by decide)⟩
  rw [← Finset.card_pos, card_constructionICode (m := 3) (ℓ := 4) (n := 11) (t := 1)
    (by omega) (by omega) (by decide)]
  exact Nat.mul_pos (by positivity) (card_zeroDominantSet_pos (by omega))

/-- Joint intended-domain non-vacuity witness for Section V (Lemmas 6 and 7 and VT single-edit
intersection): the explicit $2$-word extended constrained DNA code
$\mathcal{C}_0 \subseteq \Sigma_{\mathrm{DNA}}^4$ formed by $\mathrm{TCTC}$ and $\mathrm{CTCT}$ is
$3$-SSA, $3$-run-length limited, and strictly GC-balanced ($\varepsilon = 1/4 \in (0, 0.5)$); its
$3$-fold concatenation $\mathcal{C}' = \mathrm{partitionConcatCode}\,3\,\mathcal{C}_0 \subseteq
\Sigma_{\mathrm{DNA}}^{12}$ has cardinality $8$ and is simultaneously $3$-SSA, $3$-run-length
limited, GC-$(4, 1/4)$-partition balanced, and GC-$(9, \delta)$-locally balanced (with
$2 \cdot 4 < 9 \le 12$ and $\delta = \mathrm{localBalanceDelta}(4, 9, 1/4) = 5/12 < 0.5$). -/
theorem sectionV_intended_domain_nonvacuity :
    ∃ C' : Finset (Fin (4 * 3) → DNABase),
      C'.card = 8 ∧
        IsSSACode 3 (C' : Set (Fin (4 * 3) → DNABase)) ∧
        IsRunLengthLimitedCode 3 (C' : Set (Fin (4 * 3) → DNABase)) ∧
        IsGCPartitionBalancedCode 4 (1 / 4 : ℝ) (C' : Set (Fin (4 * 3) → DNABase)) ∧
        IsGCLocallyBalancedCode 9 (localBalanceDelta 4 9 (1 / 4 : ℝ))
          (C' : Set (Fin (4 * 3) → DNABase)) ∧
        localBalanceDelta 4 9 (1 / 4 : ℝ) < 0.5 := by
  let w₁ : Fin 4 → DNABase := ![.T, .C, .T, .C]
  let w₂ : Fin 4 → DNABase := ![.C, .T, .C, .T]
  let C₀ : Finset (Fin 4 → DNABase) := {w₁, w₂}
  have hcard₀ : C₀.card = 2 :=
    Finset.card_pair fun h ↦ by have := congrFun h 0; revert this; decide
  have hw₁_ext : IsExtendedConstrainedWord 3 (1 / 4 : ℝ) w₁ := by
    rw [isExtendedConstrainedWord_iff]
    refine ⟨by omega, ?_, ?_, ?_, by simp [w₁], by simp [w₁], by decide,
      by simp [w₁], by simp [w₁], by decide⟩
    · rw [isTCDominant_iff_mul]; intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : i ≤ 1) with rfl | rfl <;>
      · rw [tcWeight_eq_sum, Fin.sum_univ_three]; simp [subword_apply, w₁]
    · rw [isRunLengthLimited_iff_not_exists_const_succ]; intro i hi hconst
      obtain rfl : i = 0 := by omega
      have h01 := hconst 0 1; simp [w₁] at h01
    · rw [isGCGloballyBalanced_def, gcWeight_eq_sum, Fin.sum_univ_four]; simp [w₁]; norm_num
  have hw₂_ext : IsExtendedConstrainedWord 3 (1 / 4 : ℝ) w₂ := by
    rw [isExtendedConstrainedWord_iff]
    refine ⟨by omega, ?_, ?_, ?_, by simp [w₂], by simp [w₂], by decide,
      by simp [w₂], by simp [w₂], by decide⟩
    · rw [isTCDominant_iff_mul]; intro i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : i ≤ 1) with rfl | rfl <;>
      · rw [tcWeight_eq_sum, Fin.sum_univ_three]; simp [subword_apply, w₂]
    · rw [isRunLengthLimited_iff_not_exists_const_succ]; intro i hi hconst
      obtain rfl : i = 0 := by omega
      have h01 := hconst 0 1; simp [w₂] at h01
    · rw [isGCGloballyBalanced_def, gcWeight_eq_sum, Fin.sum_univ_four]; simp [w₂]; norm_num
  have hC₀_ext : ∀ w ∈ C₀, IsExtendedConstrainedWord 3 (1 / 4 : ℝ) w := fun w hw ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hC'_ext : ∀ w ∈ partitionConcatCode 3 C₀, IsExtendedConstrainedWord 3 (1 / 4 : ℝ) w := by
    intro w hw; obtain ⟨B, hB, rfl⟩ := mem_partitionConcatCode.mp hw
    exact isExtendedConstrainedWord_concatBlocks (by omega) (by omega) fun i ↦ hC₀_ext (B i) (hB i)
  have hpart :
      IsGCPartitionBalancedCode 4 (1 / 4 : ℝ)
        (partitionConcatCode 3 C₀ : Set (Fin (4 * 3) → DNABase)) :=
    isGCPartitionBalancedCode_partitionConcatCode 3 (by omega)
      ((isGCGloballyBalancedCode_def _ _).mpr fun w hw ↦ (hC₀_ext w hw).isGCGloballyBalanced)
  exact ⟨partitionConcatCode 3 C₀, by rw [card_partitionConcatCode, hcard₀]; rfl,
    (isSSACode_def 3 _).mpr fun w hw ↦ (hC'_ext w hw).isSSA,
    (isRunLengthLimitedCode_def 3 _).mpr fun w hw ↦ (hC'_ext w hw).isRunLengthLimited,
    hpart, isGCLocallyBalancedCode_of_isGCPartitionBalancedCode (by norm_num)
      (by omega) (by omega) hpart,
    localBalanceDelta_lt_half (by omega) (by omega) (by norm_num)⟩

/-- End-to-end non-vacuity witness for Construction IV (`exists_constructionIV_code`):
instantiating $(F, r, \ell, \varepsilon, n, t_{\mathrm{rep}}, s) = (\mathbb{Z}_2, 2, 3, 2/5, 20,
3, 145)$ gives $t = 3$, $s_0 = 72$, $N = 216$, and a nonempty DNA code
$\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^{216}$ produced by Construction IV that is
simultaneously $3$-SSA, $3$-run-length limited, GC-$(145, \delta)$-locally balanced with
$\delta = \mathrm{localBalanceDelta}(72, 145, 2/5) < 0.5$, single-edit-error correcting, and
satisfies $2^3 \le 4 \cdot 216 \cdot |\mathcal{C}|$. -/
theorem constructionIV_end_to_end_nonvacuity :
    ∃ C : Finset (Fin 216 → DNABase),
      C.Nonempty ∧
      IsSSACode 3 (C : Set (Fin 216 → DNABase)) ∧
      IsRunLengthLimitedCode 3 (C : Set (Fin 216 → DNABase)) ∧
      IsGCLocallyBalancedCode 145 (localBalanceDelta 72 145 (2 / 5 : ℝ))
        (C : Set (Fin 216 → DNABase)) ∧
      localBalanceDelta 72 145 (2 / 5 : ℝ) < 0.5 ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ w : List DNABase,
        List.editDist (List.ofFn c₁) w ≤ 1 → List.editDist (List.ofFn c₂) w ≤ 1 → c₁ = c₂) ∧
      2 ^ 3 ≤ (4 * 216) * C.card := by
  have hε : (0 : ℝ) < 2 / 5 := by norm_num
  have hε_half : (2 / 5 : ℝ) < 0.5 := by norm_num
  have hlog20 : Real.log (20 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
  have hn_log : (1 / (2 / 5 : ℝ) ^ 2) * Real.log ((20 : ℕ) : ℝ) < ((20 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hcard : Fintype.card (ZMod 2) ≤ (extendedSet 3 (2 / 5 : ℝ) 20 (by omega)).card := by
    rw [ZMod.card, card_extendedSet, card_codeC 3 hε (by omega) hn_log]
    have hf : 1 ≤ (zeroDomRLLSet 3 20).card :=
      (zeroDomRLLSet_nonempty (n := 20) (by omega)).card_pos
    calc 2 ≤ 2 ^ (20 - 1) * 1 := by norm_num
      _ ≤ 2 ^ (20 - 1) * (zeroDomRLLSet 3 20).card := Nat.mul_le_mul_left _ hf
  have h2s₀ :
      2 * ((20 + 4) * (((Fintype.card (ZMod 2)) ^ 2 - 1) / (Fintype.card (ZMod 2) - 1))) <
        145 := by rw [ZMod.card]; norm_num
  have hsn :
      145 ≤ ((20 + 4) * (((Fintype.card (ZMod 2)) ^ 2 - 1) / (Fintype.card (ZMod 2) - 1))) *
        3 := by rw [ZMod.card]; norm_num
  obtain ⟨eIdx, π, a₀, b₀, hne, hSSA, hRLL, hLoc, hdelta, hed, hcard_ab, -⟩ :=
    exists_constructionIV_code (F := ZMod 2) (ℓ := 3) (n := 20) (r := 2) (t_rep := 3) (s := 145)
      (ε := 2 / 5) (by omega) hε hε_half (by omega) hn_log (by omega) hcard (by omega) h2s₀ hsn
  exact ⟨vtIntersectDNACode (codeLocal 2 20 _ 3 eIdx π) a₀ b₀,
    hne, hSSA, hRLL, hLoc, hdelta, hed, hcard_ab⟩

end Papers.arxiv_2307_00221
