module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2305_17585.IndexFactorization
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Sections 6–7: Generating-Function Approach and $q$-Calculus Applications

This module formalizes Sections 6 and 7 of C. Vignat and M. Milgram,
*"Curious multisection identities by index factorization"* (`arXiv:2305.17585`,
`main.tex`, lines 859–1215):

- **Section 6**: Teixeira's identity (first proof via $\varphi(t) + \varphi(-t) = 2\varphi(t^2)$
  and telescoping, second proof via Proposition 6.1 and `dirichletEta`), weight-correction partial
  sums, Section 6 errata counterexamples (`main.tex:925, 952`), and generalized base-$b$ Teixeira
  identities.
- **Section 7**: Base-$b$ splitting of `TauCeti.qPochhammerInf`, canonical logarithm
  `qPochhammerLog`, Proposition 7.1 (base $2$ and base $3$ for integer, real, and complex
  exponents), Proposition 7.2 for $(a; q)_\infty$, and Remark 7.1 ($2$-adic valuation partition
  and reciprocal product).
-/

@[expose] public section

namespace Papers.arxiv_2305_17585

open Filter Finset
open scoped Function Topology LSeries.notation

/-! ### Auxiliary analytic telescoping and super-exponential decay lemmas -/

section Helpers

private lemma norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜] {z : 𝕜} (hz : ‖z‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖z ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hm.ne'

private lemma one_sub_pow_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - z ^ m ≠ 0 := fun h ↦ by
  have h1 : ‖z ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  linarith [norm_pow_lt_one_of_pos hz hm]

private lemma one_add_pow_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + z ^ m ≠ 0 := fun h ↦ by
  have h1 : ‖z ^ m‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  linarith [norm_pow_lt_one_of_pos hz hm]

private lemma one_sub_norm_le_norm_one_sub_pow {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - ‖z‖ ≤ ‖1 - z ^ m‖ := by
  have h1 : 1 - ‖z ^ m‖ ≤ ‖1 - z ^ m‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z ^ m)
  have h2 : ‖z ^ m‖ ≤ ‖z‖ := by
    rw [norm_pow]; simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg z) hz.le hm
  linarith

private lemma summable_pow_mul_pow_pow {b : ℕ} (hb : 2 ≤ b) {C r : ℝ} (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable fun k : ℕ ↦ C ^ k * r ^ (b ^ k) := by
  have h2r : Tendsto (fun m : ℕ ↦ C * r ^ (2 ^ m)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ r ^ (2 ^ m)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ pow_nonneg hr0 _)
        (fun m ↦ pow_le_pow_of_le_one hr0 hr1.le Nat.lt_two_pow_self.le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simpa only [mul_zero] using hpow.const_mul C
  obtain ⟨k₀, hk₀⟩ := (h2r.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [← summable_nat_add_iff k₀]
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hC _) (pow_nonneg hr0 _))
    (fun j ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C ^ k₀))
  have hexp : 2 ^ k₀ * j ≤ b ^ (j + k₀) :=
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans <|
      (by rw [add_comm, pow_add] : 2 ^ k₀ * 2 ^ j = 2 ^ (j + k₀)).le.trans
        (Nat.pow_le_pow_left hb _)
  calc C ^ (j + k₀) * r ^ (b ^ (j + k₀)) ≤ C ^ (j + k₀) * r ^ (2 ^ k₀ * j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hexp) (pow_nonneg hC _)
    _ = C ^ k₀ * (C * r ^ (2 ^ k₀)) ^ j := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ C ^ k₀ * (1 / 2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hr0 _)) hk₀.le j) (pow_nonneg hC _)

private lemma hasSum_sub_succ {u : ℕ → ℂ} (hu : Summable u) :
    HasSum (fun j : ℕ ↦ u j - u (j + 1)) (u 0) := by
  have hshift : HasSum (fun j : ℕ ↦ u (j + 1)) ((∑' j : ℕ, u j) - u 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hu.hasSum
  simpa only [sub_sub_cancel] using hu.hasSum.sub hshift

end Helpers

/-! ### Section 6.1: Teixeira's Identity, Weight Correction, and Generalized Teixeira -/

section Section6Generating

/-- Generating function $\varphi(z) = z / (1 - z)$ used in Section 6 (`main.tex:887, 985, 1032`). -/
noncomputable def genTeixeiraPhi (z : ℂ) : ℂ := z / (1 - z)

/-- Unfolding lemma for `genTeixeiraPhi`. -/
theorem genTeixeiraPhi_def (z : ℂ) : genTeixeiraPhi z = z / (1 - z) := rfl

/-- Auxiliary rational function $\chi_b(q; z) = (\sum_{r=1}^{b-1} z^r - (q - 1) z^b) / (1 - z^b)$
for arbitrary base $b$ (`main.tex:985, 1032`). -/
noncomputable def genTeixeiraChi (b : ℕ) (q z : ℂ) : ℂ :=
  ((∑ r ∈ Finset.Ico 1 b, z ^ r) - (q - 1) * z ^ b) / (1 - z ^ b)

/-- Unfolding lemma for `genTeixeiraChi`. -/
theorem genTeixeiraChi_def (b : ℕ) (q z : ℂ) :
    genTeixeiraChi b q z =
      ((∑ r ∈ Finset.Ico 1 b, z ^ r) - (q - 1) * z ^ b) / (1 - z ^ b) := rfl

/-- Functional equation $\varphi(t) + \varphi(-t) = 2 \varphi(t^2)$ (`main.tex:891`). -/
theorem teixeira_func_eq {t : ℂ} (h1 : t ≠ 1) (h2 : t ≠ -1) :
    genTeixeiraPhi t + genTeixeiraPhi (-t) = 2 * genTeixeiraPhi (t ^ 2) := by
  have h1' : 1 - t ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2' : 1 + t ≠ 0 := fun h ↦ h2 (eq_neg_of_add_eq_zero_right h)
  have h3' : 1 - t ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - t ^ 2 = (1 - t) * (1 + t) by ring]; exact mul_ne_zero h1' h2'
  simp only [genTeixeiraPhi_def, sub_neg_eq_add]
  field_simp [h1', h2', h3']; ring

private lemma teixeira_step {t : ℂ} (ht : ‖t‖ < 1) (k : ℕ) :
    (2 : ℂ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) =
      (2 : ℂ) ^ k * genTeixeiraPhi (t ^ 2 ^ k) -
        (2 : ℂ) ^ (k + 1) * genTeixeiraPhi (t ^ 2 ^ (k + 1)) := by
  have hk : 0 < 2 ^ k := Nat.pow_pos two_pos
  have hfe := teixeira_func_eq
    (fun h ↦ one_sub_pow_ne_zero ht hk (sub_eq_zero.mpr h.symm))
    (fun h ↦ one_add_pow_ne_zero ht hk (by rw [h]; ring))
  have hneg : genTeixeiraPhi (-(t ^ 2 ^ k)) = -(t ^ 2 ^ k / (1 + t ^ 2 ^ k)) := by
    simp [genTeixeiraPhi_def, neg_div]
  rw [hneg, ← pow_mul, ← pow_succ] at hfe
  rw [pow_succ]; linear_combination -(2 : ℂ) ^ k * hfe

/-- Finite telescoping partial sum for Teixeira's identity (`main.tex:885–893`). -/
theorem teixeira_partial_sum {t : ℂ} (ht : ‖t‖ < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 : ℂ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) =
      t / (1 - t) - (2 : ℂ) ^ N * (t ^ 2 ^ N / (1 - t ^ 2 ^ N)) := by
  rw [Finset.sum_congr rfl fun k _ ↦ teixeira_step ht k,
    Finset.sum_range_sub' (fun k ↦ (2 : ℂ) ^ k * genTeixeiraPhi (t ^ 2 ^ k)) N]
  simp [genTeixeiraPhi_def]

/-- **Teixeira's identity (first proof, `HasSum` form)** (`main.tex:877`, `\eqref{eq:Teixeira}`):
for $\lVert t \rVert < 1$, $\sum_{k \ge 0} 2^k \frac{t^{2^k}}{1 + t^{2^k}} = \frac{t}{1 - t}$. -/
theorem hasSum_teixeira {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ (2 : ℂ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k))) (t / (1 - t)) := by
  have hu : Summable fun k : ℕ ↦ (2 : ℂ) ^ k * genTeixeiraPhi (t ^ 2 ^ k) := by
    refine Summable.of_norm_bounded
      ((summable_pow_mul_pow_pow (b := 2) le_rfl (by norm_num : (0 : ℝ) ≤ 2)
        (norm_nonneg t) ht).div_const (1 - ‖t‖)) fun k ↦ ?_
    rw [genTeixeiraPhi_def, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_ofNat,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht)
      (one_sub_norm_le_norm_one_sub_pow ht (Nat.pow_pos two_pos))
  have hsub := hasSum_sub_succ hu
  simp only [pow_zero, one_mul, pow_one] at hsub
  exact (genTeixeiraPhi_def t ▸ hsub).congr_fun fun k ↦ teixeira_step ht k

/-- **Teixeira's identity (`tsum` form over `ℂ`)** (`main.tex:877`, `\eqref{eq:Teixeira}`). -/
theorem tsum_teixeira {t : ℂ} (ht : ‖t‖ < 1) :
    ∑' k : ℕ, (2 : ℂ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) = t / (1 - t) :=
  (hasSum_teixeira ht).tsum_eq

/-- **Teixeira's identity (`HasSum` form over `ℝ`)** (`main.tex:877`, `\eqref{eq:Teixeira}`). -/
theorem hasSum_teixeira_real {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (2 : ℝ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k))) (t / (1 - t)) := by
  have htC : ‖(t : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
  have h := Complex.reCLM.hasSum (hasSum_teixeira htC)
  have hcast : ∀ k : ℕ, (((2 : ℂ) ^ k * ((t : ℂ) ^ 2 ^ k / (1 + (t : ℂ) ^ 2 ^ k)))).re =
      (2 : ℝ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) := fun k ↦ by
    rw [show (2 : ℂ) ^ k * ((t : ℂ) ^ 2 ^ k / (1 + (t : ℂ) ^ 2 ^ k)) =
      (((2 : ℝ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hlim : (((t : ℂ) / (1 - (t : ℂ)))).re = t / (1 - t) := by
    rw [show (t : ℂ) / (1 - (t : ℂ)) = ((t / (1 - t) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  simpa only [Complex.reCLM_apply, hcast, hlim] using h

/-- **Teixeira's identity (`tsum` form over `ℝ`)** (`main.tex:877`, `\eqref{eq:Teixeira}`). -/
theorem tsum_teixeira_real {t : ℝ} (ht : |t| < 1) :
    ∑' k : ℕ, (2 : ℝ) ^ k * (t ^ 2 ^ k / (1 + t ^ 2 ^ k)) = t / (1 - t) :=
  (hasSum_teixeira_real ht).tsum_eq

/-- Weight-correction interpretation of the $J$-th partial sum of Teixeira's identity
(`main.tex:975–979`): every $t^m$ ($m \ge 1$) has unit weight except multiples of $2^{J+1}$,
which carry weight $1 - 2^{J+1}$. -/
theorem teixeira_weight_correction {t : ℂ} (ht : ‖t‖ < 1) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (2 : ℂ) ^ j * (t ^ 2 ^ j / (1 + t ^ 2 ^ j)) =
      ∑' n : ℕ, (if 2 ^ (J + 1) ∣ (n + 1) then (1 - (2 : ℂ) ^ (J + 1)) else 1) * t ^ (n + 1) := by
  rw [teixeira_partial_sum ht (J + 1)]
  set M : ℕ := 2 ^ (J + 1)
  have hM : 0 < M := Nat.pow_pos two_pos
  have hgeom1 : HasSum (fun n : ℕ ↦ t ^ (n + 1)) (t / (1 - t)) := by
    simpa only [div_eq_mul_inv, pow_succ'] using (hasSum_geometric_of_norm_lt_one ht).mul_left t
  have hgeomM : HasSum (fun k : ℕ ↦ (t ^ M) ^ (k + 1)) (t ^ M / (1 - t ^ M)) := by
    simpa only [div_eq_mul_inv, pow_succ'] using
      (hasSum_geometric_of_norm_lt_one (norm_pow_lt_one_of_pos ht hM)).mul_left (t ^ M)
  let emb : ℕ → ℕ := fun k ↦ (k + 1) * M - 1
  have hemb : Function.Injective emb := fun k₁ k₂ h ↦ by
    have h1 : 1 ≤ (k₁ + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
    have h2 : 1 ≤ (k₂ + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
    have heq : (k₁ + 1) * M = (k₂ + 1) * M := by dsimp only [emb] at h; omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hM heq)
  have hsubM : HasSum (fun n : ℕ ↦ (if M ∣ (n + 1) then (1 : ℂ) else 0) * t ^ (n + 1))
      (t ^ M / (1 - t ^ M)) := by
    rw [← hemb.hasSum_iff]
    · refine hgeomM.congr_fun fun k ↦ ?_
      dsimp only [Function.comp_def, emb]
      rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hM),
        ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_left M (k + 1)) h, one_mul, ← pow_mul, mul_comm]
    · intro n hn
      have hndvd : ¬ M ∣ (n + 1) := fun ⟨q, hq⟩ ↦ by
        rcases q with _ | q'
        · simp at hq
        · exact hn ⟨q', by dsimp only [emb]; rw [mul_comm] at hq; omega⟩
      simp [hndvd]
  rw [← (hgeom1.sub (hsubM.mul_left ((2 : ℂ) ^ (J + 1)))).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  by_cases hd : M ∣ (n + 1) <;> simp [hd]; ring

/-- Generalized Teixeira functional equation $\varphi(z) - \chi_b(q; z) = q\,\varphi(z^b)$ for
arbitrary base $b \ge 1$ (`main.tex:1036`). -/
theorem genTeixeiraPhi_sub_chi {b : ℕ} (hb : 1 ≤ b) (q : ℂ) {z : ℂ}
    (hz1 : z ≠ 1) (hzb : z ^ b ≠ 1) :
    genTeixeiraPhi z - genTeixeiraChi b q z = q * genTeixeiraPhi (z ^ b) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1zb : 1 - z ^ b ≠ 0 := sub_ne_zero.mpr hzb.symm
  have hgeom : (1 - z) * ∑ r ∈ Finset.Ico 1 b, z ^ r = z - z ^ b := by
    have hsplit : ∑ r ∈ Finset.range b, z ^ r = 1 + ∑ r ∈ Finset.Ico 1 b, z ^ r := by
      rw [show Finset.range b = insert 0 (Finset.Ico 1 b) by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), pow_zero]
    have hfull : (1 - z) * ∑ r ∈ Finset.range b, z ^ r = 1 - z ^ b := by
      rw [mul_comm, ← geom_sum_mul_neg]
    rw [hsplit] at hfull; linear_combination hfull
  simp only [genTeixeiraPhi_def, genTeixeiraChi_def]
  field_simp [h1z, h1zb]; linear_combination -hgeom

/-- Base-$2$ specialization of `genTeixeiraChi` (`main.tex:985`). -/
theorem genTeixeiraChi_two (q z : ℂ) :
    genTeixeiraChi 2 q z = (z - (q - 1) * z ^ 2) / (1 - z ^ 2) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simp [genTeixeiraChi_def, hIco]

/-- Base-$2$ functional equation $\frac{1}{q}(\varphi(z) - \chi_2(q; z)) = \varphi(z^2)$
(`main.tex:989`). -/
theorem genTeixeira_baseTwo_func_eq {q z : ℂ} (hq : q ≠ 0) (hz1 : z ≠ 1) (hz2 : z ^ 2 ≠ 1) :
    (1 / q) * (genTeixeiraPhi z - genTeixeiraChi 2 q z) = genTeixeiraPhi (z ^ 2) := by
  rw [genTeixeiraPhi_sub_chi (by omega : 1 ≤ 2) q hz1 hz2]; field_simp [hq]

private lemma genTeixeira_step {b : ℕ} (hb : 2 ≤ b) (q : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    q ^ j * genTeixeiraChi b q (z ^ b ^ j) =
      q ^ j * genTeixeiraPhi (z ^ b ^ j) - q ^ (j + 1) * genTeixeiraPhi (z ^ b ^ (j + 1)) := by
  have hb0 : 0 < b := by omega
  have hz1 : z ^ b ^ j ≠ 1 :=
    fun h ↦ one_sub_pow_ne_zero hz (Nat.pow_pos hb0) (sub_eq_zero.mpr h.symm)
  have hzb : (z ^ b ^ j) ^ b ≠ 1 := by
    rw [← pow_mul, ← pow_succ]
    exact fun h ↦ one_sub_pow_ne_zero hz (Nat.pow_pos hb0) (sub_eq_zero.mpr h.symm)
  have hfe := genTeixeiraPhi_sub_chi (by omega : 1 ≤ b) q hz1 hzb
  rw [← pow_mul, ← pow_succ] at hfe
  rw [pow_succ]; linear_combination -(q ^ j * hfe)

/-- Finite telescoping partial sum for the generalized base-$b$ Teixeira identity
(`main.tex:993, 1040`). -/
theorem genTeixeira_partial_sum {b : ℕ} (hb : 2 ≤ b) (q : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j * genTeixeiraChi b q (z ^ b ^ j) =
      genTeixeiraPhi z - q ^ N * genTeixeiraPhi (z ^ b ^ N) := by
  rw [Finset.sum_congr rfl fun j _ ↦ genTeixeira_step hb q hz j,
    Finset.sum_range_sub' (fun j ↦ q ^ j * genTeixeiraPhi (z ^ b ^ j)) N]
  simp

/-- **Generalized Teixeira identity in arbitrary base $b \ge 2$ (`HasSum` form)**
(`main.tex:997, 1041, 1045`): for every $b \ge 2$, $q \in \mathbb{C}$, and $\lVert z \rVert < 1$,
$\sum_{j \ge 0} q^j \chi_b(q; z^{b^j}) = z / (1 - z)$. -/
theorem hasSum_genTeixeira {b : ℕ} (hb : 2 ≤ b) (q : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ q ^ j * genTeixeiraChi b q (z ^ b ^ j)) (z / (1 - z)) := by
  have hb0 : 0 < b := by omega
  have hu : Summable fun j : ℕ ↦ q ^ j * genTeixeiraPhi (z ^ b ^ j) := by
    refine Summable.of_norm_bounded
      ((summable_pow_mul_pow_pow hb (norm_nonneg q) (norm_nonneg z) hz).div_const (1 - ‖z‖))
      fun j ↦ ?_
    rw [genTeixeiraPhi_def, norm_mul, norm_div, norm_pow, norm_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hz)
      (one_sub_norm_le_norm_one_sub_pow hz (Nat.pow_pos hb0))
  have hsub := hasSum_sub_succ hu
  simp only [pow_zero, one_mul, pow_one] at hsub
  exact (genTeixeiraPhi_def z ▸ hsub).congr_fun fun j ↦ genTeixeira_step hb q hz j

/-- **Generalized Teixeira identity in arbitrary base $b \ge 2$ (`tsum` form)**
(`main.tex:997, 1041, 1045`). -/
theorem tsum_genTeixeira {b : ℕ} (hb : 2 ≤ b) (q : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' j : ℕ, q ^ j * genTeixeiraChi b q (z ^ b ^ j) = z / (1 - z) :=
  (hasSum_genTeixeira hb q hz).tsum_eq

end Section6Generating

/-! ### Section 6.2: Proposition 6.1, Second Proof of Teixeira, and Section 6 Errata -/

section Section6Borwein

private lemma conv_alt_eq_divisor_sum (a : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ((fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1)) ⍟ a) k =
      ∑ d ∈ k.divisors, (-1 : ℂ) ^ (k / d - 1) * a d := by
  rw [LSeries.convolution_def]; dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (-1 : ℂ) ^ (x + 1) * a y)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hq : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd)
  rw [show k / d + 1 = (k / d - 1) + 2 by omega, pow_add]; norm_num

private lemma abscissa_le_of_poly_bound {f : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ r) :
    LSeries.abscissaOfAbsConv f ≤ ((r + 1 : ℕ) : ℝ) := by
  simpa only [Nat.cast_add, Nat.cast_one, EReal.coe_add, EReal.coe_one] using
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := f) (x := (r : ℝ))
      ⟨C, fun n hn ↦ by simpa only [Real.rpow_natCast] using hf n (Nat.pos_of_ne_zero hn)⟩

/-- The Dirichlet eta function $\eta(s) = (1 - 2^{1 - s}) \zeta(s)$ for $s \ne 1$,
extended continuously at $s = 1$ by $\eta(1) = \ln 2$. -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  if s = 1 then (Real.log 2 : ℂ) else (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

private lemma dirichletEta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  simp [dirichletEta, hs]

private lemma one_sub_two_cpow_ne_zero_of_re_ne_one {s : ℂ} (hs : s.re ≠ 1) :
    1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
  intro h
  have h1 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h1
  simp only [Complex.sub_re, Complex.one_re] at h1
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · exact ne_of_gt (Real.one_lt_rpow one_lt_two (by linarith)) h1
  · exact ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)) h1

private lemma LSeries_neg_one_pow_add_one_eq_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1)) s = dirichletEta s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs, dirichletEta_eq_of_ne_one hs1]

private lemma dirichletEta_mul_LSeries_iff_divisor_conv {a b : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (hab : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r ∧ ‖b n‖ ≤ C * (n : ℝ) ^ r) :
    (∀ s : ℂ, ((r + 1 : ℕ) : ℝ) < s.re → dirichletEta s * LSeries a s = LSeries b s) ↔
      (∀ k : ℕ, 1 ≤ k → b k = ∑ d ∈ k.divisors, (-1 : ℂ) ^ (k / d - 1) * a d) := by
  let alt : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1)
  have halt_abs : LSeries.abscissaOfAbsConv alt ≤ (1 : ℝ) := by
    simpa only [EReal.coe_one] using
      LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by simp [alt]⟩
  have ha_abs := abscissa_le_of_poly_bound fun n hn ↦ (hab n hn).1
  have hb_abs := abscissa_le_of_poly_bound fun n hn ↦ (hab n hn).2
  have hprod : ∀ s : ℂ, ((r + 1 : ℕ) : ℝ) < s.re →
      LSeries (alt ⍟ a) s = dirichletEta s * LSeries a s := fun s hs ↦ by
    have hs1 : (1 : ℝ) < s.re := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos r) hs
    rw [LSeries_convolution (halt_abs.trans_lt (EReal.coe_lt_coe_iff.mpr hs1))
      (ha_abs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)),
      LSeries_neg_one_pow_add_one_eq_dirichletEta hs1]
  constructor
  · intro h k hk
    have hconv_lt : LSeries.abscissaOfAbsConv (alt ⍟ a) < ⊤ :=
      (LSeries.abscissaOfAbsConv_convolution_le alt a).trans_lt
        (max_lt (halt_abs.trans_lt (EReal.coe_lt_top _)) (ha_abs.trans_lt (EReal.coe_lt_top _)))
    have hev : (fun x : ℝ ↦ LSeries (alt ⍟ a) x) =ᶠ[atTop] fun x : ℝ ↦ LSeries b x := by
      filter_upwards [eventually_gt_atTop ((r + 1 : ℕ) : ℝ)] with x hx
      have hx' : ((r + 1 : ℕ) : ℝ) < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
      rw [hprod x hx', h x hx']
    have heq := LSeries.eq_of_LSeries_eventually_eq hconv_lt
      (hb_abs.trans_lt (EReal.coe_lt_top _)) hev (by omega : k ≠ 0)
    rw [← heq, conv_alt_eq_divisor_sum a hk]
  · intro h s hs
    rw [← hprod s hs]
    refine LSeries_congr (fun {k} hk ↦ ?_) s
    rw [conv_alt_eq_divisor_sum a (Nat.pos_of_ne_zero hk), h k (Nat.pos_of_ne_zero hk)]

private lemma lambert_tsum_eq_divisor_conv_tsum {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r) {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' n : ℕ, a (n + 1) * (x ^ (n + 1) / (1 + x ^ (n + 1))) =
      ∑' k : ℕ, (∑ d ∈ (k + 1).divisors, (-1 : ℂ) ^ ((k + 1) / d - 1) * a d) * x ^ (k + 1) := by
  let F : ℕ+ × ℕ+ → ℂ := fun c ↦ (-1 : ℂ) ^ ((c.1 : ℕ) - 1) * a c.2 * x ^ ((c.1 : ℕ) * (c.2 : ℕ))
  have hx' : ‖‖x‖‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hx
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded ((summable_prod_mul_pow r hx').mul_left C) fun c ↦ ?_
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha c.2 c.2.2) (pow_nonneg (norm_nonneg x) _)
  have hLHS : ∑' c : ℕ+ × ℕ+, F c =
      ∑' n : ℕ, a (n + 1) * (x ^ (n + 1) / (1 + x ^ (n + 1))) := by
    have hcomm : ∑' c : ℕ+ × ℕ+, F c = ∑' c : ℕ+ × ℕ+, (F ∘ Equiv.prodComm ℕ+ ℕ+) c :=
      ((Equiv.prodComm ℕ+ ℕ+).tsum_eq F).symm
    have hcomm_sum : Summable (F ∘ Equiv.prodComm ℕ+ ℕ+) :=
      (Equiv.prodComm ℕ+ ℕ+).summable_iff.mpr hF_sum
    rw [hcomm, hcomm_sum.tsum_prod' (fun b ↦ hcomm_sum.comp_injective (Prod.mk_right_injective b)),
      ← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hxn : ‖-(x ^ (n + 1))‖ < 1 := by
      rw [norm_neg]; exact norm_pow_lt_one_of_pos hx (Nat.succ_pos n)
    have hgeom := (hasSum_geometric_of_norm_lt_one hxn).mul_left (a (n + 1) * x ^ (n + 1))
    rw [sub_neg_eq_add, mul_assoc, ← div_eq_mul_inv] at hgeom
    rw [← hgeom.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    change (-1 : ℂ) ^ ((m + 1) - 1) * a (n + 1) * x ^ ((m + 1) * (n + 1)) =
      a (n + 1) * x ^ (n + 1) * (-(x ^ (n + 1))) ^ m
    rw [Nat.add_sub_cancel, neg_pow (x ^ (n + 1)), ← pow_mul, mul_comm (m + 1) (n + 1), mul_add,
      mul_one, pow_add]; ring
  have hRHS : ∑' c : ℕ+ × ℕ+, F c =
      ∑' k : ℕ, (∑ d ∈ (k + 1).divisors, (-1 : ℂ) ^ ((k + 1) / d - 1) * a d) * x ^ (k + 1) := by
    let G := F ∘ sigmaAntidiagonalEquivProd
    have hsigma : Summable G := sigmaAntidiagonalEquivProd.summable_iff.mpr hF_sum
    have h0 : ∑' c : ℕ+ × ℕ+, F c = ∑' p, G p := (sigmaAntidiagonalEquivProd.tsum_eq F).symm
    rw [h0, hsigma.tsum_sigma, ← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach]
    change ∑ p ∈ (k + 1).divisorsAntidiagonal.attach, G ⟨⟨k + 1, Nat.succ_pos k⟩, p⟩ = _
    have hrew : ∑ p ∈ (k + 1).divisorsAntidiagonal.attach, G ⟨⟨k + 1, Nat.succ_pos k⟩, p⟩ =
        ∑ p ∈ (k + 1).divisorsAntidiagonal, (-1 : ℂ) ^ (p.1 - 1) * a p.2 * x ^ (k + 1) := by
      rw [← (k + 1).divisorsAntidiagonal.sum_attach
        (fun p ↦ (-1 : ℂ) ^ (p.1 - 1) * a p.2 * x ^ (k + 1))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (-1 : ℂ) ^ (p.1.1 - 1) * a p.1.2 * x ^ (p.1.1 * p.1.2) =
        (-1 : ℂ) ^ (p.1.1 - 1) * a p.1.2 * x ^ (k + 1)
      rw [(Nat.mem_divisorsAntidiagonal.mp p.2).1]
    rw [hrew, ← Finset.sum_mul,
      Nat.sum_divisorsAntidiagonal' (f := fun p q ↦ (-1 : ℂ) ^ (p - 1) * a q)]
  rw [← hLHS, hRHS]

private lemma eq_zero_of_tsum_pow_succ_eq_zero {u : ℕ → ℂ} {M : ℝ} {d : ℕ}
    (hu : ∀ n : ℕ, ‖u n‖ ≤ M * ((n + 1 : ℕ) : ℝ) ^ d)
    (hzero : ∀ x : ℂ, ‖x‖ < 1 → ∑' n : ℕ, u n * x ^ (n + 1) = 0) : ∀ n : ℕ, u n = 0 := by
  have hhalf : Summable fun n : ℕ ↦ ‖u n‖ * (1 / 2 : ℝ) ^ n := by
    have hdom := ((summable_pow_mul_geometric_of_norm_lt_one d
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective Nat.succ_injective).mul_left (M * 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    have hpow : (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by rw [pow_succ']; ring
    calc ‖u n‖ * (1 / 2 : ℝ) ^ n ≤ M * ((n + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hu n) (by positivity)
      _ = M * 2 * (((n + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (n + 1)) := by rw [← hpow]; ring
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have htail_sum : Summable fun j : ℕ ↦ ‖u (j + (N + 1))‖ * (1 / 2 : ℝ) ^ j := by
      refine (((summable_nat_add_iff (N + 1)).mpr hhalf).mul_left ((2 : ℝ) ^ (N + 1))).congr
        fun j ↦ ?_
      have h2 : (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [pow_add (1 / 2 : ℝ) j (N + 1)]
      linear_combination (‖u (j + (N + 1))‖ * (1 / 2 : ℝ) ^ j) * h2
    let B : ℝ := ∑' j : ℕ, ‖u (j + (N + 1))‖ * (1 / 2 : ℝ) ^ j
    have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ‖u N‖ ≤ t * B := fun t ht0 ht2 ↦ by
      have htC : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; linarith
      have hterm : ∀ {m : ℕ} (k : ℕ), ‖u m * (t : ℂ) ^ k‖ ≤ ‖u m‖ * (1 / 2 : ℝ) ^ k := fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht2 k) (norm_nonneg _)
      have htsum : Summable fun n : ℕ ↦ ‖u n * (t : ℂ) ^ (n + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hterm (n + 1)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.le_succ n)) (norm_nonneg _))) hhalf
      have hsplit := htsum.of_norm.sum_add_tsum_nat_add (N + 1)
      rw [hzero (t : ℂ) htC, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        rw [ih i (Finset.mem_range.mp hi), zero_mul], zero_add] at hsplit
      have htail : ∑' j : ℕ, u (j + (N + 1)) * (t : ℂ) ^ (j + (N + 1) + 1) =
          (t : ℂ) ^ (N + 1) * ((t : ℂ) * ∑' j : ℕ, u (j + (N + 1)) * (t : ℂ) ^ j) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [pow_succ, pow_add]; ring
      rw [htail] at hsplit
      have huN : u N = -((t : ℂ) * ∑' j : ℕ, u (j + (N + 1)) * (t : ℂ) ^ j) :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
          linear_combination hsplit : (t : ℂ) ^ (N + 1) *
            (u N + (t : ℂ) * ∑' j : ℕ, u (j + (N + 1)) * (t : ℂ) ^ j) = 0)).resolve_left
          (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht0.ne')))
      have htail_t : Summable fun j : ℕ ↦ ‖u (j + (N + 1)) * (t : ℂ) ^ j‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hterm j) htail_sum
      rw [huN, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm htail_t).trans
        (htail_t.tsum_le_tsum (fun j ↦ hterm j) htail_sum)) ht0.le
    by_contra hne
    have hpos : 0 < ‖u N‖ := norm_pos_iff.mpr hne
    let t : ℝ := min (1 / 2 : ℝ) (‖u N‖ / (2 * B + 2))
    have hle := hbound t (lt_min (by norm_num) (div_pos hpos (by linarith))) (min_le_left _ _)
    have hlt : t * B < ‖u N‖ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB).trans_lt <| by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact (mul_lt_mul_of_pos_left (by rw [div_lt_one (by linarith)]; linarith) hpos).trans_eq
          (mul_one _)
    linarith

/-- **Proposition 6.1** (`main.tex:902–913`, `\eqref{Borwein1}` $\iff$ `\eqref{Borwein2}`):
for polynomially bounded sequences $a, b : \mathbb{N} \to \mathbb{C}$, the Dirichlet-eta identity
$\eta(s) \sum_{n \ge 1} a_n / n^s = \sum_{n \ge 1} b_n / n^s$ on $\mathrm{Re}(s) > r + 1$ holds
if and only if the Lambert-series identity
$\sum_{n \ge 1} a_n \frac{x^n}{1 + x^n} = \sum_{n \ge 1} b_n x^n$ holds on $\lVert x \rVert < 1$. -/
theorem prop_6_1_borwein {a b : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (hab : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ r ∧ ‖b n‖ ≤ C * (n : ℝ) ^ r) :
    (∀ s : ℂ, ((r + 1 : ℕ) : ℝ) < s.re → dirichletEta s * LSeries a s = LSeries b s) ↔
      (∀ x : ℂ, ‖x‖ < 1 →
        ∑' n : ℕ, a (n + 1) * (x ^ (n + 1) / (1 + x ^ (n + 1))) =
          ∑' n : ℕ, b (n + 1) * x ^ (n + 1)) := by
  rw [dirichletEta_mul_LSeries_iff_divisor_conv hab]
  have hC : 0 ≤ C := by
    have := (hab 1 le_rfl).1; simp only [Nat.cast_one, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  constructor
  · intro h x hx
    rw [lambert_tsum_eq_divisor_conv_tsum (fun n hn ↦ (hab n hn).1) hx]
    exact tsum_congr fun k ↦ by rw [← h (k + 1) (Nat.succ_pos k)]
  · intro hlam k hk
    let c : ℕ → ℂ := fun n ↦ ∑ d ∈ (n + 1).divisors, (-1 : ℂ) ^ ((n + 1) / d - 1) * a d
    have hc_bd : ∀ n : ℕ, ‖c n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (r + 1) := fun n ↦ by
      calc ‖c n‖ ≤ ∑ d ∈ (n + 1).divisors, ‖(-1 : ℂ) ^ ((n + 1) / d - 1) * a d‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ (n + 1).divisors, C * ((n + 1 : ℕ) : ℝ) ^ r :=
          Finset.sum_le_sum fun d hd ↦ by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            refine ((hab d (Nat.pos_of_mem_divisors hd)).1).trans ?_
            have hle : (d : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_divisors hd)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg d) hle r) hC
        _ = ((n + 1).divisors.card : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ r) := by simp [nsmul_eq_mul]
        _ ≤ ((n + 1 : ℕ) : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self (n + 1))
            (by positivity)
        _ = C * ((n + 1 : ℕ) : ℝ) ^ (r + 1) := by rw [pow_succ']; ring
    have hu_bd : ∀ n : ℕ, ‖b (n + 1) - c n‖ ≤ (2 * C) * ((n + 1 : ℕ) : ℝ) ^ (r + 1) := fun n ↦ by
      have hb1 : ‖b (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (r + 1) := by
        refine ((hab (n + 1) (Nat.succ_pos n)).2).trans ?_; rw [pow_succ]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos n)) hC
      calc ‖b (n + 1) - c n‖ ≤ ‖b (n + 1)‖ + ‖c n‖ := norm_sub_le _ _
        _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ (r + 1) + C * ((n + 1 : ℕ) : ℝ) ^ (r + 1) :=
          add_le_add hb1 (hc_bd n)
        _ = (2 * C) * ((n + 1 : ℕ) : ℝ) ^ (r + 1) := by ring
    have hu_zero : ∀ x : ℂ, ‖x‖ < 1 → ∑' n : ℕ, (b (n + 1) - c n) * x ^ (n + 1) = 0 := by
      intro x hx
      have hx' : ‖‖x‖‖ < 1 := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hx
      have hsum_b : Summable fun n : ℕ ↦ b (n + 1) * x ^ (n + 1) :=
        Summable.of_norm_bounded (((summable_pow_mul_geometric_of_norm_lt_one r
          hx').comp_injective Nat.succ_injective).mul_left C) fun n ↦ by
            dsimp only [Function.comp_def]; rw [norm_mul, norm_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hab (n + 1) (Nat.succ_pos n)).2 (by positivity)
      have hsum_c : Summable fun n : ℕ ↦ c n * x ^ (n + 1) :=
        Summable.of_norm_bounded (((summable_pow_mul_geometric_of_norm_lt_one (r + 1)
          hx').comp_injective Nat.succ_injective).mul_left C) fun n ↦ by
            dsimp only [Function.comp_def]; rw [norm_mul, norm_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hc_bd n) (by positivity)
      have hsub := hsum_b.hasSum.sub hsum_c.hasSum
      rw [← lambert_tsum_eq_divisor_conv_tsum (fun n hn ↦ (hab n hn).1) hx, hlam x hx,
        sub_self] at hsub
      simpa only [sub_mul] using hsub.tsum_eq
    have h0 := eq_zero_of_tsum_pow_succ_eq_zero hu_bd hu_zero (k - 1)
    dsimp only [c] at h0; rw [Nat.sub_add_cancel hk] at h0
    exact sub_eq_zero.mp h0

/-- The dyadic indicator sequence $a_n = 2^l$ if $n = 2^l$ ($l \ge 0$) and $0$ otherwise
(`main.tex:916–920`). -/
def teixeiraCoeff (n : ℕ) : ℂ :=
  if ∃ l ∈ Finset.range n, n = 2 ^ l then (n : ℂ) else 0

/-- Evaluation of `teixeiraCoeff` at a power of $2$. -/
@[simp]
theorem teixeiraCoeff_two_pow (l : ℕ) : teixeiraCoeff (2 ^ l) = (2 : ℂ) ^ l := by
  unfold teixeiraCoeff
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨l, Finset.mem_range.mpr Nat.lt_two_pow_self, rfl⟩ h,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Vanishing of `teixeiraCoeff` off the powers of $2$. -/
theorem teixeiraCoeff_eq_zero {n : ℕ} (hn : ∀ l : ℕ, n ≠ 2 ^ l) : teixeiraCoeff n = 0 := by
  simp [teixeiraCoeff, hn]

/-- Linear norm bound $\lVert a_n \rVert \le n$ for `teixeiraCoeff`. -/
theorem norm_teixeiraCoeff_le (n : ℕ) : ‖teixeiraCoeff n‖ ≤ (n : ℝ) := by
  unfold teixeiraCoeff; split_ifs <;> simp

private lemma tsum_teixeiraCoeff_lambert (x : ℂ) :
    ∑' l : ℕ, (2 : ℂ) ^ l * (x ^ 2 ^ l / (1 + x ^ 2 ^ l)) =
      ∑' n : ℕ, teixeiraCoeff (n + 1) * (x ^ (n + 1) / (1 + x ^ (n + 1))) := by
  let emb : ℕ → ℕ := fun l ↦ 2 ^ l - 1
  have hemb : Function.Injective emb := fun l₁ l₂ h ↦ by
    have h1 : 1 ≤ 2 ^ l₁ := Nat.pow_pos two_pos
    have h2 : 1 ≤ 2 ^ l₂ := Nat.pow_pos two_pos
    have heq : 2 ^ l₁ = 2 ^ l₂ := by dsimp only [emb] at h; omega
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) heq
  have h1 := hemb.tsum_eq
    (f := fun n : ℕ ↦ teixeiraCoeff (n + 1) * (x ^ (n + 1) / (1 + x ^ (n + 1))))
    fun n hn ↦ by
      by_contra hnot; apply hn; dsimp only [Function.mem_support, ne_eq, not_not]
      rw [teixeiraCoeff_eq_zero (fun l hl ↦ hnot ⟨l, by dsimp only [emb]; omega⟩), zero_mul]
  rw [← h1]
  refine tsum_congr fun l ↦ ?_
  dsimp only [emb]
  rw [Nat.sub_add_cancel (Nat.pow_pos two_pos), teixeiraCoeff_two_pow]

/-- Evaluation of the Dirichlet series of `teixeiraCoeff` on $\mathrm{Re}(s) > 1$
(`main.tex:930–931`): $\sum_{n \ge 1} a_n / n^s = (1 - 2^{1 - s})^{-1}$. -/
theorem LSeries_teixeiraCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeries teixeiraCoeff s = (1 - (2 : ℂ) ^ (1 - s))⁻¹ := by
  have hnorm : ‖(2 : ℂ) ^ (1 - s)‖ < 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos two_pos]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hinj : Function.Injective (fun l : ℕ ↦ 2 ^ l) := Nat.pow_right_injective (by omega : 2 ≤ 2)
  have hL : HasSum (LSeries.term teixeiraCoeff s) (1 - (2 : ℂ) ^ (1 - s))⁻¹ := by
    rw [← hinj.hasSum_iff]
    · refine (hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun l ↦ ?_
      dsimp only [Function.comp_def]
      rw [LSeries.term_of_ne_zero (Nat.pow_pos two_pos).ne', teixeiraCoeff_two_pow, Nat.cast_pow,
        Nat.cast_ofNat]
      have hpow : ((2 : ℂ) ^ l) ^ s = ((2 : ℂ) ^ s) ^ l := by
        rw [Complex.cpow_def_of_ne_zero (pow_ne_zero l two_ne_zero),
          Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.exp_nat_mul]
        have hlog : Complex.log ((2 : ℂ) ^ l) = (l : ℂ) * Complex.log (2 : ℂ) := by
          rw [show (2 : ℂ) ^ l = (((2 : ℝ) ^ l : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_log (by positivity), Real.log_pow,
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
          push_cast; ring
        rw [hlog]; ring_nf
      rw [hpow, ← div_pow, Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [LSeries.term_of_ne_zero hn0, teixeiraCoeff_eq_zero fun l hl ↦ hn ⟨l, hl.symm⟩, zero_div]
  exact hL.tsum_eq

/-- Product identity $\eta(s) L(a, s) = \zeta(s)$ on $\mathrm{Re}(s) > 1$ (`main.tex:930–932`). -/
theorem dirichletEta_mul_LSeries_teixeiraCoeff {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s * LSeries teixeiraCoeff s = riemannZeta s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hne : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := one_sub_two_cpow_ne_zero_of_re_ne_one hs.ne'
  rw [dirichletEta_eq_of_ne_one hs1, LSeries_teixeiraCoeff hs]; field_simp [hne]

/-- **Second proof of Teixeira's identity** (`main.tex:914–939`): applying Proposition 6.1
(`prop_6_1_borwein`) to `teixeiraCoeff` and the constant-$1$ sequence recovers Teixeira's
identity on $\lVert x \rVert < 1$. -/
theorem teixeira_via_borwein {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' l : ℕ, (2 : ℂ) ^ l * (x ^ 2 ^ l / (1 + x ^ 2 ^ l)) = x / (1 - x) := by
  have hbd : ∀ n : ℕ, 1 ≤ n →
      ‖teixeiraCoeff n‖ ≤ 1 * (n : ℝ) ^ 1 ∧ ‖(1 : ℂ)‖ ≤ 1 * (n : ℝ) ^ 1 := fun n hn ↦ by
    simpa only [one_mul, pow_one, norm_one] using
      ⟨norm_teixeiraCoeff_le n, (by exact_mod_cast hn : (1 : ℝ) ≤ n)⟩
  have hdir : ∀ s : ℂ, ((1 + 1 : ℕ) : ℝ) < s.re →
      dirichletEta s * LSeries teixeiraCoeff s = LSeries (fun _ ↦ (1 : ℂ)) s := fun s hs ↦ by
    have hs1 : 1 < s.re := by norm_num at hs; linarith
    rw [dirichletEta_mul_LSeries_teixeiraCoeff hs1, ← LSeries_one_eq_riemannZeta hs1]; rfl
  have hlam := (prop_6_1_borwein (a := teixeiraCoeff) (b := fun _ ↦ 1) (C := 1) (r := 1) hbd).mp
    hdir x hx
  have hRHS : ∑' n : ℕ, (1 : ℂ) * x ^ (n + 1) = x / (1 - x) := by
    simpa only [one_mul, div_eq_mul_inv, pow_succ'] using
      ((hasSum_geometric_of_norm_lt_one hx).mul_left x).tsum_eq
  rw [tsum_teixeiraCoeff_lambert x, hlam, hRHS]

/-- Counterexample to the literal lower index $l \ge 1$ in `main.tex:925` (`arXiv:2305.17585`):
at $x = 1/2$, the $n = 1$ ($l = 0$) term $\frac{1}{3}$ is missing from the right-hand sum. -/
theorem sec6_l925_literal_counterexample :
    ∑' n : ℕ, teixeiraCoeff (n + 1) *
        ((1 / 2 : ℂ) ^ (n + 1) / (1 + (1 / 2 : ℂ) ^ (n + 1))) ≠
      ∑' l : ℕ, (2 : ℂ) ^ (l + 1) *
        ((1 / 2 : ℂ) ^ 2 ^ (l + 1) / (1 + (1 / 2 : ℂ) ^ 2 ^ (l + 1))) := by
  have hfull := hasSum_teixeira (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  rw [← tsum_teixeiraCoeff_lambert, hfull.tsum_eq, ((hasSum_nat_add_iff' 1).mpr hfull).tsum_eq]
  norm_num

/-- Counterexample to the literal sign $(-1)^n$ in `main.tex:952` (`arXiv:2305.17585`): at
$t = 1/2$, $\frac{t}{1 + t} = \frac{1}{3}$ whereas $\sum_{n \ge 1} (-1)^n t^n = -\frac{1}{3}$. -/
theorem sec6_l952_literal_counterexample :
    (1 / 2 : ℂ) / (1 + 1 / 2) ≠ ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1) := by
  have h := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖-(1 / 2 : ℂ)‖ < 1)).mul_left
    (-(1 / 2 : ℂ))
  rw [sub_neg_eq_add, ← div_eq_mul_inv] at h
  have hgeom : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ) ^ (n + 1))
      (-(1 / 2 : ℂ) / (1 + 1 / 2)) :=
    h.congr_fun fun n ↦ by rw [← mul_pow, ← pow_succ']; ring
  rw [hgeom.tsum_eq]; norm_num

/-- Repaired sign identity for `main.tex:952`: for $\lVert t \rVert < 1$,
$\frac{t}{1 + t} = \sum_{n \ge 1} (-1)^{n - 1} t^n$. -/
theorem sec6_l952_repaired {t : ℂ} (ht : ‖t‖ < 1) :
    t / (1 + t) = ∑' n : ℕ, (-1 : ℂ) ^ n * t ^ (n + 1) := by
  have hnt : ‖-t‖ < 1 := by simpa only [norm_neg] using ht
  have h := (hasSum_geometric_of_norm_lt_one hnt).mul_left t
  rw [sub_neg_eq_add, ← div_eq_mul_inv] at h
  rw [← h.tsum_eq]; exact tsum_congr fun n ↦ by rw [neg_pow, pow_succ']; ring

end Section6Borwein

/-! ### Section 7: $q$-Calculus Applications to Infinite $q$-Pochhammer Products -/

section Section7QCalculus

/-- Canonical holomorphic logarithm $\sum_{n=0}^{\infty} \log(1 - a q^n)$ of the infinite
$q$-Pochhammer symbol $(a; q)_\infty$ for $\lVert q \rVert < 1$. -/
noncomputable def qPochhammerLog (a q : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - a * q ^ n)

/-- Unfolding lemma for `qPochhammerLog`. -/
theorem qPochhammerLog_def (a q : ℂ) :
    qPochhammerLog a q = ∑' n : ℕ, Complex.log (1 - a * q ^ n) := rfl

private lemma summable_qPochhammerLog (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ Complex.log (1 - a * q ^ n) := by
  simpa only [← sub_eq_add_neg] using Complex.summable_log_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg)

/-- Exponentiation recovers `TauCeti.qPochhammerInf`: for $\lVert q \rVert < 1$ and
$\forall n, a q^n \ne 1$, $\exp(\mathrm{qPochhammerLog}(a, q)) = (a; q)_\infty$. -/
theorem exp_qPochhammerLog {a q : ℂ} (hq : ‖q‖ < 1) (ha : ∀ n : ℕ, a * q ^ n ≠ 1) :
    Complex.exp (qPochhammerLog a q) = TauCeti.qPochhammerInf a q := by
  rw [qPochhammerLog_def, QSeries.qPochhammerInf_eq_tprod a hq]
  exact Complex.cexp_tsum_eq_tprod (fun n ↦ sub_ne_zero.mpr (ha n).symm)
    (summable_qPochhammerLog a hq)

private lemma tendsto_prod_range {α 𝕜 : Type*} [CommMonoid 𝕜] [TopologicalSpace 𝕜]
    [ContinuousMul 𝕜] {l : Filter α} {f : ℕ → α → 𝕜} {g : ℕ → 𝕜} (b : ℕ)
    (h : ∀ r < b, Tendsto (f r) l (𝓝 (g r))) :
    Tendsto (fun x ↦ ∏ r ∈ Finset.range b, f r x) l (𝓝 (∏ r ∈ Finset.range b, g r)) := by
  induction b with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr)).mul (h m (Nat.lt_succ_self m))

/-- Base-$b$ splitting identity for `TauCeti.qPochhammerInf`: for $b \ge 2$, $k \ge 1$, and
$\lVert q \rVert < 1$ in a complete normed field,
$(q^k; q^k)_\infty = \left(\prod_{r=1}^{b-1} (q^{r k}; q^{b k})_\infty\right)
(q^{b k}; q^{b k})_\infty$. -/
theorem qPochhammerInf_split_base {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ k) (q ^ k) =
      (∏ r ∈ Finset.Ico 1 b, TauCeti.qPochhammerInf (q ^ (r * k)) (q ^ (b * k))) *
        TauCeti.qPochhammerInf (q ^ (b * k)) (q ^ (b * k)) := by
  have hb1 : 1 ≤ b := by omega
  have hqk : ‖q ^ k‖ < 1 := norm_pow_lt_one_of_pos hq hk
  have hfin : ∀ N : ℕ, TauCeti.qPochhammer (q ^ k) (q ^ k) (b * N) =
      ∏ r ∈ Finset.range b, TauCeti.qPochhammer (q ^ k * (q ^ k) ^ r) ((q ^ k) ^ b) N := fun N ↦ by
    simp only [TauCeti.qPochhammer_def]; rw [← Finset.prod_product']
    refine Finset.prod_nbij' (fun j ↦ (j % b, j / b)) (fun p ↦ p.1 + b * p.2)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt j hb1, (Nat.div_lt_iff_lt_mul hb1).mpr (by simpa [mul_comm] using hj)⟩)
      (fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; rw [Finset.mem_range]
        have h1 : b * p.2 + b ≤ b * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b hp.2
        omega)
      (fun j _ ↦ Nat.mod_add_div j b)
      (fun p hp ↦ by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact Prod.ext ((Nat.add_mul_mod_self_left p.1 b p.2).trans (Nat.mod_eq_of_lt hp.1))
          (by rw [Nat.add_mul_div_left _ _ hb1, Nat.div_eq_of_lt hp.1, zero_add]))
      (fun j _ ↦ by conv_lhs => rw [← Nat.mod_add_div j b, pow_add, pow_mul, ← mul_assoc])
  have hL : Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (q ^ k) (q ^ k) (b * N)) atTop
      (𝓝 (TauCeti.qPochhammerInf (q ^ k) (q ^ k))) :=
    (TauCeti.tendsto_qPochhammer hqk (q ^ k)).comp
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦ hN.trans (Nat.le_mul_of_pos_left N hb1)⟩)
  have hR := tendsto_prod_range b fun r _ ↦
    TauCeti.tendsto_qPochhammer (norm_pow_lt_one_of_pos hqk hb1) (q ^ k * (q ^ k) ^ r)
  have hsplit := tendsto_nhds_unique (hL.congr hfin) hR
  have hrew : ∀ r : ℕ, TauCeti.qPochhammerInf (q ^ k * (q ^ k) ^ r) ((q ^ k) ^ b) =
      TauCeti.qPochhammerInf (q ^ ((r + 1) * k)) (q ^ (b * k)) := fun r ↦ by
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm k b, mul_comm k r, add_mul, one_mul, add_comm]
  rw [hsplit]; simp_rw [hrew]
  rw [show Finset.range b = Finset.range (b - 1 + 1) by congr 1; omega, Finset.prod_range_succ,
    show b - 1 + 1 = b by omega]
  congr 1
  refine Finset.prod_nbij' (· + 1) (· - 1)
    (fun _ hr ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by rw [Finset.mem_range] at hr; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
    (fun _ _ ↦ by omega) (fun _ hr ↦ by rw [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)

private lemma qPochhammerLog_split_base (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) {b : ℕ} (hb : 1 ≤ b) :
    qPochhammerLog a q = ∑ r ∈ Finset.range b, qPochhammerLog (a * q ^ r) (q ^ b) := by
  let e : Fin b × ℕ ≃ ℕ :=
    { toFun := fun p ↦ b * p.2 + p.1.1
      invFun := fun n ↦ (⟨n % b, Nat.mod_lt n hb⟩, n / b)
      left_inv := fun p ↦ Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]))
        (by dsimp only; rw [Nat.mul_add_div hb, Nat.div_eq_of_lt p.1.2, add_zero])
      right_inv := fun n ↦ Nat.div_add_mod n b }
  have hs : Summable fun p : Fin b × ℕ ↦ Complex.log (1 - a * q ^ e p) :=
    e.summable_iff.mpr (summable_qPochhammerLog a hq)
  rw [qPochhammerLog_def, ← e.tsum_eq, hs.tsum_prod, tsum_fintype]
  have hfin : ∑ r : Fin b, ∑' m : ℕ, Complex.log (1 - a * q ^ e (r, m)) =
      ∑ r ∈ Finset.range b, ∑' m : ℕ, Complex.log (1 - a * q ^ (b * m + r)) :=
    Fin.sum_univ_eq_sum_range (fun r ↦ ∑' m : ℕ, Complex.log (1 - a * q ^ (b * m + r))) b
  rw [hfin]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ ?_
  rw [pow_add, pow_mul, mul_comm ((q ^ b) ^ m), ← mul_assoc]

private lemma norm_qPochhammerLog_le {a q : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ < 1) :
    ‖qPochhammerLog a q‖ ≤ (3 / 2 : ℝ) * ‖a‖ / (1 - ‖q‖) := by
  have hdom : Summable fun n : ℕ ↦ (3 / 2 : ℝ) * ‖a‖ * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ((3 / 2 : ℝ) * ‖a‖)
  have hpt : ∀ n : ℕ, ‖Complex.log (1 - a * q ^ n)‖ ≤ (3 / 2 : ℝ) * ‖a‖ * ‖q‖ ^ n := fun n ↦ by
    have hle : ‖-(a * q ^ n)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans ha
    have hlog := Complex.norm_log_one_add_half_le_self hle
    rw [← sub_eq_add_neg, norm_neg, norm_mul, norm_pow] at hlog; linarith
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom
  calc ‖qPochhammerLog a q‖ ≤ ∑' n : ℕ, ‖Complex.log (1 - a * q ^ n)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (3 / 2 : ℝ) * ‖a‖ * ‖q‖ ^ n := hnorm_sum.tsum_le_tsum hpt hdom
    _ = (3 / 2 : ℝ) * ‖a‖ / (1 - ‖q‖) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, ← div_eq_mul_inv]

private lemma hasSum_qPochhammerLog_base {b : ℕ} (hb : 2 ≤ b) (p : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun j : ℕ ↦ p ^ j *
        ((∑ r ∈ Finset.Ico 1 b, qPochhammerLog (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) -
          (p - 1) * qPochhammerLog (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1)))))
      (qPochhammerLog q q) := by
  have hb0 : 0 < b := by omega
  have hsmall : ∀ᶠ j : ℕ in atTop, ‖q ^ (b ^ j)‖ ≤ 1 / 2 := by
    have hlim : Tendsto (fun j : ℕ ↦ ‖q ^ (b ^ j)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb j)))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    exact hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hu : Summable fun j : ℕ ↦ p ^ j * qPochhammerLog (q ^ (b ^ j)) (q ^ (b ^ j)) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_pow_mul_pow_pow hb (norm_nonneg p) (norm_nonneg q) hq).mul_left
        ((3 / 2 : ℝ) / (1 - ‖q‖))) ?_
    filter_upwards [hsmall] with j hj
    have hqbj : ‖q ^ (b ^ j)‖ < 1 := norm_pow_lt_one_of_pos hq (Nat.pow_pos hb0)
    have h1qle : 1 - ‖q‖ ≤ 1 - ‖q ^ (b ^ j)‖ := by
      rw [norm_pow]
      have : ‖q‖ ^ (b ^ j) ≤ ‖q‖ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.pow_pos hb0)
      linarith
    rw [norm_mul, norm_pow]
    calc ‖p‖ ^ j * ‖qPochhammerLog (q ^ (b ^ j)) (q ^ (b ^ j))‖
        ≤ ‖p‖ ^ j * ((3 / 2 : ℝ) * ‖q ^ (b ^ j)‖ / (1 - ‖q ^ (b ^ j)‖)) :=
          mul_le_mul_of_nonneg_left (norm_qPochhammerLog_le hj hqbj) (pow_nonneg (norm_nonneg p) j)
      _ ≤ ‖p‖ ^ j * ((3 / 2 : ℝ) * ‖q ^ (b ^ j)‖ / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq)
            h1qle) (pow_nonneg (norm_nonneg p) j)
      _ = (3 / 2 : ℝ) / (1 - ‖q‖) * (‖p‖ ^ j * ‖q‖ ^ (b ^ j)) := by rw [norm_pow]; ring
  have hsub := hasSum_sub_succ hu
  simp only [pow_zero, one_mul, pow_one] at hsub
  refine hsub.congr_fun fun j ↦ ?_
  have hsplit := qPochhammerLog_split_base (q ^ (b ^ j)) (q := q ^ (b ^ j))
    (norm_pow_lt_one_of_pos hq (Nat.pow_pos hb0)) (by omega : 1 ≤ b)
  have hrew : ∀ r : ℕ, qPochhammerLog (q ^ (b ^ j) * (q ^ (b ^ j)) ^ r) ((q ^ (b ^ j)) ^ b) =
      qPochhammerLog (q ^ ((r + 1) * b ^ j)) (q ^ (b ^ (j + 1))) := fun r ↦ by
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_succ, mul_comm (b ^ j) r, add_mul, one_mul,
      add_comm]
  simp_rw [hrew] at hsplit
  rw [show Finset.range b = Finset.range (b - 1 + 1) by congr 1; omega, Finset.sum_range_succ,
    show b - 1 + 1 = b by omega, ← pow_succ'] at hsplit
  have hIco : ∑ r ∈ Finset.range (b - 1),
      qPochhammerLog (q ^ ((r + 1) * b ^ j)) (q ^ (b ^ (j + 1))) =
      ∑ r ∈ Finset.Ico 1 b, qPochhammerLog (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))) :=
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun _ hr ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by rw [Finset.mem_range] at hr; omega⟩)
      (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
      (fun _ _ ↦ by omega) (fun _ hr ↦ by rw [Finset.mem_Ico] at hr; omega) (fun _ _ ↦ rfl)
  rw [hIco] at hsplit; rw [hsplit, pow_succ]; ring

/-- Master base-$b$ holomorphic-logarithm $q$-Pochhammer product identity (`main.tex:1064, 1068`)
for every base $b \ge 2$, complex exponent $p \in \mathbb{C}$, and $\lVert q \rVert < 1$. -/
theorem hasProd_qPochhammerInf_base_log {b : ℕ} (hb : 2 ≤ b) (p : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ Complex.exp (p ^ j *
        ((∑ r ∈ Finset.Ico 1 b, qPochhammerLog (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) -
          (p - 1) * qPochhammerLog (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1))))))
      (TauCeti.qPochhammerInf q q) := by
  have hexp : Complex.exp (qPochhammerLog q q) = TauCeti.qPochhammerInf q q :=
    exp_qPochhammerLog hq fun n h ↦
      one_sub_pow_ne_zero hq (Nat.succ_pos n) (by rw [pow_succ', sub_eq_zero, h])
  rw [← hexp]; exact (hasSum_qPochhammerLog_base hb p hq).cexp

/-- Master base-$b$ integer-exponent $q$-Pochhammer product identity (`main.tex:1064, 1068`) for
every base $b \ge 2$, integer exponent $p \in \mathbb{Z}$, and $\lVert q \rVert < 1$. -/
theorem hasProd_qPochhammerInf_base_int {b : ℕ} (hb : 2 ≤ b) (p : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        ((∏ r ∈ Finset.Ico 1 b,
            TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) /
          TauCeti.qPochhammerInf (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hb0 : 0 < b := by omega
  refine (hasProd_qPochhammerInf_base_log hb (p : ℂ) hq).congr_fun fun j ↦ ?_
  have hexp_pow : ∀ (m d : ℕ), 1 ≤ m → 1 ≤ d →
      Complex.exp (qPochhammerLog (q ^ m) (q ^ d)) = TauCeti.qPochhammerInf (q ^ m) (q ^ d) :=
    fun m d hm hd ↦ exp_qPochhammerLog (norm_pow_lt_one_of_pos hq hd) fun n h ↦ by
      rw [← pow_mul, ← pow_add] at h
      exact one_sub_pow_ne_zero hq (by omega : 0 < m + d * n) (sub_eq_zero.mpr h.symm)
  rw [show ((p : ℂ) ^ j) = ((p ^ j : ℤ) : ℂ) by push_cast; rfl, Complex.exp_int_mul,
    Complex.exp_sub, Complex.exp_sum,
    show ((p : ℂ) - 1) = ((p - 1 : ℤ) : ℂ) by push_cast; rfl, Complex.exp_int_mul,
    hexp_pow (b ^ (j + 1)) (b ^ (j + 1)) (Nat.pow_pos hb0) (Nat.pow_pos hb0)]
  congr 2
  refine (Finset.prod_congr rfl fun r hr ↦ ?_).symm
  exact hexp_pow (r * b ^ j) (b ^ (j + 1))
    (Nat.mul_pos (Finset.mem_Ico.mp hr).1 (Nat.pow_pos hb0)) (Nat.pow_pos hb0)

/-- **Proposition 7.1 (base $2$, integer $p$)** (`main.tex:1064`). -/
theorem prop_7_1_baseTwo_int (p : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (2 ^ (j + 1))) (q ^ (2 ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa only [hIco, Finset.prod_singleton, one_mul] using
    hasProd_qPochhammerInf_base_int (b := 2) le_rfl p hq

/-- **Proposition 7.1 (base $2$, $p = 2$)** (`main.tex:1060`). -/
theorem prop_7_1_baseTwo_two {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (2 ^ (j + 1))) (q ^ (2 ^ (j + 1)))) ^ (2 ^ j))
      (TauCeti.qPochhammerInf q q) :=
  (prop_7_1_baseTwo_int 2 hq).congr_fun fun j ↦ by
    rw [show (2 : ℤ) - 1 = 1 by rfl, zpow_one,
      show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

/-- **Proposition 7.1 (base $2$, $p = 3$)** (`main.tex:1108`). -/
theorem prop_7_1_baseTwo_three {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (2 ^ (j + 1))) (q ^ (2 ^ (j + 1))) ^ 2) ^ (3 ^ j))
      (TauCeti.qPochhammerInf q q) :=
  (prop_7_1_baseTwo_int 3 hq).congr_fun fun j ↦ by
    rw [show (3 : ℤ) - 1 = (2 : ℕ) by rfl, zpow_natCast,
      show ((3 : ℤ) ^ j) = ((3 ^ j : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

/-- **Proposition 7.1 (base $2$, $p = 1$)** (`main.tex:1073`, `\eqref{QPochhammer2}`). -/
theorem prop_7_1_baseTwo_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))))
      (TauCeti.qPochhammerInf q q) := by
  simpa using prop_7_1_baseTwo_int 1 hq

/-- **Proposition 7.1 (base $3$, integer $p$)** (`main.tex:1068`). -/
theorem prop_7_1_baseThree_int (p : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (3 ^ j)) (q ^ (3 ^ (j + 1))) *
          TauCeti.qPochhammerInf (q ^ (2 * 3 ^ j)) (q ^ (3 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (3 ^ (j + 1))) (q ^ (3 ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  simpa only [hIco, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), one_mul] using
    hasProd_qPochhammerInf_base_int (b := 3) (by omega) p hq

/-- **Proposition 7.1 (base $3$, $p = 1$)** (`main.tex:1077`). -/
theorem prop_7_1_baseThree_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦
        TauCeti.qPochhammerInf (q ^ (3 ^ j)) (q ^ (3 ^ (j + 1))) *
          TauCeti.qPochhammerInf (q ^ (2 * 3 ^ j)) (q ^ (3 ^ (j + 1))))
      (TauCeti.qPochhammerInf q q) := by
  simpa using prop_7_1_baseThree_int 1 hq

private lemma qPochhammerInf_ofReal_pos_and_log {q : ℝ} (hq : |q| < 1) {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    0 < TauCeti.qPochhammerInf (q ^ m) (q ^ d) ∧
      ((TauCeti.qPochhammerInf (q ^ m) (q ^ d) : ℝ) : ℂ) =
        TauCeti.qPochhammerInf ((q : ℂ) ^ m) ((q : ℂ) ^ d) ∧
      qPochhammerLog ((q : ℂ) ^ m) ((q : ℂ) ^ d) =
        (Real.log (TauCeti.qPochhammerInf (q ^ m) (q ^ d)) : ℂ) := by
  have hqR : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have hfac_pos : ∀ n : ℕ, 0 < 1 - q ^ m * (q ^ d) ^ n := fun n ↦ by
    rw [← pow_mul, ← pow_add, sub_pos]
    exact (le_abs_self _).trans_lt (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega))
  have hsum_real : Summable fun n : ℕ ↦ Real.log (1 - q ^ m * (q ^ d) ^ n) := by
    simpa only [← sub_eq_add_neg] using Real.summable_log_one_add_of_summable
      (((summable_geometric_of_norm_lt_one (norm_pow_lt_one_of_pos hqR hd)).mul_left (q ^ m)).neg)
  have hexp_real : Real.exp (∑' n : ℕ, Real.log (1 - q ^ m * (q ^ d) ^ n)) =
      TauCeti.qPochhammerInf (q ^ m) (q ^ d) := by
    rw [QSeries.qPochhammerInf_eq_tprod (q ^ m) (norm_pow_lt_one_of_pos hqR hd)]
    exact Real.rexp_tsum_eq_tprod hfac_pos hsum_real
  have hlog_eq : qPochhammerLog ((q : ℂ) ^ m) ((q : ℂ) ^ d) =
      ((∑' n : ℕ, Real.log (1 - q ^ m * (q ^ d) ^ n) : ℝ) : ℂ) := by
    rw [qPochhammerLog_def, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show (1 : ℂ) - (q : ℂ) ^ m * ((q : ℂ) ^ d) ^ n =
      ((1 - q ^ m * (q ^ d) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (hfac_pos n).le]
  have hcast : ((TauCeti.qPochhammerInf (q ^ m) (q ^ d) : ℝ) : ℂ) =
      TauCeti.qPochhammerInf ((q : ℂ) ^ m) ((q : ℂ) ^ d) := by
    rw [← hexp_real, Complex.ofReal_exp, ← hlog_eq]
    refine exp_qPochhammerLog (norm_pow_lt_one_of_pos hqC hd) fun n h ↦ ?_
    rw [← pow_mul, ← pow_add] at h
    exact one_sub_pow_ne_zero hqC (by omega : 0 < m + d * n) (sub_eq_zero.mpr h.symm)
  exact ⟨hexp_real ▸ Real.exp_pos _, hcast, by rw [hlog_eq, ← hexp_real, Real.log_exp]⟩

private lemma hasProd_qPochhammerInf_base_real_rpow {b : ℕ} (hb : 2 ≤ b) (p : ℝ) {q : ℝ}
    (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        ((∏ r ∈ Finset.Ico 1 b,
            TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) /
          TauCeti.qPochhammerInf (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hb0 : 0 < b := by omega
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have hsum := Complex.reCLM.hasSum (hasSum_qPochhammerLog_base hb (p : ℂ) hqC)
  have h0 := qPochhammerInf_ofReal_pos_and_log hq (m := 1) (d := 1) le_rfl le_rfl
  simp only [pow_one] at h0
  rw [Complex.reCLM_apply, h0.2.2, Complex.ofReal_re] at hsum
  have hexp := hsum.rexp; rw [Real.exp_log h0.1] at hexp
  refine hexp.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  have hB := qPochhammerInf_ofReal_pos_and_log hq (m := b ^ (j + 1)) (d := b ^ (j + 1))
    (Nat.pow_pos hb0) (Nat.pow_pos hb0)
  have hA : ∀ r ∈ Finset.Ico 1 b,
      0 < TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))) ∧
        qPochhammerLog ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1))) =
          (Real.log (TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) : ℂ) :=
    fun r hr ↦
      let h' := qPochhammerInf_ofReal_pos_and_log hq
        (Nat.mul_pos (Finset.mem_Ico.mp hr).1 (Nat.pow_pos hb0)) (Nat.pow_pos hb0)
      ⟨h'.1, h'.2.2⟩
  have hsum_cast : (∑ r ∈ Finset.Ico 1 b,
        qPochhammerLog ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1)))) =
      ((∑ r ∈ Finset.Ico 1 b,
        Real.log (TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun r hr ↦ (hA r hr).2
  rw [hsum_cast, hB.2.2,
    show (p : ℂ) ^ j * (((∑ r ∈ Finset.Ico 1 b,
        Real.log (TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) : ℝ) : ℂ) -
      ((p : ℂ) - 1) * (Real.log (TauCeti.qPochhammerInf (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1)))) :
        ℂ)) = ((p ^ j * ((∑ r ∈ Finset.Ico 1 b,
        Real.log (TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))))) -
      (p - 1) * Real.log (TauCeti.qPochhammerInf (q ^ (b ^ (j + 1))) (q ^ (b ^ (j + 1))))) : ℝ) :
        ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hprod_pos : 0 < ∏ r ∈ Finset.Ico 1 b,
      TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))) :=
    Finset.prod_pos fun r hr ↦ (hA r hr).1
  rw [Real.rpow_def_of_pos (div_pos hprod_pos (Real.rpow_pos_of_pos hB.1 _)),
    Real.log_div hprod_pos.ne' (Real.rpow_pos_of_pos hB.1 _).ne',
    Real.log_prod fun r hr ↦ (hA r hr).1.ne', Real.log_rpow hB.1, mul_comm]

/-- **Proposition 7.1 (base $2$, real $q \in (-1, 1)$, real $p \in \mathbb{R}$)**
(`main.tex:1064`). -/
theorem prop_7_1_baseTwo_real_rpow (p : ℝ) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (2 ^ (j + 1))) (q ^ (2 ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa only [hIco, Finset.prod_singleton, one_mul] using
    hasProd_qPochhammerInf_base_real_rpow (b := 2) le_rfl p hq

/-- **Proposition 7.1 (base $3$, real $q \in (-1, 1)$, real $p \in \mathbb{R}$)**
(`main.tex:1068`). -/
theorem prop_7_1_baseThree_real_rpow (p : ℝ) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (q ^ (3 ^ j)) (q ^ (3 ^ (j + 1))) *
          TauCeti.qPochhammerInf (q ^ (2 * 3 ^ j)) (q ^ (3 ^ (j + 1))) /
          TauCeti.qPochhammerInf (q ^ (3 ^ (j + 1))) (q ^ (3 ^ (j + 1))) ^ (p - 1)) ^ (p ^ j))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  simpa only [hIco, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), one_mul] using
    hasProd_qPochhammerInf_base_real_rpow (b := 3) (by omega) p hq

private lemma hasProd_qPochhammerInf_base_real_cpow {b : ℕ} (hb : 2 ≤ b) (p : ℂ) {q : ℝ}
    (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        (∏ r ∈ Finset.Ico 1 b,
            TauCeti.qPochhammerInf ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1)))) ^ (p ^ j) /
          (TauCeti.qPochhammerInf ((q : ℂ) ^ (b ^ (j + 1))) ((q : ℂ) ^ (b ^ (j + 1)))) ^
            ((p - 1) * p ^ j))
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) := by
  have hb0 : 0 < b := by omega
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  refine (hasProd_qPochhammerInf_base_log hb p hqC).congr_fun fun j ↦ ?_
  have hB := qPochhammerInf_ofReal_pos_and_log hq (m := b ^ (j + 1)) (d := b ^ (j + 1))
    (Nat.pow_pos hb0) (Nat.pow_pos hb0)
  have hA : ∀ r ∈ Finset.Ico 1 b, 0 < TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))) ∧
      ((TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1))) : ℝ) : ℂ) =
        TauCeti.qPochhammerInf ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1))) ∧
      qPochhammerLog ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1))) =
        (Real.log (TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))) : ℂ) :=
    fun r hr ↦ qPochhammerInf_ofReal_pos_and_log hq
      (Nat.mul_pos (Finset.mem_Ico.mp hr).1 (Nat.pow_pos hb0)) (Nat.pow_pos hb0)
  let P : ℝ := ∏ r ∈ Finset.Ico 1 b, TauCeti.qPochhammerInf (q ^ (r * b ^ j)) (q ^ (b ^ (j + 1)))
  have hP_pos : 0 < P := Finset.prod_pos fun r hr ↦ (hA r hr).1
  have hP_cast : (∏ r ∈ Finset.Ico 1 b,
      TauCeti.qPochhammerInf ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1)))) = (P : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun r hr ↦ (hA r hr).2.1.symm
  have hP_log : ∑ r ∈ Finset.Ico 1 b,
      qPochhammerLog ((q : ℂ) ^ (r * b ^ j)) ((q : ℂ) ^ (b ^ (j + 1))) = (Real.log P : ℂ) := by
    rw [Real.log_prod fun r hr ↦ (hA r hr).1.ne', Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r hr ↦ (hA r hr).2.2
  rw [hP_cast, hP_log, ← hB.2.1, hB.2.2, mul_sub, Complex.exp_sub,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hP_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hB.1.ne'),
    Complex.ofReal_log hP_pos.le, Complex.ofReal_log hB.1.le]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- **Proposition 7.1 (base $2$, real $q \in (-1, 1)$, arbitrary complex $p \in \mathbb{C}$)**
(`main.tex:1064`): uses literal `Complex.cpow` on the strictly positive real $q$-Pochhammer
factors (splitting numerator and denominator powers avoids principal-branch jumps for non-real
$p$). -/
theorem prop_7_1_baseTwo_real_cpow (p : ℂ) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf ((q : ℂ) ^ (2 ^ j)) ((q : ℂ) ^ (2 ^ (j + 1)))) ^ (p ^ j) /
          (TauCeti.qPochhammerInf ((q : ℂ) ^ (2 ^ (j + 1))) ((q : ℂ) ^ (2 ^ (j + 1)))) ^
            ((p - 1) * p ^ j))
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa only [hIco, Finset.prod_singleton, one_mul] using
    hasProd_qPochhammerInf_base_real_cpow (b := 2) le_rfl p hq

/-- **Proposition 7.1 (base $3$, real $q \in (-1, 1)$, arbitrary complex $p \in \mathbb{C}$)**
(`main.tex:1068`): uses literal `Complex.cpow` on the strictly positive real $q$-Pochhammer
factors. -/
theorem prop_7_1_baseThree_real_cpow (p : ℂ) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf ((q : ℂ) ^ (3 ^ j)) ((q : ℂ) ^ (3 ^ (j + 1))) *
          TauCeti.qPochhammerInf ((q : ℂ) ^ (2 * 3 ^ j)) ((q : ℂ) ^ (3 ^ (j + 1)))) ^ (p ^ j) /
          (TauCeti.qPochhammerInf ((q : ℂ) ^ (3 ^ (j + 1))) ((q : ℂ) ^ (3 ^ (j + 1)))) ^
            ((p - 1) * p ^ j))
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  simpa only [hIco, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), one_mul] using
    hasProd_qPochhammerInf_base_real_cpow (b := 3) (by omega) p hq

/-- **Proposition 7.1 (base $2$, complex $\lVert q \rVert < 1$, arbitrary $p \in \mathbb{C}$)**
(`main.tex:1064`) via the canonical holomorphic logarithm `qPochhammerLog`. -/
theorem prop_7_1_baseTwo_complex (p : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ Complex.exp (p ^ j *
        (qPochhammerLog (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))) -
          (p - 1) * qPochhammerLog (q ^ (2 ^ (j + 1))) (q ^ (2 ^ (j + 1))))))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simpa only [hIco, Finset.sum_singleton, one_mul] using
    hasProd_qPochhammerInf_base_log (b := 2) le_rfl p hq

/-- **Proposition 7.1 (base $3$, complex $\lVert q \rVert < 1$, arbitrary $p \in \mathbb{C}$)**
(`main.tex:1068`) via the canonical holomorphic logarithm `qPochhammerLog`. -/
theorem prop_7_1_baseThree_complex (p : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ Complex.exp (p ^ j *
        (qPochhammerLog (q ^ (3 ^ j)) (q ^ (3 ^ (j + 1))) +
          qPochhammerLog (q ^ (2 * 3 ^ j)) (q ^ (3 ^ (j + 1))) -
          (p - 1) * qPochhammerLog (q ^ (3 ^ (j + 1))) (q ^ (3 ^ (j + 1))))))
      (TauCeti.qPochhammerInf q q) := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  simpa only [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), one_mul] using
    hasProd_qPochhammerInf_base_log (b := 3) (by omega) p hq

private lemma summable_two_pow_mul_qPochhammerLog_shift {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦
      (2 : ℂ) ^ j * qPochhammerLog (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ j)) := by
  have hsmall : ∀ᶠ j : ℕ in atTop, ‖a * q ^ (2 ^ j - 1)‖ ≤ 1 / 2 := by
    have hpow : Tendsto (fun j : ℕ ↦ ‖q‖ ^ (2 ^ j - 1)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ pow_nonneg (norm_nonneg q) _)
        (fun j ↦ pow_le_pow_of_le_one (norm_nonneg q) hq.le
          (by have := Nat.lt_two_pow_self (n := j); omega))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    have hmul : Tendsto (fun j : ℕ ↦ ‖a * q ^ (2 ^ j - 1)‖) atTop (𝓝 0) := by
      simpa only [norm_mul, norm_pow, mul_zero] using hpow.const_mul ‖a‖
    exact hmul.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_pow_mul_pow_pow (b := 2) le_rfl (by norm_num : (0 : ℝ) ≤ 2)
      (norm_nonneg q) hq).mul_left (3 * ‖a‖ / (1 - ‖q‖))) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hsmall] with j hj
  have hq2 : ‖q ^ (2 ^ (j + 1))‖ < 1 := norm_pow_lt_one_of_pos hq (Nat.pow_pos two_pos)
  have h1qle : 1 - ‖q‖ ≤ 1 - ‖q ^ (2 ^ (j + 1))‖ := by
    rw [norm_pow]
    have : ‖q‖ ^ (2 ^ (j + 1)) ≤ ‖q‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.pow_pos two_pos)
    linarith
  have hexp : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by
    have := Nat.pow_pos (a := 2) (n := j) two_pos; rw [pow_succ]; omega
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  calc (2 : ℝ) ^ (j + 1) * ‖qPochhammerLog (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1)))‖
      ≤ (2 : ℝ) ^ (j + 1) *
          ((3 / 2 : ℝ) * ‖a * q ^ (2 ^ (j + 1) - 1)‖ / (1 - ‖q ^ (2 ^ (j + 1))‖)) :=
        mul_le_mul_of_nonneg_left (norm_qPochhammerLog_le hj hq2) (by positivity)
    _ ≤ (2 : ℝ) ^ (j + 1) * ((3 / 2 : ℝ) * (‖a‖ * ‖q‖ ^ (2 ^ j)) / (1 - ‖q‖)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ?_ (sub_pos.mpr hq) h1qle)
          (by positivity)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp) (norm_nonneg a)) (by norm_num)
    _ = 3 * ‖a‖ / (1 - ‖q‖) * ((2 : ℝ) ^ j * ‖q‖ ^ (2 ^ j)) := by rw [pow_succ]; ring

private lemma prop_7_2_term_eq {a q : ℂ} (hq : ‖q‖ < 1) (ha_all : ∀ m : ℕ, a * q ^ m ≠ 1)
    (j : ℕ) :
    Complex.exp ((2 : ℂ) ^ j * qPochhammerLog (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ j)) -
        (2 : ℂ) ^ (j + 1) * qPochhammerLog (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1)))) =
      (TauCeti.qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ (j + 1))) /
        TauCeti.qPochhammerInf (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1)))) ^ (2 ^ j) := by
  have hsplit := qPochhammerLog_split_base (a * q ^ (2 ^ j - 1)) (q := q ^ (2 ^ j))
    (norm_pow_lt_one_of_pos hq (Nat.pow_pos two_pos)) (by omega : 1 ≤ 2)
  have hmul_exp : a * q ^ (2 ^ j - 1) * q ^ (2 ^ j) = a * q ^ (2 ^ (j + 1) - 1) := by
    rw [mul_assoc, ← pow_add]; congr 2
    have := Nat.pow_pos (a := 2) (n := j) two_pos; rw [pow_succ]; omega
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hmul_exp,
    show (q ^ (2 ^ j)) ^ 2 = q ^ (2 ^ (j + 1)) by rw [← pow_mul, ← pow_succ]] at hsplit
  have hdiff : (2 : ℂ) ^ j * qPochhammerLog (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ j)) -
        (2 : ℂ) ^ (j + 1) * qPochhammerLog (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1))) =
      ((2 ^ j : ℕ) : ℂ) * (qPochhammerLog (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ (j + 1))) -
        qPochhammerLog (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1)))) := by
    rw [hsplit, pow_succ, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hexp_a : ∀ m : ℕ, Complex.exp (qPochhammerLog (a * q ^ m) (q ^ (2 ^ (j + 1)))) =
      TauCeti.qPochhammerInf (a * q ^ m) (q ^ (2 ^ (j + 1))) := fun m ↦
    exp_qPochhammerLog (norm_pow_lt_one_of_pos hq (Nat.pow_pos two_pos)) fun n ↦ by
      rw [← pow_mul, mul_assoc, ← pow_add]; exact ha_all _
  rw [hdiff, Complex.exp_nat_mul, Complex.exp_sub, hexp_a (2 ^ j - 1), hexp_a (2 ^ (j + 1) - 1)]

/-- **Proposition 7.2** (`main.tex:1141–1155`): for $\lVert q \rVert < 1$ and $a \in \mathbb{C}$
with $a q^{m+1} \ne 1$ for all $m \in \mathbb{N}$,
$\prod_{j \ge 0} \left(\frac{(a q^{2^j - 1}; q^{2^{j+1}})_\infty}
{(a q^{2^{j+1} - 1}; q^{2^{j+1}})_\infty}\right)^{2^j} = (a; q)_\infty$. -/
theorem prop_7_2 {a q : ℂ} (hq : ‖q‖ < 1) (ha : ∀ m : ℕ, a * q ^ (m + 1) ≠ 1) :
    HasProd (fun j : ℕ ↦
        (TauCeti.qPochhammerInf (a * q ^ (2 ^ j - 1)) (q ^ (2 ^ (j + 1))) /
          TauCeti.qPochhammerInf (a * q ^ (2 ^ (j + 1) - 1)) (q ^ (2 ^ (j + 1)))) ^ (2 ^ j))
      (TauCeti.qPochhammerInf a q) := by
  by_cases ha1 : a = 1
  · subst ha1; rw [TauCeti.qPochhammerInf_one_left]
    have h0 : (TauCeti.qPochhammerInf ((1 : ℂ) * q ^ (2 ^ 0 - 1)) (q ^ (2 ^ (0 + 1))) /
        TauCeti.qPochhammerInf ((1 : ℂ) * q ^ (2 ^ (0 + 1) - 1)) (q ^ (2 ^ (0 + 1)))) ^ (2 ^ 0) =
        0 := by simp
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨{0}, fun s hs ↦
      (Finset.prod_eq_zero (hs (Finset.mem_singleton_self 0)) h0).symm⟩)
  · have ha_all : ∀ m : ℕ, a * q ^ m ≠ 1 := fun m ↦ by
      rcases m with _ | m'
      · simpa only [pow_zero, mul_one] using ha1
      · exact ha m'
    have hprod := (hasSum_sub_succ (summable_two_pow_mul_qPochhammerLog_shift (a := a) hq)).cexp
    rw [show Complex.exp ((2 : ℂ) ^ 0 * qPochhammerLog (a * q ^ (2 ^ 0 - 1)) (q ^ (2 ^ 0))) =
        TauCeti.qPochhammerInf a q by
      simpa only [pow_zero, Nat.sub_self, mul_one, one_mul, pow_one] using
        exp_qPochhammerLog hq ha_all] at hprod
    exact hprod.congr_fun fun j ↦ (prop_7_2_term_eq hq ha_all j).symm

/-- **Remark 7.1 (reciprocal product)** (`main.tex:1161–1162`, `\eqref{QPochhammer2inv}`):
for $\lVert q \rVert < 1$,
$\prod_{j \ge 0} (q^{2^j}; q^{2^{j+1}})_\infty^{-1} = (q; q)_\infty^{-1}$. -/
theorem remark_7_1_inv {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))))⁻¹)
      (TauCeti.qPochhammerInf q q)⁻¹ :=
  (prop_7_1_baseTwo_one hq).inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- **Remark 7.1 ($2$-adic valuation partition of $\mathbb{N}_{\ge 1}$)** (`main.tex:1177–1182`):
the sets $I_j = \{m \ge 1 : \nu_2(m) = j\} = \{2^j + n \cdot 2^{j+1} : n \in \mathbb{N}\}$
(`valuationPartitionSet 2 j`) form a pairwise-disjoint partition of
$\mathbb{N}_{\ge 1}$. -/
theorem remark_7_1_valuation_partition :
    Pairwise (Disjoint on valuationPartitionSet 2) ∧
      (⋃ j : ℕ, valuationPartitionSet 2 j) = {m : ℕ | 1 ≤ m} ∧
      ∀ j : ℕ, valuationPartitionSet 2 j =
        {m : ℕ | ∃ n : ℕ, m = 2 ^ j + n * 2 ^ (j + 1)} := by
  refine ⟨pairwise_disjoint_valuationPartitionSet 2,
    iUnion_valuationPartitionSet 2, fun j ↦ ?_⟩
  rw [valuationPartitionSet_eq_image (by omega : 2 ≤ 2) j]
  ext m; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, n, hr1, hr2, rfl⟩
    have hr : r = 1 := by omega
    subst hr; refine ⟨n, ?_⟩; rw [pow_succ', show 2 * (n + 1) - 1 = 1 + n * 2 by omega]; ring
  · rintro ⟨n, rfl⟩
    refine ⟨1, n, le_rfl, one_lt_two, ?_⟩
    rw [pow_succ', show 2 * (n + 1) - 1 = 1 + n * 2 by omega]; ring

private def valuationPartitionSetTwoEquiv (j : ℕ) :
    ℕ ≃ valuationPartitionSet 2 j where
  toFun n := ⟨2 ^ j + n * 2 ^ (j + 1), by
    rw [remark_7_1_valuation_partition.2.2 j]; exact ⟨n, rfl⟩⟩
  invFun i := (i.1 - 2 ^ j) / 2 ^ (j + 1)
  left_inv n := by
    dsimp only; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel n (Nat.pow_pos two_pos)]
  right_inv i := Subtype.ext <| by
    dsimp only
    have hi : ∃ n : ℕ, i.1 = 2 ^ j + n * 2 ^ (j + 1) :=
      (Set.ext_iff.mp (remark_7_1_valuation_partition.2.2 j) i.1).mp i.2
    rcases hi with ⟨n, hn⟩
    rw [hn, Nat.add_sub_cancel_left, Nat.mul_div_cancel n (Nat.pow_pos two_pos)]

/-- **Remark 7.1 (partition generating function factor on $I_j$)** (`main.tex:1171–1176`):
for $\lVert q \rVert < 1$ and every $j \in \mathbb{N}$,
$\prod_{i \in I_j} (1 - q^i)^{-1} = (q^{2^j}; q^{2^{j+1}})_\infty^{-1}$. -/
theorem remark_7_1_partition_factor {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) :
    HasProd (fun i : valuationPartitionSet 2 j ↦ (1 - q ^ i.1)⁻¹)
      (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1))))⁻¹ := by
  rw [← (valuationPartitionSetTwoEquiv j).hasProd_iff]
  have hq2 : ‖q ^ (2 ^ (j + 1))‖ < 1 := norm_pow_lt_one_of_pos hq (Nat.pow_pos two_pos)
  have hmul : Multipliable fun n : ℕ ↦ 1 - q ^ (2 ^ j) * (q ^ (2 ^ (j + 1))) ^ n := by
    simpa only [← sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (((summable_geometric_of_norm_lt_one hq2).mul_left (q ^ (2 ^ j))).neg)
  have hprod : HasProd (fun n : ℕ ↦ 1 - q ^ (2 ^ j) * (q ^ (2 ^ (j + 1))) ^ n)
      (TauCeti.qPochhammerInf (q ^ (2 ^ j)) (q ^ (2 ^ (j + 1)))) := by
    rw [QSeries.qPochhammerInf_eq_tprod (q ^ (2 ^ j)) hq2]; exact hmul.hasProd
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (a := q ^ (2 ^ j)) hq2
    (norm_pow_lt_one_of_pos hq (Nat.pow_pos two_pos))
  refine (hprod.inv₀ hne).congr_fun fun n ↦ ?_
  change (1 - q ^ (2 ^ j + n * 2 ^ (j + 1)))⁻¹ = (1 - q ^ (2 ^ j) * (q ^ (2 ^ (j + 1))) ^ n)⁻¹
  rw [pow_add, mul_comm n, pow_mul]

end Section7QCalculus

end Papers.arxiv_2305_17585
