module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.HardInstanceConc
public import Papers.arxiv_2306_10281.MutualInfoBound
public import Papers.arxiv_2306_10281.OracleReduction
public import Papers.arxiv_2306_10281.SemiOblivious

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Query Lower Bounds for Approximate Model Counting

This module completes the formalization under standard Lean axioms of the main theorems of
*Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?* (`arXiv:2306.10281v1`):

- **Theorem 1.2** (`\label{thm:main2}`, `introduction.tex:66-72`, `mainfile.tex:614-720`):
  `satSample_query_lower_bound` (valid for all $\varepsilon \ge 0$ and $\delta < 1$) and its
  direct specialization `thm_main2` ($\varepsilon \in (0, 1/2)$, $\delta \le 1/6$), proving an
  $\Omega(\log n / \log \log n)$ lower bound on the query complexity $q$ of any randomized
  adaptive $q$-query $(\varepsilon, \delta)$-approximate $\mathsf{SAT\textrm{-}Sample}$ counter.
- **Theorem 1.1** (`\label{thm:main}`, `introduction.tex:48-53`):
  `satOracle_query_lower_bound` and `thm_main`, proving the same $\Omega(\log n / \log \log n)$
  query lower bound for every randomized adaptive $q$-query $(\varepsilon, \delta)$-approximate
  $\mathsf{SAT}$-oracle model counter.
- **Counterexample to linear `argmin` proof step** (`mainfile.tex:645-648`):
  `linear_argmin_half_counterexample`, showing that the literal $\varepsilon \le 1/3$ / linear
  $\argmin_{\ell} |2^n / 2^\ell - \mathsf{Est}|$ decoder fails at $\varepsilon = 2/5 < 1/2$
  (repaired in our proof via `spacedLevelRange` and the multiplicative interval decoder
  `levelDecode`).

## Source correspondence

Formalizes Section 1 (`introduction.tex:48-72`) and
Section 3.3 (`mainfile.tex:614-720`) of Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, and
Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`).

## Formalization Notes

In `mainfile.tex` (lines 645--648 and 716), the proof of
Theorem 1.2 asserts `ε ≤ 1/3` under the weaker theorem hypothesis `ε < 1/2` and uses linear
nearest-neighbor decoding `argmin_ℓ |f_ℓ - Est|` together with `|f_ℓ - f_{ℓ'}| > (1/2) f_ℓ`,
which is false for `ℓ' = ℓ + 1` and fails at `ε = 2/5 < 1/2` (`linear_argmin_half_counterexample`);
line 716 also writes `Pr[Good]` in place of `Pr[¬ Good]`. Using the constant-factor spaced level
subgrid `spacedLevelRange n s` with multiplicative interval decoding `levelDecode` proves the full
lower bound cleanly for all `ε ≥ 0` and `δ < 1`.
-/

public section

noncomputable section

universe u

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Real

namespace Papers.arxiv_2306_10281

/-! ### 1. Spaced Level Subgrid and Hard Distribution -/

section SpacedGrid

/-- Integer level spacing `s ≥ 2` guaranteeing `2 * (1 + ε) ^ 2 ≤ 2 ^ s`. -/
def levelSpacing (ε : ℝ) : ℕ :=
  max 2 (Nat.clog 2 ⌈2 * (1 + ε) ^ 2⌉₊ + 1)

/-- Definitional unfolding of `levelSpacing`. -/
lemma levelSpacing_def (ε : ℝ) :
    levelSpacing ε = max 2 (Nat.clog 2 ⌈2 * (1 + ε) ^ 2⌉₊ + 1) := by rfl

/-- `2 ≤ levelSpacing ε`. -/
lemma two_le_levelSpacing (ε : ℝ) : 2 ≤ levelSpacing ε :=
  le_max_left 2 _

/-- For every `ε : ℝ`, the spacing `s = levelSpacing ε` satisfies
`2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ s`. -/
lemma two_mul_one_add_sq_le_two_pow_levelSpacing (ε : ℝ) :
    2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ levelSpacing ε := by
  have hceil : 2 * (1 + ε) ^ 2 ≤ (⌈2 * (1 + ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hclog : ⌈2 * (1 + ε) ^ 2⌉₊ ≤ 2 ^ Nat.clog 2 ⌈2 * (1 + ε) ^ 2⌉₊ :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hpow : 2 ^ Nat.clog 2 ⌈2 * (1 + ε) ^ 2⌉₊ ≤ 2 ^ levelSpacing ε :=
    Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.le_succ _) (le_max_right 2 _))
  exact hceil.trans (by exact_mod_cast hclog.trans hpow)

/-- Subgrid of levels in `levelRange n` divisible by `s`. -/
def spacedLevelRange (n s : ℕ) : Finset ℕ :=
  (levelRange n).filter (fun ℓ ↦ ℓ % s = 0)

/-- Definitional unfolding of `spacedLevelRange`. -/
lemma spacedLevelRange_def (n s : ℕ) :
    spacedLevelRange n s = (levelRange n).filter (fun ℓ ↦ ℓ % s = 0) := by rfl

/-- Every element of `spacedLevelRange n s` belongs to `levelRange n`. -/
lemma mem_levelRange_of_mem_spaced {n s ℓ : ℕ} (hℓ : ℓ ∈ spacedLevelRange n s) :
    ℓ ∈ levelRange n :=
  (Finset.mem_filter.mp hℓ).1

private lemma card_filter_mod_icc_ge (a b s : ℕ) (hab : a ≤ b) (hs : 1 ≤ s) :
    (Finset.Icc a b).card / s ≤ ((Finset.Icc a b).filter (fun ℓ ↦ ℓ % s = 0)).card := by
  have hs_pos : 0 < s := by omega
  let m : ℕ := (Finset.Icc a b).card / s
  let f : Fin m → ℕ := fun k ↦ ((a + k.val * s + s - 1) / s) * s
  have hmem : ∀ k : Fin m, f k ∈ (Finset.Icc a b).filter (fun ℓ ↦ ℓ % s = 0) := by
    intro k
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hcard_eq : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
    have hk_lt : k.val + 1 ≤ m := k.isLt
    have hm_mul : m * s ≤ b + 1 - a := by
      dsimp only [m]; rw [hcard_eq]; exact Nat.div_mul_le_self (b + 1 - a) s
    have hk1s : (k.val + 1) * s ≤ b + 1 - a :=
      (Nat.mul_le_mul_right s hk_lt).trans hm_mul
    have hdiv_mod := Nat.div_add_mod (a + k.val * s + s - 1) s
    rw [Nat.mul_comm] at hdiv_mod
    have hmod_lt := Nat.mod_lt (a + k.val * s + s - 1) hs_pos
    have hdiv_le : ((a + k.val * s + s - 1) / s) * s ≤ a + k.val * s + s - 1 :=
      Nat.div_mul_le_self _ s
    have hk1s_eq : (k.val + 1) * s = k.val * s + s := by ring
    refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left _ s⟩
    · dsimp only [f]; omega
    · dsimp only [f]
      have : a + k.val * s + s - 1 ≤ b := by
        calc a + k.val * s + s - 1
            = a + (k.val + 1) * s - 1 := by ring_nf
          _ ≤ a + (b + 1 - a) - 1 := by omega
          _ = b := by omega
      omega
  have hinj : Function.Injective f := by
    have hmono : StrictMono f := by
      intro i j hij
      have hdiv_i : f i ≤ a + i.val * s + s - 1 := Nat.div_mul_le_self _ s
      have hdm_j := Nat.div_add_mod (a + j.val * s + s - 1) s
      rw [Nat.mul_comm] at hdm_j
      have hml_j := Nat.mod_lt (a + j.val * s + s - 1) hs_pos
      have hj_lb : a + j.val * s ≤ f j := by dsimp only [f]; omega
      have hij_s : i.val * s + s ≤ j.val * s := by
        calc i.val * s + s = (i.val + 1) * s := by ring
          _ ≤ j.val * s := Nat.mul_le_mul_right s hij
      omega
    exact hmono.injective
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ = ((Finset.univ : Finset (Fin m)).image f).card :=
        (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ ((Finset.Icc a b).filter (fun ℓ ↦ ℓ % s = 0)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ ↦ hmem k)

/-- Lower bound on `(spacedLevelRange n s).card` whenever `16 ≤ n`, `1 ≤ s`, and `(4 * s) ^ 4 ≤ n`:
`(n : ℝ) ^ (1 / 2 : ℝ) ≤ (spacedLevelRange n s).card` and `2 ≤ (spacedLevelRange n s).card`. -/
lemma card_spacedLevelRange_ge {n s : ℕ} (hn : 16 ≤ n) (hs : 1 ≤ s) (hns : (4 * s) ^ 4 ≤ n) :
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((spacedLevelRange n s).card : ℝ) ∧
      2 ≤ (spacedLevelRange n s).card := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle_fl_ce : ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans (Nat.le_ceil _))
  have hnat_div : (levelRange n).card / s ≤ (spacedLevelRange n s).card := by
    simpa only [levelRange_def, spacedLevelRange_def] using
      card_filter_mod_icc_ge ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ s hle_fl_ce hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hdiv_real : ((levelRange n).card : ℝ) / (s : ℝ) - 1 ≤
      ((spacedLevelRange n s).card : ℝ) := by
    have hnat_lt : (levelRange n).card < s * ((levelRange n).card / s + 1) := by
      have := Nat.div_add_mod (levelRange n).card s
      have := Nat.mod_lt (levelRange n).card hs
      nlinarith
    have hltR : ((levelRange n).card : ℝ) < (s : ℝ) * (((levelRange n).card / s : ℕ) + 1) := by
      exact_mod_cast hnat_lt
    have hle1 : ((levelRange n).card : ℝ) / (s : ℝ) - 1 ≤ (((levelRange n).card / s : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs_pos]; linarith
    exact hle1.trans (by exact_mod_cast hnat_div)
  have h4s : (4 : ℝ) * (s : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow4 : ((4 : ℝ) * (s : ℝ)) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hns
    simpa using rpow_inv_nat_le (by positivity) (by decide : 1 ≤ 4) hpow4
  have hsqrt4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h4eq : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact h4eq ▸ Real.rpow_le_rpow (by norm_num) hn16 (by norm_num)
  have hmul_pow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hcard_ge := card_levelRange_ge hn
  have htwo_n : 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((levelRange n).card : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    calc 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (s : ℝ)
        = (n : ℝ) ^ (1 / 2 : ℝ) * (4 * (s : ℝ)) / 2 := by ring
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4s (Real.rpow_nonneg hn_pos.le _)) (by norm_num)
      _ = (n : ℝ) ^ (3 / 4 : ℝ) / 2 := by rw [hmul_pow]
      _ ≤ ((levelRange n).card : ℝ) := hcard_ge
  have hreal_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((spacedLevelRange n s).card : ℝ) := by linarith
  refine ⟨hreal_ge, ?_⟩
  exact_mod_cast (by linarith : (2 : ℝ) ≤ ((spacedLevelRange n s).card : ℝ))

/-- Seed-parametrized formula map `ℓ ↦ φ_ℓ(c)` extending `hardFormula` on `levelRange n`. -/
private def φOfSeed (n : ℕ) (hn : 4 ≤ n) (c : HashSeed n) (ℓ : ℕ) :
    BooleanCircuit.Formula (Fin n) :=
  if hℓ : ℓ ∈ levelRange n then
    hardFormula n ℓ (by omega) (le_of_mem_levelRange hn hℓ) c
  else .bot

private lemma φOfSeed_of_mem {n : ℕ} (hn : 4 ≤ n) (c : HashSeed n) {ℓ : ℕ}
    (hℓ : ℓ ∈ levelRange n) :
    φOfSeed n hn c ℓ = hardFormula n ℓ (by omega) (le_of_mem_levelRange hn hℓ) c := by
  simp only [φOfSeed, dite_eq_left hℓ]

/-- Uniform hard formula distribution `Γ` restricted to the spaced level grid
`spacedLevelRange n s`. -/
def spacedHardDist (n s : ℕ) (hn : 16 ≤ n) (hL : (spacedLevelRange n s).Nonempty) :
    PMF (BooleanCircuit.Formula (Fin n)) :=
  (uniformFinsetPMF (spacedLevelRange n s).attach (Finset.attach_nonempty_iff.mpr hL)).bind
    fun ℓ ↦ (uniformHashPMF n (by omega)).map fun c ↦ φOfSeed n (by omega) c ℓ.1

/-- `spacedHardDist` commutes with sampling the hash seed `c` first and then
`ℓ ∈ spacedLevelRange n s`. -/
private lemma spacedHardDist_eq_bind_seed (n s : ℕ) (hn : 16 ≤ n)
    (hL : (spacedLevelRange n s).Nonempty) :
    spacedHardDist n s hn hL =
      (uniformHashPMF n (by omega)).bind fun c ↦
        (uniformFinsetPMF (spacedLevelRange n s).attach
          (Finset.attach_nonempty_iff.mpr hL)).map fun ℓ ↦ φOfSeed n (by omega) c ℓ.1 := by
  change ((uniformFinsetPMF (spacedLevelRange n s).attach
      (Finset.attach_nonempty_iff.mpr hL)).bind fun ℓ ↦
    (uniformHashPMF n (by omega)).bind fun c ↦
      PMF.pure (φOfSeed n (by omega) c ℓ.1)) = _
  rw [PMF.bind_comm]
  rfl

end SpacedGrid

/-! ### 2. Interval Decoder and Fixed-Seed Error Lower Bound -/

section IntervalDecoder

/-- Target model-count interval `[3 / (4 * (1 + ε)) * f_ℓ, (5 / 4) * (1 + ε) * f_ℓ]`. -/
private def approxInterval (n ℓ : ℕ) (ε est : ℝ) : Prop :=
  (3 / 4 : ℝ) / (1 + ε) * expectedModelCount n ℓ ≤ est ∧
    est ≤ (1 + ε) * (5 / 4 : ℝ) * expectedModelCount n ℓ

private lemma approxInterval_of_isApproxEst {n ℓ : ℕ} {ε est : ℝ} (hn : 20 ≤ n) (hε : 0 ≤ ε)
    {count : ℕ}
    (hconc : |(count : ℝ) - expectedModelCount n ℓ| ≤
      (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ)
    (happ : IsApproxEst count ε est) :
    approxInterval n ℓ ε est := by
  rw [isApproxEst_iff] at happ
  have hf_nn : 0 ≤ expectedModelCount n ℓ := by rw [expectedModelCount_def]; positivity
  have hpow_le : (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ 1 / 4 := by
    have hle : -(n : ℝ) / 10 ≤ -(2 : ℝ) := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (2 : ℝ) ^ (-(n : ℝ) / 10)
        ≤ (2 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 1 / 4 := by norm_num
  have hc_abs : |(count : ℝ) - expectedModelCount n ℓ| ≤ 1 / 4 * expectedModelCount n ℓ :=
    hconc.trans (mul_le_mul_of_nonneg_right hpow_le hf_nn)
  rw [abs_le] at hc_abs
  have h1e_pos : 0 < 1 + ε := by linarith
  constructor
  · calc (3 / 4 : ℝ) / (1 + ε) * expectedModelCount n ℓ
        = ((3 / 4 : ℝ) * expectedModelCount n ℓ) / (1 + ε) := by ring
      _ ≤ (count : ℝ) / (1 + ε) :=
          div_le_div_of_nonneg_right (by linarith [hc_abs.1]) h1e_pos.le
      _ ≤ est := happ.1
  · calc est ≤ (1 + ε) * (count : ℝ) := happ.2
      _ ≤ (1 + ε) * ((5 / 4 : ℝ) * expectedModelCount n ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith [hc_abs.2]) h1e_pos.le
      _ = (1 + ε) * (5 / 4 : ℝ) * expectedModelCount n ℓ := by ring

private lemma approxInterval_disjoint {n s ℓ₁ ℓ₂ : ℕ} {ε est : ℝ} (hε : 0 ≤ ε)
    (hs : 2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ s) (hdiv1 : ℓ₁ % s = 0) (hdiv2 : ℓ₂ % s = 0)
    (h1 : approxInterval n ℓ₁ ε est) (h2 : approxInterval n ℓ₂ ε est) :
    ℓ₁ = ℓ₂ := by
  by_contra hne
  have hlt : ℓ₁ < ℓ₂ ∨ ℓ₂ < ℓ₁ := lt_or_gt_of_ne hne
  have horder : ∀ a b : ℕ, a % s = 0 → b % s = 0 → a < b →
      approxInterval n a ε est → approxInterval n b ε est → False := by
    intro a b ha hb hab ha_int hb_int
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs_eq0 : s = 0 := by omega
      simp [hs_eq0] at ha hb
      omega
    have ha_mul : a = s * (a / s) := by have := Nat.div_add_mod a s; omega
    have hb_mul : b = s * (b / s) := by have := Nat.div_add_mod b s; omega
    have hdiv_lt : a / s < b / s := by
      by_contra hge
      push Not at hge
      have := Nat.mul_le_mul_left s hge
      omega
    have hgap : s + a ≤ b := by
      have : a / s + 1 ≤ b / s := by omega
      have := Nat.mul_le_mul_left s this
      nlinarith
    have h2b_mul : (2 : ℝ) ^ s * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hgap
    have h1e_pos : 0 < 1 + ε := by linarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have htrans : (3 / 4 : ℝ) / (1 + ε) * expectedModelCount n a ≤
        (1 + ε) * (5 / 4 : ℝ) * expectedModelCount n b := ha_int.1.trans hb_int.2
    rw [expectedModelCount_def, expectedModelCount_def] at htrans
    have hclear : 3 * (2 : ℝ) ^ b ≤ 5 * (1 + ε) ^ 2 * (2 : ℝ) ^ a := by
      have h1 : ((3 / 4 : ℝ) / (1 + ε) * ((2 : ℝ) ^ n / (2 : ℝ) ^ a)) *
            (4 * (1 + ε) * (2 : ℝ) ^ a * (2 : ℝ) ^ b) ≤
          ((1 + ε) * (5 / 4 : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ b)) *
            (4 * (1 + ε) * (2 : ℝ) ^ a * (2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_right htrans (by positivity)
      have h2 : 3 * (2 : ℝ) ^ b * (2 : ℝ) ^ n ≤ 5 * (1 + ε) ^ 2 * (2 : ℝ) ^ a * (2 : ℝ) ^ n := by
        have hl : ((3 / 4 : ℝ) / (1 + ε) * ((2 : ℝ) ^ n / (2 : ℝ) ^ a)) *
            (4 * (1 + ε) * (2 : ℝ) ^ a * (2 : ℝ) ^ b) = 3 * (2 : ℝ) ^ b * (2 : ℝ) ^ n := by
          field_simp
        have hr : ((1 + ε) * (5 / 4 : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ b)) *
            (4 * (1 + ε) * (2 : ℝ) ^ a * (2 : ℝ) ^ b) =
            5 * (1 + ε) ^ 2 * (2 : ℝ) ^ a * (2 : ℝ) ^ n := by
          field_simp
        linarith
      exact le_of_mul_le_mul_right h2 h2n_pos
    have h5_lt : 5 * (1 + ε) ^ 2 * (2 : ℝ) ^ a < 3 * (2 : ℝ) ^ s * (2 : ℝ) ^ a := by
      have h1e_sq : 0 < (1 + ε) ^ 2 := by positivity
      have hstrict : 5 * (1 + ε) ^ 2 < 3 * (2 : ℝ) ^ s := by linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2b_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rcases hlt with h12 | h21
  · exact horder ℓ₁ ℓ₂ hdiv1 hdiv2 h12 h1 h2
  · exact horder ℓ₂ ℓ₁ hdiv2 hdiv1 h21 h2 h1

/-- Deterministic level decoder `X̂` induced by a counter policy's real output `est`. -/
private def levelDecode {n q : ℕ} (L : Finset ℕ) (hL : L.Nonempty)
    (D : DetSemiObliviousCounter n q) (ε : ℝ) :
    ((i : Fin q) → StepConfig i.val) → ↥L := fun z ↦
  let est := D.policy.output z
  @dite _ (∃ ℓ : ↥L, approxInterval n ℓ.1 ε est) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ ⟨hL.choose, hL.choose_spec⟩)

private lemma levelDecode_eq_of_isApproxEst {n q s : ℕ} (hn : 20 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : 2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ s) (hL : (spacedLevelRange n s).Nonempty)
    (D : DetSemiObliviousCounter n q) (c : HashSeed n)
    (hc₁ : ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
      |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)).card : ℝ) -
        expectedModelCount n ℓ| ≤
        (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ)
    (ω : ↥(spacedLevelRange n s) × StepTrace n q)
    (happ : IsApproxEst (sol (φOfSeed n (by omega) c ω.1.1)).card ε
      (D.policy.output (configTupleRV ω))) :
    levelDecode (spacedLevelRange n s) hL D ε (configTupleRV ω) = ω.1 := by
  have hω_mem := mem_levelRange_of_mem_spaced ω.1.2
  rw [φOfSeed_of_mem (by omega) c hω_mem] at happ
  have hω_int : approxInterval n ω.1.1 ε (D.policy.output (configTupleRV ω)) :=
    approxInterval_of_isApproxEst hn hε (hc₁ ω.1.1 hω_mem) happ
  have hex : ∃ ℓ : ↥(spacedLevelRange n s),
      approxInterval n ℓ.1 ε (D.policy.output (configTupleRV ω)) := ⟨ω.1, hω_int⟩
  dsimp only [levelDecode]
  rw [dite_eq_left hex]
  exact Subtype.ext (approxInterval_disjoint hε hs
    (Finset.mem_filter.mp (Classical.choose hex).2).2
    (Finset.mem_filter.mp ω.1.2).2
    (Classical.choose_spec hex) hω_int)

/-- Per-good-seed Fano + data-processing + Lemma 3.5 error lower bound. -/
private lemma goodSeed_errorProb_ge {n q s : ℕ} (hn : 20 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : 2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ s) (hL : (spacedLevelRange n s).Nonempty)
    (hcard2 : 2 ≤ Fintype.card ↥(spacedLevelRange n s))
    (D : DetSemiObliviousCounter n q) (c : HashSeed n)
    (hc₁ : ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
      |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)).card : ℝ) -
        expectedModelCount n ℓ| ≤
        (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ)
    (hc₂ : ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
      D.SatisfiesTraceConc ℓ
        (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c)) :
    let L := spacedLevelRange n s
    let φc := φOfSeed n (by omega) c
    let B : ℝ := (q : ℝ) * (6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
      Real.log (3 * ((q : ℝ) + 2)) +
      (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)))
    1 - (B + Real.log 2) / Real.log (Fintype.card ↥L) ≤
      ((levelTracePMF L hL D φc).toMeasure).real
        {ω | ¬ IsApproxEst (sol (φc ω.1.1)).card ε (D.policy.output (configTupleRV ω))} := by
  intro L φc B
  let P := (levelTracePMF L hL D φc).toMeasure
  let Xhat : ↥L × StepTrace n q → ↥L := levelDecode L hL D ε ∘ configTupleRV
  have hfano := fano_uniform_error_lower_bound (P := P) hcard2 measurable_levelRV
    (measurable_of_levelTrace Xhat) (levelTraceMeasure_map_levelRV_singleton hL D φc)
  have hdp : (mutualInfoRV levelRV Xhat P).toReal ≤
      (mutualInfoRV levelRV configTupleRV P).toReal :=
    dataProcessing_comp_right measurable_levelRV.aemeasurable
      measurable_configTupleRV.aemeasurable Measurable.of_discrete
  have hconcL : ∀ ℓ ∈ L, D.SatisfiesTraceConc ℓ (φc ℓ) := fun ℓ hℓ ↦ by
    have hmem := mem_levelRange_of_mem_spaced hℓ
    simpa only [φc, φOfSeed_of_mem (by omega) c hmem] using hc₂ ℓ hmem
  have hmi : (mutualInfoRV levelRV configTupleRV P).toReal ≤ B :=
    mutualInfo_configTupleRV_le (by omega) hL D hconcL
  have hlog_pos : 0 < Real.log (Fintype.card ↥L) :=
    Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 1 < 2) hcard2))
  have hfrac_le : ((mutualInfoRV levelRV Xhat P).toReal + Real.log 2) / Real.log (Fintype.card ↥L) ≤
      (B + Real.log 2) / Real.log (Fintype.card ↥L) :=
    div_le_div_of_nonneg_right (by linarith [hdp.trans hmi]) hlog_pos.le
  have herr_sub : {ω : ↥L × StepTrace n q | Xhat ω ≠ levelRV ω} ⊆
      {ω : ↥L × StepTrace n q |
        ¬ IsApproxEst (sol (φc ω.1.1)).card ε (D.policy.output (configTupleRV ω))} := by
    intro ω hne happ
    exact hne (by simpa only [Xhat, Function.comp_apply, levelRV_apply] using
      levelDecode_eq_of_isApproxEst hn hε hs hL D c hc₁ ω happ)
  have herr_mono : P.real {ω | Xhat ω ≠ levelRV ω} ≤
      P.real {ω | ¬ IsApproxEst (sol (φc ω.1.1)).card ε (D.policy.output (configTupleRV ω))} :=
    measureReal_mono herr_sub (measure_ne_top P _)
  linarith

end IntervalDecoder

/-! ### 3. Asymptotic Tail Estimates and Main Theorems -/

section MainProof

private lemma four_lt_log_of_hundred_le {n : ℕ} (hlog : (100 : ℝ) ≤ Real.log (n : ℝ)) :
    4 ≤ Real.log (Real.log (n : ℝ)) := by
  have he4 : Real.exp 4 ≤ (100 : ℝ) := by
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 4).trans (by norm_num)
  rw [← Real.log_exp 4]
  exact Real.log_le_log (Real.exp_pos 4) (he4.trans hlog)

private lemma log_le_hundredth_of_hundred_le_log {n : ℕ} (hlog : (100 : ℝ) ≤ Real.log (n : ℝ)) :
    Real.log (n : ℝ) ≤ 0.01 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    simp [hn0] at hlog; linarith
  have hn_ge : (40000 : ℝ) ≤ (n : ℝ) := by
    have h40k : (40000 : ℝ) ≤ (2.71 : ℝ) ^ (100 : ℕ) := by norm_num
    exact h40k.trans
      (((exp_pow_ge 100).trans (Real.exp_le_exp.mpr hlog)).trans (Real.exp_log hn_pos).le)
  have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ 0.005 * (n : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith
  have hd := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < 1 / 2 by norm_num)
  linarith

private lemma tail_bounds_of_small_q {n q : ℕ} {d : ℝ} (hd : d < 1)
    (hlog : max 100 (16 / (1 - d)) ≤ Real.log (n : ℝ))
    (hq : (q : ℝ) ≤ Real.log (n : ℝ) / 512) :
    (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) ≤ (1 - d) / 8 ∧
      4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) ≤ (1 - d) / 8 ∧
      (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) ≤ 1 := by
  set L : ℝ := Real.log (n : ℝ)
  have h100 : 100 ≤ L := (le_max_left _ _).trans hlog
  have hd16 : 16 / (1 - d) ≤ L := (le_max_right _ _).trans hlog
  have h1md : 0 < 1 - d := sub_pos.mpr hd
  have hL_pos : 0 < L := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    simp [L, hn0] at h100; linarith
  have hL_le_n : L ≤ (n : ℝ) := by
    have := Real.add_one_le_exp L
    rw [Real.exp_log hn_pos] at this
    linarith
  have hinv_n_le : (n : ℝ)⁻¹ ≤ (1 - d) / 8 := by
    have h8 : 8 / (1 - d) ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) h1md.le).trans (hd16.trans hL_le_n)
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    have h8_mul : 8 ≤ (n : ℝ) * (1 - d) := (div_le_iff₀ h1md).mp h8
    linarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow_exp : ∀ m : ℕ, (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := fun m ↦ by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 m
  have hn_rpow : (n : ℝ) ^ (L ^ (3 : ℕ)) = Real.exp (L ^ (4 : ℕ)) := by
    rw [Real.rpow_def_of_pos hn_pos, show L * L ^ (3 : ℕ) = L ^ (4 : ℕ) by ring]
  have hL_le_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hterm1 : (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) ≤ (1 - d) / 8 := by
    have hlog2 : 0.69 ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
    have hL_01 : L ≤ 0.01 * (n : ℝ) := log_le_hundredth_of_hundred_le_log h100
    have hexp_eq : (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) =
        Real.exp (L - ((n : ℝ) / 20) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hn_pos,
        ← Real.exp_add]
      congr 1; ring
    have hexp_neg : L - ((n : ℝ) / 20) * Real.log 2 ≤ -L := by
      have : 0.0345 * (n : ℝ) ≤ ((n : ℝ) / 20) * Real.log 2 := by nlinarith
      nlinarith
    have hle_inv : Real.exp (L - ((n : ℝ) / 20) * Real.log 2) ≤ (n : ℝ)⁻¹ := by
      conv_rhs => rw [← Real.exp_log hn_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr hexp_neg
    exact hexp_eq ▸ hle_inv.trans hinv_n_le
  have hterm2 : 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
      (n : ℝ) ^ (L ^ (3 : ℕ)) ≤ (1 - d) / 8 := by
    have hq_exp : ((3 * q ^ 2 + 3 * q : ℕ) : ℝ) ≤ 4 * L ^ (2 : ℕ) := by
      push_cast; nlinarith [hq, h100]
    have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : (2.71 : ℝ) ^ (2 : ℕ) ≤ Real.exp 2 := exp_pow_ge 2
      linarith
    have hnum : 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) ≤
        Real.exp (2 + 4 * L ^ (2 : ℕ) + L) := by
      rw [← Real.exp_log hn_pos, Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul h4_le_exp2
        ((hpow_exp _).trans (Real.exp_le_exp.mpr hq_exp)) (by positivity) (by positivity))
        le_rfl (by positivity) (by positivity)
    have hexp_diff : 2 + 4 * L ^ (2 : ℕ) + L - L ^ (4 : ℕ) ≤ -L := by
      have hL2 : (10000 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
      have hL4 : 10000 * L ^ (2 : ℕ) ≤ L ^ (4 : ℕ) := by nlinarith
      nlinarith
    have hdiv_le : 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) / (n : ℝ) ^ (L ^ (3 : ℕ)) ≤
        (n : ℝ)⁻¹ := by
      rw [hn_rpow]
      calc 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) / Real.exp (L ^ (4 : ℕ))
          ≤ Real.exp (2 + 4 * L ^ (2 : ℕ) + L) / Real.exp (L ^ (4 : ℕ)) :=
            div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
        _ = Real.exp (2 + 4 * L ^ (2 : ℕ) + L - L ^ (4 : ℕ)) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp_diff
        _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
    exact hdiv_le.trans hinv_n_le
  have hterm3 : (2 : ℝ) ^ (2 * q) * 64 * L ^ (10 : ℕ) / (n : ℝ) ^ (L ^ (3 : ℕ)) ≤ 1 := by
    have h64 : (64 : ℝ) ≤ Real.exp 5 :=
      (by norm_num : (64 : ℝ) ≤ (2.71 : ℝ) ^ (5 : ℕ)).trans (exp_pow_ge 5)
    have hL10 : L ^ (10 : ℕ) ≤ Real.exp (10 * L) := by
      rw [show (10 : ℝ) * L = ((10 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hL_pos.le hL_le_exp 10
    have hq2 : ((2 * q : ℕ) : ℝ) ≤ L := by push_cast; linarith
    have hnum : (2 : ℝ) ^ (2 * q) * 64 * L ^ (10 : ℕ) ≤ Real.exp (L + 5 + 10 * L) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul ((hpow_exp _).trans (Real.exp_le_exp.mpr hq2)) h64
        (by positivity) (by positivity)) hL10 (by positivity) (by positivity)
    have hle0 : L + 5 + 10 * L ≤ L ^ (4 : ℕ) := by
      have hL2 : (10000 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
      have hL3 : (1000000 : ℝ) ≤ L ^ (3 : ℕ) := by nlinarith
      nlinarith
    rw [hn_rpow, div_le_one (Real.exp_pos _)]
    exact hnum.trans (Real.exp_le_exp.mpr hle0)
  exact ⟨hterm1, hterm2, hterm3⟩

/-- **Theorem 1.2 (General Parameter Form)**: for any $\varepsilon \ge 0$ and
$\delta < 1$, there exist $N_0 \in \mathbb{N}$ and $c > 0$ such that for all $n \ge N_0$ and all
$q \in \mathbb{N}$, any randomized adaptive $q$-query $(\varepsilon, \delta)$-approximate
$\mathsf{SAT\textrm{-}Sample}$ model counter on $n$-variable Boolean formulas satisfies
$q \ge c \cdot \frac{\log n}{\log \log n}$. -/
theorem satSample_query_lower_bound {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (q : ℕ) (Alg : RandQueryCounter.{u} n q),
        Alg.IsSatSampleApproxCounter ε δ →
          c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (q : ℝ) := by
  let d : ℝ := max δ 0
  have hd0 : 0 ≤ d := le_max_right δ 0
  have hd1 : d < 1 := max_lt hδ (by norm_num)
  have h1md : 0 < 1 - d := sub_pos.mpr hd1
  let c : ℝ := (1 - d) / 256
  have hc_pos : 0 < c := by positivity
  let s : ℕ := levelSpacing ε
  have hs2 : 2 ≤ s := two_le_levelSpacing ε
  have hs_pow : 2 * (1 + ε) ^ 2 ≤ (2 : ℝ) ^ s := two_mul_one_add_sq_le_two_pow_levelSpacing ε
  let L₀ : ℝ := max 100 (16 / (1 - d))
  let N₀ : ℕ := max (Nat.ceil (Real.exp L₀)) ((4 * s) ^ 4)
  refine ⟨N₀, c, hc_pos, fun n hn q Alg hAlg ↦ ?_⟩
  by_contra hlt_q
  push Not at hlt_q
  have hL₀_log : L₀ ≤ Real.log (n : ℝ) := by
    have hexp_le : Real.exp L₀ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) hn))
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hexp_le
  have h100 : (100 : ℝ) ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hL₀_log
  have hd16 : 16 / (1 - d) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hL₀_log
  have h10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlog4 : 4 ≤ Real.log (Real.log (n : ℝ)) := four_lt_log_of_hundred_le h100
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    simp [hn0] at h100; linarith
  have hn16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ (n : ℝ) :=
      (by norm_num : (16 : ℝ) ≤ (2.71 : ℝ) ^ (100 : ℕ)).trans
        (((exp_pow_ge 100).trans (Real.exp_le_exp.mpr h100)).trans (Real.exp_log hn_pos).le)
    exact_mod_cast this
  have hn20 : 20 ≤ n := by
    have : (20 : ℝ) ≤ (n : ℝ) :=
      (by norm_num : (20 : ℝ) ≤ (2.71 : ℝ) ^ (100 : ℕ)).trans
        (((exp_pow_ge 100).trans (Real.exp_le_exp.mpr h100)).trans (Real.exp_log hn_pos).le)
    exact_mod_cast this
  have hns : (4 * s) ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hcard_rpow, hcard2⟩ := card_spacedLevelRange_ge hn16 (by omega : 1 ≤ s) hns
  let L : Finset ℕ := spacedLevelRange n s
  have hL : L.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hcard2)
  have hcardL2 : 2 ≤ Fintype.card ↥L := by simpa only [Fintype.card_coe] using hcard2
  have hq_le_div : (q : ℝ) ≤ Real.log (n : ℝ) / 512 := by
    have hc_le : c ≤ 1 / 256 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hdiv_le : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / 4 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog4
    have : c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        (1 / 256) * (Real.log (n : ℝ) / 4) :=
      mul_le_mul hc_le hdiv_le (div_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  obtain ⟨ht1, ht2, ht3⟩ := tail_bounds_of_small_q hd1 hL₀_log hq_le_div
  obtain ⟨D, hD⟩ := exists_detSemiOblivious_of_satSampleCounter Alg hAlg
    (spacedHardDist n s hn16 hL)
  let μ := (uniformHashPMF n (by omega)).toMeasure
  let errSeed : HashSeed n → ℝ≥0∞ := fun c₀ ↦
    (levelTracePMF L hL D (φOfSeed n (by omega) c₀)).toMeasure
      {ω | ¬ IsApproxEst (sol (φOfSeed n (by omega) c₀ ω.1.1)).card ε
        (D.policy.output (configTupleRV ω))}
  have hsum_seed :
      (∑' c₀ : HashSeed n, uniformHashPMF n (by omega) c₀ * errSeed c₀) ≤ ENNReal.ofReal δ := by
    have hL_eq :
        (∑' φ, spacedHardDist n s hn16 hL φ * D.errorProb ε φ) =
          ∑' c₀ : HashSeed n, uniformHashPMF n (by omega) c₀ * errSeed c₀ := by
      rw [spacedHardDist_eq_bind_seed, pmf_bind_tsum_mul]
      refine tsum_congr fun c₀ ↦ congr_arg _ ?_
      rw [pmf_map_tsum_mul, tsum_fintype]
      dsimp only [errSeed]
      rw [levelTraceMeasure_errorProb_eq]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [uniformFinsetPMF_apply, ite_eq_left (Finset.mem_attach L ℓ), Finset.card_attach,
        Fintype.card_coe]
    exact hL_eq ▸ hD
  have herr_le1 : ∀ c₀ : HashSeed n, errSeed c₀ ≤ 1 := fun c₀ ↦ prob_le_one
  have hsum_real : ∑ c₀ : HashSeed n, (uniformHashPMF n (by omega) c₀).toReal *
      (errSeed c₀).toReal ≤ d := by
    have hfin : ∑ c₀ : HashSeed n, uniformHashPMF n (by omega) c₀ * errSeed c₀ ≤
        ENNReal.ofReal d :=
      (tsum_fintype _).symm.trans_le (hsum_seed.trans (ENNReal.ofReal_le_ofReal (le_max_left δ 0)))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rw [ENNReal.toReal_ofReal hd0, ENNReal.toReal_sum (fun c₀ _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top
        (herr_le1 c₀)))] at hle
    simpa only [ENNReal.toReal_mul] using hle
  let good₁ : Set (HashSeed n) := {c₀ : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
    |((sol (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c₀)).card : ℝ) -
      expectedModelCount n ℓ| ≤
      (2 : ℝ) ^ (-(n : ℝ) / 10) * expectedModelCount n ℓ}
  let good₂ : Set (HashSeed n) := {c₀ : HashSeed n | ∀ ℓ : ℕ, ∀ hℓ : ℓ ∈ levelRange n,
    D.SatisfiesTraceConc ℓ
      (hardFormula n ℓ (by omega) (le_of_mem_levelRange (by omega) hℓ) c₀)}
  let good : Set (HashSeed n) := good₁ ∩ good₂
  have hgood₁ := prob_sol_hardFormula_approx_ge hn16
  have hgood₂ := prob_satisfiesTraceConc_ge_log_cube n q hn16 h10 D
  have hcompl : μ.real goodᶜ ≤ (1 - d) / 4 := by
    have hsub : goodᶜ = good₁ᶜ ∪ good₂ᶜ := Set.compl_inter good₁ good₂
    have hc1 : μ.real good₁ᶜ ≤ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 20) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
    have hc2 : μ.real good₂ᶜ ≤ 4 * (2 : ℝ) ^ (3 * q ^ 2 + 3 * q) * (n : ℝ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
    rw [hsub]
    exact (measureReal_union_le good₁ᶜ good₂ᶜ).trans (by linarith)
  have hgood_ge : 1 - (1 - d) / 4 ≤ μ.real good := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hcompl
    linarith
  have hlog_card_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (Fintype.card ↥L) := by
    have hrw : ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.log ((n : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow hn_pos]
    rw [hrw, Fintype.card_coe]
    exact Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hcard_rpow
  have hB_tail : ∀ c₀ ∈ good, 1 - (1 - d) / 4 ≤ (errSeed c₀).toReal := by
    intro c₀ ⟨hc1, hc2⟩
    have hlb := goodSeed_errorProb_ge hn20 hε hs_pow hL hcardL2 D c₀ hc1 hc2
    let B : ℝ := (q : ℝ) * (6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
      Real.log (3 * ((q : ℝ) + 2)) +
      (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
        (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)))
    have h3q : 3 * ((q : ℝ) + 2) ≤ Real.log (n : ℝ) := by linarith [hq_le_div, h100]
    have hlog3q : Real.log (3 * ((q : ℝ) + 2)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) h3q
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hpar_le : 6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
        Real.log (3 * ((q : ℝ) + 2)) +
        (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
          (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) ≤ 16 * Real.log (Real.log (n : ℝ)) := by
      linarith [hlog4, hlog3q, hlog2, ht3]
    have hB_le : B ≤ ((1 - d) / 16) * Real.log (n : ℝ) := by
      calc B ≤ (q : ℝ) * (16 * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hpar_le (Nat.cast_nonneg q)
        _ ≤ (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) *
              (16 * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hlt_q.le (by positivity)
        _ = ((1 - d) / 16) * Real.log (n : ℝ) := by
            have hll : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
            dsimp only [c]; field_simp; norm_num
    have hlog2_le : Real.log 2 ≤ ((1 - d) / 16) * Real.log (n : ℝ) := by
      have h1 : 1 ≤ ((1 - d) / 16) * Real.log (n : ℝ) := by
        rw [mul_comm, ← div_le_iff₀ (by positivity : (0 : ℝ) < (1 - d) / 16), one_div_div]
        exact hd16
      linarith
    have hnum_nn : 0 ≤ B + Real.log 2 := by
      have hpar_nn : 0 ≤ 6 * Real.log (Real.log (n : ℝ)) + 6 + Real.log 2 +
          Real.log (3 * ((q : ℝ) + 2)) +
          (2 : ℝ) ^ (2 * q) * 64 * (Real.log (n : ℝ)) ^ (10 : ℕ) /
            (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (3 : ℕ)) := by
        have h3q_nn : 0 ≤ Real.log (3 * ((q : ℝ) + 2)) := Real.log_nonneg (by linarith)
        have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        have := (one_lt_log_of_sixteen_le hn16).le
        positivity
      have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg q) hpar_nn
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hfrac : (B + Real.log 2) / Real.log (Fintype.card ↥L) ≤ (1 - d) / 4 := by
      calc (B + Real.log 2) / Real.log (Fintype.card ↥L)
          ≤ (B + Real.log 2) / ((1 / 2 : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hlog_card_ge
        _ ≤ (((1 - d) / 8) * Real.log (n : ℝ)) / ((1 / 2 : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (1 - d) / 4 := by
            have hLne : Real.log (n : ℝ) ≠ 0 := by linarith
            field_simp; norm_num
    have herr_eq : ((levelTracePMF L hL D (φOfSeed n (by omega) c₀)).toMeasure).real
        {ω | ¬ IsApproxEst (sol (φOfSeed n (by omega) c₀ ω.1.1)).card ε
          (D.policy.output (configTupleRV ω))} = (errSeed c₀).toReal := rfl
    linarith
  classical
  have hgood_sum : μ.real good =
      ∑ c₀ ∈ Finset.univ.filter (· ∈ good), (uniformHashPMF n (by omega) c₀).toReal := by
    rw [Measure.real, PMF.toMeasure_apply _ .of_discrete, tsum_fintype,
      ENNReal.toReal_sum (fun c₀ _ ↦ by
        by_cases hc : c₀ ∈ good
        · simp [hc, PMF.apply_ne_top]
        · simp [hc]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    by_cases hc : c₀ ∈ good
    · simp [hc]
    · simp [hc]
  have hlower_sum : μ.real good * (1 - (1 - d) / 4) ≤
      ∑ c₀ : HashSeed n, (uniformHashPMF n (by omega) c₀).toReal * (errSeed c₀).toReal := by
    calc μ.real good * (1 - (1 - d) / 4)
        = ∑ c₀ ∈ Finset.univ.filter (· ∈ good),
            (uniformHashPMF n (by omega) c₀).toReal * (1 - (1 - d) / 4) := by
          rw [hgood_sum, Finset.sum_mul]
      _ ≤ ∑ c₀ ∈ Finset.univ.filter (· ∈ good),
            (uniformHashPMF n (by omega) c₀).toReal * (errSeed c₀).toReal :=
          Finset.sum_le_sum fun c₀ hc ↦ mul_le_mul_of_nonneg_left
            (hB_tail c₀ (Finset.mem_filter.mp hc).2) ENNReal.toReal_nonneg
      _ ≤ ∑ c₀ : HashSeed n, (uniformHashPMF n (by omega) c₀).toReal * (errSeed c₀).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hprod_gt : d < (1 - (1 - d) / 4) * (1 - (1 - d) / 4) := by nlinarith
  have hprod_le : (1 - (1 - d) / 4) * (1 - (1 - d) / 4) ≤ μ.real good * (1 - (1 - d) / 4) :=
    mul_le_mul_of_nonneg_right hgood_ge (by linarith)
  linarith

/-- **Theorem 1.2 (`\label{thm:main2}`, `introduction.tex:66-71`)**: for any
$\varepsilon \in [0, 1/2)$ and $\delta \le 1/6$, computing an $(\varepsilon, \delta)$-approximation
to $|\mathsf{sol}(\varphi)|$ requires $\Omega(\log n / \log \log n)$ queries to a
$\mathsf{SAT\textrm{-}Sample}$ oracle. -/
theorem thm_main2 {ε δ : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) (hδ : δ ≤ 1 / 6) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (q : ℕ) (Alg : RandQueryCounter.{u} n q),
        Alg.IsSatSampleApproxCounter ε δ →
          c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (q : ℝ) :=
  satSample_query_lower_bound hε.1 (by linarith)

/-- **Theorem 1.1 (General Parameter Form)**: for any $\varepsilon \ge 0$ and
$\delta < 1$, any randomized adaptive $q$-query $(\varepsilon, \delta)$-approximate
$\mathsf{SAT}$-oracle model counter on $n$-variable Boolean formulas requires
$q \ge c \cdot \frac{\log n}{\log \log n}$ queries. -/
theorem satOracle_query_lower_bound {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ < 1) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (q : ℕ) (Alg : RandQueryCounter.{u} n q),
        Alg.IsSatOracleApproxCounter ε δ →
          c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (q : ℝ) := by
  obtain ⟨N₀, c, hc_pos, hbound⟩ := satSample_query_lower_bound.{u} hε hδ
  refine ⟨N₀, c, hc_pos, fun n hn q Alg hAlg ↦ ?_⟩
  obtain ⟨Alg', hAlg'⟩ := exists_satSampleCounter_of_satOracleCounter Alg hAlg
  exact hbound n hn q Alg' hAlg'

/-- **Theorem 1.1 (`\label{thm:main}`, `introduction.tex:48-53`)**: for any
$\varepsilon, \delta \in (0, 1)$, computing an $(\varepsilon, \delta)$-approximation to
$|\mathsf{sol}(\varphi)|$ requires $\Omega(\log n / \log \log n)$ queries to a $\mathsf{SAT}$
oracle. -/
theorem thm_main {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (q : ℕ) (Alg : RandQueryCounter.{u} n q),
        Alg.IsSatOracleApproxCounter ε δ →
          c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ (q : ℝ) :=
  satOracle_query_lower_bound hε.1.le hδ.2

end MainProof

/-! ### 4. Counterexample to the Linear `argmin` Proof Step (`mainfile.tex:645-648`) -/

section ArgminCounterexample

/-- **Errata #4 Counterexample** (`mainfile.tex:645-648`): at `n = 16`, levels
`2, 3 ∈ levelRange 16` satisfy `|f_2 - f_3| = (1 / 2) * f_2` (not strictly greater than
`(1 / 2) * f_2`), and for `ε = 2 / 5 < 1 / 2` and `est = f_2 / (1 + 2 / 5)`, `est` is an exact
`(2 / 5)`-approximation of `f_2 = 2 ^ 14` while `|f_3 - est| < |f_2 - est|`, refuting the paper's
`ε ≤ 1 / 3` / linear nearest-neighbor `argmin` claim. -/
theorem linear_argmin_half_counterexample :
    (2 ∈ levelRange 16 ∧ 3 ∈ levelRange 16) ∧
      |expectedModelCount 16 2 - expectedModelCount 16 3| = (1 / 2 : ℝ) * expectedModelCount 16 2 ∧
      let f₂ : ℕ := 2 ^ 14
      let est : ℝ := (f₂ : ℝ) / (1 + (2 / 5 : ℝ))
      (f₂ : ℝ) = expectedModelCount 16 2 ∧
        IsApproxEst f₂ (2 / 5 : ℝ) est ∧
        |expectedModelCount 16 3 - est| < |expectedModelCount 16 2 - est| := by
  have hfl : ⌊((16 : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌋₊ = 2 := by
    have h16 : ((16 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h16]; norm_num
  have hce : ⌈((16 : ℕ) : ℝ) ^ (3 / 4 : ℝ)⌉₊ = 8 := by
    have h16 : ((16 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 8 := by
      rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h16]; norm_num
  have hmem2 : 2 ∈ levelRange 16 := by
    rw [levelRange_def, Finset.mem_Icc, hfl, hce]; omega
  have hmem3 : 3 ∈ levelRange 16 := by
    rw [levelRange_def, Finset.mem_Icc, hfl, hce]; omega
  refine ⟨⟨hmem2, hmem3⟩, ?_, ?_⟩
  · rw [expectedModelCount_def, expectedModelCount_def]; norm_num
  · dsimp only
    have hf2 : ((2 ^ 14 : ℕ) : ℝ) = expectedModelCount 16 2 := by
      rw [expectedModelCount_def]; norm_num
    have hf3 : expectedModelCount 16 3 = 8192 := by
      rw [expectedModelCount_def]; norm_num
    refine ⟨hf2, ?_, ?_⟩
    · rw [isApproxEst_iff]; norm_num
    · rw [← hf2, hf3]; norm_num

end ArgminCounterexample

end Papers.arxiv_2306_10281

end
