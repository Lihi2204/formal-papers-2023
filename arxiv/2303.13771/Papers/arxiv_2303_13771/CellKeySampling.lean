module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parastoo Sadeghi, Chien-Hung Chien, "On the
   connection between the ABS perturbation methodology and differential privacy",
   arXiv:2303.13771 (v1), https://arxiv.org/abs/2303.13771. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13771.NoiseDistribution
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cell-Key Construction, Quantised Lookup-Table Sampling, and Post-Sampling Privacy

This module formalizes the cell-key construction and the quantised lookup-table perturbation
sampling scheme with its post-sampling utility and differential privacy analysis from Sadeghi and
Chien (`arXiv:2303.13771v1`):

1. **Cell-key construction**: modular summation of per-record keys across four components
   (`cellKeyComponent`), bitwise XOR combination (`combineCellKey`, `cellKeyFromRecords`), and
   bit-width preservation under `2 ^ w` (`cellKeyFromRecords_lt_two_pow`).
2. **Cumulative mass function, ceiling quantisation, and lookup-table sampler**: interval-supported
   probability mass functions (`IsIntervalPmf`), the discrete cumulative mass function `cmfZ`, its
   ceiling-quantised lookup table `quantisedCmf`, unique lookup-interval existence
   (`existsUnique_lookup_interval`), and the deterministic lookup sampler `lookupSample`.
3. **Quantised PMF, exact sampling law, bias/variance approximation, and post-sampling DP**:
   the induced quantised mass function `quantisedPmfReal` and `quantisedPMF`, exact equality between
   the pushforward of the uniform cell-key distribution and `quantisedPMF`
   (`map_uniform_lookupSample_eq_quantisedPMF`), full-support criteria (`quantisedPmfReal_pos_iff`,
   `quantisedPmfReal_pos_of_inv_lt`), summation-by-parts bias bounds (`quantisedBias_mem_Ioc`),
   variance nonnegativity (`quantisedVar_nonneg`), asymptotic convergence as the key space grows
   (`tendsto_quantisedBias`, `tendsto_quantisedVar`, `tendsto_quantisedDelta`), the `1 / keySize`
   lower bound on `quantisedDelta` (`inv_keySize_le_quantisedDelta`), and exact as well as
   symmetric-threshold $(\varepsilon^Q, \delta^Q)$-differential privacy of the post-sampling
   additive noise mechanism (`quantised_mechanism_exact_dp`, `quantisedExactDelta_of_le_eps`,
   `quantised_mechanism_dp`).

## Main declarations

- `Papers.arxiv_2303_13771.cellKeyComponent`, `Papers.arxiv_2303_13771.combineCellKey`,
  `Papers.arxiv_2303_13771.cellKeyFromRecords`,
  `Papers.arxiv_2303_13771.cellKeyFromRecords_lt_two_pow`: four-component modular record-key
  summation, bitwise XOR combination, and power-of-two range preservation.
- `Papers.arxiv_2303_13771.IsIntervalPmf`,
  `Papers.arxiv_2303_13771.isIntervalPmf_tableBuilderPmfReal`,
  `Papers.arxiv_2303_13771.cmfZ`, `Papers.arxiv_2303_13771.quantisedCmf`,
  `Papers.arxiv_2303_13771.existsUnique_lookup_interval`,
  `Papers.arxiv_2303_13771.lookupSample`: interval-supported PMFs, cumulative mass function,
  ceiling-quantised lookup table, and unique interval lookup sampler.
- `Papers.arxiv_2303_13771.quantisedPmfReal`,
  `Papers.arxiv_2303_13771.isIntervalPmf_quantisedPmfReal`,
  `Papers.arxiv_2303_13771.quantisedPMF`,
  `Papers.arxiv_2303_13771.map_uniform_lookupSample_eq_quantisedPMF`,
  `Papers.arxiv_2303_13771.quantisedPmfReal_pos_iff`,
  `Papers.arxiv_2303_13771.quantisedPmfReal_pos_of_inv_lt`: quantised noise PMF, exact uniform
  lookup sampling distribution theorem, and full-support characterization.
- `Papers.arxiv_2303_13771.quantisedBias`, `Papers.arxiv_2303_13771.quantisedVar`,
  `Papers.arxiv_2303_13771.quantisedVar_nonneg`,
  `Papers.arxiv_2303_13771.abs_quantisedPmfReal_sub_lt`,
  `Papers.arxiv_2303_13771.quantisedBias_mem_Ioc`,
  `Papers.arxiv_2303_13771.tendsto_quantisedBias`,
  `Papers.arxiv_2303_13771.tendsto_quantisedVar`: post-sampling bias, variance, pointwise mass
  error, summation-by-parts bias bounds, and large-key convergence.
- `Papers.arxiv_2303_13771.quantisedEpsSym`, `Papers.arxiv_2303_13771.quantisedDelta`,
  `Papers.arxiv_2303_13771.quantisedExactDelta`,
  `Papers.arxiv_2303_13771.quantisedEpsSym_nonneg`,
  `Papers.arxiv_2303_13771.quantised_mechanism_exact_dp`,
  `Papers.arxiv_2303_13771.quantisedExactDelta_of_le_eps`,
  `Papers.arxiv_2303_13771.quantised_mechanism_dp`,
  `Papers.arxiv_2303_13771.quantised_mechanism_dp_of_le`,
  `Papers.arxiv_2303_13771.inv_keySize_le_quantisedDelta`,
  `Papers.arxiv_2303_13771.tendsto_quantisedDelta`,
  `Papers.arxiv_2303_13771.not_one_sided_quantisedEps_dp`: post-sampling
  $(\varepsilon^Q, \delta^Q)$-DP parameters, exact hockey-stick divergence formula, differential
  privacy guarantees, lower bound `1 / keySize ≤ δ^Q`, large-key convergence, and counterexample
  to the one-sided privacy threshold.

## Source correspondence

In `ARXIV.tex` (`arXiv:2303.13771v1`):
- Section 4:
  - Eq. `\eqref{eq:cellkey}`: `cellKeyComponent`, `cellKeyComponent_lt`.
  - Eq. `\eqref{eq:cellkeybitxor}`: `combineCellKey`, `combineCellKey_lt_two_pow`,
    `cellKeyFromRecords`, `cellKeyFromRecords_lt_two_pow`.
- Section 5.1:
  - Eq. `\eqref{eq:czopt}`: `IsIntervalPmf`, `cmfZ`, `cmfZ_of_lt_neg`, `cmfZ_of_ge`,
    `cmfZ_sub_pred_eq`.
  - Eq. `\eqref{eq:czoptQ}`: `quantisedCmf`, `quantisedCmf_of_lt_neg`, `quantisedCmf_of_ge`.
  - Eq. `\eqref{eq:outputQ}`: `existsUnique_lookup_interval`, `lookupSample`,
    `lookupSample_eq_iff`, `lookupSample_mem_supportInterval`.
- Section 5.2:
  - Eq. `\eqref{eq:pzoptQ}`: `quantisedPmfReal`, `isIntervalPmf_quantisedPmfReal`, `quantisedPMF`,
    `map_uniform_lookupSample_eq_quantisedPMF`, `quantisedPmfReal_pos_iff`,
    `quantisedPmfReal_pos_of_inv_lt`.
  - Eqs. `\eqref{eq:bias:varQ}`, `\eqref{eq:bias:varQ2}`: `quantisedBias`, `quantisedVar`,
    `quantisedVar_nonneg`, `abs_quantisedPmfReal_sub_lt`, `quantisedBias_mem_Ioc`,
    `tendsto_quantisedBias`, `tendsto_quantisedVar`.
  - Eqs. `\eqref{eq:epzQ}`, `\eqref{eq:deltazQ}` (repaired symmetric log-ratio formulation and
    exact hockey-stick formula): `quantisedEpsSym`, `quantisedDelta`, `quantisedExactDelta`,
    `quantisedEpsSym_nonneg`, `quantised_mechanism_exact_dp`, `quantisedExactDelta_of_le_eps`,
    `quantised_mechanism_dp`, `quantised_mechanism_dp_of_le`, `inv_keySize_le_quantisedDelta`,
    `tendsto_quantisedDelta`, `not_one_sided_quantisedEps_dp`.

## Formalization notes

In `ARXIV.tex` (`arXiv:2303.13771v1`), Section 5.2,
Eq. `\eqref{eq:epzQ}` defines
$\varepsilon^Q = \arg\min\{\varepsilon : p^Q(z) / p^Q(z - 1) < e^\varepsilon,\ z \in [-D + 1, D]\}$.
First, using a strict inequality `< e^\varepsilon` inside $\arg\min$ leaves the minimum unattained
(unlike the non-strict inequality $p^Q(z) / p^Q(z - 1) \le e^{\varepsilon^Q}$ stated in the
preceding sentence). Second, Eq. `\eqref{eq:epzQ}` checks only the forward adjacent ratio
$p^Q(z) / p^Q(z - 1)$ (corresponding to $q(x') - q(x) = 1$, where $z = -D$ is the boundary atom
$p^Q(-D)$) and omits the reverse ratio $p^Q(z - 1) / p^Q(z)$ (corresponding to $q(x) - q(x') = 1$,
where $z = D$ is the boundary atom $p^Q(D)$). Because ceiling quantisation breaks the symmetry of
$p(z)$ (as noted in the paper's numerical example), the one-sided maximum can be strictly smaller
than `quantisedEpsSym`, and the resulting $(\varepsilon, \delta^Q)$ pair can fail approximate
differential privacy (for instance, at $D = 1$, $\gamma = \log 8$, and `keySize = 11`, where
$p^Q(-1) = 2/11$, $p^Q(0) = 8/11$, $p^Q(1) = 1/11$, the forward ratio maximum is $\log 4$ and
$\delta^Q = 2/11$, yet $p^Q(0) = 8/11 > 4 \cdot (1/11) + 2/11 = 6/11$; formalized in
`not_one_sided_quantisedEps_dp`). Taking the symmetric maximum `quantisedEpsSym` over
$|\log(p^Q(z) / p^Q(z - 1))|$ (or using `quantisedExactDelta`) restores
$(\varepsilon^Q, \delta^Q)$-differential privacy (`quantised_mechanism_dp`,
`quantised_mechanism_exact_dp`).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Filter Topology MeasureTheory

namespace Papers.arxiv_2303_13771

section CellKeyConstruction

/-- Single cell-key component `c^j = (∑_{i=0}^{N-1} rkey(i)) mod bigN` formed by summing `N`
record keys modulo `bigN`. -/
def cellKeyComponent (bigN : ℕ) (rkey : ℕ → ℕ) (N : ℕ) : ℕ :=
  (∑ i ∈ Finset.range N, rkey i) % bigN

/-- Definitional unfolding of `cellKeyComponent`. -/
lemma cellKeyComponent_def (bigN : ℕ) (rkey : ℕ → ℕ) (N : ℕ) :
    cellKeyComponent bigN rkey N = (∑ i ∈ Finset.range N, rkey i) % bigN := rfl

/-- When `0 < bigN`, each modular cell-key component is strictly less than `bigN`. -/
lemma cellKeyComponent_lt {bigN : ℕ} (hN : 0 < bigN) (rkey : ℕ → ℕ) (N : ℕ) :
    cellKeyComponent bigN rkey N < bigN :=
  Nat.mod_lt _ hN

/-- Four-component bitwise XOR cell-key combination `c1 ⊕ c2 ⊕ c3 ⊕ c4`. -/
def combineCellKey (c1 c2 c3 c4 : ℕ) : ℕ :=
  c1 ^^^ c2 ^^^ c3 ^^^ c4

/-- Definitional unfolding of `combineCellKey`. -/
lemma combineCellKey_def (c1 c2 c3 c4 : ℕ) :
    combineCellKey c1 c2 c3 c4 = c1 ^^^ c2 ^^^ c3 ^^^ c4 := rfl

/-- Bitwise XOR of four `w`-bit natural numbers (`< 2 ^ w`) remains strictly below `2 ^ w`. -/
lemma combineCellKey_lt_two_pow {c1 c2 c3 c4 w : ℕ}
    (h1 : c1 < 2 ^ w) (h2 : c2 < 2 ^ w) (h3 : c3 < 2 ^ w) (h4 : c4 < 2 ^ w) :
    combineCellKey c1 c2 c3 c4 < 2 ^ w := by
  rw [combineCellKey_def]
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3) h4

/-- Full cell key constructed from `N` records, each carrying four record-key components, by
summing each component modulo `bigN` and combining the four components via bitwise XOR. -/
def cellKeyFromRecords (bigN N : ℕ) (rkeys : Fin N → Fin 4 → ℕ) : ℕ :=
  combineCellKey
    (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 0 else 0) N)
    (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 1 else 0) N)
    (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 2 else 0) N)
    (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 3 else 0) N)

/-- Definitional unfolding of `cellKeyFromRecords`. -/
lemma cellKeyFromRecords_def (bigN N : ℕ) (rkeys : Fin N → Fin 4 → ℕ) :
    cellKeyFromRecords bigN N rkeys =
      combineCellKey
        (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 0 else 0) N)
        (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 1 else 0) N)
        (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 2 else 0) N)
        (cellKeyComponent bigN (fun i ↦ if h : i < N then rkeys ⟨i, h⟩ 3 else 0) N) := rfl

/-- Equivalence between `cellKeyFromRecords` and summing directly over `Fin N`. -/
lemma cellKeyFromRecords_eq_sum_fin (bigN N : ℕ) (rkeys : Fin N → Fin 4 → ℕ) :
    cellKeyFromRecords bigN N rkeys =
      combineCellKey
        ((∑ i : Fin N, rkeys i 0) % bigN)
        ((∑ i : Fin N, rkeys i 1) % bigN)
        ((∑ i : Fin N, rkeys i 2) % bigN)
        ((∑ i : Fin N, rkeys i 3) % bigN) := by
  simp only [cellKeyFromRecords_def, cellKeyComponent_def, Finset.sum_fin_eq_sum_range]

/-- If `0 < bigN` and `bigN ≤ 2 ^ w`, then the cell key constructed from any `N` records lies
strictly below `2 ^ w`. -/
lemma cellKeyFromRecords_lt_two_pow {bigN N w : ℕ} {rkeys : Fin N → Fin 4 → ℕ}
    (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w) :
    cellKeyFromRecords bigN N rkeys < 2 ^ w := by
  rw [cellKeyFromRecords_def]
  exact combineCellKey_lt_two_pow
    (lt_of_lt_of_le (cellKeyComponent_lt hN _ N) hbig)
    (lt_of_lt_of_le (cellKeyComponent_lt hN _ N) hbig)
    (lt_of_lt_of_le (cellKeyComponent_lt hN _ N) hbig)
    (lt_of_lt_of_le (cellKeyComponent_lt hN _ N) hbig)

end CellKeyConstruction

section CmfAndLookupSampler

/-- Predicate characterizing a real-valued probability mass function on `ℤ` supported on the
symmetric integer interval `supportInterval D = [-D, D]`. -/
def IsIntervalPmf (D : ℕ) (p : ℤ → ℝ) : Prop :=
  (∀ z : ℤ, 0 ≤ p z) ∧ (∀ z : ℤ, z ∉ supportInterval D → p z = 0) ∧
    ∑ z ∈ supportInterval D, p z = 1

/-- Definitional unfolding of `IsIntervalPmf`. -/
lemma isIntervalPmf_def (D : ℕ) (p : ℤ → ℝ) :
    IsIntervalPmf D p =
      ((∀ z : ℤ, 0 ≤ p z) ∧ (∀ z : ℤ, z ∉ supportInterval D → p z = 0) ∧
        ∑ z ∈ supportInterval D, p z = 1) := rfl

/-- Characterization of `IsIntervalPmf D p`. -/
lemma isIntervalPmf_iff (D : ℕ) (p : ℤ → ℝ) :
    IsIntervalPmf D p ↔
      (∀ z : ℤ, 0 ≤ p z) ∧ (∀ z : ℤ, z ∉ supportInterval D → p z = 0) ∧
        ∑ z ∈ supportInterval D, p z = 1 := Iff.rfl

/-- Every probability mass of an interval-supported PMF is nonnegative. -/
lemma IsIntervalPmf.nonneg {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (z : ℤ) : 0 ≤ p z :=
  hp.1 z

/-- An interval-supported PMF vanishes outside `supportInterval D`. -/
lemma IsIntervalPmf.of_notMem {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) {z : ℤ}
    (hz : z ∉ supportInterval D) : p z = 0 :=
  hp.2.1 z hz

/-- An interval-supported PMF sums to `1` over `supportInterval D`. -/
lemma IsIntervalPmf.sum_eq_one {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) :
    ∑ z ∈ supportInterval D, p z = 1 :=
  hp.2.2

/-- The symmetric TableBuilder probability mass function `tableBuilderPmfReal γ D` satisfies
`IsIntervalPmf D`. -/
lemma isIntervalPmf_tableBuilderPmfReal (γ : ℝ) (D : ℕ) :
    IsIntervalPmf D (tableBuilderPmfReal γ D) :=
  ⟨tableBuilderPmfReal_nonneg γ D, fun _ hz ↦ tableBuilderPmfReal_of_notMem hz,
    sum_tableBuilderPmfReal γ D⟩

/-- Discrete cumulative mass function `c_Z(z) = ∑_{w = -D}^{min(z, D)} p(w)` on `ℤ`. -/
def cmfZ (D : ℕ) (p : ℤ → ℝ) (z : ℤ) : ℝ :=
  ∑ w ∈ Finset.Icc (-(D : ℤ)) (min z (D : ℤ)), p w

/-- Definitional unfolding of `cmfZ`. -/
lemma cmfZ_def (D : ℕ) (p : ℤ → ℝ) (z : ℤ) :
    cmfZ D p z = ∑ w ∈ Finset.Icc (-(D : ℤ)) (min z (D : ℤ)), p w := rfl

/-- Below `-D`, the cumulative mass function `cmfZ D p z` vanishes. -/
lemma cmfZ_of_lt_neg {D : ℕ} {p : ℤ → ℝ} {z : ℤ} (hz : z < -(D : ℤ)) :
    cmfZ D p z = 0 := by
  rw [cmfZ_def]
  have hemp : Finset.Icc (-(D : ℤ)) (min z (D : ℤ)) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    omega
  rw [hemp, Finset.sum_empty]

/-- At or above `D`, the cumulative mass function `cmfZ D p z` of an interval PMF equals `1`. -/
lemma cmfZ_of_ge {D : ℕ} {p : ℤ → ℝ} {z : ℤ} (hz : (D : ℤ) ≤ z) (hp : IsIntervalPmf D p) :
    cmfZ D p z = 1 := by
  rw [cmfZ_def, min_eq_right hz, ← supportInterval_def, hp.sum_eq_one]

/-- The cumulative mass function `cmfZ D p z` is always nonnegative for an interval PMF. -/
lemma cmfZ_nonneg {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (z : ℤ) :
    0 ≤ cmfZ D p z :=
  Finset.sum_nonneg fun w _ ↦ hp.nonneg w

/-- The cumulative mass function `cmfZ D p z` is at most `1` for an interval PMF. -/
lemma cmfZ_le_one {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (z : ℤ) :
    cmfZ D p z ≤ 1 := by
  rw [cmfZ_def, ← hp.sum_eq_one, supportInterval_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (min_le_right z (D : ℤ)))
    (fun w _ _ ↦ hp.nonneg w)

/-- The cumulative mass function `cmfZ D p` is monotone nondecreasing on `ℤ`. -/
lemma cmfZ_mono {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) :
    Monotone (cmfZ D p) := by
  intro z₁ z₂ hz
  rw [cmfZ_def, cmfZ_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (min_le_min_right (D : ℤ) hz))
    (fun w _ _ ↦ hp.nonneg w)

/-- First-difference identity `cmfZ D p z - cmfZ D p (z - 1) = p z` on `supportInterval D`. -/
lemma cmfZ_sub_pred_of_mem {D : ℕ} (p : ℤ → ℝ) {z : ℤ} (hz : z ∈ supportInterval D) :
    cmfZ D p z - cmfZ D p (z - 1) = p z := by
  rw [mem_supportInterval_iff] at hz
  rcases eq_or_lt_of_le hz.1 with rfl | hgt
  · rw [cmfZ_of_lt_neg (by omega : -(D : ℤ) - 1 < -(D : ℤ)), sub_zero, cmfZ_def,
      min_eq_left hz.2, Finset.Icc_self, Finset.sum_singleton]
  · have hmin1 : min z (D : ℤ) = z := min_eq_left hz.2
    have hmin2 : min (z - 1) (D : ℤ) = z - 1 := min_eq_left (by omega)
    have hins : Finset.Icc (-(D : ℤ)) z = insert z (Finset.Icc (-(D : ℤ)) (z - 1)) := by
      ext w
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : z ∉ Finset.Icc (-(D : ℤ)) (z - 1) := by
      simp
    rw [cmfZ_def, cmfZ_def, hmin1, hmin2, hins, Finset.sum_insert hnot]
    ring

/-- First-difference identity `cmfZ D p z - cmfZ D p (z - 1) = p z` across all `z : ℤ` for an
interval-supported PMF `p`. -/
lemma cmfZ_sub_pred_eq {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (z : ℤ) :
    cmfZ D p z - cmfZ D p (z - 1) = p z := by
  by_cases hz : z ∈ supportInterval D
  · exact cmfZ_sub_pred_of_mem p hz
  · rw [hp.of_notMem hz]
    rw [mem_supportInterval_iff, not_and_or, not_le, not_le] at hz
    rcases hz with hlt | hgt
    · rw [cmfZ_of_lt_neg hlt, cmfZ_of_lt_neg (by omega), sub_zero]
    · rw [cmfZ_of_ge (by omega) hp, cmfZ_of_ge (by omega) hp, sub_self]

/-- Ceiling-quantised cumulative mass function `c_Z^Q(z) = ⌈c_Z(z) * keySize⌉` on `ℤ`. -/
noncomputable def quantisedCmf (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (z : ℤ) : ℤ :=
  ⌈cmfZ D p z * (keySize : ℝ)⌉

/-- Definitional unfolding of `quantisedCmf`. -/
lemma quantisedCmf_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (z : ℤ) :
    quantisedCmf D p keySize z = ⌈cmfZ D p z * (keySize : ℝ)⌉ := rfl

/-- Below `-D`, the ceiling-quantised cumulative mass function vanishes. -/
lemma quantisedCmf_of_lt_neg {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ} (hz : z < -(D : ℤ)) :
    quantisedCmf D p keySize z = 0 := by
  rw [quantisedCmf_def, cmfZ_of_lt_neg hz, zero_mul, Int.ceil_zero]

/-- At or above `D`, the ceiling-quantised cumulative mass function equals `keySize`. -/
lemma quantisedCmf_of_ge {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ}
    (hz : (D : ℤ) ≤ z) (hp : IsIntervalPmf D p) :
    quantisedCmf D p keySize z = (keySize : ℤ) := by
  rw [quantisedCmf_def, cmfZ_of_ge hz hp, one_mul]
  exact Int.ceil_natCast keySize

/-- The ceiling-quantised cumulative mass function is nonnegative for an interval PMF. -/
lemma quantisedCmf_nonneg {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (keySize : ℕ) (z : ℤ) :
    0 ≤ quantisedCmf D p keySize z := by
  rw [quantisedCmf_def]
  exact Int.ceil_nonneg (mul_nonneg (cmfZ_nonneg hp z) (Nat.cast_nonneg keySize))

/-- The ceiling-quantised cumulative mass function is bounded above by `keySize`. -/
lemma quantisedCmf_le {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (keySize : ℕ) (z : ℤ) :
    quantisedCmf D p keySize z ≤ (keySize : ℤ) := by
  rw [quantisedCmf_def, Int.ceil_le, Int.cast_natCast]
  calc
    cmfZ D p z * (keySize : ℝ) ≤ 1 * (keySize : ℝ) :=
      mul_le_mul_of_nonneg_right (cmfZ_le_one hp z) (Nat.cast_nonneg keySize)
    _ = (keySize : ℝ) := one_mul _

/-- The ceiling-quantised cumulative mass function is monotone nondecreasing on `ℤ`. -/
lemma quantisedCmf_mono {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (keySize : ℕ) :
    Monotone (quantisedCmf D p keySize) := by
  intro z₁ z₂ hz
  rw [quantisedCmf_def, quantisedCmf_def]
  exact Int.ceil_mono (mul_le_mul_of_nonneg_right (cmfZ_mono hp hz) (Nat.cast_nonneg keySize))

/-- For any interval probability mass function `p` on `[-D, D]`, `1 ≤ keySize`, and cell key
`u : Fin keySize`, there exists a unique lookup index `z ∈ [-D - 1, D - 1]` satisfying
`c_Z^Q(z) ≤ u < c_Z^Q(z + 1)`. -/
theorem existsUnique_lookup_interval (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (u : Fin keySize) :
    ∃! z : ℤ, -(D : ℤ) - 1 ≤ z ∧ z ≤ (D : ℤ) - 1 ∧
      quantisedCmf D p keySize z ≤ (u.val : ℤ) ∧
      (u.val : ℤ) < quantisedCmf D p keySize (z + 1) := by
  let S : Finset ℤ :=
    (Finset.Icc (-(D : ℤ) - 1) (D : ℤ)).filter
      (fun z ↦ quantisedCmf D p keySize z ≤ (u.val : ℤ))
  have hbot_mem : -(D : ℤ) - 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [quantisedCmf_of_lt_neg (by omega)]
    exact Nat.cast_nonneg u.val
  have hS_ne : S.Nonempty := ⟨-(D : ℤ) - 1, hbot_mem⟩
  let z₀ : ℤ := S.max' hS_ne
  have hz₀_mem : z₀ ∈ S := Finset.max'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hz₀_mem
  have hK_eq : keySize - 1 + 1 = keySize := Nat.sub_add_cancel hK
  have hlt_succ : u.val < keySize - 1 + 1 := by
    rw [hK_eq]
    exact u.isLt
  have hu_le_pred : u.val ≤ keySize - 1 := Nat.lt_succ_iff.mp hlt_succ
  have hu_lt : (u.val : ℤ) < (keySize : ℤ) := by
    have hle : (u.val : ℤ) ≤ ((keySize - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hu_le_pred
    have hcast : ((keySize - 1 : ℕ) : ℤ) + 1 = (keySize : ℤ) := by exact_mod_cast hK_eq
    linarith
  have hz₀_ne_D : z₀ ≠ (D : ℤ) := by
    intro hEq
    have htop := hz₀_mem.2
    rw [hEq, quantisedCmf_of_ge le_rfl hp] at htop
    omega
  have hz₀_le : z₀ ≤ (D : ℤ) - 1 := by omega
  have hz₀_succ_gt : (u.val : ℤ) < quantisedCmf D p keySize (z₀ + 1) := by
    by_contra! hle
    have hsucc_mem : z₀ + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hle⟩
    have hle_max : z₀ + 1 ≤ z₀ := Finset.le_max' S (z₀ + 1) hsucc_mem
    omega
  refine ⟨z₀, ⟨hz₀_mem.1.1, hz₀_le, hz₀_mem.2, hz₀_succ_gt⟩, ?_⟩
  rintro z ⟨_, _, hz_le, hz_gt⟩
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have hmono := quantisedCmf_mono hp keySize (by omega : z + 1 ≤ z₀)
    omega
  · rfl
  · have hmono := quantisedCmf_mono hp keySize (by omega : z₀ + 1 ≤ z)
    omega

/-- Lookup-table perturbation sampler mapping a uniform cell key `u : Fin keySize` to the unique
noise value `w = z + 1 ∈ [-D, D]` with `c_Z^Q(w - 1) ≤ u < c_Z^Q(w)`. -/
noncomputable def lookupSample (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (u : Fin keySize) : ℤ :=
  (existsUnique_lookup_interval D p keySize hp hK u).choose + 1

/-- Definitional unfolding of `lookupSample`. -/
lemma lookupSample_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (u : Fin keySize) :
    lookupSample D p keySize hp hK u =
      (existsUnique_lookup_interval D p keySize hp hK u).choose + 1 := rfl

/-- Characterization of the lookup-table sampler output `lookupSample D p keySize hp hK u = w`. -/
lemma lookupSample_eq_iff (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (u : Fin keySize) (w : ℤ) :
    lookupSample D p keySize hp hK u = w ↔
      w ∈ supportInterval D ∧ quantisedCmf D p keySize (w - 1) ≤ (u.val : ℤ) ∧
        (u.val : ℤ) < quantisedCmf D p keySize w := by
  have hspec := (existsUnique_lookup_interval D p keySize hp hK u).choose_spec
  constructor
  · rintro rfl
    rw [lookupSample_def, mem_supportInterval_iff]
    refine ⟨⟨by omega, by omega⟩, ?_, hspec.1.2.2.2⟩
    simpa [add_sub_cancel_right] using hspec.1.2.2.1
  · rintro ⟨hw_mem, hlow, hhigh⟩
    rw [mem_supportInterval_iff] at hw_mem
    have huniq : w - 1 = (existsUnique_lookup_interval D p keySize hp hK u).choose :=
      hspec.2 (w - 1) ⟨by omega, by omega, hlow, by simpa [sub_add_cancel] using hhigh⟩
    rw [lookupSample_def]
    omega

/-- Every output of `lookupSample` lies in the symmetric support interval `supportInterval D`. -/
lemma lookupSample_mem_supportInterval (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (u : Fin keySize) :
    lookupSample D p keySize hp hK u ∈ supportInterval D :=
  ((lookupSample_eq_iff D p keySize hp hK u _).mp rfl).1

end CmfAndLookupSampler

section QuantisedPmfAndMoments

private lemma sum_Icc_sub_pred {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc a b, (f z - f (z - 1)) = f b - f (a - 1) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b - a).toNat = n := ⟨(b - a).toNat, rfl⟩
  induction n generalizing b with
  | zero =>
    have hba : b = a := by omega
    subst b
    rw [Finset.Icc_self, Finset.sum_singleton]
  | succ n ih =>
    have hlt : a < b := by omega
    have hins : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : b ∉ Finset.Icc a (b - 1) := by simp
    rw [hins, Finset.sum_insert hnot, ih (by omega) (by omega)]
    ring

private lemma sum_mul_Icc_sub_pred {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc a b, (z : ℝ) * (g z - g (z - 1)) =
      (b : ℝ) * g b - (a : ℝ) * g (a - 1) - ∑ w ∈ Finset.Icc a (b - 1), g w := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b - a).toNat = n := ⟨(b - a).toNat, rfl⟩
  induction n generalizing b with
  | zero =>
    have hba : b = a := by omega
    subst b
    have hemp : Finset.Icc a (a - 1) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty]
    ring
  | succ n ih =>
    have hlt : a < b := by omega
    have hins : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : b ∉ Finset.Icc a (b - 1) := by simp
    have hins2 : Finset.Icc a (b - 1) = insert (b - 1) (Finset.Icc a (b - 1 - 1)) := by
      ext w
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2 : b - 1 ∉ Finset.Icc a (b - 1 - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot, ih (by omega) (by omega), hins2, Finset.sum_insert hnot2]
    push_cast
    ring

/-- Real-valued quantised probability mass function
`p_Z^Q(z) = (c_Z^Q(z) - c_Z^Q(z - 1)) / keySize` on `[-D, D]` and `0` outside. -/
noncomputable def quantisedPmfReal (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (z : ℤ) : ℝ :=
  if z ∈ supportInterval D then
    ((quantisedCmf D p keySize z - quantisedCmf D p keySize (z - 1)) : ℝ) / (keySize : ℝ)
  else 0

/-- Definitional unfolding of `quantisedPmfReal`. -/
lemma quantisedPmfReal_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (z : ℤ) :
    quantisedPmfReal D p keySize z =
      if z ∈ supportInterval D then
        ((quantisedCmf D p keySize z - quantisedCmf D p keySize (z - 1)) : ℝ) / (keySize : ℝ)
      else 0 := rfl

/-- Evaluation of `quantisedPmfReal D p keySize z` on `z ∈ supportInterval D`. -/
@[simp, grind =]
lemma quantisedPmfReal_of_mem {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ}
    (hz : z ∈ supportInterval D) :
    quantisedPmfReal D p keySize z =
      ((quantisedCmf D p keySize z - quantisedCmf D p keySize (z - 1)) : ℝ) / (keySize : ℝ) := by
  simp [quantisedPmfReal_def, hz]

/-- Evaluation of `quantisedPmfReal D p keySize z` outside `supportInterval D`. -/
@[simp, grind =]
lemma quantisedPmfReal_of_notMem {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ}
    (hz : z ∉ supportInterval D) :
    quantisedPmfReal D p keySize z = 0 := by
  simp [quantisedPmfReal_def, hz]

/-- For any interval probability mass function `p` on `[-D, D]` and `1 ≤ keySize`, the quantised
mass function `quantisedPmfReal D p keySize` satisfies `IsIntervalPmf D`. -/
lemma isIntervalPmf_quantisedPmfReal {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    IsIntervalPmf D (quantisedPmfReal D p keySize) := by
  refine ⟨fun z ↦ ?_, fun _ hz ↦ quantisedPmfReal_of_notMem hz, ?_⟩
  · by_cases hz : z ∈ supportInterval D
    · rw [quantisedPmfReal_of_mem hz]
      have hmono := quantisedCmf_mono hp keySize (by omega : z - 1 ≤ z)
      have hnum : (0 : ℝ) ≤ ((quantisedCmf D p keySize z - quantisedCmf D p keySize (z - 1)) : ℝ) :=
        by exact_mod_cast sub_nonneg.mpr hmono
      exact div_nonneg hnum (Nat.cast_nonneg keySize)
    · rw [quantisedPmfReal_of_notMem hz]
  · have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      ∑ z ∈ supportInterval D, quantisedPmfReal D p keySize z
        = ∑ z ∈ supportInterval D,
            (((quantisedCmf D p keySize z : ℝ) - (quantisedCmf D p keySize (z - 1) : ℝ)) /
              (keySize : ℝ)) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [quantisedPmfReal_of_mem hz]
      _ = (∑ z ∈ Finset.Icc (-(D : ℤ)) (D : ℤ),
            ((quantisedCmf D p keySize z : ℝ) - (quantisedCmf D p keySize (z - 1) : ℝ))) /
            (keySize : ℝ) := by
          rw [supportInterval_def, ← Finset.sum_div]
      _ = ((quantisedCmf D p keySize (D : ℤ) : ℝ) -
            (quantisedCmf D p keySize (-(D : ℤ) - 1) : ℝ)) / (keySize : ℝ) := by
          rw [sum_Icc_sub_pred (by omega : -(D : ℤ) ≤ (D : ℤ))]
      _ = ((keySize : ℝ) - 0) / (keySize : ℝ) := by
          rw [quantisedCmf_of_ge le_rfl hp, quantisedCmf_of_lt_neg (by omega),
            Int.cast_natCast, Int.cast_zero]
      _ = 1 := by
          rw [sub_zero, div_self hK_pos.ne']

/-- Quantised perturbation noise distribution packaged as a `PMF ℤ`. -/
noncomputable def quantisedPMF (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) : PMF ℤ :=
  PMF.ofFinset (fun z ↦ ENNReal.ofReal (quantisedPmfReal D p keySize z)) (supportInterval D)
    (by
      have hq := isIntervalPmf_quantisedPmfReal hp hK
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hq.1 z), hq.2.2, ENNReal.ofReal_one])
    (fun z hz ↦ by simp [(isIntervalPmf_quantisedPmfReal hp hK).2.1 z hz])

/-- Definitional unfolding of `quantisedPMF`. -/
lemma quantisedPMF_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    quantisedPMF D p keySize hp hK =
      PMF.ofFinset (fun z ↦ ENNReal.ofReal (quantisedPmfReal D p keySize z)) (supportInterval D)
        (by
          have hq := isIntervalPmf_quantisedPmfReal hp hK
          rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hq.1 z), hq.2.2, ENNReal.ofReal_one])
        (fun z hz ↦ by simp [(isIntervalPmf_quantisedPmfReal hp hK).2.1 z hz]) := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `quantisedPMF`. -/
@[simp, grind =]
lemma quantisedPMF_apply (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (z : ℤ) :
    quantisedPMF D p keySize hp hK z = ENNReal.ofReal (quantisedPmfReal D p keySize z) := rfl

/-- Real-valued pointwise evaluation `(quantisedPMF D p keySize hp hK z).toReal` equals
`quantisedPmfReal D p keySize z`. -/
@[grind =]
lemma toReal_quantisedPMF_apply (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (z : ℤ) :
    (quantisedPMF D p keySize hp hK z).toReal = quantisedPmfReal D p keySize z :=
  ENNReal.toReal_ofReal ((isIntervalPmf_quantisedPmfReal hp hK).1 z)

/-- Exact sampling distribution theorem: pushing the uniform distribution on `Fin keySize` through
`lookupSample` yields `quantisedPMF`. -/
theorem map_uniform_lookupSample_eq_quantisedPMF (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    have : Nonempty (Fin keySize) := ⟨⟨0, by omega⟩⟩
    (PMF.uniformFintype (Fin keySize)).map (lookupSample D p keySize hp hK) =
      quantisedPMF D p keySize hp hK := by
  classical
  refine (fun (_ : Nonempty (Fin keySize)) ↦ ?_) ⟨⟨0, by omega⟩⟩
  ext w
  rw [PMF.map_apply, tsum_fintype, quantisedPMF_apply]
  simp_rw [PMF.uniformFintype_apply, Fintype.card_fin, eq_comm (a := w)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hw : w ∈ supportInterval D
  · set a : ℕ := (quantisedCmf D p keySize (w - 1)).toNat
    set b : ℕ := (quantisedCmf D p keySize w).toNat
    have ha_nn : 0 ≤ quantisedCmf D p keySize (w - 1) := quantisedCmf_nonneg hp keySize (w - 1)
    have hb_nn : 0 ≤ quantisedCmf D p keySize w := quantisedCmf_nonneg hp keySize w
    have hab_int : quantisedCmf D p keySize (w - 1) ≤ quantisedCmf D p keySize w :=
      quantisedCmf_mono hp keySize (by omega)
    have hb_le_K : quantisedCmf D p keySize w ≤ (keySize : ℤ) := quantisedCmf_le hp keySize w
    have ha_cast : (a : ℤ) = quantisedCmf D p keySize (w - 1) := Int.toNat_of_nonneg ha_nn
    have hb_cast : (b : ℤ) = quantisedCmf D p keySize w := Int.toNat_of_nonneg hb_nn
    have hab : a ≤ b := by omega
    have hbK : b ≤ keySize := by omega
    have hcard :
        (Finset.univ.filter (fun u : Fin keySize ↦ lookupSample D p keySize hp hK u = w)).card =
          b - a := by
      rw [← Nat.card_Ico a b]
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          lookupSample_eq_iff D p keySize hp hK u w, hw, true_and] at hu
        rw [Finset.mem_Ico]
        omega
      · intro u₁ _ u₂ _ hEq
        exact Fin.ext hEq
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨⟨m, lt_of_lt_of_le hm.2 hbK⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          lookupSample_eq_iff D p keySize hp hK _ w, hw, true_and]
        omega
    rw [hcard, quantisedPmfReal_of_mem hw]
    have hdiff_real :
        (quantisedCmf D p keySize w : ℝ) - (quantisedCmf D p keySize (w - 1) : ℝ) =
          ((b - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab, ← ha_cast, ← hb_cast]
      push_cast
      ring
    rw [hdiff_real, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg (b - a)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)),
      ENNReal.ofReal_natCast]
  · have hemp :
        Finset.univ.filter (fun u : Fin keySize ↦ lookupSample D p keySize hp hK u = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hEq
      exact hw (hEq ▸ lookupSample_mem_supportInterval D p keySize hp hK u)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, quantisedPmfReal_of_notMem hw,
      ENNReal.ofReal_zero]

/-- Full-support characterization on `supportInterval D`: `quantisedPmfReal D p keySize z > 0`
if and only if `quantisedCmf D p keySize (z - 1) < quantisedCmf D p keySize z`. -/
lemma quantisedPmfReal_pos_iff {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ}
    (hz : z ∈ supportInterval D) (hK : 1 ≤ keySize) :
    0 < quantisedPmfReal D p keySize z ↔
      quantisedCmf D p keySize (z - 1) < quantisedCmf D p keySize z := by
  rw [quantisedPmfReal_of_mem hz]
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pos_iff_of_pos_right hK_pos]
  exact_mod_cast sub_pos

/-- Sufficient mass threshold for strictly positive quantised probability: if
`(keySize : ℝ)⁻¹ < p z`, then `0 < quantisedPmfReal D p keySize z`. -/
lemma quantisedPmfReal_pos_of_inv_lt {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} {z : ℤ}
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (hinv : (keySize : ℝ)⁻¹ < p z) :
    0 < quantisedPmfReal D p keySize z := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p z := lt_trans (inv_pos.mpr hK_pos) hinv
  have hz : z ∈ supportInterval D := by
    by_contra hnot
    exact hp_pos.ne' (hp.of_notMem hnot)
  rw [quantisedPmfReal_pos_iff hz hK]
  have hdiff : cmfZ D p z - cmfZ D p (z - 1) = p z := cmfZ_sub_pred_of_mem p hz
  have hmul : 1 < (cmfZ D p z - cmfZ D p (z - 1)) * (keySize : ℝ) := by
    rw [hdiff]
    calc
      1 = (keySize : ℝ)⁻¹ * (keySize : ℝ) := (inv_mul_cancel₀ hK_pos.ne').symm
      _ < p z * (keySize : ℝ) := mul_lt_mul_of_pos_right hinv hK_pos
  have hceil1 : (quantisedCmf D p keySize (z - 1) : ℝ) < cmfZ D p (z - 1) * (keySize : ℝ) + 1 := by
    rw [quantisedCmf_def]
    exact Int.ceil_lt_add_one _
  have hceil2 : cmfZ D p z * (keySize : ℝ) ≤ (quantisedCmf D p keySize z : ℝ) := by
    rw [quantisedCmf_def]
    exact Int.le_ceil _
  have hlt_real : (quantisedCmf D p keySize (z - 1) : ℝ) < (quantisedCmf D p keySize z : ℝ) := by
    linarith [sub_mul (cmfZ D p z) (cmfZ D p (z - 1)) (keySize : ℝ)]
  exact_mod_cast hlt_real

/-- Mean (bias) `B^Q = ∑_{z = -D}^D z p^Q(z)` of the quantised perturbation distribution. -/
noncomputable def quantisedBias (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) : ℝ :=
  ∑ z ∈ supportInterval D, (z : ℝ) * quantisedPmfReal D p keySize z

/-- Definitional unfolding of `quantisedBias`. -/
lemma quantisedBias_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) :
    quantisedBias D p keySize =
      ∑ z ∈ supportInterval D, (z : ℝ) * quantisedPmfReal D p keySize z := rfl

/-- Variance `V^Q = ∑_{z = -D}^D z^2 p^Q(z) - (B^Q)^2` of the quantised
perturbation distribution. -/
noncomputable def quantisedVar (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) : ℝ :=
  ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z -
    (quantisedBias D p keySize) ^ 2

/-- Definitional unfolding of `quantisedVar`. -/
lemma quantisedVar_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) :
    quantisedVar D p keySize =
      ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z -
        (quantisedBias D p keySize) ^ 2 := rfl

/-- The post-sampling variance `quantisedVar D p keySize` is nonnegative. -/
theorem quantisedVar_nonneg {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    0 ≤ quantisedVar D p keySize := by
  have hq := isIntervalPmf_quantisedPmfReal hp hK
  set μ : ℝ := quantisedBias D p keySize
  have hnonneg :
      0 ≤ ∑ z ∈ supportInterval D, ((z : ℝ) - μ) ^ 2 * quantisedPmfReal D p keySize z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (sq_nonneg _) (hq.1 z)
  have hexpand :
      ∑ z ∈ supportInterval D, ((z : ℝ) - μ) ^ 2 * quantisedPmfReal D p keySize z =
        quantisedVar D p keySize := by
    have hterm : ∀ z ∈ supportInterval D,
        ((z : ℝ) - μ) ^ 2 * quantisedPmfReal D p keySize z =
          (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z -
            2 * μ * ((z : ℝ) * quantisedPmfReal D p keySize z) +
            μ ^ 2 * quantisedPmfReal D p keySize z := by
      intro z _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← quantisedBias_def, hq.2.2, quantisedVar_def]
    ring
  linarith

/-- Pointwise quantisation error bound: on `supportInterval D`, `|p^Q(z) - p(z)| < 1 / keySize`. -/
theorem abs_quantisedPmfReal_sub_lt {D : ℕ} (p : ℤ → ℝ) {keySize : ℕ} {z : ℤ}
    (hz : z ∈ supportInterval D) (hK : 1 ≤ keySize) :
    |quantisedPmfReal D p keySize z - p z| < 1 / (keySize : ℝ) := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : cmfZ D p z - cmfZ D p (z - 1) = p z := cmfZ_sub_pred_of_mem p hz
  rw [quantisedPmfReal_of_mem hz, quantisedCmf_def, quantisedCmf_def]
  set A : ℝ := cmfZ D p z * (keySize : ℝ)
  set B : ℝ := cmfZ D p (z - 1) * (keySize : ℝ)
  have hA_low : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
  have hA_high : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
  have hB_low : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
  have hB_high : (⌈B⌉ : ℝ) < B + 1 := Int.ceil_lt_add_one B
  have hp_eq : p z = (A - B) / (keySize : ℝ) := by
    dsimp only [A, B]
    rw [← sub_mul, hdiff, mul_div_cancel_right₀ _ hK_pos.ne']
  rw [hp_eq]
  have hrew :
      ((⌈A⌉ : ℝ) - (⌈B⌉ : ℝ)) / (keySize : ℝ) - (A - B) / (keySize : ℝ) =
        (((⌈A⌉ : ℝ) - A) - ((⌈B⌉ : ℝ) - B)) / (keySize : ℝ) := by
    ring
  rw [hrew, abs_div, abs_of_pos hK_pos]
  refine div_lt_div_of_pos_right ?_ hK_pos
  rw [abs_lt]
  constructor <;> linarith

private lemma quantisedBias_eq_neg_sum {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hp_mean : ∑ z ∈ supportInterval D, (z : ℝ) * p z = 0)
    (hK : 1 ≤ keySize) :
    quantisedBias D p keySize =
      -∑ w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1),
        ((quantisedCmf D p keySize w : ℝ) / (keySize : ℝ) - cmfZ D p w) := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℤ → ℝ := fun z ↦ (quantisedCmf D p keySize z : ℝ) / (keySize : ℝ) - cmfZ D p z
  have hg_top : g (D : ℤ) = 0 := by
    dsimp only [g]
    rw [quantisedCmf_of_ge le_rfl hp, cmfZ_of_ge le_rfl hp, Int.cast_natCast,
      div_self hK_pos.ne', sub_self]
  have hg_bot : g (-(D : ℤ) - 1) = 0 := by
    dsimp only [g]
    rw [quantisedCmf_of_lt_neg (by omega), cmfZ_of_lt_neg (by omega)]
    simp
  have hdiff_sum :
      quantisedBias D p keySize - ∑ z ∈ supportInterval D, (z : ℝ) * p z =
        ∑ z ∈ Finset.Icc (-(D : ℤ)) (D : ℤ), (z : ℝ) * (g z - g (z - 1)) := by
    rw [quantisedBias_def, ← Finset.sum_sub_distrib, supportInterval_def]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← supportInterval_def] at hz
    rw [quantisedPmfReal_of_mem hz, ← cmfZ_sub_pred_of_mem p hz]
    dsimp only [g]
    ring
  rw [hp_mean, sub_zero, sum_mul_Icc_sub_pred (by omega : -(D : ℤ) ≤ (D : ℤ)),
    hg_top, hg_bot] at hdiff_sum
  linarith

/-- Closed summation-by-parts bias bound valid for all `D : ℕ`:
`-(2 * D) / keySize ≤ quantisedBias D p keySize ≤ 0`. -/
theorem quantisedBias_mem_Icc {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hp_mean : ∑ z ∈ supportInterval D, (z : ℝ) * p z = 0)
    (hK : 1 ≤ keySize) :
    -(2 * (D : ℝ)) / (keySize : ℝ) ≤ quantisedBias D p keySize ∧
      quantisedBias D p keySize ≤ 0 := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℤ → ℝ := fun z ↦ (quantisedCmf D p keySize z : ℝ) / (keySize : ℝ) - cmfZ D p z
  have hg_nn : ∀ z : ℤ, 0 ≤ g z := by
    intro z
    dsimp only [g]
    rw [sub_nonneg, le_div_iff₀ hK_pos, quantisedCmf_def]
    exact Int.le_ceil _
  have hg_lt : ∀ z : ℤ, g z < 1 / (keySize : ℝ) := by
    intro z
    dsimp only [g]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos, add_mul, one_div_mul_cancel hK_pos.ne',
      quantisedCmf_def, add_comm]
    exact Int.ceil_lt_add_one (cmfZ D p z * (keySize : ℝ))
  rw [quantisedBias_eq_neg_sum hp hp_mean hK]
  refine ⟨?_, ?_⟩
  · have hsum_le :
        ∑ w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), g w ≤ (2 * (D : ℝ)) / (keySize : ℝ) := by
      calc
        ∑ w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), g w
          ≤ ∑ _w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), (1 / (keySize : ℝ)) :=
            Finset.sum_le_sum fun w _ ↦ (hg_lt w).le
        _ = ((Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1)).card : ℝ) * (1 / (keySize : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * (1 / (keySize : ℝ)) := by
            have hcard : ((Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1)).card : ℝ) ≤ 2 * (D : ℝ) := by
              rw [Int.card_Icc]
              rcases Nat.eq_zero_or_pos D with rfl | hD
              · simp
              · have hsub : ((D : ℤ) - 1 + 1 - -(D : ℤ)).toNat = 2 * D := by omega
                rw [hsub]
                push_cast
                rfl
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * (D : ℝ)) / (keySize : ℝ) := by ring
    linarith [neg_div (keySize : ℝ) (2 * (D : ℝ))]
  · exact neg_nonpos.mpr (Finset.sum_nonneg fun w _ ↦ hg_nn w)

/-- Summation-by-parts bias bound for `1 ≤ D`:
`-(2 * D) / keySize < quantisedBias D p keySize ≤ 0`. -/
theorem quantisedBias_mem_Ioc {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hp_mean : ∑ z ∈ supportInterval D, (z : ℝ) * p z = 0)
    (hD : 1 ≤ D) (hK : 1 ≤ keySize) :
    -(2 * (D : ℝ)) / (keySize : ℝ) < quantisedBias D p keySize ∧
      quantisedBias D p keySize ≤ 0 := by
  refine ⟨?_, (quantisedBias_mem_Icc hp hp_mean hK).2⟩
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℤ → ℝ := fun z ↦ (quantisedCmf D p keySize z : ℝ) / (keySize : ℝ) - cmfZ D p z
  have hg_lt : ∀ z : ℤ, g z < 1 / (keySize : ℝ) := by
    intro z
    dsimp only [g]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos, add_mul, one_div_mul_cancel hK_pos.ne',
      quantisedCmf_def, add_comm]
    exact Int.ceil_lt_add_one (cmfZ D p z * (keySize : ℝ))
  have hne : (Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hsum_lt :
      ∑ w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), g w < (2 * (D : ℝ)) / (keySize : ℝ) := by
    calc
      ∑ w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), g w
        < ∑ _w ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1), (1 / (keySize : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun w _ ↦ hg_lt w
      _ = ((Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1)).card : ℝ) * (1 / (keySize : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (D : ℝ)) / (keySize : ℝ) := by
          rw [Int.card_Icc]
          have hsub : ((D : ℤ) - 1 + 1 - -(D : ℤ)).toNat = 2 * D := by omega
          rw [hsub]
          push_cast
          ring
  rw [quantisedBias_eq_neg_sum hp hp_mean hK]
  linarith [neg_div (keySize : ℝ) (2 * (D : ℝ))]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun K : ℕ ↦ ∑ i ∈ s, f i K) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_quantisedPmfReal_of_mem {D : ℕ} (p : ℤ → ℝ) {z : ℤ}
    (hz : z ∈ supportInterval D) :
    Tendsto (fun K : ℕ ↦ quantisedPmfReal D p K z) atTop (nhds (p z)) := by
  have h_inv : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun K ↦ inv_eq_one_div (K : ℝ)
  have h_abs : Tendsto (fun K : ℕ ↦ |quantisedPmfReal D p K z - p z|) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact (abs_quantisedPmfReal_sub_lt p hz hK).le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using h_abs

/-- As `keySize → ∞`, `quantisedBias D p keySize` converges to `∑_{z=-D}^D z p(z)`. -/
theorem tendsto_quantisedBias (D : ℕ) (p : ℤ → ℝ) :
    Tendsto (fun K : ℕ ↦ quantisedBias D p K) atTop
      (nhds (∑ z ∈ supportInterval D, (z : ℝ) * p z)) := by
  simp_rw [quantisedBias_def]
  exact tendsto_finset_sum_real _ fun z hz ↦
    (tendsto_quantisedPmfReal_of_mem p hz).const_mul (z : ℝ)

/-- As `keySize → ∞`, `quantisedVar D p keySize` converges to the variance of `p` on `[-D, D]`. -/
theorem tendsto_quantisedVar (D : ℕ) (p : ℤ → ℝ) :
    Tendsto (fun K : ℕ ↦ quantisedVar D p K) atTop
      (nhds (∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z -
        (∑ z ∈ supportInterval D, (z : ℝ) * p z) ^ 2)) := by
  simp_rw [quantisedVar_def]
  refine Tendsto.sub ?_ ((tendsto_quantisedBias D p).pow 2)
  exact tendsto_finset_sum_real _ fun z hz ↦
    (tendsto_quantisedPmfReal_of_mem p hz).const_mul ((z : ℝ) ^ 2)

end QuantisedPmfAndMoments

section PostSamplingPrivacy

/-- Symmetric post-sampling privacy parameter
`ε^Q = max_{z ∈ [-D+1, D]} |log (p^Q(z) / p^Q(z - 1))|`. -/
noncomputable def quantisedEpsSym (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (hD : 1 ≤ D) : ℝ :=
  (Finset.Icc (-(D : ℤ) + 1) (D : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    (fun z ↦ |Real.log (quantisedPmfReal D p keySize z / quantisedPmfReal D p keySize (z - 1))|)

/-- Definitional unfolding of `quantisedEpsSym`. -/
lemma quantisedEpsSym_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (hD : 1 ≤ D) :
    quantisedEpsSym D p keySize hD =
      (Finset.Icc (-(D : ℤ) + 1) (D : ℤ)).sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        (fun z ↦
          |Real.log (quantisedPmfReal D p keySize z / quantisedPmfReal D p keySize (z - 1))|) :=
  rfl

/-- Boundary leakage parameter `δ^Q = max {p^Q(-D), p^Q(D)}` of the quantised noise PMF. -/
noncomputable def quantisedDelta (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) : ℝ :=
  max (quantisedPmfReal D p keySize (-(D : ℤ))) (quantisedPmfReal D p keySize (D : ℤ))

/-- Definitional unfolding of `quantisedDelta`. -/
lemma quantisedDelta_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) :
    quantisedDelta D p keySize =
      max (quantisedPmfReal D p keySize (-(D : ℤ))) (quantisedPmfReal D p keySize (D : ℤ)) := rfl

/-- Exact two-sided hockey-stick divergence parameter `δ^Q(ε)` of the quantised additive noise
mechanism at privacy level `ε`. -/
noncomputable def quantisedExactDelta (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (ε : ℝ) : ℝ :=
  max
    (∑ z ∈ supportInterval D,
      max 0 (quantisedPmfReal D p keySize z - Real.exp ε * quantisedPmfReal D p keySize (z - 1)))
    (∑ z ∈ supportInterval D,
      max 0 (quantisedPmfReal D p keySize z - Real.exp ε * quantisedPmfReal D p keySize (z + 1)))

/-- Definitional unfolding of `quantisedExactDelta`. -/
lemma quantisedExactDelta_def (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (ε : ℝ) :
    quantisedExactDelta D p keySize ε =
      max
        (∑ z ∈ supportInterval D,
          max 0
            (quantisedPmfReal D p keySize z - Real.exp ε * quantisedPmfReal D p keySize (z - 1)))
        (∑ z ∈ supportInterval D,
          max 0
            (quantisedPmfReal D p keySize z - Real.exp ε * quantisedPmfReal D p keySize (z + 1))) :=
  rfl

/-- The symmetric post-sampling privacy parameter `quantisedEpsSym` is always nonnegative. -/
lemma quantisedEpsSym_nonneg (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (hD : 1 ≤ D) :
    0 ≤ quantisedEpsSym D p keySize hD := by
  rw [quantisedEpsSym_def]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact le_trans (abs_nonneg _)
    (Finset.le_sup'
      (f := fun z ↦
        |Real.log (quantisedPmfReal D p keySize z / quantisedPmfReal D p keySize (z - 1))|)
      h0_mem)

private lemma measureReal_additiveNoiseMechanism_quantisedPMF {X : Type*} (q : X → ℤ)
    (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    (x : X) (E : Set ℤ) :
    (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure.real E =
      ∑ z ∈ supportInterval D,
        E.indicator (fun y ↦ quantisedPmfReal D p keySize (y - q x)) (q x + z) := by
  classical
  let Z : PMF ℤ := quantisedPMF D p keySize hp hK
  let M : PMF ℤ := additiveNoiseMechanism q Z x
  let S : Finset ℤ := (supportInterval D).image (fun z ↦ q x + z)
  have hM_out : ∀ y : ℤ, y ∉ S → E.indicator M y = 0 := by
    intro y hy
    have hy_sub : y - q x ∉ supportInterval D := by
      intro hmem
      exact hy (Finset.mem_image.mpr ⟨y - q x, hmem, add_sub_cancel (q x) y⟩)
    have hZ0 : Z (y - q x) = 0 := by
      dsimp only [Z]
      rw [quantisedPMF_apply, quantisedPmfReal_of_notMem hy_sub, ENNReal.ofReal_zero]
    have hM0 : M y = 0 := by
      dsimp only [M]
      rw [additiveNoiseMechanism_apply, hZ0]
    simp [hM0]
  rw [measureReal_def, M.toMeasure_apply (MeasurableSet.of_discrete), tsum_eq_sum hM_out]
  have hinj : Set.InjOn (fun z : ℤ ↦ q x + z) (supportInterval D : Set ℤ) :=
    fun _ _ _ _ h ↦ add_right_injective (q x) h
  rw [Finset.sum_image hinj]
  have hne_top : ∀ z ∈ supportInterval D, E.indicator M (q x + z) ≠ ⊤ := by
    intro z _
    by_cases hzE : q x + z ∈ E
    · rw [Set.indicator_of_mem hzE]
      exact M.apply_ne_top _
    · rw [Set.indicator_of_notMem hzE]
      simp
  rw [ENNReal.toReal_sum hne_top]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hzE : q x + z ∈ E
  · rw [Set.indicator_of_mem hzE, Set.indicator_of_mem hzE]
    dsimp only [M, Z]
    rw [additiveNoiseMechanism_apply, add_sub_cancel_left, toReal_quantisedPMF_apply]
  · rw [Set.indicator_of_notMem hzE, Set.indicator_of_notMem hzE, ENNReal.toReal_zero]

private lemma sum_indicator_shift_le (D : ℕ) (qZ : ℤ → ℝ)
    (hqZ_nn : ∀ z : ℤ, 0 ≤ qZ z) (hqZ_out : ∀ z : ℤ, z ∉ supportInterval D → qZ z = 0)
    (ε : ℝ) (c c' δ : ℤ) (hshift : c' + δ = c) (E : Set ℤ) :
    (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c)) (c + z)) -
      Real.exp ε * (∑ w ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c')) (c' + w)) ≤
      ∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z + δ)) := by
  classical
  let T : Finset ℤ := supportInterval D ∪ (supportInterval D).image (· - δ)
  have hsum1 :
      (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c)) (c + z)) =
        ∑ z ∈ T, if c + z ∈ E then qZ z else 0 := by
    calc
      (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c)) (c + z))
        = ∑ z ∈ T, E.indicator (fun y ↦ qZ (y - c)) (c + z) := by
            refine Finset.sum_subset Finset.subset_union_left fun z _ hz_not ↦ ?_
            rw [Set.indicator_apply, add_sub_cancel_left, hqZ_out z hz_not, ite_self]
      _ = ∑ z ∈ T, if c + z ∈ E then qZ z else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Set.indicator_apply, add_sub_cancel_left]
  have hsub2 : supportInterval D ⊆ T.image (· + δ) := by
    intro w hw
    exact Finset.mem_image.mpr ⟨w - δ, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, hw, rfl⟩), sub_add_cancel w δ⟩
  have hsum2 :
      (∑ w ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c')) (c' + w)) =
        ∑ z ∈ T, if c + z ∈ E then qZ (z + δ) else 0 := by
    calc
      (∑ w ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c')) (c' + w))
        = ∑ w ∈ T.image (· + δ), E.indicator (fun y ↦ qZ (y - c')) (c' + w) := by
            refine Finset.sum_subset hsub2 fun w _ hw_not ↦ ?_
            rw [Set.indicator_apply, add_sub_cancel_left, hqZ_out w hw_not, ite_self]
      _ = ∑ z ∈ T, E.indicator (fun y ↦ qZ (y - c')) (c' + (z + δ)) :=
            Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective δ h)
      _ = ∑ z ∈ T, if c + z ∈ E then qZ (z + δ) else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            have harg : c' + (z + δ) = c + z := by omega
            rw [Set.indicator_apply, add_sub_cancel_left, harg]
  calc
    (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c)) (c + z)) -
        Real.exp ε * (∑ w ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - c')) (c' + w))
      = ∑ z ∈ T, ((if c + z ∈ E then qZ z else 0) -
          Real.exp ε * (if c + z ∈ E then qZ (z + δ) else 0)) := by
          rw [hsum1, hsum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ z ∈ T, max 0 (qZ z - Real.exp ε * qZ (z + δ)) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hzE : c + z ∈ E
          · simp only [hzE, ↓reduceIte, le_max_right]
          · simp only [hzE, ↓reduceIte, mul_zero, sub_self, le_max_left]
    _ = ∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z + δ)) := by
          symm
          refine Finset.sum_subset Finset.subset_union_left fun z _ hz_not ↦ ?_
          rw [hqZ_out z hz_not, zero_sub]
          exact max_eq_left (by nlinarith [Real.exp_pos ε, hqZ_nn (z + δ)])

private lemma additiveNoiseMechanism_one_sided_le {X : Type*} (q : X → ℤ)
    (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ) (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    {ε : ℝ} (hε : 0 ≤ ε) {x x' : X} (hq : |q x - q x'| ≤ 1) (E : Set ℤ) :
    (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure.real E ≤
      Real.exp ε *
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure.real E +
        quantisedExactDelta D p keySize ε := by
  let qZ : ℤ → ℝ := quantisedPmfReal D p keySize
  have hqZ_nn : ∀ z : ℤ, 0 ≤ qZ z := (isIntervalPmf_quantisedPmfReal hp hK).1
  have hqZ_out : ∀ z : ℤ, z ∉ supportInterval D → qZ z = 0 :=
    (isIntervalPmf_quantisedPmfReal hp hK).2.1
  have hdelta_nn : 0 ≤ quantisedExactDelta D p keySize ε := by
    rw [quantisedExactDelta_def]
    exact le_max_of_le_left (Finset.sum_nonneg fun z _ ↦ le_max_left 0 _)
  rw [measureReal_additiveNoiseMechanism_quantisedPMF q D p keySize hp hK x E,
    measureReal_additiveNoiseMechanism_quantisedPMF q D p keySize hp hK x' E]
  rw [abs_le] at hq
  have hcases : q x = q x' ∨ q x = q x' + 1 ∨ q x + 1 = q x' := by omega
  rcases hcases with heq | hplus | hminus
  · rw [heq]
    have hsum_nn :
        0 ≤ ∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x')) (q x' + z) :=
      Finset.sum_nonneg fun z _ ↦ Set.indicator_nonneg (fun y _ ↦ hqZ_nn _) _
    have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
    change (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x')) (q x' + z)) ≤
      Real.exp ε * (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x')) (q x' + z)) +
        quantisedExactDelta D p keySize ε
    nlinarith
  · have h := sum_indicator_shift_le D qZ hqZ_nn hqZ_out ε (q x) (q x') 1 hplus.symm E
    have hbr :
        (∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z + 1))) ≤
          quantisedExactDelta D p keySize ε := by
      rw [quantisedExactDelta_def]
      exact le_max_right _ _
    change (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x)) (q x + z)) ≤
      Real.exp ε * (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x')) (q x' + z)) +
        quantisedExactDelta D p keySize ε
    linarith
  · have h := sum_indicator_shift_le D qZ hqZ_nn hqZ_out ε (q x) (q x') (-1) (by omega) E
    simp_rw [← sub_eq_add_neg] at h
    have hbr :
        (∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z - 1))) ≤
          quantisedExactDelta D p keySize ε := by
      rw [quantisedExactDelta_def]
      exact le_max_left _ _
    change (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x)) (q x + z)) ≤
      Real.exp ε * (∑ z ∈ supportInterval D, E.indicator (fun y ↦ qZ (y - q x')) (q x' + z)) +
        quantisedExactDelta D p keySize ε
    linarith

/-- Exact post-sampling differential privacy theorem: for any counting query `q` with respect to
adjacency `Adj` and any `0 ≤ ε`, the additive quantised noise mechanism satisfies
`(ε, quantisedExactDelta D p keySize ε)`-indistinguishability on adjacent datasets. -/
theorem quantised_mechanism_exact_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    {ε : ℝ} (hε : 0 ≤ ε) (hq : IsCountingQuery Adj q) :
    ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε (quantisedExactDelta D p keySize ε)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure := by
  intro x x' hAdj
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E _
  rw [InformationTheory.approxIndistinguishableReal_iff]
  have h1 : |q x - q x'| ≤ 1 := hq hAdj
  have h2 : |q x' - q x| ≤ 1 := by rwa [abs_sub_comm]
  exact ⟨additiveNoiseMechanism_one_sided_le q D p keySize hp hK hε h1 E,
    additiveNoiseMechanism_one_sided_le q D p keySize hp hK hε h2 E⟩

/-- Under full quantised support on `supportInterval D`, whenever
`quantisedEpsSym D p keySize hD ≤ ε`, the exact hockey-stick parameter
`quantisedExactDelta D p keySize ε` collapses to the boundary leakage
`quantisedDelta D p keySize = max {p^Q(-D), p^Q(D)}`. -/
theorem quantisedExactDelta_of_le_eps {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hD : 1 ≤ D)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z)
    {ε : ℝ} (hε : quantisedEpsSym D p keySize hD ≤ ε) :
    quantisedExactDelta D p keySize ε = quantisedDelta D p keySize := by
  let qZ : ℤ → ℝ := quantisedPmfReal D p keySize
  have hnegD_mem : -(D : ℤ) ∈ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  have hD_mem : (D : ℤ) ∈ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  have hsum1 :
      (∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z - 1))) = qZ (-(D : ℤ)) := by
    have hins :
        supportInterval D = insert (-(D : ℤ)) (Finset.Icc (-(D : ℤ) + 1) (D : ℤ)) := by
      ext z
      simp only [supportInterval_def, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : -(D : ℤ) ∉ Finset.Icc (-(D : ℤ) + 1) (D : ℤ) := by simp
    rw [hins, Finset.sum_insert hnot]
    have hbot_out : -(D : ℤ) - 1 ∉ supportInterval D := by
      rw [mem_supportInterval_iff]
      omega
    have hfirst : max 0 (qZ (-(D : ℤ)) - Real.exp ε * qZ (-(D : ℤ) - 1)) = qZ (-(D : ℤ)) := by
      dsimp only [qZ]
      rw [quantisedPmfReal_of_notMem hbot_out, mul_zero, sub_zero]
      exact max_eq_right (hpos _ hnegD_mem).le
    have hrest :
        (∑ z ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ),
          max 0 (qZ z - Real.exp ε * qZ (z - 1))) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hz_mem : z ∈ supportInterval D := by
        rw [Finset.mem_Icc] at hz
        rw [mem_supportInterval_iff]
        omega
      have hz1_mem : z - 1 ∈ supportInterval D := by
        rw [Finset.mem_Icc] at hz
        rw [mem_supportInterval_iff]
        omega
      have hlog_le : |Real.log (qZ z / qZ (z - 1))| ≤ ε :=
        le_trans (Finset.le_sup'
          (f := fun w ↦
            |Real.log (quantisedPmfReal D p keySize w / quantisedPmfReal D p keySize (w - 1))|)
          hz) hε
      have hdiv_le : qZ z / qZ (z - 1) ≤ Real.exp ε := by
        have h1 : Real.log (qZ z / qZ (z - 1)) ≤ ε := le_trans (le_abs_self _) hlog_le
        have hpos_div : 0 < qZ z / qZ (z - 1) := div_pos (hpos z hz_mem) (hpos (z - 1) hz1_mem)
        calc
          qZ z / qZ (z - 1) = Real.exp (Real.log (qZ z / qZ (z - 1))) :=
            (Real.exp_log hpos_div).symm
          _ ≤ Real.exp ε := Real.exp_le_exp.mpr h1
      have hle : qZ z ≤ Real.exp ε * qZ (z - 1) :=
        (div_le_iff₀ (hpos (z - 1) hz1_mem)).mp hdiv_le
      exact max_eq_left (sub_nonpos.mpr hle)
    rw [hfirst, hrest, add_zero]
  have hsum2 :
      (∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z + 1))) = qZ (D : ℤ) := by
    have hins :
        supportInterval D = insert (D : ℤ) (Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1)) := by
      ext z
      simp only [supportInterval_def, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (D : ℤ) ∉ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1) := by simp
    rw [hins, Finset.sum_insert hnot]
    have htop_out : (D : ℤ) + 1 ∉ supportInterval D := by
      rw [mem_supportInterval_iff]
      omega
    have hfirst : max 0 (qZ (D : ℤ) - Real.exp ε * qZ ((D : ℤ) + 1)) = qZ (D : ℤ) := by
      dsimp only [qZ]
      rw [quantisedPmfReal_of_notMem htop_out, mul_zero, sub_zero]
      exact max_eq_right (hpos _ hD_mem).le
    have hrest :
        (∑ z ∈ Finset.Icc (-(D : ℤ)) ((D : ℤ) - 1),
          max 0 (qZ z - Real.exp ε * qZ (z + 1))) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hz_mem : z ∈ supportInterval D := by
        rw [Finset.mem_Icc] at hz
        rw [mem_supportInterval_iff]
        omega
      have hz1_mem : z + 1 ∈ supportInterval D := by
        rw [Finset.mem_Icc] at hz
        rw [mem_supportInterval_iff]
        omega
      have hsucc_in : z + 1 ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ) := by
        rw [Finset.mem_Icc] at hz ⊢
        omega
      have hlog_le : |Real.log (qZ (z + 1) / qZ z)| ≤ ε := by
        have hsup := Finset.le_sup'
          (f := fun w ↦
            |Real.log (quantisedPmfReal D p keySize w / quantisedPmfReal D p keySize (w - 1))|)
          hsucc_in
        simpa [add_sub_cancel_right] using le_trans hsup hε
      have hdiv_le : qZ z / qZ (z + 1) ≤ Real.exp ε := by
        have hneg : -Real.log (qZ (z + 1) / qZ z) ≤ ε := le_trans (neg_le_abs _) hlog_le
        have hpos_div : 0 < qZ z / qZ (z + 1) := div_pos (hpos z hz_mem) (hpos (z + 1) hz1_mem)
        have hlog_inv : Real.log (qZ z / qZ (z + 1)) = -Real.log (qZ (z + 1) / qZ z) := by
          rw [← Real.log_inv, inv_div]
        calc
          qZ z / qZ (z + 1) = Real.exp (Real.log (qZ z / qZ (z + 1))) :=
            (Real.exp_log hpos_div).symm
          _ ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
      have hle : qZ z ≤ Real.exp ε * qZ (z + 1) :=
        (div_le_iff₀ (hpos (z + 1) hz1_mem)).mp hdiv_le
      exact max_eq_left (sub_nonpos.mpr hle)
    rw [hfirst, hrest, add_zero]
  rw [quantisedExactDelta_def, hsum1, hsum2, quantisedDelta_def]

/-- Post-sampling `(ε^Q, δ^Q)`-differential privacy theorem: under full quantised support on
`supportInterval D`, the additive quantised noise mechanism achieves
`(quantisedEpsSym D p keySize hD, quantisedDelta D p keySize)`-indistinguishability on adjacent
datasets for any counting query. -/
theorem quantised_mechanism_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (hD : 1 ≤ D)
    (hq : IsCountingQuery Adj q)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) :
    ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable
        (quantisedEpsSym D p keySize hD) (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure := by
  have hε_nn : 0 ≤ quantisedEpsSym D p keySize hD := quantisedEpsSym_nonneg D p keySize hD
  have hdelta_eq :
      quantisedExactDelta D p keySize (quantisedEpsSym D p keySize hD) =
        quantisedDelta D p keySize :=
    quantisedExactDelta_of_le_eps hD hpos le_rfl
  intro x x' hAdj
  rw [← hdelta_eq]
  exact quantised_mechanism_exact_dp hp hK hε_nn hq hAdj

/-- Under full quantised support on `supportInterval D`, the post-sampling boundary leakage
`quantisedDelta D p keySize` is bounded below by `1 / keySize`. -/
theorem inv_keySize_le_quantisedDelta {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hK : 1 ≤ keySize)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) :
    1 / (keySize : ℝ) ≤ quantisedDelta D p keySize := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnegD_mem : -(D : ℤ) ∈ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  have hpos_negD : 0 < quantisedPmfReal D p keySize (-(D : ℤ)) := hpos _ hnegD_mem
  rw [quantisedPmfReal_of_mem hnegD_mem, div_pos_iff_of_pos_right hK_pos] at hpos_negD
  have hdiff_int :
      (1 : ℤ) ≤ quantisedCmf D p keySize (-(D : ℤ)) - quantisedCmf D p keySize (-(D : ℤ) - 1) := by
    have hlt : (0 : ℤ) <
        quantisedCmf D p keySize (-(D : ℤ)) - quantisedCmf D p keySize (-(D : ℤ) - 1) := by
      exact_mod_cast hpos_negD
    omega
  have hdiff_real :
      (1 : ℝ) ≤
        ((quantisedCmf D p keySize (-(D : ℤ)) - quantisedCmf D p keySize (-(D : ℤ) - 1)) : ℝ) := by
    exact_mod_cast hdiff_int
  have hle_negD : 1 / (keySize : ℝ) ≤ quantisedPmfReal D p keySize (-(D : ℤ)) := by
    rw [quantisedPmfReal_of_mem hnegD_mem]
    exact div_le_div_of_nonneg_right hdiff_real hK_pos.le
  rw [quantisedDelta_def]
  exact le_trans hle_negD (le_max_left _ _)

/-- Post-sampling `(ε, δ^Q)`-differential privacy for any privacy level `ε ≥ ε^Q` under full
quantised support on `supportInterval D`. -/
theorem quantised_mechanism_dp_of_le {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (hD : 1 ≤ D)
    (hq : IsCountingQuery Adj q)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z)
    {ε : ℝ} (hε : quantisedEpsSym D p keySize hD ≤ ε) :
    ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure := by
  have hε_nn : 0 ≤ ε := le_trans (quantisedEpsSym_nonneg D p keySize hD) hε
  have hdelta_eq : quantisedExactDelta D p keySize ε = quantisedDelta D p keySize :=
    quantisedExactDelta_of_le_eps hD hpos hε
  intro x x' hAdj
  rw [← hdelta_eq]
  exact quantised_mechanism_exact_dp hp hK hε_nn hq hAdj

/-- As `keySize → ∞`, `quantisedDelta D p keySize` converges to `max (p (-D)) (p D)`. -/
theorem tendsto_quantisedDelta (D : ℕ) (p : ℤ → ℝ) :
    Tendsto (fun K : ℕ ↦ quantisedDelta D p K) atTop
      (nhds (max (p (-(D : ℤ))) (p (D : ℤ)))) := by
  have hnegD_mem : -(D : ℤ) ∈ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  have hD_mem : (D : ℤ) ∈ supportInterval D := by
    rw [mem_supportInterval_iff]
    omega
  simp_rw [quantisedDelta_def]
  exact (tendsto_quantisedPmfReal_of_mem p hnegD_mem).max
    (tendsto_quantisedPmfReal_of_mem p hD_mem)

/-- Counterexample showing that the one-sided log-ratio bound
`max_{z ∈ [-D+1, D]} log (p^Q(z) / p^Q(z - 1))` can fail to yield `(ε, δ^Q)`-differential
privacy even for a symmetric unimodal TableBuilder noise distribution (`D = 1`, `γ = log 8`)
with full quantised support (`keySize = 11`). -/
theorem not_one_sided_quantisedEps_dp :
    let D : ℕ := 1
    let keySize : ℕ := 11
    let p : ℤ → ℝ := tableBuilderPmfReal (Real.log 8) D
    let hp : IsIntervalPmf D p := isIntervalPmf_tableBuilderPmfReal (Real.log 8) D
    let q : Bool → ℤ := fun b ↦ if b then 1 else 0
    (∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) ∧
      (∀ z ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ),
        Real.log (quantisedPmfReal D p keySize z / quantisedPmfReal D p keySize (z - 1)) ≤
          Real.log 4) ∧
      IsCountingQuery (fun _ _ : Bool ↦ True) q ∧
      ¬ InformationTheory.IsApproxIndistinguishable (Real.log 4) (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by omega)) true).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by omega)) false).toMeasure := by
  dsimp only
  let p : ℤ → ℝ := tableBuilderPmfReal (Real.log 8) 1
  let hp : IsIntervalPmf 1 p := isIntervalPmf_tableBuilderPmfReal (Real.log 8) 1
  let q : Bool → ℤ := fun b ↦ if b then 1 else 0
  have hsupp : supportInterval 1 = {-1, 0, 1} := by
    ext z
    simp only [supportInterval_def, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Nat.cast_one]
    omega
  have hexp8 : Real.exp (-Real.log 8 * (1 : ℝ) ^ 2) = 1 / 8 := by
    rw [one_pow, mul_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div]
  have hZ : tableBuilderZ (Real.log 8) 1 = 5 / 4 := by
    rw [tableBuilderZ_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, hexp8]
    norm_num
  have hC : tableBuilderNormConst (Real.log 8) 1 = 4 / 5 := by
    rw [tableBuilderNormConst_def, hZ]
    norm_num
  have hp_neg1 : p (-1) = 1 / 10 := by
    dsimp only [p]
    rw [tableBuilderPmfReal_of_mem (by rw [hsupp]; simp), hC]
    push_cast
    rw [neg_sq, hexp8]
    norm_num
  have hp_zero : p 0 = 4 / 5 := by
    dsimp only [p]
    rw [tableBuilderPmfReal_of_mem (by rw [hsupp]; simp), hC]
    simp
  have hp_pos1 : p 1 = 1 / 10 := by
    rw [← hp_neg1]
    exact (tableBuilderPmfReal_neg (Real.log 8) 1 1).symm
  have hcmf_neg1 : cmfZ 1 p (-1) = 1 / 10 := by
    rw [cmfZ_def]
    have hmin : min (-1 : ℤ) ((1 : ℕ) : ℤ) = -1 := by norm_num
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (-1) = {-1} := by decide
    rw [hmin, hIcc, Finset.sum_singleton, hp_neg1]
  have hcmf_zero : cmfZ 1 p 0 = 9 / 10 := by
    have hsub := cmfZ_sub_pred_of_mem p (by rw [hsupp]; simp : (0 : ℤ) ∈ supportInterval 1)
    rw [zero_sub, hcmf_neg1, hp_zero] at hsub
    linarith
  have hqcmf_neg2 : quantisedCmf 1 p 11 (-2) = 0 := quantisedCmf_of_lt_neg (by omega)
  have hqcmf_neg1 : quantisedCmf 1 p 11 (-1) = 2 := by
    rw [quantisedCmf_def, hcmf_neg1, Int.ceil_eq_iff]; norm_num
  have hqcmf_zero : quantisedCmf 1 p 11 0 = 10 := by
    rw [quantisedCmf_def, hcmf_zero, Int.ceil_eq_iff]; norm_num
  have hqcmf_pos1 : quantisedCmf 1 p 11 1 = 11 := quantisedCmf_of_ge (by omega) hp
  have hq_neg1 : quantisedPmfReal 1 p 11 (-1) = 2 / 11 := by
    rw [quantisedPmfReal_of_mem (by rw [hsupp]; simp),
      show (-1 : ℤ) - 1 = -2 by norm_num, hqcmf_neg1, hqcmf_neg2]; norm_num
  have hq_zero : quantisedPmfReal 1 p 11 0 = 8 / 11 := by
    rw [quantisedPmfReal_of_mem (by rw [hsupp]; simp), zero_sub, hqcmf_zero, hqcmf_neg1]; norm_num
  have hq_pos1 : quantisedPmfReal 1 p 11 1 = 1 / 11 := by
    rw [quantisedPmfReal_of_mem (by rw [hsupp]; simp),
      show (1 : ℤ) - 1 = 0 by norm_num, hqcmf_pos1, hqcmf_zero]; norm_num
  have hdelta : quantisedDelta 1 p 11 = 2 / 11 := by
    rw [quantisedDelta_def, Nat.cast_one, hq_neg1, hq_pos1]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hsupp] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · rw [hq_neg1]; norm_num
    · rw [hq_zero]; norm_num
    · rw [hq_pos1]; norm_num
  · intro z hz
    rw [Finset.mem_Icc, Nat.cast_one] at hz
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [zero_sub, hq_zero, hq_neg1, show (8 / 11 : ℝ) / (2 / 11 : ℝ) = 4 by norm_num]
    · rw [show (1 : ℤ) - 1 = 0 by norm_num, hq_pos1, hq_zero]
      exact Real.log_le_log (by norm_num) (by norm_num)
  · intro b₁ b₂ _
    cases b₁ <;> cases b₂ <;> simp
  · intro hDP
    have hreal := (hDP.approxIndistinguishableReal (measurableSet_singleton (1 : ℤ))).1
    have hm1 :
        (additiveNoiseMechanism q (quantisedPMF 1 p 11 hp (by omega)) true).toMeasure.real
          {(1 : ℤ)} = 8 / 11 := by
      rw [measureReal_additiveNoiseMechanism_quantisedPMF q 1 p 11 hp (by omega) true {(1 : ℤ)},
        hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [q, ↓reduceIte, Set.indicator_apply, Set.mem_singleton_iff]
      norm_num
      rw [hqcmf_zero, hqcmf_neg1]
      norm_num
    have hm2 :
        (additiveNoiseMechanism q (quantisedPMF 1 p 11 hp (by omega)) false).toMeasure.real
          {(1 : ℤ)} = 1 / 11 := by
      rw [measureReal_additiveNoiseMechanism_quantisedPMF q 1 p 11 hp (by omega) false {(1 : ℤ)},
        hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [q, Bool.false_eq_true, ↓reduceIte, Set.indicator_apply, Set.mem_singleton_iff]
      norm_num
      rw [hqcmf_pos1, hqcmf_zero]
      norm_num
    rw [hm1, hm2, hdelta, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hreal
    linarith

end PostSamplingPrivacy

end Papers.arxiv_2303_13771
