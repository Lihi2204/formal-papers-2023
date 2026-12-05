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

public import Papers.arxiv_2303_13771.CellKeySampling
public import Papers.arxiv_2303_13771.DifferentialPrivacy

/-!
# End-to-End Cell-Key Sampling, Finite-Key Bounds, and Post-Sampling DP Asymptotics

This module extends `Papers.arxiv_2303_13771.CellKeySampling` and
`Papers.arxiv_2303_13771.DifferentialPrivacy` with end-to-end cell-key lookup sampling,
support-depletion criteria, finite-key variance bounds, post-sampling differential privacy
tightness and minimality, and large-key convergence for the optimal TableBuilder noise schedule
from Sections 4–5 of Sadeghi and Chien (`arXiv:2303.13771v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **End-to-end cell-key lookup sampler**: `cellKeyLookupSample` composes four-component modular
   record-key summation and bitwise XOR (`cellKeyFromRecords`) with ceiling-quantised lookup
   sampling (`lookupSample`) on `2 ^ w`, together with support membership
   (`cellKeyLookupSample_mem_supportInterval`), interval characterization
   (`cellKeyLookupSample_eq_iff`), and record-order permutation invariance
   (`cellKeyFromRecords_perm`, `cellKeyLookupSample_perm`).
2. **Cumulative mass representation and support depletion**: infinite-sum representation of `cmfZ`
   (`cmfZ_eq_tsum`), full-support surjectivity criterion (`lookupSample_surjective_iff`),
   general small-`keySize` support-depletion theorem
   (`exists_not_mem_range_lookupSample_of_cmfZ_le`), and formal verification of the paper's
   Example 2 depletion at `keySize = 2 ^ 8` (`example2_small_keySize_not_full_support`) versus
   full support at `keySize = 2 ^ 32` (`example2_large_keySize_full_support`).
3. **Finite-`keySize` variance error bound**: explicit `O(1 / keySize)` bound on the difference
   between the post-sampling variance `quantisedVar` and the target zero-mean variance
   (`abs_quantisedVar_sub_le`).
4. **Post-sampling differential privacy tightness, minimality, and dataset DP**: interior
   adjacent-ratio characterization of `quantisedEpsSym`
   (`no_interior_privacy_loss_iff_quantisedEpsSym_le`), exact tightness of `quantisedExactDelta` and
   `quantisedDelta` (`quantised_mechanism_exact_delta_tight`, `quantised_mechanism_delta_tight`),
   failure below the exact hockey-stick and symmetric thresholds
   (`not_quantised_dp_of_quantisedDelta_lt_quantisedExactDelta`,
   `not_quantised_dp_of_lt_quantisedEpsSym`), counterexample to the strict one-sided threshold set
   in Eq. `\eqref{eq:epzQ}` (`strict_one_sided_quantisedEps_no_min_and_not_dp`), non-negative
   clamped counting mechanism DP (`quantised_nonneg_mechanism_dp`), dataset-level
   `InformationTheory.IsDifferentiallyPrivate` (`quantised_mechanism_isDifferentiallyPrivate`), and
   an unconditional joint-hypothesis witness (`quantised_mechanism_nondegenerate_witness`).
5. **Large-`keySize` asymptotics for optimal TableBuilder parameters**: convergence of
   `quantisedEpsSym` (`tendsto_quantisedEpsSym`), closed-form limit `ε + ι * (2 * D - 1) < ε` for
   the optimal schedule `optGamma ε D ι` (`quantisedEpsSym_tableBuilder_optGamma_eq`,
   `tendsto_quantisedEpsSym_optGamma`), and eventual full support plus
   `(ε, quantisedDelta D p K)`-differential privacy for all sufficiently large `K`
   (`eventually_quantised_optGamma_dp`).

## Main declarations

- `Papers.arxiv_2303_13771.cellKeyLookupSample`,
  `Papers.arxiv_2303_13771.cellKeyLookupSample_mem_supportInterval`,
  `Papers.arxiv_2303_13771.cellKeyLookupSample_eq_iff`,
  `Papers.arxiv_2303_13771.cellKeyFromRecords_perm`,
  `Papers.arxiv_2303_13771.cellKeyLookupSample_perm`: end-to-end record-to-noise sampler and
  record-permutation invariance.
- `Papers.arxiv_2303_13771.cmfZ_eq_tsum`,
  `Papers.arxiv_2303_13771.lookupSample_surjective_iff`,
  `Papers.arxiv_2303_13771.exists_not_mem_range_lookupSample_of_cmfZ_le`,
  `Papers.arxiv_2303_13771.example2_small_keySize_not_full_support`,
  `Papers.arxiv_2303_13771.example2_large_keySize_full_support`: infinite-sum CMF identity,
  support depletion for small cell-key spaces, and full support for large cell-key spaces.
- `Papers.arxiv_2303_13771.abs_quantisedVar_sub_le`: explicit finite-`keySize` variance error
  bound.
- `Papers.arxiv_2303_13771.no_interior_privacy_loss_iff_quantisedEpsSym_le`,
  `Papers.arxiv_2303_13771.quantised_mechanism_exact_delta_tight`,
  `Papers.arxiv_2303_13771.quantised_mechanism_delta_tight`,
  `Papers.arxiv_2303_13771.not_quantised_dp_of_quantisedDelta_lt_quantisedExactDelta`,
  `Papers.arxiv_2303_13771.not_quantised_dp_of_lt_quantisedEpsSym`,
  `Papers.arxiv_2303_13771.strict_one_sided_quantisedEps_no_min_and_not_dp`,
  `Papers.arxiv_2303_13771.quantised_nonneg_mechanism_dp`,
  `Papers.arxiv_2303_13771.quantised_mechanism_isDifferentiallyPrivate`,
  `Papers.arxiv_2303_13771.quantised_mechanism_nondegenerate_witness`: interior privacy-loss
  characterization, tightness, minimality, strict one-sided counterexample, clamped non-negative DP,
  dataset-level DP, and unconditional non-degenerate witness.
- `Papers.arxiv_2303_13771.tendsto_quantisedEpsSym`,
  `Papers.arxiv_2303_13771.quantisedEpsSym_tableBuilder_optGamma_eq`,
  `Papers.arxiv_2303_13771.tendsto_quantisedEpsSym_optGamma`,
  `Papers.arxiv_2303_13771.eventually_quantised_optGamma_dp`: large-`keySize` asymptotics and
  eventual `(ε, δ^Q)`-differential privacy for the optimal TableBuilder distribution.

## Source correspondence

In `ARXIV.tex` (`arXiv:2303.13771v1`):
- Section 4, Eqs. `\eqref{eq:cellkey}`–`\eqref{eq:cellkeybitxor}`, and
  Section 5.1, Eq. `\eqref{eq:outputQ}`: `cellKeyLookupSample`,
  `cellKeyLookupSample_mem_supportInterval`, `cellKeyLookupSample_eq_iff`,
  `cellKeyFromRecords_perm`, `cellKeyLookupSample_perm`.
- Section 5.1, Eq. `\eqref{eq:czopt}` and step 5 (support depletion when `keySize` is small) and
  Example 2: `cmfZ_eq_tsum`, `lookupSample_surjective_iff`,
  `exists_not_mem_range_lookupSample_of_cmfZ_le`, `example2_small_keySize_not_full_support`,
  `example2_large_keySize_full_support`.
- Section 5.2, Eqs. `\eqref{eq:bias:varQ}`–`\eqref{eq:bias:varQ2}`: `abs_quantisedVar_sub_le`.
- Section 5.2, Eqs. `\eqref{eq:epzQ}`–`\eqref{eq:deltazQ}`:
  `no_interior_privacy_loss_iff_quantisedEpsSym_le`, `quantised_mechanism_exact_delta_tight`,
  `quantised_mechanism_delta_tight`, `not_quantised_dp_of_quantisedDelta_lt_quantisedExactDelta`,
  `not_quantised_dp_of_lt_quantisedEpsSym`, `strict_one_sided_quantisedEps_no_min_and_not_dp`,
  `quantised_nonneg_mechanism_dp`, `quantised_mechanism_isDifferentiallyPrivate`,
  `quantised_mechanism_nondegenerate_witness`, `tendsto_quantisedEpsSym`,
  `quantisedEpsSym_tableBuilder_optGamma_eq`, `tendsto_quantisedEpsSym_optGamma`,
  `eventually_quantised_optGamma_dp`.
-/

public section

namespace Papers.arxiv_2303_13771

open scoped BigOperators ENNReal NNReal
open Filter Topology MeasureTheory

section EndToEndCellKeySampling

/-- End-to-end cell-key lookup sampler mapping `N` four-component record keys `rkeys` to an
integer perturbation noise value via modular summation, bitwise XOR (`cellKeyFromRecords`), and
lookup-table sampling (`lookupSample`) on `2 ^ w`. -/
@[expose] noncomputable def cellKeyLookupSample (D bigN N w : ℕ) (p : ℤ → ℝ)
    (hp : IsIntervalPmf D p) (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w)
    (rkeys : Fin N → Fin 4 → ℕ) : ℤ :=
  lookupSample D p (2 ^ w) hp Nat.one_le_two_pow
    ⟨cellKeyFromRecords bigN N rkeys, cellKeyFromRecords_lt_two_pow hN hbig⟩

/-- Definitional unfolding of `cellKeyLookupSample`. -/
lemma cellKeyLookupSample_def (D bigN N w : ℕ) (p : ℤ → ℝ) (hp : IsIntervalPmf D p)
    (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w) (rkeys : Fin N → Fin 4 → ℕ) :
    cellKeyLookupSample D bigN N w p hp hN hbig rkeys =
      lookupSample D p (2 ^ w) hp Nat.one_le_two_pow
        ⟨cellKeyFromRecords bigN N rkeys, cellKeyFromRecords_lt_two_pow hN hbig⟩ := rfl

/-- Every output of `cellKeyLookupSample` lies in the symmetric support interval
`supportInterval D`. -/
lemma cellKeyLookupSample_mem_supportInterval (D bigN N w : ℕ) (p : ℤ → ℝ) (hp : IsIntervalPmf D p)
    (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w) (rkeys : Fin N → Fin 4 → ℕ) :
    cellKeyLookupSample D bigN N w p hp hN hbig rkeys ∈ supportInterval D :=
  lookupSample_mem_supportInterval D p (2 ^ w) hp Nat.one_le_two_pow _

/-- Lookup-interval characterization of `cellKeyLookupSample D bigN N w p hp hN hbig rkeys = z`. -/
lemma cellKeyLookupSample_eq_iff (D bigN N w : ℕ) (p : ℤ → ℝ) (hp : IsIntervalPmf D p)
    (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w) (rkeys : Fin N → Fin 4 → ℕ) (z : ℤ) :
    cellKeyLookupSample D bigN N w p hp hN hbig rkeys = z ↔
      z ∈ supportInterval D ∧
        quantisedCmf D p (2 ^ w) (z - 1) ≤ (cellKeyFromRecords bigN N rkeys : ℤ) ∧
        (cellKeyFromRecords bigN N rkeys : ℤ) < quantisedCmf D p (2 ^ w) z :=
  lookupSample_eq_iff D p (2 ^ w) hp Nat.one_le_two_pow
    ⟨cellKeyFromRecords bigN N rkeys, cellKeyFromRecords_lt_two_pow hN hbig⟩ z

/-- Permuting the order of records leaves the combined cell key `cellKeyFromRecords` invariant. -/
theorem cellKeyFromRecords_perm (bigN N : ℕ) (rkeys : Fin N → Fin 4 → ℕ)
    (e : Equiv.Perm (Fin N)) :
    cellKeyFromRecords bigN N (fun i ↦ rkeys (e i)) = cellKeyFromRecords bigN N rkeys := by
  simp only [cellKeyFromRecords_eq_sum_fin,
    Equiv.sum_comp e (fun i ↦ rkeys i 0), Equiv.sum_comp e (fun i ↦ rkeys i 1),
    Equiv.sum_comp e (fun i ↦ rkeys i 2), Equiv.sum_comp e (fun i ↦ rkeys i 3)]

/-- Permuting the order of records leaves the end-to-end perturbation output
`cellKeyLookupSample` invariant. -/
theorem cellKeyLookupSample_perm (D bigN N w : ℕ) (p : ℤ → ℝ) (hp : IsIntervalPmf D p)
    (hN : 0 < bigN) (hbig : bigN ≤ 2 ^ w) (rkeys : Fin N → Fin 4 → ℕ)
    (e : Equiv.Perm (Fin N)) :
    cellKeyLookupSample D bigN N w p hp hN hbig (fun i ↦ rkeys (e i)) =
      cellKeyLookupSample D bigN N w p hp hN hbig rkeys := by
  simp only [cellKeyLookupSample_def, cellKeyFromRecords_perm]

end EndToEndCellKeySampling

section CmfRepresentationAndSupportDepletion

/-- Infinite-sum representation of `cmfZ D p z` over `{w : ℤ // w ≤ z}` for any interval-supported
PMF `p`. -/
theorem cmfZ_eq_tsum {D : ℕ} {p : ℤ → ℝ} (hp : IsIntervalPmf D p) (z : ℤ) :
    cmfZ D p z = ∑' w : {w : ℤ // w ≤ z}, p w.1 := by
  classical
  let I : Finset ℤ := Finset.Icc (-(D : ℤ)) (min z (D : ℤ))
  let S : Finset {w : ℤ // w ≤ z} := I.subtype (fun w ↦ w ≤ z)
  have hzero : ∀ u : {w : ℤ // w ≤ z}, u ∉ S → p u.1 = 0 := by
    intro u hu
    rw [Finset.mem_subtype] at hu
    refine hp.of_notMem fun hsupp ↦ hu ?_
    rw [mem_supportInterval_iff] at hsupp
    rw [Finset.mem_Icc]
    exact ⟨hsupp.1, le_min u.2 hsupp.2⟩
  rw [tsum_eq_sum hzero, Finset.sum_subtype_eq_sum_filter, cmfZ_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp only [I, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun hw ↦ ⟨hw, le_trans hw.2 (min_le_left z (D : ℤ))⟩, And.left⟩

/-- Surjectivity of `lookupSample D p keySize hp hK` onto `supportInterval D` holds if and only if
`quantisedCmf D p keySize` increases strictly at every point of `supportInterval D`. -/
theorem lookupSample_surjective_iff (D : ℕ) (p : ℤ → ℝ) (keySize : ℕ)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    (∀ z ∈ supportInterval D, ∃ u : Fin keySize, lookupSample D p keySize hp hK u = z) ↔
      ∀ z ∈ supportInterval D, quantisedCmf D p keySize (z - 1) < quantisedCmf D p keySize z := by
  constructor
  · intro hsurj z hz
    obtain ⟨u, hu⟩ := hsurj z hz
    have hiff := (lookupSample_eq_iff D p keySize hp hK u z).mp hu
    omega
  · intro hinc z hz
    have hlt := hinc z hz
    have hnn := quantisedCmf_nonneg hp keySize (z - 1)
    have hle := quantisedCmf_le hp keySize z
    set m : ℕ := (quantisedCmf D p keySize (z - 1)).toNat
    have hm_cast : (m : ℤ) = quantisedCmf D p keySize (z - 1) := Int.toNat_of_nonneg hnn
    have hm_lt : m < keySize := by omega
    refine ⟨⟨m, hm_lt⟩, (lookupSample_eq_iff D p keySize hp hK ⟨m, hm_lt⟩ z).mpr ⟨hz, ?_, ?_⟩⟩
    · dsimp only
      omega
    · dsimp only
      omega

/-- Support-depletion criterion: if `z₁ < z₂` in `[-D, D]` satisfy `0 < cmfZ D p z₁` and
`cmfZ D p z₂ ≤ (keySize : ℝ)⁻¹`, then `quantisedCmf` collapses to `1` on `[z₁, z₂]`,
`quantisedPmfReal D p keySize z₂ = 0`, and `z₂` is never output by `lookupSample`. -/
theorem exists_not_mem_range_lookupSample_of_cmfZ_le {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) {z₁ z₂ : ℤ} (hz₁ : -(D : ℤ) ≤ z₁)
    (hz₁₂ : z₁ < z₂) (hz₂ : z₂ ≤ (D : ℤ)) (hpos₁ : 0 < cmfZ D p z₁)
    (hle₂ : cmfZ D p z₂ ≤ (keySize : ℝ)⁻¹) :
    quantisedCmf D p keySize z₁ = 1 ∧
      quantisedCmf D p keySize z₂ = 1 ∧
      quantisedPmfReal D p keySize z₂ = 0 ∧
      ∀ u : Fin keySize, lookupSample D p keySize hp hK u ≠ z₂ := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcmf_le : cmfZ D p z₁ ≤ cmfZ D p z₂ := cmfZ_mono hp hz₁₂.le
  have hmul₁_pos : 0 < cmfZ D p z₁ * (keySize : ℝ) := mul_pos hpos₁ hK_pos
  have hmul₂_le : cmfZ D p z₂ * (keySize : ℝ) ≤ 1 := by
    calc
      cmfZ D p z₂ * (keySize : ℝ) ≤ (keySize : ℝ)⁻¹ * (keySize : ℝ) :=
        mul_le_mul_of_nonneg_right hle₂ hK_pos.le
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'
  have hmul₁_le : cmfZ D p z₁ * (keySize : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hcmf_le hK_pos.le) hmul₂_le
  have hmul₂_pos : 0 < cmfZ D p z₂ * (keySize : ℝ) :=
    lt_of_lt_of_le hmul₁_pos (mul_le_mul_of_nonneg_right hcmf_le hK_pos.le)
  have hq₁ : quantisedCmf D p keySize z₁ = 1 := by
    rw [quantisedCmf_def, Int.ceil_eq_iff]
    norm_num
    exact ⟨hmul₁_pos, hmul₁_le⟩
  have hq₂ : quantisedCmf D p keySize z₂ = 1 := by
    rw [quantisedCmf_def, Int.ceil_eq_iff]
    norm_num
    exact ⟨hmul₂_pos, hmul₂_le⟩
  have hq_pred : quantisedCmf D p keySize (z₂ - 1) = 1 := by
    apply le_antisymm
    · calc
        quantisedCmf D p keySize (z₂ - 1) ≤ quantisedCmf D p keySize z₂ :=
          quantisedCmf_mono hp keySize (by omega)
        _ = 1 := hq₂
    · calc
        (1 : ℤ) = quantisedCmf D p keySize z₁ := hq₁.symm
        _ ≤ quantisedCmf D p keySize (z₂ - 1) := quantisedCmf_mono hp keySize (by omega)
  have hz₂_mem : z₂ ∈ supportInterval D := (mem_supportInterval_iff D z₂).mpr ⟨by omega, hz₂⟩
  have hpmf0 : quantisedPmfReal D p keySize z₂ = 0 := by
    rw [quantisedPmfReal_of_mem hz₂_mem, hq₂, hq_pred]
    simp
  refine ⟨hq₁, hq₂, hpmf0, fun u hu ↦ ?_⟩
  have hiff := (lookupSample_eq_iff D p keySize hp hK u z₂).mp hu
  omega

/-- Example 2 depletion witness: for the Example 1 TableBuilder distribution (`D = 25`,
`γ = 1 / 98 - 4 / 100000`) with small cell-key size `2 ^ 8`, `quantisedPmfReal 25 p (2 ^ 8) (-24)`
vanishes and `-24` is never reached by `lookupSample`. -/
theorem example2_small_keySize_not_full_support :
    let γ : ℝ := 1 / 98 - 4 / 100000
    let p : ℤ → ℝ := tableBuilderPmfReal γ 25
    quantisedPmfReal 25 p (2 ^ 8) (-24) = 0 ∧
      ∀ u : Fin (2 ^ 8),
        lookupSample 25 p (2 ^ 8) (isIntervalPmf_tableBuilderPmfReal γ 25) (by norm_num) u ≠
          -24 := by
  intro γ p
  have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
  have hp : IsIntervalPmf 25 p := isIntervalPmf_tableBuilderPmfReal γ 25
  have hZ_gt : (8 : ℝ) < tableBuilderZ γ 25 := by
    rw [tableBuilderZ_def]
    have hsub : ({1, 2, 3, 4, 5} : Finset ℕ) ⊆ Finset.Icc (1 : ℕ) 25 := by decide
    have hsum_ge :
        ∑ z ∈ ({1, 2, 3, 4, 5} : Finset ℕ), Real.exp (-γ * (z : ℝ) ^ 2) ≤
          ∑ z ∈ Finset.Icc (1 : ℕ) 25, Real.exp (-γ * (z : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
    have hterm : ∀ z ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
        1 - 25 * γ ≤ Real.exp (-γ * (z : ℝ) ^ 2) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have hz_sq : (z : ℝ) ^ 2 ≤ 25 := by
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hlin : 1 - 25 * γ ≤ Real.exp (-25 * γ) := by
        linarith [Real.add_one_le_exp (-25 * γ)]
      exact hlin.trans (Real.exp_le_exp.mpr (by nlinarith))
    have h5 : 5 * (1 - 25 * γ) ≤
        ∑ z ∈ ({1, 2, 3, 4, 5} : Finset ℕ), Real.exp (-γ * (z : ℝ) ^ 2) := by
      have hconst : ∑ _z ∈ ({1, 2, 3, 4, 5} : Finset ℕ), (1 - 25 * γ) = 5 * (1 - 25 * γ) := by
        simp [nsmul_eq_mul]
        ring
      linarith [Finset.sum_le_sum hterm]
    have hnum : (8 : ℝ) < 2 * (5 * (1 - 25 * γ)) + 1 := by dsimp only [γ]; norm_num
    linarith
  have hC_lt : tableBuilderNormConst γ 25 < 1 / 8 := by
    rw [tableBuilderNormConst_def, one_div]
    exact (inv_lt_inv₀ (lt_trans (by norm_num) hZ_gt) (by norm_num)).mpr hZ_gt
  have hexp_bound : ∀ c : ℝ, 58 / 10 ≤ c → Real.exp (-c) < 1 / 128 := by
    intro c hc
    have hc_nn : 0 ≤ c := by linarith
    have hpoly : (128 : ℝ) < ∑ k ∈ Finset.range 6, c ^ k / (Nat.factorial k : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
      nlinarith [sq_nonneg (c - 58 / 10), pow_nonneg hc_nn 3]
    have hexp_gt : (128 : ℝ) < Real.exp c :=
      lt_of_lt_of_le hpoly (Real.sum_le_exp_of_nonneg hc_nn 6)
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (lt_trans (by norm_num) hexp_gt) (by norm_num)).mpr hexp_gt
  have hexp625 : Real.exp (-γ * ((-25 : ℤ) : ℝ) ^ 2) < 1 / 128 := by
    have heq : -γ * ((-25 : ℤ) : ℝ) ^ 2 = -(625 * γ) := by push_cast; ring
    rw [heq]
    exact hexp_bound (625 * γ) (by dsimp only [γ]; norm_num)
  have hexp576 : Real.exp (-γ * ((-24 : ℤ) : ℝ) ^ 2) < 1 / 128 := by
    have heq : -γ * ((-24 : ℤ) : ℝ) ^ 2 = -(576 * γ) := by push_cast; ring
    rw [heq]
    exact hexp_bound (576 * γ) (by dsimp only [γ]; norm_num)
  have hcmf24 : cmfZ 25 p (-24) = p (-25) + p (-24) := by
    rw [cmfZ_def]
    have hmin : min (-24 : ℤ) ((25 : ℕ) : ℤ) = -24 := by norm_num
    have hIcc : Finset.Icc (-((25 : ℕ) : ℤ)) (-24) = {-25, -24} := by decide
    rw [hmin, hIcc, Finset.sum_pair (by decide)]
  have hm25 : (-25 : ℤ) ∈ supportInterval 25 := (mem_supportInterval_iff 25 (-25)).mpr (by omega)
  have hm24 : (-24 : ℤ) ∈ supportInterval 25 := (mem_supportInterval_iff 25 (-24)).mpr (by omega)
  have hpos25 : 0 < cmfZ 25 p (-25) := by
    rw [cmfZ_def]
    have hmin : min (-25 : ℤ) ((25 : ℕ) : ℤ) = -25 := by norm_num
    have hIcc : Finset.Icc (-((25 : ℕ) : ℤ)) (-25) = {-25} := by decide
    rw [hmin, hIcc, Finset.sum_singleton]
    exact tableBuilderPmfReal_pos_of_mem hm25
  have hle24 : cmfZ 25 p (-24) ≤ ((2 ^ 8 : ℕ) : ℝ)⁻¹ := by
    rw [hcmf24]
    dsimp only [p]
    rw [tableBuilderPmfReal_of_mem hm25, tableBuilderPmfReal_of_mem hm24, ← mul_add]
    have hC_pos : 0 < tableBuilderNormConst γ 25 := tableBuilderNormConst_pos γ 25
    have hsum_lt :
        Real.exp (-γ * ((-25 : ℤ) : ℝ) ^ 2) + Real.exp (-γ * ((-24 : ℤ) : ℝ) ^ 2) < 1 / 64 := by
      linarith
    have hprod :
        tableBuilderNormConst γ 25 *
          (Real.exp (-γ * ((-25 : ℤ) : ℝ) ^ 2) + Real.exp (-γ * ((-24 : ℤ) : ℝ) ^ 2)) <
          (1 / 8) * (1 / 64) :=
      mul_lt_mul'' hC_lt hsum_lt hC_pos.le (by positivity)
    linarith [show (1 / 8 : ℝ) * (1 / 64) ≤ ((2 ^ 8 : ℕ) : ℝ)⁻¹ by norm_num]
  have hdep :=
    exists_not_mem_range_lookupSample_of_cmfZ_le hp (by norm_num : 1 ≤ 2 ^ 8)
      (by omega : -((25 : ℕ) : ℤ) ≤ -25) (by omega : (-25 : ℤ) < -24)
      (by omega : (-24 : ℤ) ≤ (25 : ℕ)) hpos25 hle24
  exact ⟨hdep.2.2.1, hdep.2.2.2⟩

private lemma inv_lt_tableBuilderPmfReal_of_le {γ : ℝ} {D k K : ℕ}
    (hγ : 0 < γ) (hk : γ * (D : ℝ) ^ 2 ≤ (k : ℝ))
    (hK_gt : (2 * (D : ℝ) + 1) * (3 : ℝ) ^ k < (K : ℝ)) :
    ∀ z ∈ supportInterval D, (K : ℝ)⁻¹ < tableBuilderPmfReal γ D z := by
  intro z hz
  have hz_bounds := (mem_supportInterval_iff D z).mp hz
  have hz_abs : |(z : ℝ)| ≤ (D : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hz_bounds.1, by exact_mod_cast hz_bounds.2⟩
  have hz_sq : (z : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    nlinarith [abs_nonneg (z : ℝ), sq_abs (z : ℝ)]
  have hexp_ge : Real.exp (-(k : ℝ)) ≤ Real.exp (-γ * (z : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hb :=
    Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) (by omega : 1 ≤ 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  have hexp1_le : Real.exp 1 ≤ 3 := by linarith
  have hexp_k_le : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_le k
  have hexp_inv : ((3 : ℝ) ^ k)⁻¹ ≤ Real.exp (-γ * (z : ℝ) ^ 2) := by
    calc
      ((3 : ℝ) ^ k)⁻¹ ≤ (Real.exp (k : ℝ))⁻¹ :=
        inv_anti₀ (Real.exp_pos (k : ℝ)) hexp_k_le
      _ = Real.exp (-(k : ℝ)) := (Real.exp_neg (k : ℝ)).symm
      _ ≤ Real.exp (-γ * (z : ℝ) ^ 2) := hexp_ge
  have hZ_le : tableBuilderZ γ D ≤ 2 * (D : ℝ) + 1 := by
    rw [tableBuilderZ_def]
    have hsum_le : ∑ w ∈ Finset.Icc 1 D, Real.exp (-γ * (w : ℝ) ^ 2) ≤ (D : ℝ) := by
      calc
        ∑ w ∈ Finset.Icc 1 D, Real.exp (-γ * (w : ℝ) ^ 2)
          ≤ ∑ _w ∈ Finset.Icc 1 D, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w : ℝ)])
        _ = (D : ℝ) := by simp [Nat.card_Icc]
    linarith
  have hC_ge : (2 * (D : ℝ) + 1)⁻¹ ≤ tableBuilderNormConst γ D := by
    rw [tableBuilderNormConst_def]
    exact inv_anti₀ (tableBuilderZ_pos γ D) hZ_le
  have hprod_pos : (0 : ℝ) < (2 * (D : ℝ) + 1) * (3 : ℝ) ^ k := by positivity
  have hinv_lt : (K : ℝ)⁻¹ < ((2 * (D : ℝ) + 1) * (3 : ℝ) ^ k)⁻¹ :=
    inv_strictAnti₀ hprod_pos hK_gt
  rw [tableBuilderPmfReal_of_mem hz]
  calc
    (K : ℝ)⁻¹ < ((2 * (D : ℝ) + 1) * (3 : ℝ) ^ k)⁻¹ := hinv_lt
    _ = (2 * (D : ℝ) + 1)⁻¹ * ((3 : ℝ) ^ k)⁻¹ := by rw [mul_inv_rev, mul_comm]
    _ ≤ tableBuilderNormConst γ D * Real.exp (-γ * (z : ℝ) ^ 2) :=
      mul_le_mul hC_ge hexp_inv (by positivity) (tableBuilderNormConst_pos γ D).le

/-- Example 2 full-support witness: for the Example 1 TableBuilder distribution (`D = 25`,
`γ = 1 / 98 - 4 / 100000`) with large cell-key size `2 ^ 32`, every integer in
`supportInterval 25` receives strictly positive quantised probability mass. -/
theorem example2_large_keySize_full_support :
    let γ : ℝ := 1 / 98 - 4 / 100000
    let p : ℤ → ℝ := tableBuilderPmfReal γ 25
    ∀ z ∈ supportInterval 25, 0 < quantisedPmfReal 25 p (2 ^ 32) z := by
  intro γ p z hz
  refine quantisedPmfReal_pos_of_inv_lt (isIntervalPmf_tableBuilderPmfReal γ 25) (by norm_num) ?_
  exact inv_lt_tableBuilderPmfReal_of_le (k := 7) (by dsimp only [γ]; norm_num)
    (by dsimp only [γ]; norm_num) (by norm_num) z hz

end CmfRepresentationAndSupportDepletion

section FiniteKeyVarianceBound

private lemma sum_sq_Icc_nat (D : ℕ) :
    ∑ z ∈ Finset.Icc 1 D, (z : ℝ) ^ 2 = (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 6 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos D), ih]
    push_cast
    ring

private lemma sum_sq_supportInterval (D : ℕ) :
    ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 =
      (D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3 := by
  let S_pos : Finset ℤ := (Finset.Icc 1 D).image (fun n : ℕ ↦ (n : ℤ))
  let S_neg : Finset ℤ := (Finset.Icc 1 D).image (fun n : ℕ ↦ -(n : ℤ))
  have hdisj : Disjoint S_pos S_neg := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [S_pos, S_neg, Finset.mem_image, Finset.mem_Icc] at hz₁ hz₂
    omega
  have hzero : (0 : ℤ) ∉ S_pos ∪ S_neg := by
    simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    omega
  have hdecomp : supportInterval D = insert 0 (S_pos ∪ S_neg) := by
    ext z
    simp only [supportInterval_def, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      S_pos, S_neg, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩) <;> omega
  rw [hdecomp, Finset.sum_insert hzero, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h))]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Int.cast_natCast, Int.cast_neg, neg_sq]
  rw [sum_sq_Icc_nat]
  ring

/-- Explicit finite-`keySize` variance error bound for a zero-mean interval-supported PMF `p`
on `[-D, D]`. -/
theorem abs_quantisedVar_sub_le {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp_mean : ∑ z ∈ supportInterval D, (z : ℝ) * p z = 0)
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) :
    |quantisedVar D p keySize - ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z| ≤
      ((D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3 + 4 * (D : ℝ) ^ 2 / (keySize : ℝ)) /
        (keySize : ℝ) := by
  have hK_pos : (0 : ℝ) < (keySize : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff :
      quantisedVar D p keySize - ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z =
        (∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)) -
          (quantisedBias D p keySize) ^ 2 := by
    rw [quantisedVar_def]
    have hrearr :
        (∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z) -
            (quantisedBias D p keySize) ^ 2 -
            ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z =
          ((∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z) -
              ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z) -
            (quantisedBias D p keySize) ^ 2 := by ring
    rw [hrearr, ← Finset.sum_sub_distrib]
    have hterm : ∀ z ∈ supportInterval D,
        (z : ℝ) ^ 2 * quantisedPmfReal D p keySize z - (z : ℝ) ^ 2 * p z =
          (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm]
  have hterm_bound :
      |∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)| ≤
        ((D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3) / (keySize : ℝ) := by
    calc
      |∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)|
        ≤ ∑ z ∈ supportInterval D, |(z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * |quantisedPmfReal D p keySize z - p z| := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (1 / (keySize : ℝ)) :=
            Finset.sum_le_sum fun z hz ↦
              mul_le_mul_of_nonneg_left (abs_quantisedPmfReal_sub_lt p hz hK).le (sq_nonneg _)
      _ = (∑ z ∈ supportInterval D, (z : ℝ) ^ 2) * (1 / (keySize : ℝ)) := by
            rw [← Finset.sum_mul]
      _ = ((D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3) / (keySize : ℝ) := by
            rw [sum_sq_supportInterval, mul_one_div]
  have hbias_bounds := quantisedBias_mem_Icc hp hp_mean hK
  have hbias_abs : |quantisedBias D p keySize| ≤ 2 * (D : ℝ) / (keySize : ℝ) := by
    rw [abs_le]
    refine ⟨?_, le_trans hbias_bounds.2 (by positivity)⟩
    linarith [neg_div (keySize : ℝ) (2 * (D : ℝ))]
  have hbias_sq :
      |(quantisedBias D p keySize) ^ 2| ≤ (4 * (D : ℝ) ^ 2 / (keySize : ℝ)) / (keySize : ℝ) := by
    rw [abs_pow]
    calc
      |quantisedBias D p keySize| ^ 2 ≤ (2 * (D : ℝ) / (keySize : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbias_abs 2
      _ = (4 * (D : ℝ) ^ 2 / (keySize : ℝ)) / (keySize : ℝ) := by ring
  calc
    |quantisedVar D p keySize - ∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * p z|
      = |(∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)) -
          (quantisedBias D p keySize) ^ 2| := by rw [hdiff]
    _ ≤ |∑ z ∈ supportInterval D, (z : ℝ) ^ 2 * (quantisedPmfReal D p keySize z - p z)| +
          |(quantisedBias D p keySize) ^ 2| := abs_sub _ _
    _ ≤ ((D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3) / (keySize : ℝ) +
          (4 * (D : ℝ) ^ 2 / (keySize : ℝ)) / (keySize : ℝ) := add_le_add hterm_bound hbias_sq
    _ = ((D : ℝ) * ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) / 3 + 4 * (D : ℝ) ^ 2 / (keySize : ℝ)) /
          (keySize : ℝ) := by ring

end FiniteKeyVarianceBound

section PostSamplingDpTightnessAndMinimality

private lemma measureReal_quantised_shift {X : Type*} (q : X → ℤ) (D : ℕ) (p : ℤ → ℝ)
    (keySize : ℕ) (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (x : X) (E : Set ℤ) :
    (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure.real E =
      ∑ z ∈ supportInterval D,
        E.indicator (fun y ↦ quantisedPmfReal D p keySize (y - q x)) (q x + z) := by
  classical
  let Z : PMF ℤ := quantisedPMF D p keySize hp hK
  let M : PMF ℤ := additiveNoiseMechanism q Z x
  let S : Finset ℤ := (supportInterval D).image (fun z ↦ q x + z)
  have hM_out : ∀ y : ℤ, y ∉ S → E.indicator M y = 0 := by
    intro y hy
    have hy_sub : y - q x ∉ supportInterval D := fun hmem ↦
      hy (Finset.mem_image.mpr ⟨y - q x, hmem, add_sub_cancel (q x) y⟩)
    have hM0 : M y = 0 := by
      dsimp only [M, Z]
      rw [additiveNoiseMechanism_apply, quantisedPMF_apply, quantisedPmfReal_of_notMem hy_sub,
        ENNReal.ofReal_zero]
    simp [hM0]
  rw [measureReal_def, M.toMeasure_apply (MeasurableSet.of_discrete), tsum_eq_sum hM_out,
    Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective (q x) h)]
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

private lemma hockey_stick_branch_le_of_indistinguishable {X : Type*} {q : X → ℤ} {D : ℕ}
    {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    {ε δ' : ℝ} {u v : X} {step : ℤ} (hstep : q u = q v + step)
    (hInd : InformationTheory.IsApproxIndistinguishable ε δ'
      (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) u).toMeasure
      (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) v).toMeasure) :
    ∑ z ∈ supportInterval D,
        max 0 (quantisedPmfReal D p keySize z -
          Real.exp ε * quantisedPmfReal D p keySize (z + step)) ≤
      δ' := by
  classical
  let qZ : ℤ → ℝ := quantisedPmfReal D p keySize
  let F : Finset ℤ := (supportInterval D).filter (fun z ↦ Real.exp ε * qZ (z + step) < qZ z)
  let E_fin : Finset ℤ := F.image (fun z ↦ q u + z)
  have hreal :=
    (hInd.approxIndistinguishableReal (Set.to_countable (E_fin : Set ℤ)).measurableSet).1
  have hMu :
      (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) u).toMeasure.real
        (E_fin : Set ℤ) = ∑ z ∈ F, qZ z := by
    rw [measureReal_quantised_shift q D p keySize hp hK u (E_fin : Set ℤ),
      ← Finset.sum_subset (Finset.filter_subset (fun z ↦ Real.exp ε * qZ (z + step) < qZ z)
        (supportInterval D))]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hmem : q u + z ∈ (E_fin : Set ℤ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)
      rw [Set.indicator_of_mem hmem, add_sub_cancel_left]
    · intro z _ hz_not
      have hnot : q u + z ∉ (E_fin : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_image]
        rintro ⟨w, hw, heq⟩
        exact hz_not ((add_right_injective (q u) heq) ▸ hw)
      exact Set.indicator_of_notMem hnot _
  have hMv :
      (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) v).toMeasure.real
        (E_fin : Set ℤ) = ∑ z ∈ F, qZ (z + step) := by
    rw [measureReal_quantised_shift q D p keySize hp hK v (E_fin : Set ℤ)]
    let F_in : Finset ℤ := F.filter (fun z ↦ z + step ∈ supportInterval D)
    have hsub_in : F_in.image (fun z ↦ z + step) ⊆ supportInterval D := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hz).2
    rw [← Finset.sum_subset hsub_in]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective step h)]
      have hsum_F_in :
          ∑ z ∈ F_in, (E_fin : Set ℤ).indicator (fun y ↦ qZ (y - q v)) (q v + (z + step)) =
            ∑ z ∈ F, qZ (z + step) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun z ↦ z + step ∈ supportInterval D) F)]
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzF : z ∈ F := (Finset.mem_filter.mp hz).1
          have hmem : q v + (z + step) ∈ (E_fin : Set ℤ) := by
            rw [Finset.mem_coe, Finset.mem_image]
            exact ⟨z, hzF, by omega⟩
          rw [Set.indicator_of_mem hmem]
          congr 1
          omega
        · intro z _ hz_not
          have hnot_supp : z + step ∉ supportInterval D := fun hs ↦
            hz_not (Finset.mem_filter.mpr ⟨‹_›, hs⟩)
          exact quantisedPmfReal_of_notMem hnot_supp
      exact hsum_F_in
    · intro w _ hw_not
      have hnot_E : q v + w ∉ (E_fin : Set ℤ) := by
        rw [Finset.mem_coe, Finset.mem_image]
        rintro ⟨z, hz, heq⟩
        have hw_eq : w = z + step := by omega
        have hz_supp : z + step ∈ supportInterval D := hw_eq ▸ ‹w ∈ supportInterval D›
        exact hw_not (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hz_supp⟩, hw_eq.symm⟩)
      exact Set.indicator_of_notMem hnot_E _
  have hsum_F :
      ∑ z ∈ supportInterval D, max 0 (qZ z - Real.exp ε * qZ (z + step)) =
        ∑ z ∈ F, (qZ z - Real.exp ε * qZ (z + step)) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun z ↦ Real.exp ε * qZ (z + step) < qZ z)
      (supportInterval D))]
    · refine Finset.sum_congr rfl fun z hz ↦ max_eq_right ?_
      linarith [(Finset.mem_filter.mp hz).2]
    · intro z hz hz_not
      rw [Finset.mem_filter, not_and, not_lt] at hz_not
      exact max_eq_left (by linarith [hz_not hz])
  rw [hMu, hMv] at hreal
  rw [hsum_F, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Characterization of `quantisedEpsSym D p keySize hD ≤ ε` under full quantised support:
`ε^Q ≤ ε` holds if and only if both forward (`p^Q(z) ≤ exp ε * p^Q(z - 1)`) and reverse
(`p^Q(z - 1) ≤ exp ε * p^Q(z)`) adjacent mass ratios are bounded by `exp ε` for every interior
step `z ∈ [-D + 1, D]`. -/
theorem no_interior_privacy_loss_iff_quantisedEpsSym_le {D keySize : ℕ} {p : ℤ → ℝ}
    (hD : 1 ≤ D) (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z)
    (ε : ℝ) :
    quantisedEpsSym D p keySize hD ≤ ε ↔
      ∀ z ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ),
        quantisedPmfReal D p keySize z ≤ Real.exp ε * quantisedPmfReal D p keySize (z - 1) ∧
          quantisedPmfReal D p keySize (z - 1) ≤ Real.exp ε * quantisedPmfReal D p keySize z := by
  let qZ : ℤ → ℝ := quantisedPmfReal D p keySize
  rw [quantisedEpsSym_def]
  refine (Finset.sup'_le_iff _ _).trans (forall₂_congr fun z hz ↦ ?_)
  have hz_bounds := Finset.mem_Icc.mp hz
  have hz_mem : z ∈ supportInterval D :=
    (mem_supportInterval_iff D z).mpr ⟨by omega, hz_bounds.2⟩
  have hz1_mem : z - 1 ∈ supportInterval D :=
    (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
  have hqz : 0 < qZ z := hpos z hz_mem
  have hqz1 : 0 < qZ (z - 1) := hpos (z - 1) hz1_mem
  have hfwd : Real.log (qZ z / qZ (z - 1)) ≤ ε ↔ qZ z ≤ Real.exp ε * qZ (z - 1) := by
    rw [Real.log_le_iff_le_exp (div_pos hqz hqz1), div_le_iff₀ hqz1]
  have hrev : -ε ≤ Real.log (qZ z / qZ (z - 1)) ↔ qZ (z - 1) ≤ Real.exp ε * qZ z := by
    have hlog_inv : -Real.log (qZ z / qZ (z - 1)) = Real.log (qZ (z - 1) / qZ z) := by
      rw [← Real.log_inv, inv_div]
    rw [neg_le, hlog_inv, Real.log_le_iff_le_exp (div_pos hqz1 hqz), div_le_iff₀ hqz]
  rw [abs_le, and_comm]
  exact and_congr hfwd hrev

/-- Exact tightness of `quantisedExactDelta D p keySize ε`: whenever an adjacent dataset pair
attains unit sensitivity `|q x - q x'| = 1`, any valid `(ε, δ')`-DP guarantee requires
`quantisedExactDelta D p keySize ε ≤ δ'`. -/
theorem quantised_mechanism_exact_delta_tight {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    {ε δ' : ℝ} (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1)
    (hdp : ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε δ'
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure) :
    quantisedExactDelta D p keySize ε ≤ δ' := by
  obtain ⟨x, x', hadj, hsens⟩ := hex
  have hcases : q x - q x' = 1 ∨ q x - q x' = -1 := by
    rcases abs_cases (q x - q x') with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  rw [quantisedExactDelta_def]
  rcases hcases with hp1 | hm1
  · have hplus :=
      hockey_stick_branch_le_of_indistinguishable hp hK (by omega : q x = q x' + 1) (hdp hadj)
    have hminus :=
      hockey_stick_branch_le_of_indistinguishable hp hK (by omega : q x' = q x + (-1))
        (hdp hadj).symm
    simp_rw [← sub_eq_add_neg] at hminus
    exact max_le hminus hplus
  · have hplus :=
      hockey_stick_branch_le_of_indistinguishable hp hK (by omega : q x' = q x + 1) (hdp hadj).symm
    have hminus :=
      hockey_stick_branch_le_of_indistinguishable hp hK (by omega : q x = q x' + (-1)) (hdp hadj)
    simp_rw [← sub_eq_add_neg] at hminus
    exact max_le hminus hplus

/-- Tightness of `quantisedDelta D p keySize` for any privacy level `ε ≥ quantisedEpsSym`: whenever
an adjacent dataset pair attains unit sensitivity, `quantisedDelta D p keySize ≤ δ'`. -/
theorem quantised_mechanism_delta_tight {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    (hD : 1 ≤ D) (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z)
    {ε δ' : ℝ} (hε : quantisedEpsSym D p keySize hD ≤ ε)
    (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1)
    (hdp : ∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε δ'
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure) :
    quantisedDelta D p keySize ≤ δ' := by
  rw [← quantisedExactDelta_of_le_eps hD hpos hε]
  exact quantised_mechanism_exact_delta_tight hp hK hex hdp

/-- Whenever `quantisedDelta D p keySize < quantisedExactDelta D p keySize ε` and an adjacent
dataset pair attains unit sensitivity, `(ε, quantisedDelta D p keySize)`-DP fails. -/
theorem not_quantised_dp_of_quantisedDelta_lt_quantisedExactDelta {X : Type*} {Adj : X → X → Prop}
    {q : X → ℤ} {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    {ε : ℝ} (hδ_lt : quantisedDelta D p keySize < quantisedExactDelta D p keySize ε)
    (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1) :
    ¬ (∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure) := by
  intro hdp
  linarith [quantised_mechanism_exact_delta_tight hp hK hex hdp]

/-- Minimality of `quantisedEpsSym` when the endpoint quantised masses match
(`quantisedPmfReal D p keySize (-D) = quantisedPmfReal D p keySize D`): for any
`ε < quantisedEpsSym D p keySize hD`, `(ε, quantisedDelta D p keySize)`-DP fails whenever an
adjacent pair attains unit sensitivity. -/
theorem not_quantised_dp_of_lt_quantisedEpsSym {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    (hD : 1 ≤ D) (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z)
    (heq_end : quantisedPmfReal D p keySize (-(D : ℤ)) = quantisedPmfReal D p keySize (D : ℤ))
    {ε : ℝ} (hε_lt : ε < quantisedEpsSym D p keySize hD)
    (hex : ∃ x x' : X, Adj x x' ∧ |q x - q x'| = 1) :
    ¬ (∀ ⦃x x' : X⦄, Adj x x' →
      InformationTheory.IsApproxIndistinguishable ε (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) x').toMeasure) := by
  refine not_quantised_dp_of_quantisedDelta_lt_quantisedExactDelta hp hK ?_ hex
  let qZ : ℤ → ℝ := quantisedPmfReal D p keySize
  have hdelta_eq : quantisedDelta D p keySize = qZ (-(D : ℤ)) := by
    rw [quantisedDelta_def]
    dsimp only [qZ]
    rw [heq_end, max_self]
  rw [quantisedEpsSym_def] at hε_lt
  obtain ⟨z₀, hz₀_icc, hz₀_lt⟩ := (Finset.lt_sup'_iff _).mp hε_lt
  have hz₀_bounds := Finset.mem_Icc.mp hz₀_icc
  have hz₀_supp : z₀ ∈ supportInterval D :=
    (mem_supportInterval_iff D z₀).mpr ⟨by omega, hz₀_bounds.2⟩
  have hz₀1_supp : z₀ - 1 ∈ supportInterval D :=
    (mem_supportInterval_iff D (z₀ - 1)).mpr ⟨by omega, by omega⟩
  have hq₀_pos : 0 < qZ z₀ := hpos z₀ hz₀_supp
  have hq₀1_pos : 0 < qZ (z₀ - 1) := hpos (z₀ - 1) hz₀1_supp
  rw [quantisedExactDelta_def]
  rcases abs_cases (Real.log (qZ z₀ / qZ (z₀ - 1))) with ⟨hlog_eq, _⟩ | ⟨hlog_eq, _⟩
  · rw [hlog_eq] at hz₀_lt
    have hexp_lt : Real.exp ε < qZ z₀ / qZ (z₀ - 1) := by
      calc
        Real.exp ε < Real.exp (Real.log (qZ z₀ / qZ (z₀ - 1))) := Real.exp_lt_exp.mpr hz₀_lt
        _ = qZ z₀ / qZ (z₀ - 1) := Real.exp_log (div_pos hq₀_pos hq₀1_pos)
    have hterm_pos : 0 < qZ z₀ - Real.exp ε * qZ (z₀ - 1) :=
      sub_pos.mpr ((lt_div_iff₀ hq₀1_pos).mp hexp_lt)
    have hsub : ({-(D : ℤ), z₀} : Finset ℤ) ⊆ supportInterval D := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_supportInterval_iff D (-(D : ℤ))).mpr ⟨le_rfl, by omega⟩
      · exact hz₀_supp
    have hsum_ge :
        ∑ w ∈ ({-(D : ℤ), z₀} : Finset ℤ), max 0 (qZ w - Real.exp ε * qZ (w - 1)) ≤
          ∑ w ∈ supportInterval D, max 0 (qZ w - Real.exp ε * qZ (w - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_left 0 _
    have hne : -(D : ℤ) ≠ z₀ := by omega
    have hbot_out : -(D : ℤ) - 1 ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
    rw [Finset.sum_pair hne] at hsum_ge
    have hfirst : max 0 (qZ (-(D : ℤ)) - Real.exp ε * qZ (-(D : ℤ) - 1)) = qZ (-(D : ℤ)) := by
      dsimp only [qZ]
      rw [quantisedPmfReal_of_notMem hbot_out, mul_zero, sub_zero]
      exact max_eq_right (hpos _ ((mem_supportInterval_iff D (-(D : ℤ))).mpr ⟨le_rfl, by omega⟩)).le
    rw [hfirst, max_eq_right hterm_pos.le] at hsum_ge
    exact lt_of_lt_of_le (by linarith [hdelta_eq]) (le_trans hsum_ge (le_max_left _ _))
  · rw [hlog_eq] at hz₀_lt
    have hlog_inv : -Real.log (qZ z₀ / qZ (z₀ - 1)) = Real.log (qZ (z₀ - 1) / qZ z₀) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hz₀_lt
    have hexp_lt : Real.exp ε < qZ (z₀ - 1) / qZ z₀ := by
      calc
        Real.exp ε < Real.exp (Real.log (qZ (z₀ - 1) / qZ z₀)) := Real.exp_lt_exp.mpr hz₀_lt
        _ = qZ (z₀ - 1) / qZ z₀ := Real.exp_log (div_pos hq₀1_pos hq₀_pos)
    have hterm_pos : 0 < qZ (z₀ - 1) - Real.exp ε * qZ ((z₀ - 1) + 1) := by
      rw [sub_add_cancel]
      exact sub_pos.mpr ((lt_div_iff₀ hq₀_pos).mp hexp_lt)
    have hsub : ({(D : ℤ), z₀ - 1} : Finset ℤ) ⊆ supportInterval D := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_supportInterval_iff D (D : ℤ)).mpr ⟨by omega, le_rfl⟩
      · exact hz₀1_supp
    have hsum_ge :
        ∑ w ∈ ({(D : ℤ), z₀ - 1} : Finset ℤ), max 0 (qZ w - Real.exp ε * qZ (w + 1)) ≤
          ∑ w ∈ supportInterval D, max 0 (qZ w - Real.exp ε * qZ (w + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_left 0 _
    have hne : (D : ℤ) ≠ z₀ - 1 := by omega
    have htop_out : (D : ℤ) + 1 ∉ supportInterval D := by rw [mem_supportInterval_iff]; omega
    rw [Finset.sum_pair hne] at hsum_ge
    have hfirst : max 0 (qZ (D : ℤ) - Real.exp ε * qZ ((D : ℤ) + 1)) = qZ (D : ℤ) := by
      dsimp only [qZ]
      rw [quantisedPmfReal_of_notMem htop_out, mul_zero, sub_zero]
      exact max_eq_right (hpos _ ((mem_supportInterval_iff D (D : ℤ)).mpr ⟨by omega, le_rfl⟩)).le
    rw [hfirst, max_eq_right hterm_pos.le] at hsum_ge
    have hdelta_top : quantisedDelta D p keySize = qZ (D : ℤ) := hdelta_eq.trans heq_end
    exact lt_of_lt_of_le (by linarith [hdelta_top]) (le_trans hsum_ge (le_max_right _ _))

/-- Counterexample showing that the strict one-sided ratio set in Eq. `\eqref{eq:epzQ}`,
`S = {ε : p^Q(z) / p^Q(z - 1) < exp ε, z ∈ [-D + 1, D]}`, has no least element (forming the open
ray `(log 4, ∞)` when `D = 1`, `γ = log 8`, `keySize = 11`), and that even interior points such
as `ε = log 5 ∈ S` fail `(ε, δ^Q)`-differential privacy because the reverse ratio
`p^Q(0) / p^Q(1) = 8` exceeds `exp (log 5) = 5`. -/
theorem strict_one_sided_quantisedEps_no_min_and_not_dp :
    let D : ℕ := 1
    let keySize : ℕ := 11
    let p : ℤ → ℝ := tableBuilderPmfReal (Real.log 8) 1
    let hp : IsIntervalPmf D p := isIntervalPmf_tableBuilderPmfReal (Real.log 8) 1
    let q : Bool → ℤ := fun b ↦ if b then 1 else 0
    let S : Set ℝ :=
      {ε : ℝ | ∀ z ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ),
        quantisedPmfReal D p keySize z / quantisedPmfReal D p keySize (z - 1) < Real.exp ε}
    (¬ ∃ ε₀ ∈ S, ∀ ε ∈ S, ε₀ ≤ ε) ∧
      Real.log 5 ∈ S ∧
      ¬ InformationTheory.IsApproxIndistinguishable (Real.log 5) (quantisedDelta D p keySize)
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by omega)) true).toMeasure
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by omega)) false).toMeasure := by
  dsimp only
  let p : ℤ → ℝ := tableBuilderPmfReal (Real.log 8) 1
  let hp : IsIntervalPmf 1 p := isIntervalPmf_tableBuilderPmfReal (Real.log 8) 1
  let q : Bool → ℤ := fun b ↦ if b then 1 else 0
  let S : Set ℝ :=
    {ε : ℝ | ∀ z ∈ Finset.Icc (-(1 : ℤ) + 1) (1 : ℤ),
      quantisedPmfReal 1 p 11 z / quantisedPmfReal 1 p 11 (z - 1) < Real.exp ε}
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
  have hmem_iff : ∀ ε : ℝ, ε ∈ S ↔ Real.log 4 < ε := by
    intro ε
    simp only [S, Set.mem_ofPred_eq, Finset.mem_Icc]
    constructor
    · intro h
      have h0 := h 0 ⟨by omega, by omega⟩
      rw [zero_sub, hq_zero, hq_neg1, show (8 / 11 : ℝ) / (2 / 11 : ℝ) = 4 by norm_num] at h0
      calc
        Real.log 4 < Real.log (Real.exp ε) := Real.log_lt_log (by norm_num) h0
        _ = ε := Real.log_exp ε
    · intro hε z hz
      have hcases : z = 0 ∨ z = 1 := by omega
      have hexp4 : (4 : ℝ) < Real.exp ε := by
        calc
          (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ < Real.exp ε := Real.exp_lt_exp.mpr hε
      rcases hcases with rfl | rfl
      · rw [zero_sub, hq_zero, hq_neg1]
        linarith
      · rw [show (1 : ℤ) - 1 = 0 by norm_num, hq_pos1, hq_zero]
        linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ε₀, hε₀, hmin⟩
    have hlt : Real.log 4 < ε₀ := (hmem_iff ε₀).mp hε₀
    have hmid_mem : (Real.log 4 + ε₀) / 2 ∈ S := (hmem_iff _).mpr (by linarith)
    have hle := hmin _ hmid_mem
    linarith
  · exact (hmem_iff (Real.log 5)).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  · intro hDP
    have hreal := (hDP.approxIndistinguishableReal (measurableSet_singleton (1 : ℤ))).1
    have hm1 :
        (additiveNoiseMechanism q (quantisedPMF 1 p 11 hp (by omega)) true).toMeasure.real
          {(1 : ℤ)} = 8 / 11 := by
      rw [measureReal_quantised_shift q 1 p 11 hp (by omega) true {(1 : ℤ)},
        hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [q, ↓reduceIte, Set.indicator_apply, Set.mem_singleton_iff]
      norm_num
      rw [hqcmf_zero, hqcmf_neg1]
      norm_num
    have hm2 :
        (additiveNoiseMechanism q (quantisedPMF 1 p 11 hp (by omega)) false).toMeasure.real
          {(1 : ℤ)} = 1 / 11 := by
      rw [measureReal_quantised_shift q 1 p 11 hp (by omega) false {(1 : ℤ)},
        hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [q, Bool.false_eq_true, ↓reduceIte, Set.indicator_apply, Set.mem_singleton_iff]
      norm_num
      rw [hqcmf_pos1, hqcmf_zero]
      norm_num
    rw [hm1, hm2, hdelta, Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hreal
    linarith

/-- Post-sampling `(ε^Q, δ^Q)`-differential privacy for non-negative clamped integer counting
mechanisms `nonnegCountingMechanism`. -/
theorem quantised_nonneg_mechanism_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℕ}
    {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ} (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize)
    (hD : 1 ≤ D) (hq : IsNatCountingQuery Adj q)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) :
    IsApproxDPMechanism Adj (nonnegCountingMechanism q (quantisedPMF D p keySize hp hK))
      (quantisedEpsSym D p keySize hD) (quantisedDelta D p keySize) :=
  IsApproxDPMechanism.map
    (fun _ _ h ↦ quantised_mechanism_dp hp hK hD hq.isCountingQuery hpos h) Int.toNat
    (measurable_of_countable _)

/-- Dataset-level `InformationTheory.IsDifferentiallyPrivate` guarantee on `Fin n → Record` under
`InformationTheory.AdjacentDatasets` for the post-sampling quantised additive noise mechanism. -/
theorem quantised_mechanism_isDifferentiallyPrivate {Record : Type*} {n : ℕ}
    {q : (Fin n → Record) → ℤ} {D : ℕ} {p : ℤ → ℝ} {keySize : ℕ}
    (hp : IsIntervalPmf D p) (hK : 1 ≤ keySize) (hD : 1 ≤ D)
    (hq : IsCountingQuery InformationTheory.AdjacentDatasets q)
    (hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) :
    InformationTheory.IsDifferentiallyPrivate
      (fun S ↦ (additiveNoiseMechanism q (quantisedPMF D p keySize hp hK) S).toMeasure)
      (quantisedEpsSym D p keySize hD) (quantisedDelta D p keySize) :=
  isDifferentiallyPrivate_toMeasure_of_isApproxDPMechanism
    (quantised_mechanism_dp hp hK hD hq hpos)

/-- Unconditional non-degenerate joint-hypothesis witness on `Fin 3 → Bool` (`D = 2`,
`γ = 1 / 2`, `keySize = 2 ^ 8`, `bigN = 251`, `w = 8`) with the record-count query
`q S = ↑(Finset.univ.filter (fun i ↦ S i = true)).card`, jointly witnessing full quantised
support, unit sensitivity, post-sampling `(ε^Q, δ^Q)`-differential privacy, exact tightness of
`quantisedDelta`, `cellKeyFromRecords` range preservation, and `cellKeyLookupSample` record-order
permutation invariance. -/
theorem quantised_mechanism_nondegenerate_witness :
    let D : ℕ := 2
    let γ : ℝ := (1 / 2 : ℝ)
    let keySize : ℕ := 2 ^ 8
    let bigN : ℕ := 251
    let w : ℕ := 8
    let p : ℤ → ℝ := tableBuilderPmfReal γ D
    let hp : IsIntervalPmf D p := isIntervalPmf_tableBuilderPmfReal γ D
    let Adj := InformationTheory.AdjacentDatasets (Z := Bool) (n := 3)
    let q : (Fin 3 → Bool) → ℤ :=
      fun S ↦ ((Finset.univ.filter (fun i ↦ S i = true)).card : ℤ)
    (∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z) ∧
      IsCountingQuery Adj q ∧
      (∃ S S' : Fin 3 → Bool, Adj S S' ∧ |q S - q S'| = 1) ∧
      0 < quantisedDelta D p keySize ∧
      IsApproxDPMechanism Adj
        (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by norm_num)))
        (quantisedEpsSym D p keySize (by norm_num)) (quantisedDelta D p keySize) ∧
      (∀ ε δ' : ℝ, quantisedEpsSym D p keySize (by norm_num) ≤ ε →
        IsApproxDPMechanism Adj
          (additiveNoiseMechanism q (quantisedPMF D p keySize hp (by norm_num))) ε δ' →
        quantisedDelta D p keySize ≤ δ') ∧
      (∀ rkeys : Fin 3 → Fin 4 → ℕ, cellKeyFromRecords bigN 3 rkeys < 2 ^ w) ∧
      (∀ (rkeys : Fin 3 → Fin 4 → ℕ) (e : Equiv.Perm (Fin 3)),
        cellKeyLookupSample D bigN 3 w p hp (by norm_num) (by norm_num)
          (fun i ↦ rkeys (e i)) =
          cellKeyLookupSample D bigN 3 w p hp (by norm_num) (by norm_num) rkeys) := by
  intro D γ keySize bigN w p hp Adj q
  have hpos : ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p keySize z := by
    intro z hz
    refine quantisedPmfReal_pos_of_inv_lt hp (by norm_num) ?_
    exact inv_lt_tableBuilderPmfReal_of_le (k := 2) (by dsimp only [γ]; norm_num)
      (by dsimp only [γ, D]; norm_num) (by dsimp only [D, keySize]; norm_num) z hz
  have hq : IsCountingQuery Adj q := (isNatCountingQuery_boolCount 3).isCountingQuery
  have hex : ∃ S S' : Fin 3 → Bool, Adj S S' ∧ |q S - q S'| = 1 := by
    let i₀ : Fin 3 := ⟨0, by decide⟩
    let S : Fin 3 → Bool := fun _ ↦ false
    let S' : Fin 3 → Bool := Function.update S i₀ true
    refine ⟨S, S', InformationTheory.adjacentDatasets_update S i₀ true, ?_⟩
    have hqS : q S = 0 := by dsimp only [q, S]; decide
    have hqS' : q S' = 1 := by dsimp only [q, S', S, i₀]; decide
    rw [hqS, hqS']
    norm_num
  have hdelta_pos : 0 < quantisedDelta D p keySize :=
    lt_of_lt_of_le (by dsimp only [keySize]; norm_num)
      (inv_keySize_le_quantisedDelta (by norm_num) hpos)
  refine ⟨hpos, hq, hex, hdelta_pos,
    quantised_mechanism_dp hp (by norm_num) (by norm_num) hq hpos, ?_, ?_, ?_⟩
  · intro ε δ' hε hdp
    exact quantised_mechanism_delta_tight hp (by norm_num) (by norm_num) hpos hε hex hdp
  · intro rkeys
    exact cellKeyFromRecords_lt_two_pow (by dsimp only [bigN]; norm_num)
      (by dsimp only [bigN, w]; norm_num)
  · intro rkeys e
    exact cellKeyLookupSample_perm D bigN 3 w p hp (by norm_num) (by norm_num) rkeys e

end PostSamplingDpTightnessAndMinimality

section LargeKeyAsymptotics

private lemma tendsto_quantisedPmfReal_pointwise {D : ℕ} (p : ℤ → ℝ) {z : ℤ}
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

private lemma tendsto_finset_sup'_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun K : ℕ ↦ s.sup' hs (fun i ↦ f i K)) atTop (nhds (s.sup' hs l)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun :
        (fun K : ℕ ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i K)) =
          fun K : ℕ ↦ f a K ⊔ t.sup' ht (fun i ↦ f i K) :=
      funext fun K ↦ Finset.sup'_cons ht (fun i ↦ f i K)
    rw [hfun, Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- As `keySize → ∞`, `quantisedEpsSym D p keySize hD` converges to the maximum adjacent log-mass
ratio `max_{z ∈ [-D+1, D]} |log (p z / p (z - 1))|` of the target distribution `p`. -/
theorem tendsto_quantisedEpsSym {D : ℕ} (hD : 1 ≤ D) {p : ℤ → ℝ}
    (hp_pos : ∀ z ∈ supportInterval D, 0 < p z) :
    Tendsto (fun K : ℕ ↦ quantisedEpsSym D p K hD) atTop
      (nhds ((Finset.Icc (-(D : ℤ) + 1) (D : ℤ)).sup'
        ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        (fun z ↦ |Real.log (p z / p (z - 1))|))) := by
  simp_rw [quantisedEpsSym_def]
  refine tendsto_finset_sup'_real _ _ fun z hz ↦ ?_
  have hz_bounds := Finset.mem_Icc.mp hz
  have hz_supp : z ∈ supportInterval D := (mem_supportInterval_iff D z).mpr ⟨by omega, hz_bounds.2⟩
  have hz1_supp : z - 1 ∈ supportInterval D :=
    (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
  have hp1_pos : 0 < p (z - 1) := hp_pos (z - 1) hz1_supp
  have hdiv_pos : 0 < p z / p (z - 1) := div_pos (hp_pos z hz_supp) hp1_pos
  have hdiv :
      Tendsto (fun K : ℕ ↦ quantisedPmfReal D p K z / quantisedPmfReal D p K (z - 1)) atTop
        (nhds (p z / p (z - 1))) :=
    (tendsto_quantisedPmfReal_pointwise p hz_supp).div
      (tendsto_quantisedPmfReal_pointwise p hz1_supp) hp1_pos.ne'
  exact continuous_abs.continuousAt.tendsto.comp
    ((Real.continuousAt_log hdiv_pos.ne').tendsto.comp hdiv)

/-- Exact maximum adjacent log-ratio of the optimal TableBuilder distribution with decay parameter
`optGamma ε D ι` equals `ε + ι * (2 * D - 1) < ε`. -/
theorem quantisedEpsSym_tableBuilder_optGamma_eq {ε ι : ℝ} {D : ℕ}
    (hε : 0 < ε) (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    let hD : 1 ≤ D := one_le_of_iota_bounds hε hι_neg hι_le
    let p : ℤ → ℝ := tableBuilderPmfReal (optGamma ε D ι) D
    (Finset.Icc (-(D : ℤ) + 1) (D : ℤ)).sup'
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      (fun z ↦ |Real.log (p z / p (z - 1))|) = ε + ι * (2 * (D : ℝ) - 1) := by
  intro hD p
  have hγ_pos : 0 < optGamma ε D ι := optGamma_pos hε hι_neg hι_le
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2D_sub : 0 < 2 * (D : ℝ) - 1 := by linarith
  have hC_pos : 0 < tableBuilderNormConst (optGamma ε D ι) D := tableBuilderNormConst_pos _ D
  have hratio : ∀ z ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ),
      |Real.log (p z / p (z - 1))| = optGamma ε D ι * |1 - 2 * (z : ℝ)| := by
    intro z hz
    have hz_bounds := Finset.mem_Icc.mp hz
    have hz_supp : z ∈ supportInterval D :=
      (mem_supportInterval_iff D z).mpr ⟨by omega, hz_bounds.2⟩
    have hz1_supp : z - 1 ∈ supportInterval D :=
      (mem_supportInterval_iff D (z - 1)).mpr ⟨by omega, by omega⟩
    dsimp only [p]
    rw [tableBuilderPmfReal_of_mem hz_supp, tableBuilderPmfReal_of_mem hz1_supp,
      mul_div_mul_left _ _ hC_pos.ne', ← Real.exp_sub, Real.log_exp]
    have hexp :
        -optGamma ε D ι * (z : ℝ) ^ 2 - -optGamma ε D ι * ((z - 1 : ℤ) : ℝ) ^ 2 =
          optGamma ε D ι * (1 - 2 * (z : ℝ)) := by
      push_cast
      ring
    rw [hexp, abs_mul, abs_of_pos hγ_pos]
  have hγ_prod : optGamma ε D ι * (2 * (D : ℝ) - 1) = ε + ι * (2 * (D : ℝ) - 1) := by
    rw [optGamma_def, add_mul, div_mul_cancel₀ _ h2D_sub.ne']
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz ↦ ?_
    rw [hratio z hz, ← hγ_prod]
    refine mul_le_mul_of_nonneg_left ?_ hγ_pos.le
    have hz_bounds := Finset.mem_Icc.mp hz
    have hz_lo : -(D : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz_bounds.1
    have hz_hi : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast hz_bounds.2
    rw [abs_le]
    constructor <;> linarith
  · have hD_mem : (D : ℤ) ∈ Finset.Icc (-(D : ℤ) + 1) (D : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hD_val : |Real.log (p (D : ℤ) / p ((D : ℤ) - 1))| = ε + ι * (2 * (D : ℝ) - 1) := by
      rw [hratio (D : ℤ) hD_mem, Int.cast_natCast,
        show 1 - 2 * (D : ℝ) = -(2 * (D : ℝ) - 1) by ring, abs_neg, abs_of_pos h2D_sub, hγ_prod]
    exact hD_val ▸ Finset.le_sup' (fun z ↦ |Real.log (p z / p (z - 1))|) hD_mem

/-- As `keySize → ∞`, `quantisedEpsSym` for the optimal TableBuilder distribution converges to
`ε + ι * (2 * D - 1) < ε`. -/
theorem tendsto_quantisedEpsSym_optGamma {ε ι : ℝ} {D : ℕ}
    (hε : 0 < ε) (hι_neg : 0 < -ι) (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) :
    let hD : 1 ≤ D := one_le_of_iota_bounds hε hι_neg hι_le
    Tendsto (fun K : ℕ ↦ quantisedEpsSym D (tableBuilderPmfReal (optGamma ε D ι) D) K hD)
      atTop (nhds (ε + ι * (2 * (D : ℝ) - 1))) := by
  intro hD
  rw [← quantisedEpsSym_tableBuilder_optGamma_eq hε hι_neg hι_le]
  exact tendsto_quantisedEpsSym hD fun _ hz ↦ tableBuilderPmfReal_pos_of_mem hz

/-- Eventual full support and `(ε, quantisedDelta D p K)`-differential privacy for the quantised
optimal TableBuilder mechanism as the cell-key space `K` grows sufficiently large. -/
theorem eventually_quantised_optGamma_dp {X : Type*} {Adj : X → X → Prop} {q : X → ℤ}
    {ε ι : ℝ} {D : ℕ} (hε : 0 < ε) (hι_neg : 0 < -ι)
    (hι_le : -ι ≤ 2 * ε / (4 * (D : ℝ) ^ 2 - 1)) (hq : IsCountingQuery Adj q) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ (K : ℕ) (hK : 1 ≤ K), K₀ ≤ K →
      (∀ z ∈ supportInterval D,
        0 < quantisedPmfReal D (tableBuilderPmfReal (optGamma ε D ι) D) K z) ∧
      IsApproxDPMechanism Adj
        (additiveNoiseMechanism q
          (quantisedPMF D (tableBuilderPmfReal (optGamma ε D ι) D) K
            (isIntervalPmf_tableBuilderPmfReal (optGamma ε D ι) D) hK))
        ε (quantisedDelta D (tableBuilderPmfReal (optGamma ε D ι) D) K) := by
  let hD : 1 ≤ D := one_le_of_iota_bounds hε hι_neg hι_le
  let p : ℤ → ℝ := tableBuilderPmfReal (optGamma ε D ι) D
  let hp : IsIntervalPmf D p := isIntervalPmf_tableBuilderPmfReal (optGamma ε D ι) D
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h2D_sub : 0 < 2 * (D : ℝ) - 1 := by linarith
  have hlim_lt : ε + ι * (2 * (D : ℝ) - 1) < ε := by nlinarith
  have hev_eps : ∀ᶠ K : ℕ in atTop, quantisedEpsSym D p K hD < ε :=
    (tendsto_quantisedEpsSym_optGamma hε hι_neg hι_le).eventually (gt_mem_nhds hlim_lt)
  have h_inv : Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hev_pos : ∀ᶠ K : ℕ in atTop,
      ∀ z ∈ supportInterval D, 0 < quantisedPmfReal D p K z := by
    rw [Finset.eventually_all]
    intro z hz
    have hpz_pos : 0 < p z := tableBuilderPmfReal_pos_of_mem hz
    filter_upwards [eventually_ge_atTop 1, h_inv.eventually (gt_mem_nhds hpz_pos)] with K hK hinv
    exact quantisedPmfReal_pos_of_inv_lt hp hK hinv
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 1).and (hev_eps.and hev_pos))
  refine ⟨K₀, (hK₀ K₀ le_rfl).1, fun K hK hK_ge ↦ ?_⟩
  obtain ⟨_, hK_eps, hK_pos⟩ := hK₀ K hK_ge
  refine ⟨hK_pos, ?_⟩
  intro x x' hadj
  exact quantised_mechanism_dp_of_le hp hK hD hq hK_pos hK_eps.le hadj

end LargeKeyAsymptotics

end Papers.arxiv_2303_13771
