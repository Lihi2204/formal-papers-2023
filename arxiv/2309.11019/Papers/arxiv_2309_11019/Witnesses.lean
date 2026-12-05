module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11019.Defs
import Papers.arxiv_2309_11019.SidonBounds
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses for `arxiv-2309.11019`

This module provides unconditional, non-degenerate (`n ≥ 4`, `k ≥ 2`, `d ≥ 2`, non-constant)
joint-hypothesis non-vacuity witnesses for the core definitions and headline theorems of
arXiv:2309.11019, ensuring that no definition, source class, or theorem hypothesis is vacuous.

## Main results

* `uniform_mem_binaryPolySources`: `U_n ∈ BinaryPolySources n d k` whenever `1 ≤ d` and `k ≤ n`.
* `witness_nondegenerate_quadratic_nobf_source`: explicit non-degenerate degree-`2` polynomial
  NOBF source on `BitString 6` (`minEntropy = 3`) that is simultaneously a binary polynomial
  source, a binary variety source, and supported on a Sidon set.
* `witness_nondegenerate_sumset_source`: explicit non-degenerate `(2, 2)` sumset source on
  `BitString 4`.
* `witness_nondegenerate_extractor_and_disperser`: explicit non-degenerate seedless extractor and
  disperser on `BitString 4`.
* `witness_lemma412_joint_hypotheses`: concrete non-degenerate parameters (`n = 128, d = 2, g = 4,
  r = 12, k = 124`) jointly satisfying all hypotheses of Lemma 4.13 with a nonempty source class.
* `witness_lem46_joint_hypotheses`: concrete non-degenerate parameters (`n = 128, d = 2, k = 64,
  m = 20, ε = 1 / 4`) jointly satisfying all hypotheses of Lemma 4.6 with a nonempty source class.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped Finset

/-- The uniform distribution `U_n` is a degree-`d` binary polynomial source of min-entropy `n`
for every `d ≥ 1`, and hence lies in `BinaryPolySources n d k` whenever `k ≤ n`. -/
theorem uniform_mem_binaryPolySources {n d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : k ≤ (n : ℝ)) :
    PMF.uniformOfFintype (BitString n) ∈ BinaryPolySources n d k := by
  refine ⟨⟨n, fun i ↦ MvPolynomial.X i, fun i ↦ ?_, ?_⟩, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · have heval : evalPolyMap (fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) =
        id := by
      funext v i; simp [evalPolyMap_apply]
    rw [heval, PMF.map_id]
    ext y
    rw [PMF.map_apply, tsum_eq_single ((zmod2EquivBitString n) y)]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_congr (zmod2EquivBitString n).toEquiv]
    · intro x hx
      have hne : y ≠ (zmod2EquivBitString n).symm x := by
        intro h
        exact hx ((zmod2EquivBitString n).symm.injective (by simpa using h.symm))
      rw [ite_eq_right hne]
  · rw [minEntropy_uniformOfFintype, BitString.card, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact hk

/-- Unconditional non-degenerate witness (`n = 6, d = 2, k = 3`): there exists a degree-`2`
polynomial NOBF source `X` on `BitString 6` which is simultaneously a degree-`2` binary polynomial
source, a degree-`2` binary variety source, has `minEntropy X = 3`, and whose support is a Sidon
set containing no nontrivial sumset. -/
theorem witness_nondegenerate_quadratic_nobf_source :
    ∃ X : PMF (BitString 6),
      IsBinaryPolyNOBFSource 2 3 X ∧
      IsBinaryPolySource 2 X ∧
      IsBinaryVarietySource 2 X ∧
      minEntropy X = 3 ∧
      X ∈ BinaryPolySources 6 2 3 ∧
      IsBinarySidon X.support := by
  obtain ⟨X, S, hS, hnobf, hmin, hXeq, hsidon⟩ := claim_2_poly_sidon_set (t := 3) (by norm_num)
  have hpv := claim_binary_poly_nobf_is_poly_and_variety_source (by norm_num) hnobf
  have hmin' : minEntropy X = 3 := by simpa using hmin
  have hsupp : X.support = (S : Set (BitString 6)) := by
    ext x
    simp [hXeq, PMF.mem_support_iff, PMF.uniformOfFinset_apply]
  exact ⟨X, hnobf, hpv.1, hpv.2, hmin', ⟨hpv.1, hmin'.ge⟩, hsupp ▸ hsidon⟩

private theorem le_minEntropy_map_uniform_of_inj {m n : ℕ}
    (f : BitString m → BitString n) (hf : Function.Injective f) :
    (m : ℝ) ≤ minEntropy ((PMF.uniformOfFintype (BitString m)).map f) := by
  classical
  rw [le_minEntropy_iff]
  intro x
  have hle : ((PMF.uniformOfFintype (BitString m)).map f) x ≤
      (Fintype.card (BitString m) : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hx : ∃ a₀, x = f a₀
    · obtain ⟨a₀, rfl⟩ := hx
      rw [Finset.sum_eq_single a₀]
      · simp [PMF.uniformOfFintype_apply]
      · intro a _ hne
        exact ite_eq_right fun heq ↦ hne (hf heq.symm)
      · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
    · push Not at hx
      refine (Finset.sum_eq_zero fun a _ ↦ ite_eq_right (hx a)).trans_le zero_le
  calc (((PMF.uniformOfFintype (BitString m)).map f) x).toReal
      ≤ ((Fintype.card (BitString m) : ENNReal)⁻¹).toReal :=
        ENNReal.toReal_mono (by simp) hle
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, BitString.card, Nat.cast_pow,
          Nat.cast_ofNat, Real.rpow_neg two_pos.le, Real.rpow_natCast]

/-- Unconditional non-degenerate witness (`n = 4, k = 2`): there exists a `(2, 2)` sumset source
`X = A + B` on `BitString 4` belonging to `SumsetSources 4 2`. -/
theorem witness_nondegenerate_sumset_source :
    ∃ X : PMF (BitString 4), IsSumsetSource 2 2 X ∧ X ∈ SumsetSources 4 2 := by
  let embA : BitString 2 → BitString 4 := fun a i ↦
    if h : i.1 < 2 then a ⟨i.1, h⟩ else false
  let embB : BitString 2 → BitString 4 := fun b i ↦
    if h : 2 ≤ i.1 then b ⟨i.1 - 2, by omega⟩ else false
  have hinjA : Function.Injective embA := by
    intro a₁ a₂ h
    funext j
    have hj := congrFun h ⟨j.1, by omega⟩
    dsimp only [embA] at hj
    rw [dite_eq_left j.2, dite_eq_left j.2] at hj
    exact hj
  have hinjB : Function.Injective embB := by
    intro b₁ b₂ h
    funext j
    have hj := congrFun h ⟨j.1 + 2, by omega⟩
    dsimp only [embB] at hj
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hj
    simpa using hj
  let A : PMF (BitString 4) := (PMF.uniformOfFintype (BitString 2)).map embA
  let B : PMF (BitString 4) := (PMF.uniformOfFintype (BitString 2)).map embB
  have hA : (2 : ℝ) ≤ minEntropy A := by
    simpa using le_minEntropy_map_uniform_of_inj embA hinjA
  have hB : (2 : ℝ) ≤ minEntropy B := by
    simpa using le_minEntropy_map_uniform_of_inj embB hinjB
  exact ⟨A.bind fun a ↦ B.map fun b ↦ a + b, ⟨A, B, hA, hB, rfl⟩, ⟨A, B, hA, hB, rfl⟩⟩

/-- Unconditional non-degenerate witness (`n = 4, m = 2`): prefix projection is a `0`-extractor
and coordinate-`0` projection is a disperser for `{U_4}`. -/
theorem witness_nondegenerate_extractor_and_disperser :
    let ext : BitString 4 → BitString 2 := fun x i ↦ x (Fin.castLE (by omega) i)
    let disp : BitString 4 → Bool := fun x ↦ x 0
    IsSeedlessExtractor ext {PMF.uniformOfFintype (BitString 4)} 0 ∧
    IsDisperser disp {PMF.uniformOfFintype (BitString 4)} := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [Set.mem_singleton_iff] at hX
    subst hX
    have hmap : (PMF.uniformOfFintype (BitString 4)).map
          (fun x i ↦ x (Fin.castLE (by omega : 2 ≤ 4) i)) =
        PMF.uniformOfFintype (BitString 2) :=
      Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding
        ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
    rw [hmap, dist_self]
  · intro X hX
    rw [Set.mem_singleton_iff] at hX
    subst hX
    ext b
    simp only [Set.mem_univ, iff_true, PMF.mem_support_map_iff]
    exact ⟨fun _ ↦ b, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

/-- Unconditional joint-hypothesis non-vacuity witness for **Lemma 4.13** (`n = 128, d = 2, g = 4,
r = 12, k = 124`): all numerical hypotheses hold simultaneously and `BinaryPolySources 128 2 124`
is nonempty. -/
theorem witness_lemma412_joint_hypotheses :
    let d : ℕ := 2
    let g : ℕ := 4
    let r : ℕ := 12
    let n : ℕ := 128
    let k : ℝ := 124
    g + (8 * r + 24) ≤ n ∧
    (n : ℝ) - g ≤ k ∧
    4 * (d : ℝ) + Real.logb 2 ((g : ℝ) + 1) ≤ (r : ℝ) ∧
    (BinaryPolySources n d k).Nonempty := by
  refine ⟨by norm_num, by norm_num, ?_,
    ⟨PMF.uniformOfFintype (BitString 128),
      uniform_mem_binaryPolySources (by norm_num) (by norm_num)⟩⟩
  have hlog5 : Real.logb 2 ((4 : ℝ) + 1) ≤ 4 := by
    have h5 : (4 : ℝ) + 1 ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h5
    rwa [Real.logb_rpow two_pos (by norm_num)] at h
  push_cast
  linarith

/-- Unconditional joint-hypothesis non-vacuity witness for **Lemma 4.6** (`n = 128, d = 2, k = 64,
m = 20, ε = 1 / 4`): all numerical hypotheses hold simultaneously and `BinaryPolySources 128 2 64`
is nonempty. -/
theorem witness_lem46_joint_hypotheses :
    let n : ℕ := 128
    let d : ℕ := 2
    let k : ℕ := 64
    let m : ℕ := 20
    let ε : ℝ := 1 / 4
    0 < ε ∧ ε ≤ 1 ∧
    24 * d ≤ k ∧
    2 * Real.logb 2 (max n 1 : ℕ) + 4 * Real.logb 2 ε⁻¹ + 12 ≤ (k : ℝ) ∧
    (m : ℝ) ≤ (k : ℝ) - 2 * Real.logb 2 ε⁻¹ - 5 ∧
    (BinaryPolySources n d (k : ℝ)).Nonempty := by
  have hlog128 : Real.logb 2 ((max 128 1 : ℕ) : ℝ) = 7 := by
    rw [show ((max 128 1 : ℕ) : ℝ) = (2 : ℝ) ^ (7 : ℝ) by norm_num,
      Real.logb_rpow two_pos (by norm_num)]
  have hlog4 : Real.logb 2 ((1 / 4 : ℝ)⁻¹) = 2 := by
    rw [show ((1 / 4 : ℝ)⁻¹) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow two_pos (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith,
    ⟨PMF.uniformOfFintype (BitString 128),
      uniform_mem_binaryPolySources (by norm_num) (by norm_num)⟩⟩

end Papers.arxiv_2309_11019
