module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "An
   Implementation of the Optimal Scheme for Energy Efficient Bus Encoding", arXiv:2303.06409
   (v1), https://arxiv.org/abs/2303.06409. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# General Framework and Minimum Achievable Average Distance for Bus Encoding

This module formalizes Section II (`sec:preliminary`) of Valentini and Chiani
(`arXiv:2303.06409v1`):
- Differential line-encoding framework (`subsec:GenFrame`, `eq:DGenFrame`): invertible encoders
  $f(\cdot; \mathbf{x}_{j-1}) : \{0,1\}^k \to \{0,1\}^n$ and average Hamming transition
  distance $D = \mathbb{E}[d_\mathrm{H}(\mathbf{x}_j, \mathbf{x}_{j-1})]$.
- Uncoded distance distribution `eq:PdistGivenk` and uncoded average distance
  $D_\mathrm{unc}(k) = k / 2$.
- Minimum achievable average distance `eq:Dopt` (`subsec:Bound`), exact optimality lower bound
  over all invertible encoders, equality characterization via lowest-weight transition codebooks,
  redundancy monotonicity, and the bound $2 d_{\max}(k, b) \le k + b$ for $b > 0$.
- Canonical binary-to-integer equivalence `(Fin k → ZMod 2) ≃ Fin (2 ^ k)`.

## Source correspondence

- `eq:DGenFrame`, `subsec:GenFrame` (`arxiv2024.tex:139-160`): `IsInvertibleBusEncoder`,
  `avgHammingDist`, `jointAvgHammingDist`, `uniformAvgHammingDist`, `diffCodebook`.
- `eq:PdistGivenk`, `D_unc` (`arxiv2024.tex:163-173`): `uncodedEncoder`, `uncodedDistProb`,
  `uncodedDistProb_eq`, `avgHammingDist_uncodedEncoder`.
- `eq:Dopt`, `subsec:Bound` (`arxiv2024.tex:177-220`): `dMax`, `dOpt`,
  `avgWeight_eq_dOpt_of_isWeightOptimal`, `dOpt_le_avgWeight_of_card_eq`,
  `dOpt_le_avgHammingDist`, `avgHammingDist_eq_dOpt_iff`, `two_mul_dMax_le_of_pos`.

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2303_06409

open TauCeti

private lemma zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma zmod2_neg_eq {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  funext fun i ↦ CharTwo.neg_eq (x i)

section Framework

/-- A state-dependent bus encoder `f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)`
is invertible given the previous bus state `xPrev` when `u ↦ f u xPrev` is injective for every
`xPrev`. -/
def IsInvertibleBusEncoder {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ xPrev : Fin n → ZMod 2, Function.Injective (fun u ↦ f u xPrev)

/-- Definitional expansion of `IsInvertibleBusEncoder`. -/
theorem isInvertibleBusEncoder_def {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsInvertibleBusEncoder f =
      ∀ xPrev : Fin n → ZMod 2, Function.Injective (fun u ↦ f u xPrev) := by rfl

/-- Characterization of `IsInvertibleBusEncoder` by pointwise injectivity. -/
@[simp]
theorem isInvertibleBusEncoder_iff {k n : ℕ}
    {f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)} :
    IsInvertibleBusEncoder f ↔
      ∀ xPrev : Fin n → ZMod 2, Function.Injective (fun u ↦ f u xPrev) := by rfl

/-- An encoder is invertible given the previous codeword `xPrev` if and only if there exists a
line decoder `h` recovering `u` from `(f u xPrev, xPrev)`. -/
theorem isInvertibleBusEncoder_iff_exists_decoder {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsInvertibleBusEncoder f ↔
      ∃ h : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin k → ZMod 2),
        ∀ u xPrev, h (f u xPrev) xPrev = u := by
  classical
  constructor
  · intro hf
    refine ⟨fun x xPrev ↦ if h : ∃ u, f u xPrev = x then h.choose else 0, fun u xPrev ↦ ?_⟩
    dsimp only
    split_ifs with h
    · exact hf xPrev h.choose_spec
    · exact absurd ⟨u, rfl⟩ h
  · rintro ⟨h, hh⟩ xPrev u₁ u₂ heq
    have h1 : h (f u₁ xPrev) xPrev = u₁ := hh u₁ xPrev
    have h2 : h (f u₂ xPrev) xPrev = u₂ := hh u₂ xPrev
    change f u₁ xPrev = f u₂ xPrev at heq
    rw [heq] at h1
    exact h1.symm.trans h2

/-- Differential codeword set `{f u xPrev + xPrev | u}` for a fixed previous bus state `xPrev`.
Over `ZMod 2`, `x - xPrev = x + xPrev`. -/
def diffCodebook {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (xPrev : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.image (fun u ↦ f u xPrev + xPrev)

/-- Definitional expansion of `diffCodebook`. -/
theorem diffCodebook_def {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (xPrev : Fin n → ZMod 2) :
    diffCodebook f xPrev = Finset.univ.image (fun u ↦ f u xPrev + xPrev) := by rfl

/-- Membership in `diffCodebook f xPrev`. -/
@[simp]
theorem mem_diffCodebook {k n : ℕ}
    {f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {xPrev d : Fin n → ZMod 2} :
    d ∈ diffCodebook f xPrev ↔ ∃ u : Fin k → ZMod 2, f u xPrev + xPrev = d := by
  simp [diffCodebook]

/-- In `Fin n → ZMod 2`, `hammingDist x y` equals `hammingNorm (x + y)` (bitwise XOR weight). -/
theorem hammingDist_eq_hammingNorm_add {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm_sub, sub_eq_add_neg, zmod2_neg_eq]

/-- An invertible encoder yields a differential codebook of cardinality `2 ^ k` for every
`xPrev`. -/
theorem card_diffCodebook {k n : ℕ}
    {f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) (xPrev : Fin n → ZMod 2) :
    (diffCodebook f xPrev).card = 2 ^ k := by
  rw [diffCodebook_def, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro u₁ u₂ h
    exact hf xPrev (add_right_cancel h)

/-- Average Hamming transition distance for a fixed previous bus state `xPrev`, averaging over a
uniform source `u ∈ (Fin k → ZMod 2)`. -/
noncomputable def avgHammingDist {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (xPrev : Fin n → ZMod 2) : ℝ :=
  (∑ u : Fin k → ZMod 2, (hammingDist (f u xPrev) xPrev : ℝ)) / (2 ^ k : ℝ)

/-- Definitional expansion of `avgHammingDist`. -/
theorem avgHammingDist_def {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (xPrev : Fin n → ZMod 2) :
    avgHammingDist f xPrev =
      (∑ u : Fin k → ZMod 2, (hammingDist (f u xPrev) xPrev : ℝ)) / (2 ^ k : ℝ) := by rfl

/-- Average Hamming transition distance expressed via the differential word weights
`hammingNorm (f u xPrev + xPrev)`. -/
theorem avgHammingDist_eq_sum_hammingNorm_add {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (xPrev : Fin n → ZMod 2) :
    avgHammingDist f xPrev =
      (∑ u : Fin k → ZMod 2, (hammingNorm (f u xPrev + xPrev) : ℝ)) / (2 ^ k : ℝ) := by
  simp only [avgHammingDist_def, hammingDist_eq_hammingNorm_add]

/-- For an invertible encoder, `avgHammingDist f xPrev` equals the average Hamming weight of its
differential codebook `diffCodebook f xPrev`. -/
theorem avgHammingDist_eq_sum_diffCodebook {k n : ℕ}
    {f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) (xPrev : Fin n → ZMod 2) :
    avgHammingDist f xPrev =
      (∑ d ∈ diffCodebook f xPrev, (hammingNorm d : ℝ)) / (2 ^ k : ℝ) := by
  rw [avgHammingDist_eq_sum_hammingNorm_add, diffCodebook_def, Finset.sum_image]
  intro u₁ _ u₂ _ h
  exact hf xPrev (add_right_cancel h)

/-- Average Hamming transition distance under an arbitrary probability distribution `w` on the
previous bus word `xPrev` independent of the uniform source `u`. -/
noncomputable def jointAvgHammingDist {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (w : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ xPrev : Fin n → ZMod 2, w xPrev * avgHammingDist f xPrev

/-- Definitional expansion of `jointAvgHammingDist`. -/
theorem jointAvgHammingDist_def {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (w : (Fin n → ZMod 2) → ℝ) :
    jointAvgHammingDist f w =
      ∑ xPrev : Fin n → ZMod 2, w xPrev * avgHammingDist f xPrev := by rfl

/-- Average Hamming transition distance under the uniform distribution on `(u, xPrev)`. -/
noncomputable def uniformAvgHammingDist {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) : ℝ :=
  (∑ xPrev : Fin n → ZMod 2, avgHammingDist f xPrev) / (2 ^ n : ℝ)

/-- Definitional expansion of `uniformAvgHammingDist`. -/
theorem uniformAvgHammingDist_def {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    uniformAvgHammingDist f =
      (∑ xPrev : Fin n → ZMod 2, avgHammingDist f xPrev) / (2 ^ n : ℝ) := by rfl

/-- `uniformAvgHammingDist` is `jointAvgHammingDist` for the uniform distribution `2 ^ (-n)`. -/
theorem uniformAvgHammingDist_eq_joint {k n : ℕ}
    (f : (Fin k → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    uniformAvgHammingDist f = jointAvgHammingDist f (fun _ ↦ (2 ^ n : ℝ)⁻¹) := by
  simp [uniformAvgHammingDist_def, jointAvgHammingDist_def, ← Finset.mul_sum, div_eq_mul_inv,
    mul_comm]

end Framework

section Uncoded

/-- Uncoded bus transmission (`b = 0`): `uncodedEncoder k u _ = u`. -/
def uncodedEncoder (k : ℕ) (u _ : Fin k → ZMod 2) : Fin k → ZMod 2 := u

/-- Unfolding lemma for `uncodedEncoder`. -/
@[simp]
theorem uncodedEncoder_apply (k : ℕ) (u xPrev : Fin k → ZMod 2) :
    uncodedEncoder k u xPrev = u := by rfl

/-- The uncoded encoder is trivially invertible. -/
theorem isInvertibleBusEncoder_uncodedEncoder (k : ℕ) :
    IsInvertibleBusEncoder (uncodedEncoder k) := fun _ _ _ h ↦ h

/-- Probability `p(d) = choose(k, d) / 2^k` that two independent uniform binary `k`-tuples are at
Hamming distance `d` (`eq:PdistGivenk`). -/
noncomputable def uncodedDistProb (k d : ℕ) : ℝ := (k.choose d : ℝ) / (2 ^ k : ℝ)

/-- Definitional expansion of `uncodedDistProb`. -/
theorem uncodedDistProb_def (k d : ℕ) :
    uncodedDistProb k d = (k.choose d : ℝ) / (2 ^ k : ℝ) := by rfl

/-- Uncoded average Hamming distance `D_unc(k) = k / 2`. -/
noncomputable def dUnc (k : ℕ) : ℝ := (k : ℝ) / 2

/-- Definitional expansion of `dUnc`. -/
theorem dUnc_def (k : ℕ) : dUnc k = (k : ℝ) / 2 := by rfl

/-- For any fixed `xPrev : Fin k → ZMod 2`, the number of `u` at Hamming distance `d` from `xPrev`
is `k.choose d`. -/
theorem card_filter_hammingDist_eq (k d : ℕ) (xPrev : Fin k → ZMod 2) :
    (Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d)).card = k.choose d := by
  have hbij :
      Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d) =
        (weightShell (Fin k) (ZMod 2) d).image (fun v ↦ v + xPrev) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_weightShell,
      hammingDist_eq_hammingNorm_add]
    constructor
    · intro h
      refine ⟨u + xPrev, h, ?_⟩
      rw [add_assoc, zmod2_add_self, add_zero]
    · rintro ⟨v, hv, rfl⟩
      rw [add_assoc, zmod2_add_self, add_zero]
      exact hv
  rw [hbij, Finset.card_image_of_injective _ (add_left_injective xPrev), card_weightShell]
  simp [Fintype.card_fin, ZMod.card]

/-- Proof of `eq:PdistGivenk`: for fixed `xPrev`, the empirical fraction of `u` at Hamming distance
`d` is `uncodedDistProb k d`. -/
theorem uncodedDistProb_eq (k d : ℕ) (xPrev : Fin k → ZMod 2) :
    ((Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d)).card : ℝ) /
        (2 ^ k : ℝ) = uncodedDistProb k d := by
  rw [card_filter_hammingDist_eq, uncodedDistProb_def]

/-- Proof of `eq:PdistGivenk` over all uniform pairs `(u, xPrev)`. -/
theorem uncodedDistProb_eq_uniform_pairs (k d : ℕ) :
    ((Finset.univ.filter
        (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦
          hammingDist p.1 p.2 = d)).card : ℝ) / (2 ^ (2 * k) : ℝ) = uncodedDistProb k d := by
  have hcard :
      (Finset.univ.filter
          (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦ hammingDist p.1 p.2 = d)).card =
        2 ^ k * k.choose d := by
    let S : Finset ((_ : Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
      (Finset.univ : Finset (Fin k → ZMod 2)).sigma
        (fun xPrev ↦ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d))
    let f : ((_ : Fin k → ZMod 2) × (Fin k → ZMod 2)) ↪
        (Fin k → ZMod 2) × (Fin k → ZMod 2) :=
      ⟨fun p ↦ (p.2, p.1), fun a b h ↦ by
        rcases a with ⟨a1, a2⟩
        rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at h
        cases h.1; cases h.2; rfl⟩
    have hfilt :
        Finset.univ.filter
            (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) ↦ hammingDist p.1 p.2 = d) =
          S.map f := by
      ext ⟨u, xPrev⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        S, f]
      constructor
      · intro h
        exact ⟨⟨xPrev, u⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, hb, heq⟩
        have hba : (b, a) = (u, xPrev) := heq
        cases hba
        exact hb
    rw [hfilt, Finset.card_map, Finset.card_sigma]
    simp only [card_filter_hammingDist_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, smul_eq_mul]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show 2 * k = k + k by omega, pow_add]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [uncodedDistProb_def]
  field_simp

/-- Combinatorial identity `2 * ∑ d ≤ k, choose(k, d) * d = k * 2^k`. -/
theorem two_mul_sum_choose_mul (k : ℕ) :
    2 * ∑ d ∈ Finset.range (k + 1), k.choose d * d = k * 2 ^ k := by
  have hsymm :
      ∑ d ∈ Finset.range (k + 1), k.choose d * d =
        ∑ d ∈ Finset.range (k + 1), k.choose d * (k - d) := by
    rw [← Finset.sum_range_reflect (fun d ↦ k.choose d * d) (k + 1)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_symm hdk]
  have hadd :
      2 * ∑ d ∈ Finset.range (k + 1), k.choose d * d =
        ∑ d ∈ Finset.range (k + 1), (k.choose d * d + k.choose d * (k - d)) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hsymm]
    rw [← Finset.sum_add_distrib]
  rw [hadd]
  have hsum :
      ∑ d ∈ Finset.range (k + 1), (k.choose d * d + k.choose d * (k - d)) =
        ∑ d ∈ Finset.range (k + 1), k.choose d * k := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [← mul_add, Nat.add_sub_cancel' hdk]
  rw [hsum, ← Finset.sum_mul, Nat.sum_range_choose, mul_comm]

/-- Uncoded average Hamming distance formula (`eq:DGenFrame` & `D_unc(k)`):
`∑ d=0..k d * p(d) = k / 2`. -/
theorem sum_uncodedDistProb_mul_eq (k : ℕ) :
    ∑ d ∈ Finset.range (k + 1), (d : ℝ) * uncodedDistProb k d = dUnc k := by
  simp only [uncodedDistProb_def, dUnc_def, mul_div_assoc', ← Finset.sum_div]
  have hnat :
      ∑ d ∈ Finset.range (k + 1), (d : ℝ) * (k.choose d : ℝ) = (k : ℝ) * (2 : ℝ) ^ k / 2 := by
    have h := congrArg (fun m : ℕ ↦ (m : ℝ)) (two_mul_sum_choose_mul k)
    push_cast at h
    have h' : ∑ d ∈ Finset.range (k + 1), (d : ℝ) * (k.choose d : ℝ) =
        ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * (d : ℝ) :=
      Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    linarith
  rw [hnat]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- The uncoded encoder has average Hamming transition distance `dUnc k = k / 2` for every
previous word `xPrev`. -/
theorem avgHammingDist_uncodedEncoder (k : ℕ) (xPrev : Fin k → ZMod 2) :
    avgHammingDist (uncodedEncoder k) xPrev = dUnc k := by
  rw [avgHammingDist_def]
  have hpart :
      ∑ u : Fin k → ZMod 2, (hammingDist u xPrev : ℝ) =
        ∑ d ∈ Finset.range (k + 1),
          (d : ℝ) * ((Finset.univ.filter
            (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d)).card : ℝ) := by
    have hfib :
        ∑ d ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d),
              (hammingDist u xPrev : ℝ) =
          ∑ u : Fin k → ZMod 2, (hammingDist u xPrev : ℝ) :=
      Finset.sum_fiberwise_of_maps_to (fun u _ ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := xPrev)) _
    rw [← hfib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst :
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d),
            (hammingDist u xPrev : ℝ) =
          ∑ _ ∈ Finset.univ.filter (fun u : Fin k → ZMod 2 ↦ hammingDist u xPrev = d),
            (d : ℝ) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [uncodedEncoder_apply]
  rw [hpart]
  simp only [card_filter_hammingDist_eq]
  have hsum := sum_uncodedDistProb_mul_eq k
  simp only [uncodedDistProb_def, mul_div_assoc', ← Finset.sum_div] at hsum
  exact hsum

/-- Under any distribution `w` on `xPrev`, the uncoded encoder has average Hamming distance
`dUnc k = k / 2`. -/
theorem jointAvgHammingDist_uncodedEncoder (k : ℕ) {w : (Fin k → ZMod 2) → ℝ}
    (hw_sum : ∑ x, w x = 1) :
    jointAvgHammingDist (uncodedEncoder k) w = dUnc k := by
  rw [jointAvgHammingDist_def]
  simp_rw [avgHammingDist_uncodedEncoder]
  rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Under a uniform distribution on `(u, xPrev)`, the uncoded encoder has average Hamming
distance `dUnc k = k / 2`. -/
theorem uniformAvgHammingDist_uncodedEncoder (k : ℕ) :
    uniformAvgHammingDist (uncodedEncoder k) = dUnc k := by
  rw [uniformAvgHammingDist_eq_joint]
  refine jointAvgHammingDist_uncodedEncoder k ?_
  simp [Finset.sum_const, Fintype.card_fin, ZMod.card]

end Uncoded

section OptimalBound

/-- Existence of a radius `d` whose binary Hamming ball in length `k + b` covers at least `2 ^ k`
words (witnessed by `d = k + b`). -/
theorem exists_two_pow_le_hammingBallVolume (k b : ℕ) :
    ∃ d : ℕ, 2 ^ k ≤ hammingBallVolume 2 (k + b) d := by
  refine ⟨k + b, ?_⟩
  rw [hammingBallVolume_self (by decide)]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b)

/-- Minimum integer `d_max(k, b)` such that `∑ i=0..d_max, choose(k+b, i) ≥ 2^k`
(`subsec:Bound`). -/
noncomputable def dMax (k b : ℕ) : ℕ :=
  Nat.find (exists_two_pow_le_hammingBallVolume k b)

/-- Defining bound for `dMax`: `2 ^ k ≤ hammingBallVolume 2 (k + b) (dMax k b)`. -/
theorem dMax_spec (k b : ℕ) :
    2 ^ k ≤ hammingBallVolume 2 (k + b) (dMax k b) :=
  Nat.find_spec (exists_two_pow_le_hammingBallVolume k b)

/-- Minimality of `dMax`: for `d < dMax k b`, `hammingBallVolume 2 (k + b) d < 2 ^ k`. -/
theorem dMax_min {k b d : ℕ} (hd : d < dMax k b) :
    hammingBallVolume 2 (k + b) d < 2 ^ k :=
  Nat.lt_of_not_ge (Nat.find_min (exists_two_pow_le_hammingBallVolume k b) hd)

/-- Equivalence characterization `dMax k b ≤ d ↔ 2 ^ k ≤ hammingBallVolume 2 (k + b) d`. -/
theorem dMax_le_iff {k b d : ℕ} :
    dMax k b ≤ d ↔ 2 ^ k ≤ hammingBallVolume 2 (k + b) d :=
  ⟨fun hd ↦ (dMax_spec k b).trans (by
    rw [hammingBallVolume_def, hammingBallVolume_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hd 1))),
   fun hd ↦ Nat.find_le hd⟩

/-- Exact characterization `dMax k b = d` from the two bounding inequalities. -/
theorem dMax_eq_iff {k b d : ℕ} :
    dMax k b = d ↔
      2 ^ k ≤ hammingBallVolume 2 (k + b) d ∧
        (d = 0 ∨ hammingBallVolume 2 (k + b) (d - 1) < 2 ^ k) := by
  constructor
  · rintro rfl
    refine ⟨dMax_spec k b, ?_⟩
    rcases Nat.eq_zero_or_pos (dMax k b) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (dMax_min (Nat.sub_lt hpos zero_lt_one))
  · rintro ⟨hle, h0 | hlt⟩
    · subst h0
      exact Nat.eq_zero_of_le_zero (dMax_le_iff.mpr hle)
    · refine le_antisymm (dMax_le_iff.mpr hle) ?_
      by_contra! hlt'
      have hle' : dMax k b ≤ d - 1 := Nat.le_sub_one_of_lt hlt'
      exact absurd (dMax_le_iff.mp hle') (Nat.not_le_of_lt hlt)

/-- Upper bound `dMax k b ≤ k + b`. -/
theorem dMax_le_add (k b : ℕ) : dMax k b ≤ k + b :=
  dMax_le_iff.mpr (by
    rw [hammingBallVolume_self (by decide)]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right k b))

/-- At `k = 0`, `dMax 0 b = 0`. -/
@[simp]
theorem dMax_zero_left (b : ℕ) : dMax 0 b = 0 :=
  dMax_eq_iff.mpr ⟨by simp [hammingBallVolume_zero_right], Or.inl rfl⟩

/-- At `b = 0`, `dMax k 0 = k`. -/
@[simp]
theorem dMax_zero_right (k : ℕ) : dMax k 0 = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact dMax_zero_left 0
  · refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
    · rw [add_zero, hammingBallVolume_self (by decide : 1 ≤ 2)]
    · have h := (hammingBallVolume_succ 2 k (k - 1)).symm
      rw [Nat.sub_add_cancel hk, hammingSphereVolume_def,
        hammingBallVolume_self (by decide : 1 ≤ 2), Nat.choose_self, one_mul] at h
      have hpow : (2 - 1 : ℕ) ^ k = 1 := by simp
      rw [hpow] at h
      rw [add_zero]
      omega

/-- `dMax` is antitone in the redundancy `b`. -/
theorem dMax_antitone_redundancy {k b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    dMax k b₂ ≤ dMax k b₁ :=
  dMax_le_iff.mpr ((dMax_spec k b₁).trans
    (hammingBallVolume_mono_length (Nat.add_le_add_left hb k) _))

private lemma two_pow_le_hammingBallVolume_half (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ hammingBallVolume 2 n (n / 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    have hsplit :
        2 * hammingBallVolume 2 (m + m) m =
          (∑ j ∈ Finset.range (m + 1), (m + m).choose j) +
            ∑ j ∈ Finset.range (m + 1), (m + m).choose (m + m - j) := by
      rw [two_mul, hammingBallVolume_def]
      simp only [Nat.reduceSub, one_pow, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + m := by
        have := Finset.mem_range.mp hj
        omega
      rw [Nat.choose_symm hjm]
    have hsum_all :
        (∑ j ∈ Finset.range (m + 1), (m + m).choose j) +
            ∑ j ∈ Finset.range m, (m + m).choose (m + m - j) =
          2 ^ (m + m) := by
      have htop :
          (∑ j ∈ Finset.range m, (m + m).choose (m + m - j)) =
            ∑ i ∈ Finset.Ico (m + 1) (m + m + 1), (m + m).choose i := by
        refine Finset.sum_bij (fun j _ ↦ m + m - j) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro j hj
          have := Finset.mem_range.mp hj
          rw [Finset.mem_Ico]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          have := Finset.mem_range.mp hj₁
          have := Finset.mem_range.mp hj₂
          omega
        · intro i hi
          rw [Finset.mem_Ico] at hi
          refine ⟨m + m - i, Finset.mem_range.mpr (by omega), by omega⟩
      rw [htop]
      have hcat := Finset.sum_range_add_sum_Ico (fun i ↦ (m + m).choose i)
        (by omega : m + 1 ≤ m + m + 1)
      exact hcat.trans (Nat.sum_range_choose (m + m))
    have hterm :
        ∑ j ∈ Finset.range (m + 1), (m + m).choose (m + m - j) =
          (∑ j ∈ Finset.range m, (m + m).choose (m + m - j)) + (m + m).choose m := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have hpos : 0 < (m + m).choose m := Nat.choose_pos (by omega)
    have h2pow : 2 * 2 ^ (m + m - 1) = 2 ^ (m + m) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf, hammingBallVolume_def]
    simp only [Nat.reduceSub, one_pow, mul_one, Nat.sum_range_choose_halfway]
    have hpow : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hpow, pow_mul]
    norm_num

/-- **Section III.D inequality (`arxiv2024.tex:344`)**: whenever `b > 0`, `n = k + b ≥ 2 * dMax k b`
(and hence `n ≥ 2 * m` for all `0 ≤ m ≤ dMax k b`). -/
theorem two_mul_dMax_le_of_pos {k b : ℕ} (hb : 0 < b) :
    2 * dMax k b ≤ k + b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hn : 1 ≤ k + b := by omega
    have h1 : 2 ^ k ≤ 2 ^ (k + b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (k + b - 1) ≤ hammingBallVolume 2 (k + b) ((k + b) / 2) :=
      two_pow_le_hammingBallVolume_half (k + b) hn
    have hd : dMax k b ≤ (k + b) / 2 := dMax_le_iff.mpr (h1.trans h2)
    omega

/-- Optimal average Hamming distance `D_opt(k, b)` (`eq:Dopt`):
`d_max - ∑ i=0..d_max-1 ((d_max - i) / 2^k) * choose(k+b, i)`. -/
noncomputable def dOpt (k b : ℕ) : ℝ :=
  (dMax k b : ℝ) -
    ∑ i ∈ Finset.range (dMax k b),
      ((dMax k b - i : ℕ) : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ)

/-- Definitional expansion of `dOpt`. -/
theorem dOpt_def (k b : ℕ) :
    dOpt k b =
      (dMax k b : ℝ) -
        ∑ i ∈ Finset.range (dMax k b),
          ((dMax k b - i : ℕ) : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) := by rfl

/-- At `k = 0`, `dOpt 0 b = 0`. -/
@[simp]
theorem dOpt_zero_left (b : ℕ) : dOpt 0 b = 0 := by
  simp [dOpt_def]

/-- At `b = 0`, `dOpt k 0 = dUnc k = k / 2`. -/
@[simp]
theorem dOpt_zero_right (k : ℕ) : dOpt k 0 = dUnc k := by
  rw [dOpt_def, dMax_zero_right, add_zero, dUnc_def]
  have hsum :
      ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / (2 ^ k : ℝ) * (k.choose i : ℝ) =
        (k : ℝ) / 2 := by
    have h0 :
        ∑ i ∈ Finset.range (k + 1), ((k - i : ℕ) : ℝ) * (k.choose i : ℝ) =
          ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) * (k.choose i : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hnat :
        2 * ∑ i ∈ Finset.range (k + 1), (k - i) * k.choose i = k * 2 ^ k := by
      have h := two_mul_sum_choose_mul k
      rw [← Finset.sum_range_reflect (fun i ↦ k.choose i * i) (k + 1)] at h
      have href :
          ∑ i ∈ Finset.range (k + 1), k.choose (k + 1 - 1 - i) * (k + 1 - 1 - i) =
            ∑ i ∈ Finset.range (k + 1), (k - i) * k.choose i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_symm hik, mul_comm]
      linarith
    have hreal :
        ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) * (k.choose i : ℝ) =
          (k : ℝ) * (2 : ℝ) ^ k / 2 := by
      have h := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
      push_cast at h
      rw [h0] at h
      linarith
    have hdiv :
        ∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) / (2 ^ k : ℝ) * (k.choose i : ℝ) =
          (∑ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) * (k.choose i : ℝ)) / (2 ^ k : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiv, hreal]
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  rw [hsum]
  ring

private lemma weightShell_partition_sum {n : ℕ} (S : Finset (Fin n → ZMod 2)) (φ : ℕ → ℤ) :
    ∑ x ∈ S, φ (hammingNorm x) =
      ∑ i ∈ Finset.range (n + 1),
        φ i * ((S ∩ weightShell (Fin n) (ZMod 2) i).card : ℤ) := by
  have hfib :
      ∑ i ∈ Finset.range (n + 1),
          ∑ x ∈ S.filter (fun x ↦ hammingNorm x = i), φ (hammingNorm x) =
        ∑ x ∈ S, φ (hammingNorm x) :=
    Finset.sum_fiberwise_of_maps_to (fun x _ ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x)) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt :
      S.filter (fun x ↦ hammingNorm x = i) = S ∩ weightShell (Fin n) (ZMod 2) i := by
    ext x
    simp [mem_weightShell]
  rw [hfilt]
  have hconst :
      ∑ x ∈ S ∩ weightShell (Fin n) (ZMod 2) i, φ (hammingNorm x) =
        ∑ _ ∈ S ∩ weightShell (Fin n) (ZMod 2) i, φ i := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hmem := (Finset.mem_inter.mp hx).2
    rw [mem_weightShell] at hmem
    rw [hmem]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma int_sum_hammingNorm_diff_bound {k b : ℕ}
    (S : Finset (Fin (k + b) → ZMod 2)) (hcard : S.card = 2 ^ k) :
    (2 ^ k * (dMax k b : ℤ)) -
        ∑ i ∈ Finset.range (dMax k b),
          ((dMax k b - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) ≤
      ∑ x ∈ S, (hammingNorm x : ℤ) := by
  set M := dMax k b
  have hdiff :
      (2 ^ k * (M : ℤ)) - ∑ x ∈ S, (hammingNorm x : ℤ) =
        ∑ x ∈ S, ((M : ℤ) - (hammingNorm x : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [weightShell_partition_sum S (fun w ↦ (M : ℤ) - w)] at hdiff
  have hMle : M ≤ k + b := dMax_le_add k b
  have hsplit :
      ∑ i ∈ Finset.range (k + b + 1),
          ((M : ℤ) - i) * ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) =
        (∑ i ∈ Finset.range M,
          ((M : ℤ) - i) * ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ)) +
          ∑ i ∈ Finset.Ico M (k + b + 1),
            ((M : ℤ) - i) * ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : M ≤ k + b + 1)).symm
  have hlow :
      ∑ i ∈ Finset.range M,
          ((M : ℤ) - i) * ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) ≤
        ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiM : i < M := Finset.mem_range.mp hi
    rw [Nat.cast_sub hiM.le]
    have hcoeff : (0 : ℤ) ≤ (M : ℤ) - i := by omega
    have hsub :
        ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) ≤ ((k + b).choose i : ℤ) := by
      have hle := Finset.card_le_card
        (Finset.inter_subset_right : S ∩ weightShell (Fin (k + b)) (ZMod 2) i ⊆ _)
      rw [card_weightShell] at hle
      simpa [Fintype.card_fin, ZMod.card] using Int.ofNat_le.mpr hle
    exact mul_le_mul_of_nonneg_left hsub hcoeff
  have hhigh :
      ∑ i ∈ Finset.Ico M (k + b + 1),
          ((M : ℤ) - i) * ((S ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hMi : M ≤ i := (Finset.mem_Ico.mp hi).1
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
  omega

/-- **Optimal codebook lower bound (`subsec:Bound`)**: any `2 ^ k`-element set of `(k + b)`-bit
differential words has average Hamming weight at least `dOpt k b`. -/
theorem dOpt_le_avgWeight_of_card_eq {k b : ℕ}
    {S : Finset (Fin (k + b) → ZMod 2)} (hcard : S.card = 2 ^ k) :
    dOpt k b ≤ (∑ x ∈ S, (hammingNorm x : ℝ)) / (2 ^ k : ℝ) := by
  have hint := int_sum_hammingNorm_diff_bound S hcard
  have hreal := Int.cast_le (R := ℝ).mpr hint
  push_cast at hreal
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hterm :
      ∑ i ∈ Finset.range (dMax k b), ((dMax k b - i : ℕ) : ℝ) * ((k + b).choose i : ℝ) =
        (2 : ℝ) ^ k * ∑ i ∈ Finset.range (dMax k b),
          ((dMax k b - i : ℕ) : ℝ) / (2 : ℝ) ^ k * ((k + b).choose i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (2 : ℝ) ^ k ≠ 0 := hpow.ne'
    field_simp
  rw [dOpt_def]
  rw [hterm] at hreal
  have hmul :
      (2 : ℝ) ^ k * ((dMax k b : ℝ) - ∑ i ∈ Finset.range (dMax k b),
          ((dMax k b - i : ℕ) : ℝ) / (2 : ℝ) ^ k * ((k + b).choose i : ℝ)) ≤
        ∑ x ∈ S, (hammingNorm x : ℝ) := by
    linarith
  exact (le_div_iff₀ hpow).mpr (by linarith)

/-- Characterization of weight-optimal `2 ^ k`-element codebooks in `Fin (k + b) → ZMod 2`:
if `D` has cardinality `2 ^ k`, contains all words of weight `< dMax k b`, and contains no word of
weight `> dMax k b`, then its average Hamming weight equals `dOpt k b`. -/
theorem avgWeight_eq_dOpt_of_isWeightOptimal {k b : ℕ}
    {D : Finset (Fin (k + b) → ZMod 2)} (hcard : D.card = 2 ^ k)
    (hlow : ∀ x : Fin (k + b) → ZMod 2, hammingNorm x < dMax k b → x ∈ D)
    (hhigh : ∀ x ∈ D, hammingNorm x ≤ dMax k b) :
    (∑ x ∈ D, (hammingNorm x : ℝ)) / (2 ^ k : ℝ) = dOpt k b := by
  set M := dMax k b
  have hdiff :
      (2 ^ k * (M : ℤ)) - ∑ x ∈ D, (hammingNorm x : ℤ) =
        ∑ x ∈ D, ((M : ℤ) - (hammingNorm x : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [weightShell_partition_sum D (fun w ↦ (M : ℤ) - w)] at hdiff
  have hMle : M ≤ k + b := dMax_le_add k b
  have hsplit :
      ∑ i ∈ Finset.range (k + b + 1),
          ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) =
        (∑ i ∈ Finset.range M,
          ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ)) +
          ∑ i ∈ Finset.Ico M (k + b + 1),
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : M ≤ k + b + 1)).symm
  have hlow_sum :
      ∑ i ∈ Finset.range M,
          ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) =
        ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i < M := Finset.mem_range.mp hi
    have hinter :
        D ∩ weightShell (Fin (k + b)) (ZMod 2) i = weightShell (Fin (k + b)) (ZMod 2) i := by
      rw [Finset.inter_eq_right]
      intro x hx
      rw [mem_weightShell] at hx
      exact hlow x (hx ▸ hiM)
    rw [hinter, card_weightShell, Nat.cast_sub hiM.le]
    simp [Fintype.card_fin, ZMod.card]
  have hhigh_sum :
      ∑ i ∈ Finset.Ico M (k + b + 1),
          ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hMi : M ≤ i := (Finset.mem_Ico.mp hi).1
    rcases eq_or_lt_of_le hMi with rfl | hlt
    · simp
    · have hempty : D ∩ weightShell (Fin (k + b)) (ZMod 2) i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxD, hxW⟩
        have hxle := hhigh x hxD
        rw [mem_weightShell] at hxW
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hint :
      (∑ x ∈ D, (hammingNorm x : ℤ)) =
        (2 ^ k * (M : ℤ)) -
          ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by
    omega
  have hreal := congrArg (fun z : ℤ ↦ (z : ℝ)) hint
  push_cast at hreal
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hreal, dOpt_def]
  rw [sub_div, mul_div_cancel_left₀ _ hpow, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Main Optimality Theorem (`subsec:Bound`, `eq:Dopt`)**: for every invertible `(k, k + b)`
bus encoder `f` and every previous codeword `xPrev`, the average Hamming transition distance is at
least `dOpt k b`. -/
theorem dOpt_le_avgHammingDist {k b : ℕ}
    {f : (Fin k → ZMod 2) → (Fin (k + b) → ZMod 2) → (Fin (k + b) → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) (xPrev : Fin (k + b) → ZMod 2) :
    dOpt k b ≤ avgHammingDist f xPrev := by
  rw [avgHammingDist_eq_sum_diffCodebook hf xPrev]
  exact dOpt_le_avgWeight_of_card_eq (card_diffCodebook hf xPrev)

/-- Averaging over any probability distribution `w` on `xPrev` independent of `u`, any invertible
encoder achieves average distance at least `dOpt k b`. -/
theorem dOpt_le_jointAvgHammingDist {k b : ℕ}
    {f : (Fin k → ZMod 2) → (Fin (k + b) → ZMod 2) → (Fin (k + b) → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) {w : (Fin (k + b) → ZMod 2) → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    dOpt k b ≤ jointAvgHammingDist f w := by
  rw [jointAvgHammingDist_def]
  calc dOpt k b = ∑ x : Fin (k + b) → ZMod 2, w x * dOpt k b := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ x : Fin (k + b) → ZMod 2, w x * avgHammingDist f x :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (dOpt_le_avgHammingDist hf x) (hw_nonneg x)

/-- Under a uniform distribution on `(u, xPrev)`, any invertible encoder achieves average
distance at least `dOpt k b`. -/
theorem dOpt_le_uniformAvgHammingDist {k b : ℕ}
    {f : (Fin k → ZMod 2) → (Fin (k + b) → ZMod 2) → (Fin (k + b) → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) :
    dOpt k b ≤ uniformAvgHammingDist f := by
  rw [uniformAvgHammingDist_eq_joint]
  refine dOpt_le_jointAvgHammingDist hf (fun _ ↦ by positivity) ?_
  simp [Finset.sum_const, Fintype.card_fin, ZMod.card]

/-- Equality characterization for `avgHammingDist f xPrev = dOpt k b`: an invertible encoder `f`
achieves `dOpt k b` at `xPrev` if and only if its differential codebook contains every word of
weight `< dMax k b` and no word of weight `> dMax k b`. -/
theorem avgHammingDist_eq_dOpt_iff {k b : ℕ}
    {f : (Fin k → ZMod 2) → (Fin (k + b) → ZMod 2) → (Fin (k + b) → ZMod 2)}
    (hf : IsInvertibleBusEncoder f) (xPrev : Fin (k + b) → ZMod 2) :
    avgHammingDist f xPrev = dOpt k b ↔
      (∀ d : Fin (k + b) → ZMod 2, hammingNorm d < dMax k b → d ∈ diffCodebook f xPrev) ∧
        (∀ d ∈ diffCodebook f xPrev, hammingNorm d ≤ dMax k b) := by
  constructor
  · intro heq
    set D := diffCodebook f xPrev
    set M := dMax k b
    have hcard : D.card = 2 ^ k := card_diffCodebook hf xPrev
    rw [avgHammingDist_eq_sum_diffCodebook hf xPrev] at heq
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hsum_real :
        (∑ x ∈ D, (hammingNorm x : ℝ)) =
          (2 : ℝ) ^ k * (M : ℝ) -
            ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℝ) * ((k + b).choose i : ℝ) := by
      have h1 : (∑ x ∈ D, (hammingNorm x : ℝ)) = dOpt k b * (2 : ℝ) ^ k :=
        (div_eq_iff hpow.ne').mp heq
      rw [h1, dOpt_def, sub_mul, Finset.sum_mul]
      have hne : (2 : ℝ) ^ k ≠ 0 := hpow.ne'
      have hsub :
          ∑ i ∈ Finset.range M,
              ((M - i : ℕ) : ℝ) / (2 : ℝ) ^ k * ((k + b).choose i : ℝ) * (2 : ℝ) ^ k =
            ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℝ) * ((k + b).choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp
      rw [hsub]
      ring
    have hsum_int :
        (∑ x ∈ D, (hammingNorm x : ℤ)) =
          (2 ^ k * (M : ℤ)) -
            ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by
      exact_mod_cast hsum_real
    have hdiff :
        (2 ^ k * (M : ℤ)) - ∑ x ∈ D, (hammingNorm x : ℤ) =
          ∑ x ∈ D, ((M : ℤ) - (hammingNorm x : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [weightShell_partition_sum D (fun w ↦ (M : ℤ) - w)] at hdiff
    have hMle : M ≤ k + b := dMax_le_add k b
    have hsplit :
        ∑ i ∈ Finset.range (k + b + 1),
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) =
          (∑ i ∈ Finset.range M,
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ)) +
            ∑ i ∈ Finset.Ico M (k + b + 1),
              ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) :=
      (Finset.sum_range_add_sum_Ico _ (by omega : M ≤ k + b + 1)).symm
    have hlow_le :
        ∑ i ∈ Finset.range M,
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) ≤
          ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiM : i < M := Finset.mem_range.mp hi
      rw [Nat.cast_sub hiM.le]
      refine mul_le_mul_of_nonneg_left ?_ (by omega)
      have hle := Finset.card_le_card (Finset.inter_subset_right :
        D ∩ weightShell (Fin (k + b)) (ZMod 2) i ⊆ _)
      rw [card_weightShell] at hle
      simpa [Fintype.card_fin, ZMod.card] using Int.ofNat_le.mpr hle
    have hhigh_le :
        ∑ i ∈ Finset.Ico M (k + b + 1),
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg (by have := (Finset.mem_Ico.mp hi).1; omega)
          (Int.natCast_nonneg _)
    have hlow_eq :
        ∑ i ∈ Finset.range M,
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) =
          ∑ i ∈ Finset.range M, ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ) := by omega
    have hhigh_eq :
        ∑ i ∈ Finset.Ico M (k + b + 1),
            ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ) = 0 := by omega
    constructor
    · intro d hd
      have hterm := (Finset.sum_eq_sum_iff_of_le (s := Finset.range M)
        (f := fun i ↦ ((M : ℤ) - i) * ((D ∩ weightShell (Fin (k + b)) (ZMod 2) i).card : ℤ))
        (g := fun i ↦ ((M - i : ℕ) : ℤ) * ((k + b).choose i : ℤ))
        (fun i hi ↦ by
          have hiM : i < M := Finset.mem_range.mp hi
          rw [Nat.cast_sub hiM.le]
          refine mul_le_mul_of_nonneg_left ?_ (by omega)
          have hle := Finset.card_le_card (Finset.inter_subset_right :
            D ∩ weightShell (Fin (k + b)) (ZMod 2) i ⊆ _)
          rw [card_weightShell] at hle
          simpa [Fintype.card_fin, ZMod.card] using Int.ofNat_le.mpr hle)).mp hlow_eq
        (hammingNorm d) (Finset.mem_range.mpr hd)
      have hpos : (0 : ℤ) < (M : ℤ) - hammingNorm d := by omega
      have hcard_eq :
          (D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d)).card =
            (weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d)).card := by
        rw [card_weightShell]
        simp only [Fintype.card_fin, ZMod.card]
        rw [Nat.cast_sub hd.le] at hterm
        have hmul := mul_left_cancel₀ hpos.ne' hterm
        have hmul' : ((D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d)).card : ℤ) =
            (((k + b).choose (hammingNorm d) * (2 - 1) ^ hammingNorm d : ℕ) : ℤ) := by
          simpa using hmul
        exact_mod_cast hmul'
      have hsub_eq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_eq.ge
      have hmem : d ∈ D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d) := by
        rw [hsub_eq, mem_weightShell]
      exact (Finset.mem_inter.mp hmem).1
    · intro d hd
      by_contra! hgt
      have hi_mem : hammingNorm d ∈ Finset.Ico M (k + b + 1) := by
        rw [Finset.mem_Ico]
        exact ⟨hgt.le, Nat.lt_succ_of_le
          (by simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := d))⟩
      have hzero :
          ((M : ℤ) - hammingNorm d) *
              ((D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d)).card : ℤ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos fun i hi ↦
          mul_nonpos_of_nonpos_of_nonneg (by have := (Finset.mem_Ico.mp hi).1; omega)
            (Int.natCast_nonneg _)).mp hhigh_eq (hammingNorm d) hi_mem
      have hne : ((M : ℤ) - hammingNorm d) ≠ 0 := by omega
      have hc0 : (D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d)).card = 0 := by
        exact_mod_cast (mul_eq_zero.mp hzero).resolve_left hne
      have hmem : d ∈ D ∩ weightShell (Fin (k + b)) (ZMod 2) (hammingNorm d) := by
        rw [Finset.mem_inter, mem_weightShell]
        exact ⟨hd, rfl⟩
      rw [Finset.card_eq_zero.mp hc0] at hmem
      simp at hmem
  · rintro ⟨hlow, hhigh⟩
    rw [avgHammingDist_eq_sum_diffCodebook hf xPrev]
    exact avgWeight_eq_dOpt_of_isWeightOptimal (card_diffCodebook hf xPrev) hlow hhigh

/-- `dOpt k b` is at most `dMax k b`. -/
theorem dOpt_le_dMax (k b : ℕ) : dOpt k b ≤ dMax k b := by
  rw [dOpt_def]
  have hnn :
      0 ≤ ∑ i ∈ Finset.range (dMax k b),
        ((dMax k b - i : ℕ) : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-- `dOpt k b` is non-negative. -/
theorem dOpt_nonneg (k b : ℕ) : 0 ≤ dOpt k b := by
  rw [dOpt_def]
  rcases Nat.eq_zero_or_pos (dMax k b) with h0 | hpos
  · rw [h0]
    simp
  · have hlt : hammingBallVolume 2 (k + b) (dMax k b - 1) < 2 ^ k :=
      dMax_min (Nat.sub_lt hpos zero_lt_one)
    rw [hammingBallVolume_def, show dMax k b - 1 + 1 = dMax k b by omega] at hlt
    simp only [Nat.reduceSub, one_pow, mul_one] at hlt
    have hsum_le :
        ∑ i ∈ Finset.range (dMax k b),
            ((dMax k b - i : ℕ) : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) ≤
          (dMax k b : ℝ) := by
      have h1 :
          ∑ i ∈ Finset.range (dMax k b),
              ((dMax k b - i : ℕ) : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) ≤
            ∑ i ∈ Finset.range (dMax k b),
              (dMax k b : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact_mod_cast Nat.sub_le (dMax k b) i
      have h2 :
          ∑ i ∈ Finset.range (dMax k b),
              (dMax k b : ℝ) / (2 ^ k : ℝ) * ((k + b).choose i : ℝ) =
            (dMax k b : ℝ) / (2 ^ k : ℝ) *
              ∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ) := by
        rw [Finset.mul_sum]
      have hltR : (∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ)) ≤ (2 ^ k : ℝ) := by
        exact_mod_cast hlt.le
      have h3 :
          (dMax k b : ℝ) / (2 ^ k : ℝ) *
              ∑ i ∈ Finset.range (dMax k b), ((k + b).choose i : ℝ) ≤
            (dMax k b : ℝ) / (2 ^ k : ℝ) * (2 ^ k : ℝ) :=
        mul_le_mul_of_nonneg_left hltR (by positivity)
      have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h4 : (dMax k b : ℝ) / (2 ^ k : ℝ) * (2 ^ k : ℝ) = (dMax k b : ℝ) := by field_simp
      linarith
    linarith

/-- Existence of an optimal `2 ^ k`-element codebook in `Fin (k + b) → ZMod 2` realizing
`dOpt k b`. -/
theorem exists_optimalCodebook (k b : ℕ) :
    ∃ D : Finset (Fin (k + b) → ZMod 2),
      D.card = 2 ^ k ∧ (∑ x ∈ D, (hammingNorm x : ℝ)) / (2 ^ k : ℝ) = dOpt k b := by
  let below : Finset (Fin (k + b) → ZMod 2) :=
    (Finset.range (dMax k b)).biUnion (fun i ↦ weightShell (Fin (k + b)) (ZMod 2) i)
  have hdisj : (Finset.range (dMax k b) : Set ℕ).PairwiseDisjoint
      (fun i ↦ weightShell (Fin (k + b)) (ZMod 2) i) :=
    pairwiseDisjoint_weightShell (Fin (k + b)) (ZMod 2) _
  have hbelow_card : below.card = ∑ i ∈ Finset.range (dMax k b), (k + b).choose i := by
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [card_weightShell]
    simp [Fintype.card_fin, ZMod.card]
  rcases Nat.eq_zero_or_pos (dMax k b) with h0 | hpos
  · have hk0 : k = 0 := by
      have hspec := dMax_spec k b
      rw [h0, hammingBallVolume_zero_right] at hspec
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rfl
      · have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow hkpos.ne' 2
        omega
    subst hk0
    refine ⟨{0}, by simp, ?_⟩
    simp
  · have hlt : below.card < 2 ^ k := by
      rw [hbelow_card]
      have h := dMax_min (Nat.sub_lt hpos zero_lt_one)
      rw [hammingBallVolume_def, show dMax k b - 1 + 1 = dMax k b by omega] at h
      simpa only [Nat.reduceSub, one_pow, mul_one] using h
    have hrem : 2 ^ k - below.card ≤ (weightShell (Fin (k + b)) (ZMod 2) (dMax k b)).card := by
      rw [card_weightShell]
      simp only [Fintype.card_fin, ZMod.card, Nat.reduceSub, one_pow, mul_one]
      have hspec := dMax_spec k b
      rw [hammingBallVolume_def, Finset.sum_range_succ] at hspec
      simp only [Nat.reduceSub, one_pow, mul_one] at hspec
      omega
    obtain ⟨topSub, htopSub, htopCard⟩ := Finset.exists_subset_card_eq hrem
    have hdisjBT : Disjoint below topSub := by
      rw [Finset.disjoint_left]
      intro x hxB hxT
      have h1 : hammingNorm x < dMax k b := by
        rcases Finset.mem_biUnion.mp hxB with ⟨i, hi, hxi⟩
        rw [mem_weightShell] at hxi
        exact hxi ▸ Finset.mem_range.mp hi
      have h2 := htopSub hxT
      rw [mem_weightShell] at h2
      omega
    refine ⟨below ∪ topSub, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjBT, htopCard]
      omega
    · refine avgWeight_eq_dOpt_of_isWeightOptimal
        (by rw [Finset.card_union_of_disjoint hdisjBT, htopCard]; omega)
        (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨hammingNorm x, Finset.mem_range.mpr hx,
            (mem_weightShell (ι := Fin (k + b)) (F := ZMod 2)).mpr rfl⟩))
        (fun x hx ↦ ?_)
      rcases Finset.mem_union.mp hx with hxB | hxT
      · rcases Finset.mem_biUnion.mp hxB with ⟨i, hi, hxi⟩
        rw [mem_weightShell] at hxi
        exact hxi ▸ (Finset.mem_range.mp hi).le
      · have h2 := htopSub hxT
        rw [mem_weightShell] at h2
        exact h2.le

/-- `dOpt k b` is antitone in the redundancy `b`: adding extra bus lines cannot increase the
minimum achievable average Hamming distance. -/
theorem dOpt_antitone_redundancy {k b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    dOpt k b₂ ≤ dOpt k b₁ := by
  obtain ⟨D₁, hcard₁, havg₁⟩ := exists_optimalCodebook k b₁
  let lift : (Fin (k + b₁) → ZMod 2) → (Fin (k + b₂) → ZMod 2) :=
    fun x i ↦ if hi : i.1 < k + b₁ then x ⟨i.1, hi⟩ else 0
  have hinj : Function.Injective lift := by
    intro x y hxy
    ext j
    have hj := congrFun hxy ⟨j.1, by omega⟩
    simpa [lift, j.2] using hj
  have hnorm : ∀ x, hammingNorm (lift x) = hammingNorm x := by
    intro x
    simp only [hammingNorm, lift]
    have hbij :
        (Finset.univ.filter fun i : Fin (k + b₂) ↦
            (if hi : i.1 < k + b₁ then x ⟨i.1, hi⟩ else 0) ≠ 0) =
          (Finset.univ.filter fun j : Fin (k + b₁) ↦ x j ≠ 0).image
            (fun j ↦ ⟨j.1, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        by_cases hlt : i.1 < k + b₁
        · refine ⟨⟨i.1, hlt⟩, ?_, Fin.ext rfl⟩
          simpa [hlt] using hi
        · simp [hlt] at hi
      · rintro ⟨j, hj, rfl⟩
        simpa [j.2] using hj
    rw [hbij, Finset.card_image_of_injective]
    intro a b hab
    exact Fin.ext (Fin.mk.inj hab)
  let D₂ : Finset (Fin (k + b₂) → ZMod 2) := D₁.image lift
  have hcard₂ : D₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hinj, hcard₁]
  have hle := dOpt_le_avgWeight_of_card_eq (k := k) (b := b₂) hcard₂
  have hsum : ∑ y ∈ D₂, (hammingNorm y : ℝ) = ∑ x ∈ D₁, (hammingNorm x : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hnorm x]
  rw [hsum, havg₁] at hle
  exact hle

end OptimalBound

section BinaryNaturalEquiv

/-- Little-endian integer value `∑ i, (u i).val * 2 ^ i` of a binary `k`-tuple
`u : Fin k → ZMod 2`. -/
def bitsToNat {k : ℕ} (u : Fin k → ZMod 2) : ℕ :=
  ∑ i : Fin k, (u i).val * 2 ^ i.1

/-- Definitional expansion of `bitsToNat`. -/
theorem bitsToNat_def {k : ℕ} (u : Fin k → ZMod 2) :
    bitsToNat u = ∑ i : Fin k, (u i).val * 2 ^ i.1 := by rfl

/-- Little-endian binary `k`-tuple representation of a natural number `u`. -/
def natToBits (k u : ℕ) : Fin k → ZMod 2 :=
  fun i ↦ ((u / 2 ^ i.1 % 2 : ℕ) : ZMod 2)

/-- Coordinate evaluation of `natToBits`. -/
@[simp]
theorem natToBits_apply (k u : ℕ) (i : Fin k) :
    natToBits k u i = ((u / 2 ^ i.1 % 2 : ℕ) : ZMod 2) := by rfl

/-- `bitsToNat u < 2 ^ k` for every `u : Fin k → ZMod 2`. -/
theorem bitsToNat_lt : ∀ {k : ℕ} (u : Fin k → ZMod 2), bitsToNat u < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, u => by
    rw [bitsToNat_def, Fin.sum_univ_castSucc, pow_succ']
    have hprev := bitsToNat_lt (fun i : Fin k ↦ u i.castSucc)
    have hval : (u (Fin.last k)).val < 2 := by
      simpa [ZMod.card] using ZMod.val_lt (u (Fin.last k))
    change bitsToNat (fun i : Fin k ↦ u i.castSucc) + (u (Fin.last k)).val * 2 ^ k < 2 * 2 ^ k
    nlinarith

/-- Decoding then re-encoding a binary `k`-tuple recovers it identically. -/
@[simp]
theorem natToBits_bitsToNat :
    ∀ {k : ℕ} (u : Fin k → ZMod 2), natToBits k (bitsToNat u) = u
  | 0, u => by ext i; exact i.elim0
  | k + 1, u => by
    have hsplit :
        bitsToNat u =
          bitsToNat (fun i : Fin k ↦ u i.castSucc) + (u (Fin.last k)).val * 2 ^ k := by
      rw [bitsToNat_def, Fin.sum_univ_castSucc]; rfl
    have hlt : bitsToNat (fun i : Fin k ↦ u i.castSucc) < 2 ^ k :=
      bitsToNat_lt _
    have hlast : (u (Fin.last k)).val < 2 := by
      simpa [ZMod.card] using ZMod.val_lt (u (Fin.last k))
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [natToBits_apply, Fin.val_last, hsplit]
      have hdiv :
          (bitsToNat (fun j : Fin k ↦ u j.castSucc) + (u (Fin.last k)).val * 2 ^ k) / 2 ^ k =
            (u (Fin.last k)).val := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt hlast, ZMod.natCast_zmod_val]
    · simp only [natToBits_apply, Fin.val_castSucc]
      have hpow : 2 ^ k = 2 ^ j.1 * 2 ^ (k - j.1) := by
        rw [← pow_add, Nat.add_sub_cancel' j.2.le]
      have htwo : 2 ∣ 2 ^ (k - j.1) := dvd_pow_self 2 (Nat.sub_pos_of_lt j.2).ne'
      have hdiv :
          bitsToNat u / 2 ^ j.1 =
            bitsToNat (fun i : Fin k ↦ u i.castSucc) / 2 ^ j.1 +
              (u (Fin.last k)).val * 2 ^ (k - j.1) := by
        rw [hsplit, hpow, mul_comm (2 ^ j.1) (2 ^ (k - j.1)), ← mul_assoc,
          Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right htwo _),
        add_zero, Nat.mod_mod]
      have ih := congrFun (natToBits_bitsToNat (fun i : Fin k ↦ u i.castSucc)) j
      simpa [natToBits_apply] using ih

/-- Encoding then decoding a natural number `u < 2 ^ k` recovers `u`. -/
@[simp]
theorem bitsToNat_natToBits :
    ∀ {k u : ℕ}, u < 2 ^ k → bitsToNat (natToBits k u) = u
  | 0, u, hu => by
    rw [pow_zero] at hu
    have hu0 : u = 0 := Nat.lt_one_iff.mp hu
    subst hu0
    simp [bitsToNat_def]
  | k + 1, u, _hu => by
    have hsplit :
        bitsToNat (natToBits (k + 1) u) =
          bitsToNat (natToBits k (u % 2 ^ k)) + (u / 2 ^ k % 2) * 2 ^ k := by
      rw [bitsToNat_def, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [natToBits_apply, Fin.val_castSucc]
        have hpow : 2 ^ k = 2 ^ j.1 * 2 ^ (k - j.1) := by
          rw [← pow_add, Nat.add_sub_cancel' j.2.le]
        have htwo : 2 ∣ 2 ^ (k - j.1) := dvd_pow_self 2 (Nat.sub_pos_of_lt j.2).ne'
        have hmod2 : (2 ^ (k - j.1) * (u / 2 ^ k)) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left htwo _)
        have hdiv := Nat.div_add_mod u (2 ^ k)
        have hmod : u % 2 ^ k / 2 ^ j.1 % 2 = u / 2 ^ j.1 % 2 := by
          calc (u % 2 ^ k) / 2 ^ j.1 % 2
              = ((u % 2 ^ k) / 2 ^ j.1 % 2 + 0) % 2 := by simp
            _ = ((u % 2 ^ k) / 2 ^ j.1 % 2 + (2 ^ (k - j.1) * (u / 2 ^ k)) % 2) % 2 := by
                  rw [hmod2]
            _ = ((u % 2 ^ k) / 2 ^ j.1 + 2 ^ (k - j.1) * (u / 2 ^ k)) % 2 := by
                  rw [← Nat.add_mod]
            _ = (2 ^ (k - j.1) * (u / 2 ^ k) + (u % 2 ^ k) / 2 ^ j.1) % 2 := by rw [add_comm]
            _ = ((2 ^ j.1 * (2 ^ (k - j.1) * (u / 2 ^ k)) + u % 2 ^ k) / 2 ^ j.1) % 2 := by
                  congr 1
                  rw [Nat.mul_add_div (by positivity)]
            _ = u / 2 ^ j.1 % 2 := by
                  rw [← mul_assoc, ← hpow, hdiv]
        rw [hmod]
      · simp only [natToBits_apply, Fin.val_last]
        have hlt : u / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hsplit, bitsToNat_natToBits (Nat.mod_lt u (by positivity))]
    have hdiv : u / 2 ^ k < 2 := by
      rw [pow_succ'] at _hu
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr _hu
    rw [Nat.mod_eq_of_lt hdiv, add_comm, mul_comm]
    exact Nat.div_add_mod u (2 ^ k)

/-- Canonical equivalence `(Fin k → ZMod 2) ≃ Fin (2 ^ k)` interpreting a binary `k`-tuple as
an unsigned integer in `{0, ..., 2^k - 1}`. -/
def bitsEquivFin (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) where
  toFun u := ⟨bitsToNat u, bitsToNat_lt u⟩
  invFun n := natToBits k n.1
  left_inv u := natToBits_bitsToNat u
  right_inv n := Fin.ext (bitsToNat_natToBits n.2)

/-- Forward evaluation of `bitsEquivFin`. -/
@[simp]
theorem bitsEquivFin_apply (k : ℕ) (u : Fin k → ZMod 2) :
    (bitsEquivFin k u : ℕ) = bitsToNat u := by rfl

/-- Inverse evaluation of `bitsEquivFin`. -/
@[simp]
theorem bitsEquivFin_symm_apply (k : ℕ) (n : Fin (2 ^ k)) :
    (bitsEquivFin k).symm n = natToBits k n.1 := by rfl

end BinaryNaturalEquiv

end Papers.arxiv_2303_06409
