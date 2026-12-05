module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Papers.lipics_itcs_2023_32.Defs
public import Papers.lipics_itcs_2023_32.Duality
public import Papers.lipics_itcs_2023_32.UpperBounds

/-!
# Approximate Index (`ApInd_k`) and `CG^pub(ApInd_k) = O(log k)`

This file formalizes Section 6.2 of the paper:

- **Definition 30** (`apInd`): The Approximate Index partial Boolean function on `k + 2 * 2^k`
  bits (using a 2-bit Boolean encoding of the ternary alphabet `{0, 1, 2}` for the `2^k`-entry
  table, as noted after Definition 30).
- **Hamming Ball Intersection Bound** (`card_hball_inter_ge`): When two centers `a, b ∈ {0,1}^k`
  lie at Hamming distance `m ≤ k / (40000 · log k)` and `r = ⌊k/2 - √(k log k)⌋`, the
  intersection `B_a(r) ∩ B_b(r)` has size at least `(1/8) · |B_a(r)|`, proved via outermost-shell
  concentration, exact hypergeometric mean/variance (Vandermonde's identity), Chebyshev's
  inequality, and symmetric pairing around `m/2`.
- **Theorem 31** (`apInd_publicCG_le_log`): There exists a universal constant `C > 0` such that
  for every `k ≥ 2`, `CG^pub(ApInd_k) ≤ C · log k`.
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString
open scoped BigOperators

/-! ## Section 1: Definition 30 — Approximate Index (`apInd`) -/

/-- Hamming distance between two `k`-bit strings. -/
@[expose] def hammingDist {k : ℕ} (a b : BitString k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => a i ≠ b i).card

/-- Hamming sphere of radius `w` centered at `a ∈ {0,1}^k`. -/
@[expose] def hammingSphere {k : ℕ} (a : BitString k) (w : ℕ) : Finset (BitString k) :=
  Finset.univ.filter fun z => hammingDist a z = w

/-- Hamming ball of radius `r` centered at `a ∈ {0,1}^k`. -/
@[expose] def hammingBall {k : ℕ} (a : BitString k) (r : ℕ) : Finset (BitString k) :=
  Finset.univ.filter fun z => hammingDist a z ≤ r

/-- Radius parameter `r(k) = ⌊k / 2 - √(k log k)⌋` for `ApInd_k`. -/
@[expose] noncomputable def apIndRadius (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) / 2 - Real.sqrt ((k : ℝ) * Real.log (k : ℝ)))

/-- Canonical index of a `k`-bit string in `Fin (2^k)`. -/
@[expose] noncomputable def bitStringIndex {k : ℕ} : BitString k ≃ Fin (2 ^ k) :=
  (Fintype.equivFinOfCardEq (by simp [BitString]))

/-- Address-bit coordinate `i ∈ Fin k` inside `Fin (k + 2 * 2^k)`. -/
@[expose] def apIndAddrCoord {k : ℕ} (i : Fin k) : Fin (k + 2 * 2 ^ k) :=
  ⟨i.1, by omega⟩

/-- Flag-bit coordinate (indicating value `2` vs `{0, 1}`) for table entry `z ∈ {0,1}^k`. -/
@[expose] noncomputable def apIndFlagCoord {k : ℕ} (z : BitString k) : Fin (k + 2 * 2 ^ k) :=
  ⟨k + 2 * (bitStringIndex z).1, by have := (bitStringIndex z).2; omega⟩

/-- Value-bit coordinate (encoding `0` vs `1`) for table entry `z ∈ {0,1}^k`. -/
@[expose] noncomputable def apIndValCoord {k : ℕ} (z : BitString k) : Fin (k + 2 * 2 ^ k) :=
  ⟨k + 2 * (bitStringIndex z).1 + 1, by have := (bitStringIndex z).2; omega⟩

/-- Extract the `k`-bit address string from an input to `ApInd_k`. -/
@[expose] def apIndAddr {k : ℕ} (x : BitString (k + 2 * 2 ^ k)) : BitString k :=
  fun i => x (apIndAddrCoord i)

/-- **Definition 30** (Approximate Index): `ApInd_k` on `k + 2 * 2^k` bits, where each table entry
`z ∈ {0,1}^k` is 2-bit encoded as `(false, false) ↦ 0`, `(false, true) ↦ 1`, `(true, false) ↦ 2`.
An input `(a, T)` is valid with value `b ∈ {0, 1}` iff every `z ∈ B_a(r(k))` carries `(false, b)`
and every `z ∉ B_a(r(k))` carries `(true, false)`. -/
@[expose] noncomputable def apInd (k : ℕ) : PartialBooleanFunction (k + 2 * 2 ^ k) :=
  fun x =>
    let a := apIndAddr x
    let b := x (apIndValCoord a)
    if (∀ z : BitString k,
        if z ∈ hammingBall a (apIndRadius k) then
          x (apIndFlagCoord z) = false ∧ x (apIndValCoord z) = b
        else
          x (apIndFlagCoord z) = true ∧ x (apIndValCoord z) = false) then
      some b
    else
      none

theorem apIndValCoord_injective {k : ℕ} :
    Function.Injective (apIndValCoord (k := k)) := by
  intro z₁ z₂ h
  have hval : k + 2 * (bitStringIndex z₁).1 + 1 = k + 2 * (bitStringIndex z₂).1 + 1 :=
    congrArg Fin.val h
  exact bitStringIndex.injective (Fin.ext (by omega))

theorem mem_hammingBall_self {k : ℕ} (a : BitString k) (r : ℕ) :
    a ∈ hammingBall a r := by
  simp [hammingBall, hammingDist]

theorem isNonconstant_apInd (k : ℕ) : IsNonconstant (apInd k) := by
  let a₀ : BitString k := fun _ => false
  let mkInput (b : Bool) : BitString (k + 2 * 2 ^ k) := fun e =>
    if h : e.1 < k then false
    else
      let idx : ℕ := (e.1 - k) / 2
      have hidx : idx < 2 ^ k := by omega
      let z := bitStringIndex.symm ⟨idx, hidx⟩
      if (e.1 - k) % 2 = 0 then
        decide (z ∉ hammingBall a₀ (apIndRadius k))
      else
        if z ∈ hammingBall a₀ (apIndRadius k) then b else false
  have hval : ∀ b : Bool, apInd k (mkInput b) = some b := by
    intro b
    have haddr : apIndAddr (mkInput b) = a₀ := by
      funext i; simp [apIndAddr, mkInput, apIndAddrCoord, a₀]
    have hflag : ∀ z : BitString k,
        mkInput b (apIndFlagCoord z) = decide (z ∉ hammingBall a₀ (apIndRadius k)) := by
      intro z
      have hnotlt : ¬ (k + 2 * (bitStringIndex z).1 < k) := by omega
      have hmod : (k + 2 * (bitStringIndex z).1 - k) % 2 = 0 := by omega
      simp only [mkInput, apIndFlagCoord, hnotlt, ↓reduceDIte, hmod, ↓reduceIte]
      have hsymm : bitStringIndex.symm ⟨(k + 2 * (bitStringIndex z).1 - k) / 2, by
          have := (bitStringIndex z).2; omega⟩ = z := by
        apply bitStringIndex.injective
        ext; simp
      rw [hsymm]
    have hvalc : ∀ z : BitString k,
        mkInput b (apIndValCoord z) = if z ∈ hammingBall a₀ (apIndRadius k) then b else false := by
      intro z
      have hnotlt : ¬ (k + 2 * (bitStringIndex z).1 + 1 < k) := by omega
      have hdiv : (k + 2 * (bitStringIndex z).1 + 1 - k) / 2 = (bitStringIndex z).1 := by omega
      have hmod : (k + 2 * (bitStringIndex z).1 + 1 - k) % 2 ≠ 0 := by omega
      simp only [mkInput, apIndValCoord, hnotlt, ↓reduceDIte, hmod, ↓reduceIte]
      have hsymm : bitStringIndex.symm ⟨(k + 2 * (bitStringIndex z).1 + 1 - k) / 2, by
          have := (bitStringIndex z).2; omega⟩ = z := by
        apply bitStringIndex.injective
        ext; simp [hdiv]
      rw [hsymm]
    have hself : mkInput b (apIndValCoord a₀) = b := by
      rw [hvalc, ite_eq_left (mem_hammingBall_self a₀ _)]
    have hcond : ∀ z : BitString k,
        if z ∈ hammingBall a₀ (apIndRadius k) then
          mkInput b (apIndFlagCoord z) = false ∧ mkInput b (apIndValCoord z) = b
        else
          mkInput b (apIndFlagCoord z) = true ∧ mkInput b (apIndValCoord z) = false := by
      intro z
      split_ifs with hz
      · rw [hflag, hvalc, ite_eq_left hz]; simp [hz]
      · rw [hflag, hvalc, ite_eq_right hz]; simp [hz]
    unfold apInd
    dsimp only
    rw [haddr, hself]
    rw [ite_eq_left hcond]
  exact ⟨⟨mkInput false, hval false⟩, ⟨mkInput true, hval true⟩⟩

private theorem apInd_eq_some_iff {k : ℕ} {x : BitString (k + 2 * 2 ^ k)} {b : Bool}
    (hx : apInd k x = some b) :
    x (apIndValCoord (apIndAddr x)) = b ∧
    ∀ z : BitString k, z ∈ hammingBall (apIndAddr x) (apIndRadius k) →
      x (apIndValCoord z) = b := by
  unfold apInd at hx
  dsimp only at hx
  split_ifs at hx with hcond
  have hb : x (apIndValCoord (apIndAddr x)) = b := Option.some.inj hx
  refine ⟨hb, fun z hz => ?_⟩
  have := hcond z
  rw [ite_eq_left hz] at this
  exact this.2.trans hb

/-! ## Section 2: Trivial Upper Bound `CG^pub(f) ≤ n` & Bernoulli-Subset Hashing -/

private theorem publicCG_le_numVars {n : ℕ} (hn : 1 ≤ n) {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) : publicCG f ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 hn_pos
  have hcg := publicCG_le_of_prob_strategy hf (R := Fin n)
    (fun _ => (n : ℝ)⁻¹)
    (fun _ => hinv_pos.le)
    (by simp [hn_pos.ne'])
    (fun i => (fun _ => i, fun _ => i))
    hinv_pos ?_
  · rwa [inv_inv] at hcg
  · intro x y
    have hne : x.1 ≠ y.1 := by
      intro h
      have hx := x.2; have hy := y.2
      rw [h, hy] at hx; exact Option.some.inj hx |> Bool.noConfusion
    have hex : ∃ i : Fin n, x.1 i ≠ y.1 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hle : (if IsCorrect (fun _ => i₀, fun _ => i₀) x y then (n : ℝ)⁻¹ else 0) ≤
        ∑ i : Fin n, if IsCorrect (fun _ => i, fun _ => i) x y then (n : ℝ)⁻¹ else 0 :=
      Finset.single_le_sum
        (f := fun i : Fin n => if IsCorrect (fun _ => i, fun _ => i) x y then (n : ℝ)⁻¹ else 0)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
    have hcorr : IsCorrect (fun _ => i₀, fun _ => i₀) x y := ⟨rfl, hi₀⟩
    simpa [hcorr] using hle

/-- Independent Bernoulli(`p`) probability that a random subset `r : α → Bool` contains a
specified element `i ∈ U` and no other element of `U`. -/
private theorem bernoulli_unique_prob {α : Type} [Fintype α] [DecidableEq α]
    (U : Finset α) (i : α) (hiU : i ∈ U) (p : ℝ) :
    let μ : (α → Bool) → ℝ := fun r => ∏ j : α, if r j then p else 1 - p
    (∑ r : α → Bool, if r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false then μ r else 0) =
      p * (1 - p) ^ (U.card - 1) := by
  intro μ
  let g : α → Bool → ℝ := fun j b =>
    if j = i then (if b then p else 0)
    else if j ∈ U then (if b then 0 else 1 - p)
    else (if b then p else 1 - p)
  have hterm : ∀ r : α → Bool,
      (if r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false then μ r else 0) =
        ∏ j : α, g j (r j) := by
    intro r
    by_cases hcond : r i = true ∧ ∀ j ∈ U, j ≠ i → r j = false
    · rw [ite_eq_left hcond]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [g]
      by_cases hji : j = i
      · subst hji; simp [hcond.1]
      · by_cases hjU : j ∈ U
        · simp [hji, hjU, hcond.2 j hjU hji]
        · simp [hji, hjU]
    · rw [ite_eq_right hcond]
      symm
      rw [Finset.prod_eq_zero_iff]
      by_cases hri : r i = true
      · have hex : ∃ j ∈ U, j ≠ i ∧ r j = true := by
          by_contra hall; push Not at hall
          exact hcond ⟨hri, fun j hjU hne => Bool.eq_false_iff.2 (hall j hjU hne)⟩
        obtain ⟨j, hjU, hne, hrj⟩ := hex
        exact ⟨j, Finset.mem_univ j, by simp [g, hne, hjU, hrj]⟩
      · have hrif : r i = false := Bool.eq_false_iff.2 hri
        exact ⟨i, Finset.mem_univ i, by simp [g, hrif]⟩
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hsum_j : ∀ j : α, (∑ b : Bool, g j b) =
      if j = i then p else if j ∈ U then 1 - p else 1 := by
    intro j
    rw [Fintype.sum_bool]
    by_cases h1 : j = i
    · simp [g, h1]
    · by_cases h2 : j ∈ U
      · simp [g, h1, h2]
      · simp [g, h1, h2]
  simp_rw [hsum_j]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hprod_rest : ∏ j ∈ Finset.univ.erase i,
      (if j = i then p else if j ∈ U then 1 - p else 1) =
      (1 - p) ^ (U.card - 1) := by
    have h1 : ∏ j ∈ Finset.univ.erase i,
        (if j = i then p else if j ∈ U then 1 - p else 1) =
        ∏ j ∈ Finset.univ.erase i, if j ∈ U.erase i then 1 - p else 1 := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.1 hj).1
      simp [hne, Finset.mem_erase]
    rw [h1, ← Finset.prod_filter]
    have hfilt : (Finset.univ.erase i).filter (fun j => j ∈ U.erase i) = U.erase i := by
      ext j; simp [Finset.mem_erase]
    rw [hfilt, Finset.prod_const, Finset.card_erase_of_mem hiU]
  rw [hprod_rest]

private theorem bernoulli_sum_one {α : Type} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ r : α → Bool, ∏ j : α, (if r j then p else 1 - p) = 1 := by
  let f : α → Bool → ℝ := fun _ b => if b then p else 1 - p
  change (∑ r : α → Bool, ∏ j : α, f j (r j)) = 1
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]; dsimp only [f]; simp

/-! ## Section 3: Hamming Sphere, Ball, and Outermost-Shell Concentration -/

private theorem card_hammingSphere {k : ℕ} (a : BitString k) (w : ℕ) :
    (hammingSphere a w).card = Nat.choose k w := by
  let e : BitString k ≃ Finset (Fin k) :=
    { toFun := fun z => Finset.univ.filter fun i => a i ≠ z i
      invFun := fun S i => if i ∈ S then !a i else a i
      left_inv := fun z => by
        funext i
        by_cases h : a i = z i
        · simp [h]
        · have hz : z i = !a i := by cases ha : a i <;> cases hzi : z i <;> simp_all
          simp [hz]
      right_inv := fun S => by
        ext i; by_cases h : i ∈ S <;> simp [h] }
  have hbij : (hammingSphere a w).card =
      (Finset.powersetCard w (Finset.univ : Finset (Fin k))).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      have hz' : (e z).card = w := (Finset.mem_filter.1 hz).2
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hz'⟩
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      have hcard := (Finset.mem_powersetCard.1 hS).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change (e (e.symm S)).card = w
      rw [e.apply_symm_apply S, hcard]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_hammingBall {k : ℕ} (a : BitString k) (r : ℕ) :
    (hammingBall a r).card = ∑ w ∈ Finset.range (r + 1), Nat.choose k w := by
  have hpart : hammingBall a r = (Finset.range (r + 1)).biUnion (fun w => hammingSphere a w) := by
    ext z
    simp only [hammingBall, hammingSphere, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h => ⟨hammingDist a z, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨w, hw, heq⟩ => heq ▸ Nat.lt_succ_iff.1 hw⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => card_hammingSphere a w
  · intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z h1 h2
    have e1 := (Finset.mem_filter.1 h1).2
    have e2 := (Finset.mem_filter.1 h2).2
    exact hne (e1.symm.trans e2)

private theorem choose_shift_le {k r : ℕ} (hr : r ≤ k) (j d : ℕ) (hjd : j + d ≤ r) :
    (Nat.choose k j : ℝ) ≤
      ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ d * (Nat.choose k (j + d) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hjd' : j + d ≤ r := by omega
    have hprev := ih hjd'
    have hstep_nat : (k - (j + d)) * Nat.choose k (j + d) =
        (j + d + 1) * Nat.choose k (j + d + 1) := by
      have h1 := Nat.choose_succ_right_eq k (j + d)
      linarith
    have hstep_real : ((k - (j + d) : ℕ) : ℝ) * (Nat.choose k (j + d) : ℝ) =
        ((j + d + 1 : ℕ) : ℝ) * (Nat.choose k (j + d + 1) : ℝ) := by
      exact_mod_cast hstep_nat
    have hden_pos : (0 : ℝ) < ((k - (j + d) : ℕ) : ℝ) := by
      have : 1 ≤ k - (j + d) := by omega
      exact_mod_cast this
    have hden2_pos : (0 : ℝ) < ((k - r + 1 : ℕ) : ℝ) := by positivity
    have hfrac : ((j + d + 1 : ℕ) : ℝ) / ((k - (j + d) : ℕ) : ℝ) ≤
        (r : ℝ) / ((k - r + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hden2_pos]
      have h1 : j + d + 1 ≤ r := by omega
      have h2 : k - r + 1 ≤ k - (j + d) := by omega
      have h1R : ((j + d + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
      have h2R : ((k - r + 1 : ℕ) : ℝ) ≤ ((k - (j + d) : ℕ) : ℝ) := by exact_mod_cast h2
      nlinarith
    have hone : (Nat.choose k (j + d) : ℝ) ≤
        ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (Nat.choose k (j + d + 1) : ℝ) := by
      have hdiv : (Nat.choose k (j + d) : ℝ) =
          (((j + d + 1 : ℕ) : ℝ) / ((k - (j + d) : ℕ) : ℝ)) *
          (Nat.choose k (j + d + 1) : ℝ) := by
        field_simp [hden_pos.ne']
        linarith [hstep_real]
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
    have hq_nn : 0 ≤ ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ d := by positivity
    calc (Nat.choose k j : ℝ)
        ≤ ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ d * (Nat.choose k (j + d) : ℝ) := hprev
      _ ≤ ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ d *
          (((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) * (Nat.choose k (j + d + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hone hq_nn
      _ = ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ (d + 1) *
          (Nat.choose k (j + (d + 1)) : ℝ) := by
          rw [pow_succ]; ring_nf

/-- Outermost `L` shells of a Hamming ball of radius `r` carry at least half its volume whenever
`(r / (k - r + 1))^L ≤ 1/2`. -/
private theorem outermost_shells_half_volume {k r L : ℕ} (hr : r ≤ k) (hLr : L ≤ r)
    (hqL : ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ L ≤ 1 / 2) :
    (1 / 2 : ℝ) * ∑ w ∈ Finset.range (r + 1), (Nat.choose k w : ℝ) ≤
      ∑ w ∈ Finset.Icc (r - L + 1) r, (Nat.choose k w : ℝ) := by
  have htail : ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k w : ℝ) ≤
      (1 / 2 : ℝ) * ∑ w ∈ Finset.range (r + 1), (Nat.choose k w : ℝ) := by
    calc ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k w : ℝ)
        ≤ ∑ w ∈ Finset.range (r - L + 1),
            ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ L * (Nat.choose k (w + L) : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hw' : w + L ≤ r := by have := Finset.mem_range.1 hw; omega
          exact choose_shift_le hr w L hw'
      _ = ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ L *
            ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k (w + L) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k (w + L) : ℝ) :=
          mul_le_mul_of_nonneg_right hqL (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ∑ w ∈ Finset.range (r + 1), (Nat.choose k w : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hinj : (Finset.range (r - L + 1)).image (· + L) ⊆ Finset.range (r + 1) := by
            intro y hy
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
            have := Finset.mem_range.1 hw
            exact Finset.mem_range.2 (by omega)
          calc ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k (w + L) : ℝ)
              = ∑ y ∈ (Finset.range (r - L + 1)).image (· + L), (Nat.choose k y : ℝ) := by
                rw [Finset.sum_image fun a _ b _ h => by omega]
            _ ≤ ∑ y ∈ Finset.range (r + 1), (Nat.choose k y : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => Nat.cast_nonneg _
  have hsplit : ∑ w ∈ Finset.range (r + 1), (Nat.choose k w : ℝ) =
      ∑ w ∈ Finset.range (r - L + 1), (Nat.choose k w : ℝ) +
      ∑ w ∈ Finset.Icc (r - L + 1) r, (Nat.choose k w : ℝ) := by
    have hunion : Finset.range (r + 1) =
        Finset.range (r - L + 1) ∪ Finset.Icc (r - L + 1) r := by
      ext w; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (r - L + 1)) (Finset.Icc (r - L + 1) r) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_range] at h1
      simp only [Finset.mem_Icc] at h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  linarith

/-! ## Section 4: Hypergeometric Moments (Vandermonde) and Single-Shell Intersection -/

private theorem card_hsphere_inter_hball_ge {k : ℕ} (a b : BitString k) {w r : ℕ}
    (hwr : w ≤ r) (hwm : hammingDist a b ≤ w) :
    ∑ u ∈ (Finset.range (hammingDist a b + 1)).filter (fun u => hammingDist a b ≤ 2 * u),
      Nat.choose (hammingDist a b) u * Nat.choose (k - hammingDist a b) (w - u) ≤
      (hammingSphere a w ∩ hammingBall b r).card := by
  set D : Finset (Fin k) := Finset.univ.filter fun i => a i ≠ b i
  set E : Finset (Fin k) := Finset.univ \ D
  set m := hammingDist a b
  have hD_card : D.card = m := rfl
  have hE_card : E.card = k - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
      hD_card]
  have hDE_disj : Disjoint D E := Finset.disjoint_sdiff
  let U := (Finset.range (m + 1)).filter (fun u => m ≤ 2 * u)
  let pairSet (u : ℕ) : Finset (Finset (Fin k) × Finset (Fin k)) :=
    D.powersetCard u ×ˢ E.powersetCard (w - u)
  let mkStr (p : Finset (Fin k) × Finset (Fin k)) : BitString k :=
    fun i => if i ∈ p.1 ∪ p.2 then !a i else a i
  let allPairs : Finset (Finset (Fin k) × Finset (Fin k)) := U.biUnion pairSet
  have hall_card : allPairs.card =
      ∑ u ∈ U, Nat.choose m u * Nat.choose (k - m) (w - u) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        hD_card, hE_card]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      have c1 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 h1).1).2
      have c2 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 h2).1).2
      exact hne (c1.symm.trans c2)
  rw [← hall_card]
  refine Finset.card_le_card_of_injOn mkStr ?_ ?_
  · intro p hp
    obtain ⟨u, huU, hp_mem⟩ := Finset.mem_biUnion.1 hp
    have hu_le_m : u ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 huU).1)
    have h2u : m ≤ 2 * u := (Finset.mem_filter.1 huU).2
    have hp1 := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp_mem).1
    have hp2 := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp_mem).2
    have hdisj12 : Disjoint p.1 p.2 := Disjoint.mono hp1.1 hp2.1 hDE_disj
    have hda : hammingDist a (mkStr p) = w := by
      have hset : (Finset.univ.filter fun i => a i ≠ mkStr p i) = p.1 ∪ p.2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkStr]
        by_cases hi : i ∈ p.1 ∪ p.2
        · simp [hi]
        · simp [hi]
      unfold hammingDist
      rw [hset, Finset.card_union_of_disjoint hdisj12, hp1.2, hp2.2]
      omega
    have hdb : hammingDist b (mkStr p) ≤ r := by
      have hset : (Finset.univ.filter fun i => b i ≠ mkStr p i) = (D \ p.1) ∪ p.2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, mkStr]
        by_cases hiD : i ∈ D
        · have hab : a i ≠ b i := (Finset.mem_filter.1 hiD).2
          have hi2 : i ∉ p.2 := fun h => Finset.disjoint_left.1 hDE_disj hiD (hp2.1 h)
          by_cases hi1 : i ∈ p.1
          · have hbi : b i = !a i := by cases ha : a i <;> cases hb : b i <;> simp_all
            simp [hiD, hi1, hi2, hbi]
          · simp [hiD, hi1, hi2, hab.symm]
        · have hab : a i = b i := by
            by_contra hne; exact hiD (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
          have hi1 : i ∉ p.1 := fun h => hiD (hp1.1 h)
          by_cases hi2 : i ∈ p.2
          · simp [hiD, hi1, hi2, hab]
          · simp [hiD, hi1, hi2, hab]
      have hdisj' : Disjoint (D \ p.1) p.2 :=
        Disjoint.mono Finset.sdiff_subset hp2.1 hDE_disj
      unfold hammingDist
      rw [hset, Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hp1.1,
        hD_card, hp1.2, hp2.2]
      omega
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hda⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hdb⟩⟩
  · intro p hp q hq heq
    obtain ⟨_, _, hp_mem⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨_, _, hq_mem⟩ := Finset.mem_biUnion.1 hq
    have hp1 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp_mem).1).1
    have hp2 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp_mem).2).1
    have hq1 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hq_mem).1).1
    have hq2 := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hq_mem).2).1
    have hunion : p.1 ∪ p.2 = q.1 ∪ q.2 := by
      ext i
      have hi := congrFun heq i
      simp only [mkStr] at hi
      by_cases hp' : i ∈ p.1 ∪ p.2 <;> by_cases hq' : i ∈ q.1 ∪ q.2 <;> simp_all
    ext i
    · constructor <;> intro hi
      · have hmem : i ∈ q.1 ∪ q.2 := hunion ▸ Finset.mem_union_left _ hi
        rcases Finset.mem_union.1 hmem with h | h
        · exact h
        · exact absurd (hq2 h) (Finset.disjoint_left.1 hDE_disj (hp1 hi))
      · have hmem : i ∈ p.1 ∪ p.2 := hunion.symm ▸ Finset.mem_union_left _ hi
        rcases Finset.mem_union.1 hmem with h | h
        · exact h
        · exact absurd (hp2 h) (Finset.disjoint_left.1 hDE_disj (hq1 hi))
    · constructor <;> intro hi
      · have hmem : i ∈ q.1 ∪ q.2 := hunion ▸ Finset.mem_union_right _ hi
        rcases Finset.mem_union.1 hmem with h | h
        · exact absurd (hp2 hi) (Finset.disjoint_left.1 hDE_disj (hq1 h))
        · exact h
      · have hmem : i ∈ p.1 ∪ p.2 := hunion.symm ▸ Finset.mem_union_right _ hi
        rcases Finset.mem_union.1 hmem with h | h
        · exact absurd (hq2 hi) (Finset.disjoint_left.1 hDE_disj (hp1 h))
        · exact h

private theorem vandermonde_sum {k m w : ℕ} (hmk : m ≤ k) (hmw : m ≤ w) :
    ∑ u ∈ Finset.range (m + 1), Nat.choose m u * Nat.choose (k - m) (w - u) =
      Nat.choose k w := by
  have hv := Nat.add_choose_eq m (k - m) w
  have hkm : m + (k - m) = k := Nat.add_sub_cancel' hmk
  rw [hkm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => Nat.choose m a * Nat.choose (k - m) b)] at hv
  rw [hv]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmw)) fun u hu hnot => ?_
  have hgt : m < u := by
    simp only [Finset.mem_range] at hu hnot; omega
  rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

private theorem mul_choose_eq {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    r * Nat.choose n r = n * Nat.choose (n - 1) (r - 1) := by
  have h1 : n = (n - 1) + 1 := by omega
  have h2 : r = (r - 1) + 1 := by omega
  have hc := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
  rw [← h1, ← h2] at hc
  linarith

private theorem hypergeom_mean_sum {k m w : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) (hmw : m ≤ w) :
    ∑ u ∈ Finset.range (m + 1), u * (Nat.choose m u * Nat.choose (k - m) (w - u)) =
      m * Nat.choose (k - 1) (w - 1) := by
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  have hterm : ∀ j ∈ Finset.range m,
      (j + 1) * (Nat.choose m (j + 1) * Nat.choose (k - m) (w - (j + 1))) =
        m * (Nat.choose (m - 1) j * Nat.choose ((k - 1) - (m - 1)) ((w - 1) - j)) := by
    intro j _
    have hch : (j + 1) * Nat.choose m (j + 1) = m * Nat.choose (m - 1) j := by
      simpa using mul_choose_eq hm1 (Nat.succ_pos j)
    have hsub1 : (k - 1) - (m - 1) = k - m := by omega
    have hsub2 : (w - 1) - j = w - (j + 1) := by omega
    rw [hsub1, hsub2, ← mul_assoc, hch, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvr := vandermonde_sum (k := k - 1) (m := m - 1) (w := w - 1) (by omega) (by omega)
  have hmr : m - 1 + 1 = m := by omega
  rw [hmr] at hvr
  rw [hvr]

private theorem hypergeom_falling2_sum {k m w : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k) (hmw : m ≤ w) :
    ∑ u ∈ Finset.range (m + 1), u * (u - 1) * (Nat.choose m u * Nat.choose (k - m) (w - u)) =
      m * (m - 1) * Nat.choose (k - 2) (w - 2) := by
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  have hm1 : m = (m - 1) + 1 := by omega
  have hsplit : ∑ x ∈ Finset.range m,
      (x + 1) * (x + 1 - 1) * (Nat.choose m (x + 1) * Nat.choose (k - m) (w - (x + 1))) =
      ∑ j ∈ Finset.range (m - 1),
        (j + 2) * (j + 1) * (Nat.choose m (j + 2) * Nat.choose (k - m) (w - (j + 2))) := by
    conv_lhs => arg 1; rw [hm1]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_self, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : j + 1 + 1 - 1 = j + 1 := by omega
    rw [h1]
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.range (m - 1),
      (j + 2) * (j + 1) * (Nat.choose m (j + 2) * Nat.choose (k - m) (w - (j + 2))) =
        m * (m - 1) *
          (Nat.choose (m - 2) j * Nat.choose ((k - 2) - (m - 2)) ((w - 2) - j)) := by
    intro j _
    have hch1 : (j + 2) * Nat.choose m (j + 2) = m * Nat.choose (m - 1) (j + 1) := by
      simpa using mul_choose_eq (by omega : 1 ≤ m) (by omega : 1 ≤ j + 2)
    have hch2 : (j + 1) * Nat.choose (m - 1) (j + 1) = (m - 1) * Nat.choose (m - 2) j := by
      have hm11 : m - 1 - 1 = m - 2 := by omega
      simpa [hm11] using mul_choose_eq (by omega : 1 ≤ m - 1) (Nat.succ_pos j)
    have hsub1 : (k - 2) - (m - 2) = k - m := by omega
    have hsub2 : (w - 2) - j = w - (j + 2) := by omega
    rw [hsub1, hsub2]
    calc (j + 2) * (j + 1) * (Nat.choose m (j + 2) * Nat.choose (k - m) (w - (j + 2)))
        = (j + 1) * ((j + 2) * Nat.choose m (j + 2)) * Nat.choose (k - m) (w - (j + 2)) := by ring
      _ = m * ((j + 1) * Nat.choose (m - 1) (j + 1)) * Nat.choose (k - m) (w - (j + 2)) := by
          rw [hch1]; ring
      _ = m * (m - 1) * (Nat.choose (m - 2) j * Nat.choose (k - m) (w - (j + 2))) := by
          rw [hch2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvr := vandermonde_sum (k := k - 2) (m := m - 2) (w := w - 2) (by omega) (by omega)
  have hmr : m - 2 + 1 = m - 1 := by omega
  rw [hmr] at hvr
  rw [hvr]

/-- Variance bound `Var(u) ≤ m / 4` for `u ~ Hypergeometric(k, m, w)`. -/
private theorem hypergeom_variance_le {k m w : ℕ} (hm2 : 2 ≤ m) (hmw : m ≤ w) (hwk : w ≤ k) :
    let μ : ℝ := (m : ℝ) * (w : ℝ) / (k : ℝ)
    (∑ u ∈ Finset.range (m + 1),
      ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) - μ) ^ 2) ≤
      ((m : ℝ) / 4) * (Nat.choose k w : ℝ) := by
  intro μ
  have hk2 : 2 ≤ k := by omega
  have hmk : m ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hS0 : (∑ u ∈ Finset.range (m + 1),
      ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ)) = (Nat.choose k w : ℝ) := by
    exact_mod_cast vandermonde_sum hmk hmw
  have hch1 : w * Nat.choose k w = k * Nat.choose (k - 1) (w - 1) :=
    mul_choose_eq (by omega) (by omega)
  have hch2 : (w - 1) * Nat.choose (k - 1) (w - 1) = (k - 1) * Nat.choose (k - 2) (w - 2) :=
    mul_choose_eq (by omega) (by omega)
  have hS1_nat : k * (m * Nat.choose (k - 1) (w - 1)) = m * w * Nat.choose k w := by
    calc k * (m * Nat.choose (k - 1) (w - 1)) = m * (k * Nat.choose (k - 1) (w - 1)) := by ring
      _ = m * (w * Nat.choose k w) := by rw [← hch1]
      _ = m * w * Nat.choose k w := by ring
  have hS1 : (∑ u ∈ Finset.range (m + 1),
      ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * (u : ℝ)) =
      μ * (Nat.choose k w : ℝ) := by
    have hsum : (∑ u ∈ Finset.range (m + 1),
        ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * (u : ℝ)) =
        ((m * Nat.choose (k - 1) (w - 1) : ℕ) : ℝ) := by
      have := hypergeom_mean_sum (by omega : 1 ≤ m) hmk hmw
      have hcast : ((∑ u ∈ Finset.range (m + 1),
          u * (Nat.choose m u * Nat.choose (k - m) (w - u)) : ℕ) : ℝ) =
          ((m * Nat.choose (k - 1) (w - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [← hcast, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by push_cast; ring
    rw [hsum]
    have hR : (k : ℝ) * ((m * Nat.choose (k - 1) (w - 1) : ℕ) : ℝ) =
        (m : ℝ) * (w : ℝ) * (Nat.choose k w : ℝ) := by exact_mod_cast hS1_nat
    simp only [μ]
    field_simp [hk_pos.ne']
    linarith
  have hS2_nat : k * (k - 1) * (m * (m - 1) * Nat.choose (k - 2) (w - 2)) =
      m * (m - 1) * w * (w - 1) * Nat.choose k w := by
    calc k * (k - 1) * (m * (m - 1) * Nat.choose (k - 2) (w - 2))
        = m * (m - 1) * k * ((k - 1) * Nat.choose (k - 2) (w - 2)) := by ring
      _ = m * (m - 1) * k * ((w - 1) * Nat.choose (k - 1) (w - 1)) := by rw [← hch2]
      _ = m * (m - 1) * (w - 1) * (k * Nat.choose (k - 1) (w - 1)) := by ring
      _ = m * (m - 1) * (w - 1) * (w * Nat.choose k w) := by rw [← hch1]
      _ = m * (m - 1) * w * (w - 1) * Nat.choose k w := by ring
  have hS2 : (∑ u ∈ Finset.range (m + 1),
      ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) * ((u : ℝ) - 1))) =
      ((m : ℝ) * ((m : ℝ) - 1) * (w : ℝ) * ((w : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1))) *
      (Nat.choose k w : ℝ) := by
    have hsum : (∑ u ∈ Finset.range (m + 1),
        ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) * ((u : ℝ) - 1))) =
        ((m * (m - 1) * Nat.choose (k - 2) (w - 2) : ℕ) : ℝ) := by
      have := hypergeom_falling2_sum hm2 hmk hmw
      have hcast : ((∑ u ∈ Finset.range (m + 1),
          u * (u - 1) * (Nat.choose m u * Nat.choose (k - m) (w - u)) : ℕ) : ℝ) =
          ((m * (m - 1) * Nat.choose (k - 2) (w - 2) : ℕ) : ℝ) := by exact_mod_cast this
      rw [← hcast, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases u with
      | zero => simp
      | succ u' => push_cast; ring
    rw [hsum]
    have hR : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((m * (m - 1) * Nat.choose (k - 2) (w - 2) : ℕ) : ℝ) =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (w : ℝ) * ((w - 1 : ℕ) : ℝ) * (Nat.choose k w : ℝ) := by
      exact_mod_cast hS2_nat
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hmm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hwm1 : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one]
    rw [hkm1, hmm1, hwm1] at hR
    have hk1ne : (k : ℝ) - 1 ≠ 0 := by linarith [hkm1, hk1_pos]
    field_simp [hk_pos.ne', hk1ne]
    linarith
  -- Expand `∑ P(u) * (u - μ)^2 = E[u(u-1)] + E[u] - μ^2`.
  have hexpand : (∑ u ∈ Finset.range (m + 1),
      ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) - μ) ^ 2) =
      (((m : ℝ) * (w : ℝ) * ((k : ℝ) - (w : ℝ)) * ((k : ℝ) - (m : ℝ))) /
        ((k : ℝ) ^ 2 * ((k : ℝ) - 1))) * (Nat.choose k w : ℝ) := by
    have hterm : ∀ u : ℕ,
        ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) - μ) ^ 2 =
        ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) +
        (1 - 2 * μ) * (((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) * (u : ℝ)) +
        μ ^ 2 * ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) := fun u => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hS0, hS1, hS2]
    have hk1ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    simp only [μ]
    field_simp [hk_pos.ne', hk1ne]
    ring
  rw [hexpand]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hk1_pos' : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hkm_le : (k : ℝ) - (m : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hw_le : (w : ℝ) * ((k : ℝ) - (w : ℝ)) ≤ (k : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((w : ℝ) - (k : ℝ) / 2)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2 * ((k : ℝ) - 1))]
  have h1 : (m : ℝ) * (w : ℝ) * ((k : ℝ) - (w : ℝ)) * ((k : ℝ) - (m : ℝ)) ≤
      (m : ℝ) * ((k : ℝ) ^ 2 / 4) * ((k : ℝ) - 1) := by
    have hmw_nn : 0 ≤ (m : ℝ) * ((w : ℝ) * ((k : ℝ) - (w : ℝ))) := by
      have hkw : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hwk
      exact mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (Nat.cast_nonneg w) (by linarith))
    calc (m : ℝ) * (w : ℝ) * ((k : ℝ) - (w : ℝ)) * ((k : ℝ) - (m : ℝ))
        = ((m : ℝ) * ((w : ℝ) * ((k : ℝ) - (w : ℝ)))) * ((k : ℝ) - (m : ℝ)) := by ring
      _ ≤ ((m : ℝ) * ((w : ℝ) * ((k : ℝ) - (w : ℝ)))) * ((k : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hkm_le hmw_nn
      _ ≤ ((m : ℝ) * ((k : ℝ) ^ 2 / 4)) * ((k : ℝ) - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hk1_pos'.le
          exact mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg m)
  linarith

/-- Ratio lower bound on `C(k - m, w - u - d) / C(k - m, w - u)` for the symmetric pairing step. -/
private theorem choose_ratio_down_ge {N j : ℕ} {ε : ℝ} (hε1 : ε ≤ 1)
    (d : ℕ) (hdj : d ≤ j) (hjN : j ≤ N)
    (hstep : ∀ s < d, (N + 1 : ℝ) - 2 * ((j - s : ℕ) : ℝ) ≤
      ε * (((N - (j - s) + 1 : ℕ) : ℝ))) :
    (1 - ε) ^ d * (Nat.choose N j : ℝ) ≤ (Nat.choose N (j - d) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (fun s hs => hstep s (by omega))
    have hjd_pos : 1 ≤ j - d := by omega
    have hnat : (N - (j - d) + 1) * Nat.choose N (j - d - 1) = (j - d) * Nat.choose N (j - d) := by
      have h1 : j - d = (j - d - 1) + 1 := by omega
      have h2 : N - (j - d - 1) = N - (j - d) + 1 := by omega
      have hc := Nat.choose_succ_right_eq N (j - d - 1)
      rw [← h1, h2] at hc
      linarith
    have hreal : ((N - (j - d) + 1 : ℕ) : ℝ) * (Nat.choose N (j - d - 1) : ℝ) =
        ((j - d : ℕ) : ℝ) * (Nat.choose N (j - d) : ℝ) := by exact_mod_cast hnat
    have hbd := hstep d (Nat.lt_succ_self d)
    have hden_pos : (0 : ℝ) < ((N - (j - d) + 1 : ℕ) : ℝ) := by positivity
    have hcoeff : (1 - ε) * ((N - (j - d) + 1 : ℕ) : ℝ) ≤ ((j - d : ℕ) : ℝ) := by
      have hsub : ((N - (j - d) + 1 : ℕ) : ℝ) = (N : ℝ) - ((j - d : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : j - d ≤ N), Nat.cast_one]
      linarith
    have hone : (1 - ε) * (Nat.choose N (j - d) : ℝ) ≤ (Nat.choose N (j - (d + 1)) : ℝ) := by
      have hsub : j - (d + 1) = j - d - 1 := by omega
      rw [hsub]
      have hmul : ((N - (j - d) + 1 : ℕ) : ℝ) * ((1 - ε) * (Nat.choose N (j - d) : ℝ)) ≤
          ((N - (j - d) + 1 : ℕ) : ℝ) * (Nat.choose N (j - d - 1) : ℝ) := by
        rw [hreal]
        calc ((N - (j - d) + 1 : ℕ) : ℝ) * ((1 - ε) * (Nat.choose N (j - d) : ℝ))
            = ((1 - ε) * ((N - (j - d) + 1 : ℕ) : ℝ)) * (Nat.choose N (j - d) : ℝ) := by ring
          _ ≤ ((j - d : ℕ) : ℝ) * (Nat.choose N (j - d) : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left hmul hden_pos
    calc (1 - ε) ^ (d + 1) * (Nat.choose N j : ℝ)
        = (1 - ε) * ((1 - ε) ^ d * (Nat.choose N j : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (1 - ε) * (Nat.choose N (j - d) : ℝ) :=
          mul_le_mul_of_nonneg_left hprev (by linarith)
      _ ≤ (Nat.choose N (j - (d + 1)) : ℝ) := hone

private theorem log_le_div_10000 {k : ℕ} (hk : 1000000 ≤ k) :
    Real.log (k : ℝ) ≤ (k : ℝ) / 10000 := by
  have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsq1 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk_pos
  have hsq2 : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.2 hsq1
  have hlog4 : Real.log (k : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (k : ℝ))) := by
    rw [Real.log_sqrt hsq1.le, Real.log_sqrt hk_pos.le]; ring
  have hle1 : Real.log (Real.sqrt (Real.sqrt (k : ℝ))) ≤
      Real.sqrt (Real.sqrt (k : ℝ)) / 2 := by
    have hsplit : Real.log (Real.sqrt (Real.sqrt (k : ℝ))) =
        Real.log (Real.sqrt (Real.sqrt (k : ℝ)) / 2) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (Real.sqrt (k : ℝ)) / 2)
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hk3 : (20000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 3 := by
    have h1 : (1000000 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hkR 3
    have h2 : (20000 : ℝ) ^ 4 ≤ (1000000 : ℝ) ^ 3 := by norm_num
    linarith
  have h1 : (20000 : ℝ) ^ 4 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    have : (20000 : ℝ) ^ 4 * (k : ℝ) ≤ (k : ℝ) ^ 3 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hk3 hk_pos.le
    linarith [show (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 by ring]
  have h2 : (20000 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 4 = (20000 : ℝ) ^ 4 * (k : ℝ) := by
    calc (20000 * Real.sqrt (Real.sqrt (k : ℝ))) ^ 4
        = (20000 : ℝ) ^ 4 * ((Real.sqrt (Real.sqrt (k : ℝ))) ^ 2) ^ 2 := by ring
      _ = (20000 : ℝ) ^ 4 * (Real.sqrt (k : ℝ)) ^ 2 := by rw [Real.sq_sqrt hsq1.le]
      _ = (20000 : ℝ) ^ 4 * (k : ℝ) := by rw [Real.sq_sqrt hk_pos.le]
  have h3 : 20000 * Real.sqrt (Real.sqrt (k : ℝ)) ≤ (k : ℝ) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hk_pos.le (by linarith)
  linarith

private theorem log_ge_one_of_large {k : ℕ} (hk : 1000000 ≤ k) :
    1 ≤ Real.log (k : ℝ) := by
  have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have := Real.exp_one_lt_d9
  exact (Real.le_log_iff_exp_le hk_pos).2 (by linarith)

/-- Single-shell intersection lower bound: for `k ≥ 10^6`, `m ≤ k / (40000 * log k)`, and
`w ∈ [r - ⌊√k⌋ + 1, r]`, at least `1/4` of the Hamming sphere `S_a(w)` lies inside `B_b(r)`. -/
private theorem single_shell_inter_ge {k m w : ℕ} (hk : 1000000 ≤ k)
    (hm_le : (m : ℝ) ≤ (k : ℝ) / (40000 * Real.log (k : ℝ)))
    (hw_lo : (k : ℝ) / 2 - 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (w : ℝ))
    (hw_hi : (w : ℝ) ≤ (k : ℝ) / 2) :
    (1 / 4 : ℝ) * (Nat.choose k w : ℝ) ≤
      ∑ u ∈ (Finset.range (m + 1)).filter (fun u => m ≤ 2 * u),
        ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ) := by
  have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge : 1 ≤ Real.log (k : ℝ) := log_ge_one_of_large hk
  have hlog_le_10k : Real.log (k : ℝ) ≤ (k : ℝ) / 10000 := log_le_div_10000 hk
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) / 100 := by linarith
  have hsqrt_klog : Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) / 10 := by
    have h1 : (k : ℝ) * Real.log (k : ℝ) ≤ ((k : ℝ) / 10) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
  have hw_ge_k4 : (k : ℝ) / 4 ≤ (w : ℝ) := by linarith
  have hm_le_k40000 : (m : ℝ) ≤ (k : ℝ) / 40000 := by
    calc (m : ℝ) ≤ (k : ℝ) / (40000 * Real.log (k : ℝ)) := hm_le
      _ ≤ (k : ℝ) / (40000 * 1) := by gcongr
      _ = (k : ℝ) / 40000 := by ring
  -- Handle `m = 0` and `m = 1` directly.
  by_cases hm0 : m = 0
  · subst hm0
    have hfilt : (Finset.range 1).filter (fun u => 0 ≤ 2 * u) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.sub_zero, one_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose k w)]
  · by_cases hm1 : m = 1
    · subst hm1
      have hfilt : (Finset.range 2).filter (fun u => 1 ≤ 2 * u) = {1} := by decide
      rw [hfilt, Finset.sum_singleton, Nat.choose_self, one_mul]
      have hw1 : 1 ≤ w := by
        have : (1 : ℝ) ≤ (w : ℝ) := by linarith
        exact_mod_cast this
      have hch_nat : w * Nat.choose k w = k * Nat.choose (k - 1) (w - 1) :=
        mul_choose_eq (by omega) hw1
      have hch_R : (w : ℝ) * (Nat.choose k w : ℝ) = (k : ℝ) * (Nat.choose (k - 1) (w - 1) : ℝ) := by
        exact_mod_cast hch_nat
      have : (k : ℝ) * ((1 / 4 : ℝ) * (Nat.choose k w : ℝ)) ≤
          (k : ℝ) * (Nat.choose (k - 1) (w - 1) : ℝ) := by
        rw [← hch_R]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose k w)]
      exact le_of_mul_le_mul_left this hk_pos
    · -- Main case `m ≥ 2`.
      have hm2 : 2 ≤ m := by omega
      have hmw : m ≤ w := by
        have : (m : ℝ) ≤ (w : ℝ) := by linarith
        exact_mod_cast this
      have hwk : w ≤ k := by
        have : (w : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      have hmk : m ≤ k := by omega
      let P (u : ℕ) : ℝ := ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ)
      have hP_nn : ∀ u, 0 ≤ P u := fun u => Nat.cast_nonneg _
      have htotal : ∑ u ∈ Finset.range (m + 1), P u = (Nat.choose k w : ℝ) := by
        change (∑ u ∈ Finset.range (m + 1),
          ((Nat.choose m u * Nat.choose (k - m) (w - u) : ℕ) : ℝ)) = (Nat.choose k w : ℝ)
        exact_mod_cast vandermonde_sum hmk hmw
      set μ : ℝ := (m : ℝ) * (w : ℝ) / (k : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      -- 1. Chebyshev: `∑_{|u - μ| ≤ √m} P(u) ≥ (3 / 4) * C(k, w)`.
      let Good : Finset ℕ :=
        (Finset.range (m + 1)).filter (fun u : ℕ => |(u : ℝ) - μ| ≤ Real.sqrt (m : ℝ))
      let Bad : Finset ℕ :=
        (Finset.range (m + 1)).filter (fun u : ℕ => ¬ |(u : ℝ) - μ| ≤ Real.sqrt (m : ℝ))
      have hBad_le : ∑ u ∈ Bad, P u ≤ (1 / 4 : ℝ) * (Nat.choose k w : ℝ) := by
        have hvar := hypergeom_variance_le hm2 hmw hwk
        have h1 : (m : ℝ) * ∑ u ∈ Bad, P u ≤ ∑ u ∈ Bad, P u * ((u : ℝ) - μ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u hu => ?_
          have hgt : Real.sqrt (m : ℝ) < |(u : ℝ) - μ| := not_le.1 (Finset.mem_filter.1 hu).2
          have hsq : (m : ℝ) ≤ ((u : ℝ) - μ) ^ 2 := by
            rw [← Real.sq_sqrt hm_pos.le, ← sq_abs ((u : ℝ) - μ)]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2
          calc (m : ℝ) * P u = P u * (m : ℝ) := mul_comm _ _
            _ ≤ P u * ((u : ℝ) - μ) ^ 2 := mul_le_mul_of_nonneg_left hsq (hP_nn u)
        have h2 : ∑ u ∈ Bad, P u * ((u : ℝ) - μ) ^ 2 ≤
            ∑ u ∈ Finset.range (m + 1), P u * ((u : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ => mul_nonneg (hP_nn u) (sq_nonneg _)
        have h3 : (m : ℝ) * ∑ u ∈ Bad, P u ≤ (m : ℝ) * ((1 / 4 : ℝ) * (Nat.choose k w : ℝ)) := by
          calc (m : ℝ) * ∑ u ∈ Bad, P u ≤ ((m : ℝ) / 4) * (Nat.choose k w : ℝ) :=
                (h1.trans h2).trans hvar
            _ = (m : ℝ) * ((1 / 4 : ℝ) * (Nat.choose k w : ℝ)) := by ring
        exact le_of_mul_le_mul_left h3 hm_pos
      have hGood_ge : (3 / 4 : ℝ) * (Nat.choose k w : ℝ) ≤ ∑ u ∈ Good, P u := by
        have hsplit : ∑ u ∈ Good, P u + ∑ u ∈ Bad, P u = ∑ u ∈ Finset.range (m + 1), P u :=
          Finset.sum_filter_add_sum_filter_not _ _ _
        linarith [htotal, hBad_le]
      -- 2. Split `Good` into `Hi` (`2u ≥ m`) and `Mid` (`2u < m` and `|u - μ| ≤ √m`).
      let Hi : Finset ℕ := (Finset.range (m + 1)).filter (fun u : ℕ => m ≤ 2 * u)
      let Mid : Finset ℕ := Good.filter (fun u : ℕ => 2 * u < m)
      have hGood_le : ∑ u ∈ Good, P u ≤ ∑ u ∈ Hi, P u + ∑ u ∈ Mid, P u := by
        have hsub : Good ⊆ Hi ∪ Mid := by
          intro u hu
          by_cases h2u : m ≤ 2 * u
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, h2u⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, by omega⟩)
        have hunion_le : ∑ u ∈ Hi ∪ Mid, P u ≤ ∑ u ∈ Hi, P u + ∑ u ∈ Mid, P u := by
          have h := Finset.sum_union_inter (s₁ := Hi) (s₂ := Mid) (f := P)
          have hnn : 0 ≤ ∑ u ∈ Hi ∩ Mid, P u := Finset.sum_nonneg fun u _ => hP_nn u
          linarith
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hP_nn u).trans hunion_le
      -- 3. Symmetric pairing `u ↦ m - u` shows `(1 / 2) * P u ≤ P (m - u)` for `u ∈ Mid`.
      have hpair : ∀ u ∈ Mid, (1 / 2 : ℝ) * P u ≤ P (m - u) := by
        intro u hu
        have hu_good := (Finset.mem_filter.1 hu).1
        have hu_lt : 2 * u < m := (Finset.mem_filter.1 hu).2
        have hu_dist : |(u : ℝ) - μ| ≤ Real.sqrt (m : ℝ) := (Finset.mem_filter.1 hu_good).2
        have hμ_gap : (m : ℝ) / 2 - μ ≤ Real.sqrt (m : ℝ) / 100 := by
          have h1 : (m : ℝ) / 2 - μ = (m : ℝ) * ((k : ℝ) / 2 - (w : ℝ)) / (k : ℝ) := by
            simp only [μ]; field_simp [hk_pos.ne']
          rw [h1]
          have h2 : (k : ℝ) / 2 - (w : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
            linarith
          have hmlog : (m : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) / 40000 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 40000 * Real.log (k : ℝ))).1 hm_le
            linarith
          have hsq : ((m : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ)) ^ 2 ≤
              (Real.sqrt (m : ℝ) / 100) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              div_pow, Real.sq_sqrt hm_pos.le]
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hstep : (m : ℝ) ^ 2 * (2 ^ 2 * ((k : ℝ) * Real.log (k : ℝ))) * 100 ^ 2 =
                ((m : ℝ) * (k : ℝ)) * (40000 * ((m : ℝ) * Real.log (k : ℝ))) := by ring
            have hstep2 : (m : ℝ) * (k : ℝ) ^ 2 = ((m : ℝ) * (k : ℝ)) * (k : ℝ) := by ring
            rw [hstep, hstep2]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h_lhs_nn : 0 ≤ (m : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ) :=
            by positivity
          have h_rhs_nn : 0 ≤ Real.sqrt (m : ℝ) / 100 := by positivity
          have h3 : (m : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ) ≤
              Real.sqrt (m : ℝ) / 100 := by nlinarith
          calc (m : ℝ) * ((k : ℝ) / 2 - (w : ℝ)) / (k : ℝ)
              ≤ (m : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ) := by gcongr
            _ ≤ Real.sqrt (m : ℝ) / 100 := h3
        set Δ : ℕ := m - 2 * u
        have hΔ_le : (Δ : ℝ) ≤ 3 * Real.sqrt (m : ℝ) := by
          have hΔR : (Δ : ℝ) = (m : ℝ) - 2 * (u : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 * u ≤ m)]; push_cast; ring
          have hμ_u : μ - (u : ℝ) ≤ Real.sqrt (m : ℝ) := by
            have := neg_le_of_abs_le hu_dist; linarith
          linarith [Real.sqrt_nonneg (m : ℝ)]
        set ε : ℝ := 24 * Real.sqrt (Real.log (k : ℝ) / (k : ℝ))
        have hε_nn : 0 ≤ ε := by positivity
        have hε_le1 : ε ≤ 1 := by
          have hsq : Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) ≤ 1 / 100 := by
            refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
            rw [div_le_iff₀ hk_pos]
            linarith
          dsimp only [ε]; linarith
        have hwm : w + m ≤ k := by
          have hR : (w : ℝ) + (m : ℝ) ≤ (k : ℝ) := by linarith
          exact_mod_cast hR
        have hratio := choose_ratio_down_ge (N := k - m) (j := w - u) hε_le1 Δ
          (by omega) (by omega) fun s hs => by
          have hjs_R : ((w - u - s : ℕ) : ℝ) = (w : ℝ) - (u : ℝ) - (s : ℝ) := by
            rw [Nat.cast_sub (by omega : s ≤ w - u), Nat.cast_sub (by omega : u ≤ w)]
          have hN_R : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
          have hden_ge : (k : ℝ) / 3 ≤ (((k - m) - (w - u - s) + 1 : ℕ) : ℝ) := by
            have hle_nat : (k - m) - (w - u - s) + 1 ≥ k - m - w := by omega
            have hR : ((k - m - w : ℕ) : ℝ) ≤ (((k - m) - (w - u - s) + 1 : ℕ) : ℝ) := by
              exact_mod_cast hle_nat
            have hsub : ((k - m - w : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) - (w : ℝ) := by
              rw [Nat.cast_sub (by omega : w ≤ k - m), Nat.cast_sub hmk]
            linarith
          have hnum_le : ((k - m : ℕ) : ℝ) + 1 - 2 * ((w - u - s : ℕ) : ℝ) ≤
              8 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
            rw [hN_R, hjs_R]
            have hs_le : (s : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hs.le
            have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
              Real.sqrt_le_sqrt (by nlinarith)
            have h1_le : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              nlinarith
            have hΔR : (Δ : ℝ) = (m : ℝ) - 2 * (u : ℝ) := by
              rw [Nat.cast_sub (by omega : 2 * u ≤ m)]; push_cast; ring
            linarith
          have hmul_eq : ε * ((k : ℝ) / 3) = 8 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
            simp only [ε]
            rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.log (k : ℝ)),
              Real.sqrt_mul hk_pos.le]
            have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk_pos).ne'
            have hdivk : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
              rw [div_eq_iff hsqk, Real.mul_self_sqrt hk_pos.le]
            calc 24 * (Real.sqrt (Real.log (k : ℝ)) / Real.sqrt (k : ℝ)) * ((k : ℝ) / 3)
                = 8 * Real.sqrt (Real.log (k : ℝ)) * ((k : ℝ) / Real.sqrt (k : ℝ)) := by ring
              _ = 8 * Real.sqrt (Real.log (k : ℝ)) * Real.sqrt (k : ℝ) := by rw [hdivk]
              _ = 8 * (Real.sqrt (k : ℝ) * Real.sqrt (Real.log (k : ℝ))) := by ring
          calc ((k - m : ℕ) : ℝ) + 1 - 2 * ((w - u - s : ℕ) : ℝ)
              ≤ 8 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := hnum_le
            _ = ε * ((k : ℝ) / 3) := hmul_eq.symm
            _ ≤ ε * (((k - m) - (w - u - s) + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hden_ge hε_nn
        have hbern : (1 / 2 : ℝ) ≤ (1 - ε) ^ Δ := by
          have hb := one_add_mul_le_pow (a := -ε) (by linarith) Δ
          have hΔε : (Δ : ℝ) * ε ≤ 1 / 2 := by
            have h1 : (Δ : ℝ) * ε ≤ 72 * (Real.sqrt (m : ℝ) *
                Real.sqrt (Real.log (k : ℝ) / (k : ℝ))) := by
              have hle : (Δ : ℝ) * ε ≤ (3 * Real.sqrt (m : ℝ)) * ε :=
                mul_le_mul_of_nonneg_right hΔ_le hε_nn
              dsimp only [ε] at hle ⊢; linarith
            have h2 : Real.sqrt (m : ℝ) * Real.sqrt (Real.log (k : ℝ) / (k : ℝ)) ≤ 1 / 200 := by
              rw [← Real.sqrt_mul hm_pos.le]
              refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
              have hmlog : (m : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) / 40000 := by
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 40000 * Real.log (k : ℝ))).1 hm_le
                linarith
              rw [mul_div_assoc', div_le_iff₀ hk_pos]
              linarith
            linarith
          have hb' : 1 - (Δ : ℝ) * ε ≤ (1 - ε) ^ Δ := by
            simpa [sub_eq_add_neg, mul_neg] using hb
          linarith
        have hsub_eq : w - u - Δ = w - (m - u) := by omega
        have hch_symm : Nat.choose m (m - u) = Nat.choose m u :=
          Nat.choose_symm (by omega : u ≤ m)
        simp only [P, Nat.cast_mul]
        rw [hch_symm]
        calc (1 / 2 : ℝ) * ((Nat.choose m u : ℝ) * (Nat.choose (k - m) (w - u) : ℝ))
            = (Nat.choose m u : ℝ) * ((1 / 2 : ℝ) * (Nat.choose (k - m) (w - u) : ℝ)) := by ring
          _ ≤ (Nat.choose m u : ℝ) * ((1 - ε) ^ Δ * (Nat.choose (k - m) (w - u) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbern (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ ≤ (Nat.choose m u : ℝ) * (Nat.choose (k - m) (w - (m - u)) : ℝ) := by
              rw [← hsub_eq]
              exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      -- 4. Combine `Mid` pairing with `Hi` to deduce `∑ Hi ≥ (1/4) * C(k, w)`.
      have hMid_le : (1 / 2 : ℝ) * ∑ u ∈ Mid, P u ≤ ∑ u ∈ Hi, P u := by
        rw [Finset.mul_sum]
        have h1 : ∑ u ∈ Mid, (1 / 2 : ℝ) * P u ≤ ∑ u ∈ Mid, P (m - u) :=
          Finset.sum_le_sum hpair
        have hmap : Mid.image (fun u => m - u) ⊆ Hi := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
          have hu_lt : 2 * u < m := (Finset.mem_filter.1 hu).2
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
        have hinj : Set.InjOn (fun u => m - u) (Mid : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ h
          dsimp only at h
          have h1' : 2 * u₁ < m := (Finset.mem_filter.1 hu₁).2
          have h2' : 2 * u₂ < m := (Finset.mem_filter.1 hu₂).2
          omega
        calc ∑ u ∈ Mid, (1 / 2 : ℝ) * P u ≤ ∑ u ∈ Mid, P (m - u) := h1
          _ = ∑ v ∈ Mid.image (fun u => m - u), P v := (Finset.sum_image hinj).symm
          _ ≤ ∑ v ∈ Hi, P v := Finset.sum_le_sum_of_subset_of_nonneg hmap fun v _ _ => hP_nn v
      linarith

/-- **Hamming Ball Intersection Lower Bound**: For `k ≥ 10^6` and any two centers `a, b ∈ {0,1}^k`
at Hamming distance `m ≤ k / (40000 · log k)`, the Hamming balls of radius `apIndRadius k` satisfy
`|(B_a(r) ∩ B_b(r))| ≥ (1 / 8) · |B_a(r)|`. -/
theorem card_hammingBall_inter_ge {k : ℕ} (hk : 1000000 ≤ k) (a b : BitString k)
    (hm : (hammingDist a b : ℝ) ≤ (k : ℝ) / (40000 * Real.log (k : ℝ))) :
    (1 / 8 : ℝ) * ((hammingBall a (apIndRadius k)).card : ℝ) ≤
      ((hammingBall a (apIndRadius k) ∩ hammingBall b (apIndRadius k)).card : ℝ) := by
  set r := apIndRadius k
  set L := Nat.floor (Real.sqrt (k : ℝ))
  have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge : 1 ≤ Real.log (k : ℝ) := log_ge_one_of_large hk
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) / 100 := by
    have := log_le_div_10000 hk; linarith
  have hsqrt_klog : Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hsqrt_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) / 1000 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hsqrt_k_ge : 1000 ≤ Real.sqrt (k : ℝ) :=
    (Real.le_sqrt (by norm_num) hk_pos.le).2 (by linarith)
  have hr_pos_arg : 0 ≤ (k : ℝ) / 2 - Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by linarith
  have hr_le_real : (r : ℝ) ≤ (k : ℝ) / 2 - Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
    Nat.floor_le hr_pos_arg
  have hr_ge_real : (k : ℝ) / 2 - Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) - 1 ≤ (r : ℝ) := by
    have hlt : (k : ℝ) / 2 - Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) < (r : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hL_le_real : (L : ℝ) ≤ Real.sqrt (k : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hL_ge_real : Real.sqrt (k : ℝ) / 2 ≤ (L : ℝ) := by
    have hlt : Real.sqrt (k : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hr_le_k : r ≤ k := by
    have : (r : ℝ) ≤ (k : ℝ) := by linarith [Real.sqrt_nonneg ((k : ℝ) * Real.log (k : ℝ))]
    exact_mod_cast this
  have hL_le_r : L ≤ r := by
    have : (L : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  -- 1. Show `(r / (k - r + 1))^L ≤ 1/2`.
  have hqL : ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ L ≤ 1 / 2 := by
    have hden_pos : (0 : ℝ) < ((k - r + 1 : ℕ) : ℝ) := by positivity
    have hden_le_k : ((k - r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : k - r + 1 ≤ k := by
        have : (1 : ℝ) ≤ (r : ℝ) := by linarith
        have hr1 : 1 ≤ r := by exact_mod_cast this
        omega
      exact_mod_cast this
    have hq_le : (r : ℝ) / ((k - r + 1 : ℕ) : ℝ) ≤
        1 - 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ) := by
      have hsub : ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hr_le_k, Nat.cast_one]
      have hden_ne : (k : ℝ) - (r : ℝ) + 1 ≠ 0 := by linarith [hsub, hden_pos]
      have hnum : 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) - 2 * (r : ℝ) + 1 := by
        linarith
      calc (r : ℝ) / ((k - r + 1 : ℕ) : ℝ)
          = 1 - ((k : ℝ) - 2 * (r : ℝ) + 1) / ((k - r + 1 : ℕ) : ℝ) := by
            rw [hsub]; field_simp [hden_ne]; ring
        _ ≤ 1 - (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ) := by
            have hdiv : (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) / (k : ℝ) ≤
                ((k : ℝ) - 2 * (r : ℝ) + 1) / ((k - r + 1 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hk_pos hden_pos]
              have h1 : 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) * ((k - r + 1 : ℕ) : ℝ) ≤
                  2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) * (k : ℝ) :=
                mul_le_mul_of_nonneg_left hden_le_k (by positivity)
              have h2 : 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) * (k : ℝ) ≤
                  ((k : ℝ) - 2 * (r : ℝ) + 1) * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hnum hk_pos.le
              linarith
            linarith
    have hq_exp : (r : ℝ) / ((k - r + 1 : ℕ) : ℝ) ≤
        Real.exp (-(2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ))) := by
      have := Real.add_one_le_exp (-(2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ)))
      linarith
    calc ((r : ℝ) / ((k - r + 1 : ℕ) : ℝ)) ^ L
        ≤ (Real.exp (-(2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ)))) ^ L :=
          pow_le_pow_left₀ (by positivity) hq_exp L
      _ = Real.exp (-(L : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-Real.log 2) := by
          apply Real.exp_le_exp.2
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hprod_ge : 1 ≤ (L : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ)) := by
            have h1 : Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ) =
                Real.sqrt (Real.log (k : ℝ)) := by
              rw [Real.sqrt_mul hk_pos.le]
              have hsq_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
                Real.mul_self_sqrt hk_pos.le
              field_simp [hk_pos.ne']
              nlinarith [hsq_sq]
            have h2 : 1 ≤ Real.sqrt (Real.log (k : ℝ)) :=
              (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
            calc (1 : ℝ) ≤ Real.sqrt (Real.log (k : ℝ)) := h2
              _ = (Real.sqrt (k : ℝ) / 2) *
                  (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ)) := by
                  rw [← h1]; ring
              _ ≤ (L : ℝ) * (2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_right hL_ge_real (by positivity)
          linarith
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  -- 2. Sum single-shell lower bounds over `w ∈ [r - L + 1, r]`.
  have houter := outermost_shells_half_volume hr_le_k hL_le_r hqL
  have hpart : (Finset.Icc (r - L + 1) r).biUnion (fun w => hammingSphere a w ∩ hammingBall b r) ⊆
      hammingBall a r ∩ hammingBall b r := by
    intro z hz
    obtain ⟨w, hw, hzm⟩ := Finset.mem_biUnion.1 hz
    have hwr : w ≤ r := (Finset.mem_Icc.1 hw).2
    have hza : hammingDist a z = w := (Finset.mem_filter.1 (Finset.mem_inter.1 hzm).1).2
    exact Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hza ▸ hwr⟩,
      (Finset.mem_inter.1 hzm).2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (r - L + 1) r : Set ℕ)
      (fun w => hammingSphere a w ∩ hammingBall b r) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z h1 h2
    have e1 := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).1).2
    have e2 := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).1).2
    exact hne (e1.symm.trans e2)
  have hcard_inter : ∑ w ∈ Finset.Icc (r - L + 1) r,
      ((hammingSphere a w ∩ hammingBall b r).card : ℝ) ≤
      ((hammingBall a r ∩ hammingBall b r).card : ℝ) := by
    have hnat : ∑ w ∈ Finset.Icc (r - L + 1) r, (hammingSphere a w ∩ hammingBall b r).card ≤
        (hammingBall a r ∩ hammingBall b r).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hpart
    exact_mod_cast hnat
  have hshell_sum : (1 / 4 : ℝ) * ∑ w ∈ Finset.Icc (r - L + 1) r, (Nat.choose k w : ℝ) ≤
      ∑ w ∈ Finset.Icc (r - L + 1) r, ((hammingSphere a w ∩ hammingBall b r).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_lo_nat : r - L + 1 ≤ w := (Finset.mem_Icc.1 hw).1
    have hw_hi_nat : w ≤ r := (Finset.mem_Icc.1 hw).2
    have hw_lo : (k : ℝ) / 2 - 2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (w : ℝ) := by
      have hwR : ((r - L + 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_lo_nat
      have hsub : ((r - L + 1 : ℕ) : ℝ) = (r : ℝ) - (L : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hL_le_r, Nat.cast_one]
      have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hw_hi : (w : ℝ) ≤ (k : ℝ) / 2 := by
      have hwR : (w : ℝ) ≤ (r : ℝ) := by exact_mod_cast hw_hi_nat
      linarith [Real.sqrt_nonneg ((k : ℝ) * Real.log (k : ℝ))]
    have hmw : hammingDist a b ≤ w := by
      have hm_le_k40000 : (hammingDist a b : ℝ) ≤ (k : ℝ) / 40000 := by
        calc (hammingDist a b : ℝ) ≤ (k : ℝ) / (40000 * Real.log (k : ℝ)) := hm
          _ ≤ (k : ℝ) / (40000 * 1) := by gcongr
          _ = (k : ℝ) / 40000 := by ring
      have : (hammingDist a b : ℝ) ≤ (w : ℝ) := by linarith
      exact_mod_cast this
    have h1 := single_shell_inter_ge hk hm hw_lo hw_hi
    have h2 : (∑ u ∈ (Finset.range (hammingDist a b + 1)).filter (fun u => hammingDist a b ≤ 2 * u),
        ((Nat.choose (hammingDist a b) u * Nat.choose (k - hammingDist a b) (w - u) : ℕ) : ℝ)) ≤
        ((hammingSphere a w ∩ hammingBall b r).card : ℝ) := by
      exact_mod_cast card_hsphere_inter_hball_ge a b hw_hi_nat hmw
    exact h1.trans h2
  have hball_cast : ((hammingBall a r).card : ℝ) =
      ∑ w ∈ Finset.range (r + 1), (Nat.choose k w : ℝ) := by
    rw [card_hammingBall]; push_cast; rfl
  rw [hball_cast]
  linarith

/-! ## Section 5: Theorem 31 — `CG^pub(ApInd_k) = O(log k)` -/

/-- For `k ≥ 10^6`, `CG^pub(ApInd_k) ≤ 80000 · log k`. -/
theorem apInd_publicCG_le_of_large {k : ℕ} (hk : 1000000 ≤ k) :
    publicCG (apInd k) ≤ 80000 * Real.log (k : ℝ) := by
  have hkR : (1000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_ge : 1 ≤ Real.log (k : ℝ) := log_ge_one_of_large hk
  have hnc := isNonconstant_apInd k
  set r := apIndRadius k
  set L : ℕ := ∑ w ∈ Finset.range (r + 1), Nat.choose k w
  have hL_eq : ∀ a : BitString k, (hammingBall a r).card = L := fun a => card_hammingBall a r
  have hL_pos_nat : 1 ≤ L := by
    rw [← hL_eq (fun _ => false)]
    exact Finset.card_pos.2 ⟨fun _ => false, mem_hammingBall_self _ _⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  set p : ℝ := (L : ℝ)⁻¹
  have hp_pos : 0 < p := inv_pos.2 hL_pos
  have hp_le1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL_pos_nat)
  -- Bernoulli distribution over `BitString k → Bool` (marking table entries `z ∈ {0,1}^k`).
  let μB : (BitString k → Bool) → ℝ := fun s => ∏ z : BitString k, if s z then p else 1 - p
  have hμB_nn : ∀ s, 0 ≤ μB s := fun s => Finset.prod_nonneg fun z _ => by
    split_ifs <;> linarith
  have hμB_sum : ∑ s : BitString k → Bool, μB s = 1 := bernoulli_sum_one p
  classical
  -- Deterministic strategies for the mixture over `Ω = Fin k ⊕ (BitString k → Bool)`.
  let defaultCoord : Fin (k + 2 * 2 ^ k) := ⟨0, by omega⟩
  let pickCoord (a : BitString k) (s : BitString k → Bool) : Fin (k + 2 * 2 ^ k) :=
    let S := (hammingBall a r).filter (fun z => s z = true)
    if hS : S.Nonempty then apIndValCoord hS.choose else defaultCoord
  let strat : Sum (Fin k) (BitString k → Bool) → DetStrategy (apInd k) := fun ω =>
    match ω with
    | Sum.inl i => (fun _ => apIndAddrCoord i, fun _ => apIndAddrCoord i)
    | Sum.inr s =>
      (fun x => pickCoord (apIndAddr x.1) s, fun y => pickCoord (apIndAddr y.1) s)
  let μ : Sum (Fin k) (BitString k → Bool) → ℝ := fun ω =>
    match ω with
    | Sum.inl _ => (1 / 2 : ℝ) * (k : ℝ)⁻¹
    | Sum.inr s => (1 / 2 : ℝ) * μB s
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω => by
    cases ω with
    | inl i => dsimp only [μ]; positivity
    | inr s => dsimp only [μ]; exact mul_nonneg (by norm_num) (hμB_nn s)
  have hμ_sum : ∑ ω : Sum (Fin k) (BitString k → Bool), μ ω = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hμB_sum, mul_one]
    field_simp [hk_pos.ne']; ring
  have hω_pos : (0 : ℝ) < (80000 * Real.log (k : ℝ))⁻¹ := by positivity
  have hcg := publicCG_le_of_prob_strategy hnc (R := Sum (Fin k) (BitString k → Bool))
    μ hμ_nn hμ_sum strat hω_pos ?_
  · rwa [inv_inv] at hcg
  · intro x y
    have hx_val := apInd_eq_some_iff x.2
    have hy_val := apInd_eq_some_iff y.2
    set a := apIndAddr x.1
    set b := apIndAddr y.1
    rw [Fintype.sum_sum_type]
    by_cases hfar : (k : ℝ) / (40000 * Real.log (k : ℝ)) < (hammingDist a b : ℝ)
    · -- Case 1: `a` and `b` are far; the address-bit branch wins with prob `≥ 1/(80000·log k)`.
      have haddr_win :
          (1 / 2 : ℝ) * ((hammingDist a b : ℝ) / (k : ℝ)) ≤
            ∑ i : Fin k, if IsCorrect (strat (Sum.inl i)) x y then μ (Sum.inl i) else 0 := by
        have hterm : ∀ i : Fin k,
            (if IsCorrect (strat (Sum.inl i)) x y then μ (Sum.inl i) else 0) =
              if a i ≠ b i then (1 / 2 : ℝ) * (k : ℝ)⁻¹ else 0 := by
          intro i; simp only [isCorrect_iff, strat, μ, true_and]; rfl
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (1 / 2 : ℝ) * ((hammingDist a b : ℝ) / (k : ℝ)) ≤
          (hammingDist a b : ℝ) * ((1 / 2 : ℝ) * (k : ℝ)⁻¹)
        ring_nf; exact le_rfl
      have h2nd_nn : 0 ≤ ∑ s : BitString k → Bool,
          if IsCorrect (strat (Sum.inr s)) x y then μ (Sum.inr s) else 0 :=
        Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hμ_nn (Sum.inr s); exact le_rfl]
      have hbound : (80000 * Real.log (k : ℝ))⁻¹ ≤
          (1 / 2 : ℝ) * ((hammingDist a b : ℝ) / (k : ℝ)) := by
        have hdiv : (40000 * Real.log (k : ℝ))⁻¹ ≤ (hammingDist a b : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have hlt : (k : ℝ) / (40000 * Real.log (k : ℝ)) ≤ (hammingDist a b : ℝ) := hfar.le
          simpa [div_eq_mul_inv, mul_comm] using hlt
        calc (80000 * Real.log (k : ℝ))⁻¹
            = (1 / 2 : ℝ) * (40000 * Real.log (k : ℝ))⁻¹ := by
              have hlog_ne : Real.log (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Real.log (k : ℝ)).ne'
              field_simp [hlog_ne]; ring
          _ ≤ (1 / 2 : ℝ) * ((hammingDist a b : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by norm_num)
      linarith
    · -- Case 2: `a` and `b` are close; Bernoulli-subset branch wins with prob `≥ e⁻²/16`.
      push Not at hfar
      have hinter_card := card_hammingBall_inter_ge hk a b hfar
      set I : Finset (BitString k) := hammingBall a r ∩ hammingBall b r
      set U : Finset (BitString k) := hammingBall a r ∪ hammingBall b r
      have hU_card : U.card - 1 ≤ 2 * (L - 1) := by
        have hI_pos : 1 ≤ I.card := by
          have h1 : (0 : ℝ) < (I.card : ℝ) := by
            have : (0 : ℝ) < (1 / 8 : ℝ) * ((hammingBall a r).card : ℝ) := by
              rw [hL_eq a]; positivity
            linarith
          have : (0 : ℕ) < I.card := by exact_mod_cast h1
          omega
        have hsum := Finset.card_union_add_card_inter (hammingBall a r) (hammingBall b r)
        rw [hL_eq a, hL_eq b] at hsum
        change U.card + I.card = L + L at hsum
        omega
      have hgood : ∀ z ∈ I, ∀ s : BitString k → Bool,
          (s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false) →
          IsCorrect (strat (Sum.inr s)) x y := by
        intro z hzI s ⟨hsz, hrest⟩
        have hza : z ∈ hammingBall a r := (Finset.mem_inter.1 hzI).1
        have hzb : z ∈ hammingBall b r := (Finset.mem_inter.1 hzI).2
        have hSa : (hammingBall a r).filter (fun z' => s z' = true) = {z} := by
          ext z'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hz'a, hsz'⟩
            by_contra hne
            have := hrest z' (Finset.mem_union_left _ hz'a) hne
            rw [this] at hsz'; exact Bool.noConfusion hsz'
          · rintro rfl; exact ⟨hza, hsz⟩
        have hSb : (hammingBall b r).filter (fun z' => s z' = true) = {z} := by
          ext z'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hz'b, hsz'⟩
            by_contra hne
            have := hrest z' (Finset.mem_union_right _ hz'b) hne
            rw [this] at hsz'; exact Bool.noConfusion hsz'
          · rintro rfl; exact ⟨hzb, hsz⟩
        have hpickA : pickCoord a s = apIndValCoord z := by
          dsimp only [pickCoord]
          have hne : ((hammingBall a r).filter (fun z' => s z' = true)).Nonempty := by
            rw [hSa]; exact Finset.singleton_nonempty z
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          have hmem : hne.choose ∈ ({z} : Finset (BitString k)) := hSa ▸ hne.choose_spec
          rw [Finset.mem_singleton] at hmem
          rw [hmem]
        have hpickB : pickCoord b s = apIndValCoord z := by
          dsimp only [pickCoord]
          have hne : ((hammingBall b r).filter (fun z' => s z' = true)).Nonempty := by
            rw [hSb]; exact Finset.singleton_nonempty z
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          have hmem : hne.choose ∈ ({z} : Finset (BitString k)) := hSb ▸ hne.choose_spec
          rw [Finset.mem_singleton] at hmem
          rw [hmem]
        change pickCoord a s = pickCoord b s ∧ x.1 (pickCoord a s) ≠ y.1 (pickCoord a s)
        rw [hpickA, hpickB, hx_val.2 z hza, hy_val.2 z hzb]
        exact ⟨rfl, by decide⟩
      have hbern_win : (I.card : ℝ) * (p * (1 - p) ^ (U.card - 1)) ≤
          ∑ s : BitString k → Bool, if IsCorrect (strat (Sum.inr s)) x y then μB s else 0 := by
        have hsum_z : (I.card : ℝ) * (p * (1 - p) ^ (U.card - 1)) =
            ∑ z ∈ I, ∑ s : BitString k → Bool,
              if s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false then μB s else 0 := by
          calc (I.card : ℝ) * (p * (1 - p) ^ (U.card - 1))
              = ∑ _z ∈ I, p * (1 - p) ^ (U.card - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ z ∈ I, ∑ s : BitString k → Bool,
                  if s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false then μB s else 0 := by
                refine Finset.sum_congr rfl fun z hz => ?_
                exact (bernoulli_unique_prob U z
                  (Finset.mem_union_left _ (Finset.mem_inter.1 hz).1) p).symm
        rw [hsum_z, Finset.sum_comm]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hcor : IsCorrect (strat (Sum.inr s)) x y
        · rw [ite_eq_left hcor]
          by_cases hex : ∃ z ∈ I, s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false
          · obtain ⟨z₀, hz₀I, hz₀⟩ := hex
            rw [Finset.sum_eq_single z₀]
            · rw [ite_eq_left hz₀]
            · intro z hzI hne
              rw [ite_eq_right]
              intro hz
              have h1 := hz₀.2 z (Finset.mem_union_left _ (Finset.mem_inter.1 hzI).1) hne
              rw [h1] at hz; exact Bool.noConfusion hz.1
            · intro h; exact absurd hz₀I h
          · push Not at hex
            have h0 : ∑ z ∈ I,
                (if s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false then μB s else 0) = 0 :=
              Finset.sum_eq_zero fun z hz => ite_eq_right fun h =>
                let ⟨z', hz'U, hne, hns⟩ := hex z hz h.1
                hns (h.2 z' hz'U hne)
            rw [h0]; exact hμB_nn s
        · rw [ite_eq_right hcor]
          have h0 : ∑ z ∈ I,
              (if s z = true ∧ ∀ z' ∈ U, z' ≠ z → s z' = false then μB s else 0) = 0 :=
            Finset.sum_eq_zero fun z hz => ite_eq_right (fun h => hcor (hgood z hz s h))
          rw [h0]
      have hexp_ge : Real.exp (-2) ≤ (1 - p) ^ (U.card - 1) := by
        calc Real.exp (-2) ≤ (1 - (L : ℝ)⁻¹) ^ (2 * (L - 1)) :=
              exp_neg_two_le_one_sub_inv_pow hL_pos_nat
          _ ≤ (1 - p) ^ (U.card - 1) :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hU_card
      have h1st_nn : 0 ≤ ∑ i : Fin k,
          if IsCorrect (strat (Sum.inl i)) x y then μ (Sum.inl i) else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hμ_nn (Sum.inl i); exact le_rfl]
      have h2nd_eq : ∑ s : BitString k → Bool,
          (if IsCorrect (strat (Sum.inr s)) x y then μ (Sum.inr s) else 0) =
          (1 / 2 : ℝ) * ∑ s : BitString k → Bool,
            if IsCorrect (strat (Sum.inr s)) x y then μB s else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [μ]
      have hexp_bound : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
        have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have he2 : Real.exp 2 ≤ 9 := by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]; nlinarith [Real.exp_pos 1]
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 2) he2
      have hconst_ge : (80000 * Real.log (k : ℝ))⁻¹ ≤
          (1 / 2 : ℝ) * ((I.card : ℝ) * (p * (1 - p) ^ (U.card - 1))) := by
        have hIp : (1 / 8 : ℝ) ≤ (I.card : ℝ) * p := by
          rw [hL_eq a] at hinter_card
          have : (1 / 8 : ℝ) * (L : ℝ) * p ≤ (I.card : ℝ) * p :=
            mul_le_mul_of_nonneg_right hinter_card hp_pos.le
          have hLp : (L : ℝ) * p = 1 := mul_inv_cancel₀ hL_pos.ne'
          linarith [show (1 / 8 : ℝ) * (L : ℝ) * p = 1 / 8 by rw [mul_assoc, hLp, mul_one]]
        have hprod : (1 / 144 : ℝ) ≤
            (1 / 2 : ℝ) * ((I.card : ℝ) * (p * (1 - p) ^ (U.card - 1))) := by
          calc (1 / 144 : ℝ) = (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 9 : ℝ)) := by norm_num
            _ ≤ (1 / 2 : ℝ) * (((I.card : ℝ) * p) * (1 - p) ^ (U.card - 1)) := by
                gcongr; linarith
            _ = (1 / 2 : ℝ) * ((I.card : ℝ) * (p * (1 - p) ^ (U.card - 1))) := by ring
        have hsmall : (80000 * Real.log (k : ℝ))⁻¹ ≤ (1 / 144 : ℝ) := by
          rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          linarith
        linarith
      linarith [h1st_nn, h2nd_eq, hbern_win, hconst_ge]

/-- **Theorem 31**: The public-coin certificate game complexity of `ApInd_k` satisfies
`CG^pub(ApInd_k) = O(log k)` (explicitly, there exists a universal constant `C > 0` such that
`publicCG (apInd k) ≤ C * Real.log k` for all `k ≥ 2`). -/
theorem apInd_publicCG_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → publicCG (apInd k) ≤ C * Real.log (k : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let M : ℝ := (1000000 : ℝ) + 2 * (2 : ℝ) ^ 1000000
  have hM_nn : 0 ≤ M :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  let C : ℝ := max 80000 (M / Real.log (2 : ℝ))
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 80000) (le_max_left _ _), fun k hk => ?_⟩
  by_cases hbig : 1000000 ≤ k
  · calc publicCG (apInd k) ≤ 80000 * Real.log (k : ℝ) := apInd_publicCG_le_of_large hbig
      _ ≤ C * Real.log (k : ℝ) := by
          refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
          exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  · have hk_lt : k < 1000000 := not_le.1 hbig
    have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hnum_le : ((k + 2 * 2 ^ k : ℕ) : ℝ) ≤ M := by
      push_cast
      have hk_le : (k : ℝ) ≤ 1000000 := by exact_mod_cast hk_lt.le
      have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 1000000 :=
        pow_le_pow_right₀ (by norm_num) hk_lt.le
      exact add_le_add hk_le (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
    have hC_ge : M / Real.log (2 : ℝ) ≤ C := le_max_right _ _
    calc publicCG (apInd k)
        ≤ ((k + 2 * 2 ^ k : ℕ) : ℝ) := publicCG_le_numVars (by omega) (isNonconstant_apInd k)
      _ ≤ M := hnum_le
      _ = (M / Real.log (2 : ℝ)) * Real.log (2 : ℝ) := by field_simp [hlog2_pos.ne']
      _ ≤ C * Real.log (k : ℝ) :=
          mul_le_mul hC_ge hlog_ge hlog2_pos.le (le_trans (div_nonneg hM_nn hlog2_pos.le) hC_ge)

end Papers.lipics_itcs_2023_32

end
