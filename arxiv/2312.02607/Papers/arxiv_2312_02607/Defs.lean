module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carrier, Valérian Hatey, Jean-Pierre
   Tillich, "Projective Space Stern Decoding and Application to SDitH", arXiv:2312.02607 (v1),
   https://arxiv.org/abs/2312.02607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.WeightShell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Syndrome Decoding, Gilbert–Varshamov Distance, and Stern Decoding Parameters

This module establishes the foundational definitions and combinatorial expectation formulas for
fixed-weight syndrome decoding over finite fields (`arXiv:2312.02607v1`, Sections 1–3) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `Matrix.checkedBy`,
`Matrix.generatedBy`, `TauCeti.IsInformationSet`, `hammingNorm`, `TauCeti.weightShell`, and
`TauCeti.hammingSphereVolume`):

1. **Fixed-weight syndrome decoding (`IsSyndromeSolution`, `syndromeSolutionSet`)**: exact
   solutions `e : ι → F` satisfying `H *ᵥ e = s` and `hammingNorm e = t`, together with scalar
   invariance for zero syndromes.
2. **Gilbert–Varshamov distance (`gilbertVarshamovDistance`)**: the largest integer `t ≤ n - n / q`
   satisfying `\binom{n}{t} (q - 1)^t ≤ q^{n - k}`, proved equivalent to the `ℕ`-supremum
   definition (`gilbertVarshamovDistance_eq_sSup`).
3. **Uniform parity-check expectation (`expectedSyndromeSolutions`)**: exact counting over all
   matrices `H : Matrix (Fin r) (Fin n) F` (`|F| = q`) of the number of weight-`t` solutions to
   `H *ᵥ e = H *ᵥ e₀` for a fixed weight-`t` error `e₀` (`1 ≤ t`), proving
   `\mathbb{E}_H[|\{e : |e| = t, H e = H e_0\}|] = 1 + (\binom{n}{t}(q - 1)^t - 1) / q^r`.
4. **Classical Stern decoding formulas (`sternPartProb`, `sternSuccessProb`, `sternIterCost`)**:
   single-iteration partition probability, multi-solution success probability, and per-iteration
   arithmetic cost.

## Main declarations

* `Papers.«arxiv-2312.02607».IsSyndromeSolution`, `Papers.«arxiv-2312.02607».syndromeSolutionSet`,
  `Papers.«arxiv-2312.02607».card_syndromeSolutionSet_le_card_weightShell`.
* `Papers.«arxiv-2312.02607».gilbertVarshamovDistance`,
  `Papers.«arxiv-2312.02607».gilbertVarshamovDistance_eq_sSup`,
  `Papers.«arxiv-2312.02607».gilbertVarshamovDistance_le`,
  `Papers.«arxiv-2312.02607».spec_gilbertVarshamovDistance`.
* `Papers.«arxiv-2312.02607».expectedSyndromeSolutions`,
  `Papers.«arxiv-2312.02607».card_matrices_mulVec_eq_zero`,
  `Papers.«arxiv-2312.02607».card_matrices_mulVec_eq`,
  `Papers.«arxiv-2312.02607».sum_card_syndromeSolutionSet_eq`,
  `Papers.«arxiv-2312.02607».avg_card_syndromeSolutionSet_eq`.
* `Papers.«arxiv-2312.02607».sternPartProb`, `Papers.«arxiv-2312.02607».sternSuccessProb`,
  `Papers.«arxiv-2312.02607».sternIterCost`.

## Source correspondence

* `arXiv.tex` (`arXiv:2312.02607v1`):
  * Section 1, Problem 1.1: `IsSyndromeSolution`, `syndromeSolutionSet`.
  * Section 2, Eq. (2.3) (`d_{GV}(n, k)`): `gilbertVarshamovDistance`,
    `gilbertVarshamovDistance_eq_sSup`.
  * Section 3, Eqs. (3.3)–(3.8): `sternPartProb`, `expectedSyndromeSolutions`,
    `sum_card_syndromeSolutionSet_eq`, `avg_card_syndromeSolutionSet_eq`, `sternSuccessProb`,
    `sternIterCost`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02607

open Finset Function Matrix TauCeti
open scoped BigOperators

/-! ### 1. Fixed-Weight Syndrome Decoding (Problem 1.1) -/

section SyndromeDecoding

variable {F ρ ι : Type*}

/-- A vector `e : ι → F` is a solution to the fixed-weight syndrome decoding problem
`SD(H, s, t)` if `H *ᵥ e = s` and `e` has Hamming weight `t`. -/
def IsSyndromeSolution [Semiring F] [DecidableEq F] [Fintype ι]
    (H : Matrix ρ ι F) (s : ρ → F) (t : ℕ) (e : ι → F) : Prop :=
  H *ᵥ e = s ∧ hammingNorm e = t

/-- Definitional expansion of `IsSyndromeSolution`. -/
theorem isSyndromeSolution_def [Semiring F] [DecidableEq F] [Fintype ι]
    (H : Matrix ρ ι F) (s : ρ → F) (t : ℕ) (e : ι → F) :
    IsSyndromeSolution H s t e ↔ H *ᵥ e = s ∧ hammingNorm e = t :=
  Iff.rfl

/-- Unfolding equivalence for `IsSyndromeSolution`. -/
@[simp, grind =]
theorem isSyndromeSolution_iff [Semiring F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {s : ρ → F} {t : ℕ} {e : ι → F} :
    IsSyndromeSolution H s t e ↔ H *ᵥ e = s ∧ hammingNorm e = t :=
  Iff.rfl

/-- Scalar invariance of zero-syndrome solutions over a field. -/
theorem IsSyndromeSolution.smul_zero [Field F] [DecidableEq F] [Fintype ι]
    {H : Matrix ρ ι F} {t : ℕ} {e : ι → F} (he : IsSyndromeSolution H 0 t e)
    {α : F} (hα : α ≠ 0) :
    IsSyndromeSolution H 0 t (α • e) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_smul, he.1, _root_.smul_zero]
  · rw [hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ hα h), he.2]

/-- The finite set of all solutions `e : ι → F` to `SD(H, s, t)` when `ι`, `ρ`, and `F` are
finite. -/
noncomputable def syndromeSolutionSet [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype ρ] [Fintype F]
    (H : Matrix ρ ι F) (s : ρ → F) (t : ℕ) : Finset (ι → F) := by
  classical
  exact (weightShell ι F t).filter fun e ↦ H *ᵥ e = s

/-- Definitional expansion of `syndromeSolutionSet`. -/
theorem syndromeSolutionSet_def [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype ρ] [Fintype F]
    (H : Matrix ρ ι F) (s : ρ → F) (t : ℕ) :
    syndromeSolutionSet H s t =
      let _ := Classical.decEq ρ
      (weightShell ι F t).filter fun e ↦ H *ᵥ e = s := by
  dsimp only
  unfold syndromeSolutionSet
  congr 1

/-- Membership in `syndromeSolutionSet H s t` is equivalent to `IsSyndromeSolution H s t e`. -/
@[simp, grind =]
theorem mem_syndromeSolutionSet [Semiring F] [DecidableEq F]
    [Fintype ι] [Fintype ρ] [Fintype F]
    {H : Matrix ρ ι F} {s : ρ → F} {t : ℕ} {e : ι → F} :
    e ∈ syndromeSolutionSet H s t ↔ IsSyndromeSolution H s t e := by
  classical
  rw [syndromeSolutionSet_def]
  simp only [Finset.mem_filter, mem_weightShell, isSyndromeSolution_iff, and_comm]

/-- For the zero syndrome `s = 0`, `syndromeSolutionSet H 0 t` consists of weight-`t` codewords in
`H.checkedBy`. -/
theorem mem_syndromeSolutionSet_zero_iff [Field F] [DecidableEq F]
    [Fintype ι] [Fintype ρ] [Fintype F]
    {H : Matrix ρ ι F} {t : ℕ} {e : ι → F} :
    e ∈ syndromeSolutionSet H 0 t ↔ e ∈ H.checkedBy ∧ hammingNorm e = t := by
  rw [mem_syndromeSolutionSet, isSyndromeSolution_iff, Matrix.mem_checkedBy_iff]

/-- Every solution set to `SD(H, s, t)` has cardinality at most `(weightShell ι F t).card`. -/
theorem card_syndromeSolutionSet_le_card_weightShell
    [Semiring F] [DecidableEq F] [Fintype ι] [Fintype ρ] [Fintype F]
    (H : Matrix ρ ι F) (s : ρ → F) (t : ℕ) :
    (syndromeSolutionSet H s t).card ≤ (weightShell ι F t).card := by
  classical
  rw [syndromeSolutionSet_def]
  exact Finset.card_filter_le _ _

end SyndromeDecoding

/-! ### 2. Gilbert–Varshamov Distance (`d_{GV}(n, k)`, Eq. (2.3)) -/

section GilbertVarshamov

/-- The Gilbert–Varshamov distance `\dgv(n, k)` over a `q`-ary alphabet: the largest integer
`t ≤ n - n / q` such that `\binom{n}{t} (q - 1)^t ≤ q^{n - k}`. -/
def gilbertVarshamovDistance (q n k : ℕ) : ℕ :=
  ((Finset.range (n - n / q + 1)).filter fun t ↦
    hammingSphereVolume q n t ≤ q ^ (n - k)).sup id

/-- Definitional expansion of `gilbertVarshamovDistance`. -/
theorem gilbertVarshamovDistance_def (q n k : ℕ) :
    gilbertVarshamovDistance q n k =
      ((Finset.range (n - n / q + 1)).filter fun t ↦
        hammingSphereVolume q n t ≤ q ^ (n - k)).sup id :=
  rfl

/-- Every candidate `t ≤ n - n / q` with `\binom{n}{t}(q - 1)^t ≤ q^{n - k}` is bounded above by
`gilbertVarshamovDistance q n k`. -/
theorem le_gilbertVarshamovDistance {q n k t : ℕ}
    (ht : t ≤ n - n / q) (hvol : hammingSphereVolume q n t ≤ q ^ (n - k)) :
    t ≤ gilbertVarshamovDistance q n k := by
  rw [gilbertVarshamovDistance_def]
  have hmem : t ∈ (Finset.range (n - n / q + 1)).filter
      (fun u ↦ hammingSphereVolume q n u ≤ q ^ (n - k)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ht, hvol⟩
  exact Finset.le_sup (f := id) hmem

/-- `gilbertVarshamovDistance q n k` never exceeds `n - n / q`. -/
theorem gilbertVarshamovDistance_le (q n k : ℕ) :
    gilbertVarshamovDistance q n k ≤ n - n / q := by
  rw [gilbertVarshamovDistance_def]
  refine Finset.sup_le fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ht
  exact Nat.lt_succ_iff.mp ht.1

/-- When `1 ≤ q`, `t = 0` always satisfies `\binom{n}{0}(q - 1)^0 = 1 ≤ q^{n - k}`, so the
Gilbert–Varshamov feasible set is nonempty and `gilbertVarshamovDistance q n k` satisfies the
defining inequality. -/
theorem spec_gilbertVarshamovDistance {q n k : ℕ} (hq : 1 ≤ q) :
    gilbertVarshamovDistance q n k ≤ n - n / q ∧
      hammingSphereVolume q n (gilbertVarshamovDistance q n k) ≤ q ^ (n - k) := by
  refine ⟨gilbertVarshamovDistance_le q n k, ?_⟩
  set S := (Finset.range (n - n / q + 1)).filter
    (fun u ↦ hammingSphereVolume q n u ≤ q ^ (n - k))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, hammingSphereVolume_def,
      Nat.choose_zero_right, pow_zero, mul_one]
    exact ⟨Nat.zero_lt_succ _, Nat.one_le_pow _ _ hq⟩
  have hne : S.Nonempty := ⟨0, h0⟩
  obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S id hne
  have hsup : S.sup id = m := le_antisymm (Finset.sup_le fun x hx ↦ hmmax x hx)
    (Finset.le_sup (f := id) hmS)
  rw [gilbertVarshamovDistance_def, hsup]
  exact (Finset.mem_filter.mp hmS).2

/-- Equivalence between `gilbertVarshamovDistance q n k` and the `ℕ`-set supremum in Eq. (2.3). -/
theorem gilbertVarshamovDistance_eq_sSup {q n k : ℕ} (hq : 1 ≤ q) :
    gilbertVarshamovDistance q n k =
      sSup {t : ℕ | t ≤ n - n / q ∧ hammingSphereVolume q n t ≤ q ^ (n - k)} := by
  have hbdd : BddAbove {t : ℕ | t ≤ n - n / q ∧ hammingSphereVolume q n t ≤ q ^ (n - k)} :=
    ⟨n - n / q, fun _ ht ↦ ht.1⟩
  have hne : {t : ℕ | t ≤ n - n / q ∧ hammingSphereVolume q n t ≤ q ^ (n - k)}.Nonempty := by
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [hammingSphereVolume_def, Nat.choose_zero_right, pow_zero, mul_one]
    exact Nat.one_le_pow _ _ hq
  exact le_antisymm
    (le_csSup hbdd (spec_gilbertVarshamovDistance hq))
    (csSup_le hne fun _ ht ↦ le_gilbertVarshamovDistance ht.1 ht.2)

end GilbertVarshamov

/-! ### 3. Uniform Parity-Check Expectation (Eqs. (3.4)–(3.6)) -/

section UniformMatrixExpectation

/-- Closed-form expected number of weight-`t` solutions to `H *ᵥ e = H *ᵥ e₀` over a uniformly
random `(n - k) × n` parity-check matrix `H` over `\mathbb{F}_q`:
`N_{\mathrm{sol}} = 1 + (\binom{n}{t}(q - 1)^t - 1) / q^{n - k}` (Eq. (3.6)). -/
noncomputable def expectedSyndromeSolutions (q n k t : ℕ) : ℝ :=
  1 + ((hammingSphereVolume q n t : ℝ) - 1) / (q : ℝ) ^ (n - k)

/-- Definitional expansion of `expectedSyndromeSolutions`. -/
theorem expectedSyndromeSolutions_def (q n k t : ℕ) :
    expectedSyndromeSolutions q n k t =
      1 + ((hammingSphereVolume q n t : ℝ) - 1) / (q : ℝ) ^ (n - k) :=
  rfl

/-- For any nonzero vector `d : Fin n → F` over a finite field `F` of cardinality `q`, the number
of `r × n` matrices `H` with `H *ᵥ d = 0` is `q^{r * (n - 1)}`. -/
theorem card_matrices_mulVec_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n : ℕ} {d : Fin n → F} (hd : d ≠ 0) :
    (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ d = 0).card =
      Fintype.card F ^ (r * (n - 1)) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
  have hj₀' : d j₀ ≠ 0 := hj₀
  let eqv : {H : Matrix (Fin r) (Fin n) F // H *ᵥ d = 0} ≃
      (Fin r → {j : Fin n // j ≠ j₀} → F) :=
    { toFun := fun H s j ↦ H.1 s j.1
      invFun := fun W ↦
        ⟨fun s j ↦ if hj : j = j₀ then
            -(∑ i : {i : Fin n // i ≠ j₀}, W s i * d i.1) * (d j₀)⁻¹
          else W s ⟨j, hj⟩,
         by
           ext s
           simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
           rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
           have h0 : (if hj : j₀ = j₀ then
               -(∑ i : {i : Fin n // i ≠ j₀}, W s i * d i.1) * (d j₀)⁻¹
             else W s ⟨j₀, hj⟩) * d j₀ =
               -(∑ i : {i : Fin n // i ≠ j₀}, W s i * d i.1) := by
             rw [dite_eq_left (rfl : j₀ = j₀)]
             simp [hj₀']
           have hsum : ∑ i ∈ Finset.univ.erase j₀,
               (if hi : i = j₀ then
                 -(∑ i' : {i' : Fin n // i' ≠ j₀}, W s i' * d i'.1) * (d j₀)⁻¹
               else W s ⟨i, hi⟩) * d i =
               ∑ i' : {i' : Fin n // i' ≠ j₀}, W s i' * d i'.1 := by
             rw [← Finset.sum_coe_sort (Finset.univ.erase j₀)]
             refine Finset.sum_equiv
               { toFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                 invFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                 left_inv := fun _ ↦ rfl
                 right_inv := fun _ ↦ rfl }
               (fun _ ↦ by simp)
               (fun i _ ↦ ?_)
             have hi : i.1 ≠ j₀ := (Finset.mem_erase.mp i.2).1
             rw [dite_eq_right hi]
             rfl
           rw [h0, hsum, neg_add_cancel]⟩
      left_inv := by
        rintro ⟨H, hH⟩
        ext s j
        dsimp only
        by_cases hj : j = j₀
        · subst hj
          rw [dite_eq_left (rfl : j = j)]
          have hs : (H *ᵥ d) s = 0 := congrFun hH s
          simp only [Matrix.mulVec, dotProduct] at hs
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hs
          have hsub : ∑ i' : {i' : Fin n // i' ≠ j}, H s i'.1 * d i'.1 =
              ∑ i ∈ Finset.univ.erase j, H s i * d i := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase j)]
            exact Finset.sum_equiv
              { toFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩⟩
                invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
              (fun _ ↦ by simp) (fun _ _ ↦ rfl)
          rw [hsub]
          have hneg : H s j * d j = -(∑ i ∈ Finset.univ.erase j, H s i * d i) :=
            eq_neg_of_add_eq_zero_left hs
          rw [← hneg, mul_assoc, mul_inv_cancel₀ hj₀', mul_one]
        · rw [dite_eq_right hj]
      right_inv := by
        intro W
        ext s j
        dsimp only
        rw [dite_eq_right j.2] }
  have hsub_card : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, hsub_card, ← pow_mul, Nat.mul_comm]

/-- For distinct vectors `e ≠ e₀` in `Fin n → F`, the number of `r × n` matrices `H` with
`H *ᵥ e = H *ᵥ e₀` is `q^{r * (n - 1)}`. -/
theorem card_matrices_mulVec_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n : ℕ} {e e₀ : Fin n → F} (hne : e ≠ e₀) :
    (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = H *ᵥ e₀).card =
      Fintype.card F ^ (r * (n - 1)) := by
  have hd : e - e₀ ≠ 0 := sub_ne_zero.mpr hne
  have heq : (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = H *ᵥ e₀) =
      Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ (e - e₀) = 0 := by
    ext H
    simp [Matrix.mulVec_sub, sub_eq_zero]
  rw [heq]
  exact card_matrices_mulVec_eq_zero hd

/-- Exact sum over all `r × n` matrices `H` over `\mathbb{F}_q` of the number of weight-`t`
solutions to `H *ᵥ e = H *ᵥ e₀`, for a fixed injected error `e₀` of weight `t ≥ 1`
(Eqs. (3.4)–(3.6)). -/
theorem sum_card_syndromeSolutionSet_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r n t : ℕ} (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    ∑ H : Matrix (Fin r) (Fin n) F, (syndromeSolutionSet H (H *ᵥ e₀) t).card =
      Fintype.card F ^ (r * n) +
        (hammingSphereVolume (Fintype.card F) n t - 1) * Fintype.card F ^ (r * (n - 1)) := by
  classical
  have he₀_mem : e₀ ∈ weightShell (Fin n) F t := by
    rw [mem_weightShell]
    exact he₀
  have hcard_shell : (weightShell (Fin n) F t).card = hammingSphereVolume (Fintype.card F) n t := by
    rw [card_weightShell, Fintype.card_fin, hammingSphereVolume_def]
  have hswap : ∑ H : Matrix (Fin r) (Fin n) F, (syndromeSolutionSet H (H *ᵥ e₀) t).card =
      ∑ e ∈ weightShell (Fin n) F t,
        (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = H *ᵥ e₀).card := by
    simp_rw [syndromeSolutionSet_def, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.add_sum_erase _ _ he₀_mem]
  have hself :
      (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e₀ = H *ᵥ e₀).card =
        Fintype.card F ^ (r * n) := by
    simp only [Finset.filter_true, Finset.card_univ]
    change Fintype.card (Fin r → Fin n → F) = Fintype.card F ^ (r * n)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm]
  have hrest :
      ∑ e ∈ (weightShell (Fin n) F t).erase e₀,
        (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = H *ᵥ e₀).card =
        ((weightShell (Fin n) F t).card - 1) * Fintype.card F ^ (r * (n - 1)) := by
    have hterm : ∀ e ∈ (weightShell (Fin n) F t).erase e₀,
        (Finset.univ.filter fun H : Matrix (Fin r) (Fin n) F ↦ H *ᵥ e = H *ᵥ e₀).card =
          Fintype.card F ^ (r * (n - 1)) := by
      intro e he
      convert card_matrices_mulVec_eq (r := r) (Finset.ne_of_mem_erase he)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem he₀_mem, smul_eq_mul]
  have _ := ht
  rw [hself, hrest, hcard_shell]

/-- Exact average over uniform `H ∈ \mathbb{F}_q^{(n-k) × n}` of the number of weight-`t`
solutions to `H *ᵥ e = H *ᵥ e₀` for a fixed weight-`t` error `e₀` (`1 ≤ t`, `k ≤ n`), establishing
Eq. (3.6): `N_{\mathrm{sol}} = 1 + (\binom{n}{t}(q - 1)^t - 1) / q^{n - k}`. -/
theorem avg_card_syndromeSolutionSet_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k t : ℕ} (hk : k ≤ n) (ht : 1 ≤ t) {e₀ : Fin n → F} (he₀ : hammingNorm e₀ = t) :
    (∑ H : Matrix (Fin (n - k)) (Fin n) F,
        (syndromeSolutionSet H (H *ᵥ e₀) t).card : ℝ) /
      (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      expectedSyndromeSolutions (Fintype.card F) n k t := by
  have hn : 1 ≤ n := by
    have hle : hammingNorm e₀ ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    rw [he₀, Fintype.card_fin] at hle
    omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hcard_mat : (Fintype.card (Matrix (Fin (n - k)) (Fin n) F) : ℝ) =
      (Fintype.card F : ℝ) ^ ((n - k) * n) := by
    have hc : Fintype.card (Matrix (Fin (n - k)) (Fin n) F) =
        Fintype.card F ^ ((n - k) * n) := by
      change Fintype.card (Fin (n - k) → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        Nat.mul_comm]
    exact_mod_cast hc
  have hsum := sum_card_syndromeSolutionSet_eq (r := n - k) ht he₀
  have hvol_pos : 1 ≤ hammingSphereVolume (Fintype.card F) n t := by
    have hshell := card_weightShell (Fin n) F t
    rw [Fintype.card_fin, ← hammingSphereVolume_def] at hshell
    rw [← hshell]
    refine Finset.card_pos.mpr ⟨e₀, ?_⟩
    rw [mem_weightShell]
    exact he₀
  have hsum_real : (∑ H : Matrix (Fin (n - k)) (Fin n) F,
      (syndromeSolutionSet H (H *ᵥ e₀) t).card : ℝ) =
      (Fintype.card F : ℝ) ^ ((n - k) * n) +
        ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) := by
    exact_mod_cast hsum
  have hexp : (n - k) * (n - 1) + (n - k) = (n - k) * n := by
    calc (n - k) * (n - 1) + (n - k)
        = (n - k) * (n - 1 + 1) := by ring
      _ = (n - k) * n := by rw [Nat.sub_add_cancel hn]
  have _ := hk
  rw [hsum_real, hcard_mat, expectedSyndromeSolutions_def, add_div,
    div_self (pow_ne_zero _ hq_ne)]
  congr 1
  rw [div_eq_div_iff (pow_ne_zero _ hq_ne) (pow_ne_zero _ hq_ne)]
  calc ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) * (Fintype.card F : ℝ) ^ (n - k)
      = ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
          ((Fintype.card F : ℝ) ^ ((n - k) * (n - 1)) * (Fintype.card F : ℝ) ^ (n - k)) := by ring
    _ = ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((n - k) * (n - 1) + (n - k)) := by rw [← pow_add]
    _ = ((hammingSphereVolume (Fintype.card F) n t : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ ((n - k) * n) := by rw [hexp]

end UniformMatrixExpectation

/-! ### 4. Classical Stern Decoding Formulas (Eqs. (3.3)–(3.8)) -/

section ClassicalStern

/-- Single-iteration probability `p_{\mathrm{part}}` that a fixed weight-`t` error splits as
`(p, p)` on the two halves of the information set and vanishes on the `\ell`-bit window
(Eq. (3.3)). -/
noncomputable def sternPartProb (n k t p l : ℕ) : ℝ :=
  (((k / 2).choose p * (k - k / 2).choose p * (n - k - l).choose (t - 2 * p) : ℕ) : ℝ) /
    (n.choose t : ℝ)

/-- Definitional expansion of `sternPartProb`. -/
theorem sternPartProb_def (n k t p l : ℕ) :
    sternPartProb n k t p l =
      (((k / 2).choose p * (k - k / 2).choose p * (n - k - l).choose (t - 2 * p) : ℕ) : ℝ) /
        (n.choose t : ℝ) :=
  rfl

/-- Success probability `p_{\mathrm{succ}} = 1 - (1 - p_{\mathrm{part}})^{N_{\mathrm{sol}}}`
of one iteration of classical Stern decoding when `N_{\mathrm{sol}}` solutions exist
(Eq. (3.7)). -/
noncomputable def sternSuccessProb (q n k t p l : ℕ) : ℝ :=
  1 - (1 - sternPartProb n k t p l) ^ expectedSyndromeSolutions q n k t

/-- Definitional expansion of `sternSuccessProb`. -/
theorem sternSuccessProb_def (q n k t p l : ℕ) :
    sternSuccessProb q n k t p l =
      1 - (1 - sternPartProb n k t p l) ^ expectedSyndromeSolutions q n k t :=
  rfl

/-- Per-iteration arithmetic complexity `T_{\mathrm{iter}}` of Peters' variant of Stern's
algorithm over `\mathbb{F}_q` (Eq. (3.8)). -/
noncomputable def sternIterCost (q n k t p l : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 * ((n + k : ℕ) : ℝ) +
    (l : ℝ) * ((k : ℝ) / 2 - (p : ℝ) + 1 +
      (((k / 2).choose p + (k - k / 2).choose p : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ p) +
    ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((t - 2 * p + 1 : ℕ) : ℝ)) * (2 * (p : ℝ)) *
      (1 + ((q - 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) *
      ((((k / 2).choose p * (k - k / 2).choose p : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (2 * p) /
        (q : ℝ) ^ l)

/-- Definitional expansion of `sternIterCost`. -/
theorem sternIterCost_def (q n k t p l : ℕ) :
    sternIterCost q n k t p l =
      (1 / 2 : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 * ((n + k : ℕ) : ℝ) +
        (l : ℝ) * ((k : ℝ) / 2 - (p : ℝ) + 1 +
          (((k / 2).choose p + (k - k / 2).choose p : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ p) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((t - 2 * p + 1 : ℕ) : ℝ)) * (2 * (p : ℝ)) *
          (1 + ((q - 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ)) *
          ((((k / 2).choose p * (k - k / 2).choose p : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (2 * p) /
            (q : ℝ) ^ l) :=
  rfl

end ClassicalStern

/-! ### 5. Concrete Finite-Field Non-Vacuity Witness -/

section Witness

/-- Concrete witness over `\mathbb{F}_{251} = \mathrm{ZMod}\,251` and `\mathbb{F}_{256} =
\mathrm{GaloisField}\,2\,8` confirming that the canonical syndrome-decoding and expectation
definitions inhabit genuine SDitH fields. -/
private theorem witness_sdith_fields_card :
    Nat.card (GaloisField 2 8) = 256 ∧ Fintype.card (ZMod 251) = 251 := by
  exact ⟨GaloisField.card 2 8 (by norm_num), ZMod.card 251⟩

end Witness

end Papers.arxiv_2312_02607
