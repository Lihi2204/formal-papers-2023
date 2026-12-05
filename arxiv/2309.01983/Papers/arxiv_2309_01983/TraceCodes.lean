module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_01983.TraceHull
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.FinCases

/-!
# Trace Codes of Additive Conjucyclic Codes

This module formalizes the theoretical results of Section 4 (`\label{Sec.5}`, `acc_code.tex`,
lines 391–474) of Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary Conjucyclic Codes with
an Application to EAQEC Codes"* (`arXiv:2309.01983v1`), covering Gray weight and the Gray isometry
`ϕ = Ψ⁻¹`, cyclicity of trace codes `Tr(C)` (`\label{acccyclic}`), subcode containment
`Tr(C) ⊆ C` (`\label{trrrwc}`), the combined projection `Φ = Tr ∘ Ψ` and its generator polynomials,
orthogonality `Φ(a) ⬝ᵥ Φ(b) = 0` (`\label{ctc}`), trace-dual inclusion
`Tr(C^{\perp_{Tr}}) ⊆ Tr(C)^\perp` (`\label{tracedc}`), equality under the divisibility criterion
(`\label{tdc}`), and the LCD trace-code theorem (`acc_code.tex`, lines 467–474).

## Main declarations

* `Papers.«arxiv-2309.01983».grayWeightElem`, `Papers.«arxiv-2309.01983».grayWeight`,
  `Papers.«arxiv-2309.01983».grayDist`, `Papers.«arxiv-2309.01983».minGrayWeight`,
  `Papers.«arxiv-2309.01983».minGrayDist`,
  `Papers.«arxiv-2309.01983».hammingNorm_psiLinearEquiv_symm`: Gray weight, Gray distance, and the
  isometry between `(Fin n → F, d_G)` and `(Fin (2 * n) → ZMod 2, d_H)` via `Ψ⁻¹`.
* `Papers.«arxiv-2309.01983».traceCode`,
  `Papers.«arxiv-2309.01983».isCyclicCode_traceCode` (`\label{acccyclic}`),
  `Papers.«arxiv-2309.01983».map_traceCode_le_of_isConjucyclicCode` (`\label{trrrwc}`): trace
  codes of ACC codes are binary cyclic codes contained in the ambient code.
* `Papers.«arxiv-2309.01983».phiLinearMap`, `Papers.«arxiv-2309.01983».phiPoly`,
  `Papers.«arxiv-2309.01983».isCyclicCode_map_phiLinearMap`,
  `Papers.«arxiv-2309.01983».map_phiLinearMap_cyclicCodeOfGenPoly`: the surjective projection
  `Φ = Tr ∘ Ψ` and its generator polynomial `r(x) = gcd (Φ_p(g(x))) (x^n - 1)`.
* `Papers.«arxiv-2309.01983».phiLinearMap_dotProduct_eq_zero` (`\label{ctc}`),
  `Papers.«arxiv-2309.01983».traceCode_traceDual_le_euclideanDual_traceCode` (`\label{tracedc}`),
  `Papers.«arxiv-2309.01983».traceCode_traceDual_eq_euclideanDual_traceCode` (`\label{tdc}`),
  `Papers.«arxiv-2309.01983».isLCD_traceCode_of_isACD`: dual trace-code characterization and LCD
  criterion.

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 4 (`\label{Sec.5}`,
  lines 391–474).
-/

@[expose] public section

namespace Papers.arxiv_2309_01983

open Finset Matrix Polynomial

/-! ### Gray weight, Gray distance, and the Gray isometry `ϕ = Ψ⁻¹` -/

noncomputable section GrayWeight

/-- Gray weight of an element `x` of a quaternary field: `w_G(0) = 0`, `w_G(1) = 2`, and
`w_G(ω) = w_G(1 + ω) = 1`. -/
def grayWeightElem {F : Type*} [Field F] [DecidableEq F] (x : F) : ℕ :=
  if x = 0 then 0 else if x = 1 then 2 else 1

/-- Defining equation for `grayWeightElem`. -/
theorem grayWeightElem_def {F : Type*} [Field F] [DecidableEq F] (x : F) :
    grayWeightElem x = if x = 0 then 0 else if x = 1 then 2 else 1 := rfl

/-- The Gray weight of `0` is `0`. -/
@[simp]
theorem grayWeightElem_zero {F : Type*} [Field F] [DecidableEq F] :
    grayWeightElem (0 : F) = 0 := by
  simp [grayWeightElem_def]

/-- The Gray weight of `1` in a nontrivial field is `2`. -/
@[simp]
theorem grayWeightElem_one {F : Type*} [Field F] [DecidableEq F] :
    grayWeightElem (1 : F) = 2 := by
  simp [grayWeightElem_def]

/-- In a field of order four, any root `ω` of `X ^ 2 + X + 1` has Gray weight `1`. -/
theorem grayWeightElem_root {F : Type*} [Field F] [DecidableEq F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    grayWeightElem ω = 1 := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = 1 ^ 2 + 1 + 1 - 2 * 1 := by ring
        _ = 0 := by rw [hω, h2]; ring
    exact one_ne_zero h1
  simp [grayWeightElem_def, hω0, hω1]

/-- In a field of order four, `ω ^ 2 = 1 + ω` has Gray weight `1`. -/
theorem grayWeightElem_root_sq {F : Type*} [Field F] [DecidableEq F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    grayWeightElem (ω ^ 2) = 1 := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = 1 ^ 2 + 1 + 1 - 2 * 1 := by ring
        _ = 0 := by rw [hω, h2]; ring
    exact one_ne_zero h1
  have hsq0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hsq1 : ω ^ 2 ≠ 1 := by
    intro hsq
    have h1 : ω = 0 := by
      calc ω = (ω ^ 2 + ω + 1) - ω ^ 2 - 1 := by ring
        _ = 0 - 1 - 1 := by rw [hω, hsq]
        _ = -(2 : F) := by ring
        _ = 0 := by rw [h2, neg_zero]
    exact hω0 h1
  simp [grayWeightElem_def, hsq0, hsq1]

/-- Gray weight `w_G(c) = ∑_{i=0}^{n-1} w_G(c_i)` of a vector `c : Fin n → F`. -/
def grayWeight {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  ∑ i : Fin n, grayWeightElem (c i)

/-- Defining equation for `grayWeight`. -/
theorem grayWeight_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) :
    grayWeight c = ∑ i : Fin n, grayWeightElem (c i) := rfl

/-- The Gray weight of `0` is `0`. -/
@[simp]
theorem grayWeight_zero {F : Type*} [Field F] [DecidableEq F] (n : ℕ) :
    grayWeight (0 : Fin n → F) = 0 := by
  simp [grayWeight_def]

/-- Gray weight is zero if and only if the vector is `0`. -/
@[simp]
theorem grayWeight_eq_zero_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) :
    grayWeight c = 0 ↔ c = 0 := by
  rw [grayWeight_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    simp only [grayWeightElem_def] at hi
    split_ifs at hi with h0 h1
    exact h0
  · rintro rfl i _
    simp

/-- Gray distance `d_G(c, d) = w_G(c - d)` between two vectors in `Fin n → F`. -/
def grayDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c d : Fin n → F) : ℕ :=
  grayWeight (c - d)

/-- Defining equation for `grayDist`. -/
theorem grayDist_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (c d : Fin n → F) :
    grayDist c d = grayWeight (c - d) := rfl

/-- Minimum Gray weight `w_G(C)` of nonzero words in `C`. -/
def minGrayWeight {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) : ℕ :=
  sInf {w | ∃ c ∈ C, c ≠ 0 ∧ grayWeight c = w}

/-- Minimum Gray distance `d_G(C)` between distinct words in `C`. -/
def minGrayDist {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) : ℕ :=
  sInf {d | ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ grayDist c c' = d}

/-- For an additive code `C`, minimum Gray distance equals minimum Gray weight (`d_G(C) = w_G(C)`).
-/
theorem minGrayDist_eq_minGrayWeight {F : Type*} [Field F] [Algebra (ZMod 2) F] [DecidableEq F]
    {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    minGrayDist (C : Set (Fin n → F)) = minGrayWeight (C : Set (Fin n → F)) := by
  rw [minGrayDist, minGrayWeight]
  congr 1
  ext w
  constructor
  · rintro ⟨c, hc, c', hc', hne, rfl⟩
    exact ⟨c - c', C.sub_mem hc hc', sub_ne_zero.mpr hne, rfl⟩
  · rintro ⟨c, hc, hc0, rfl⟩
    refine ⟨c, hc, 0, C.zero_mem, hc0, ?_⟩
    rw [grayDist_def, sub_zero]

private lemma grayWeightElem_eq_card_traces {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (x : F) :
    grayWeightElem x =
      (if Algebra.trace (ZMod 2) F (ω ^ 2 * x) ≠ 0 then 1 else 0) +
        (if Algebra.trace (ZMod 2) F (ω * x) ≠ 0 then 1 else 0) := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := trace_one_eq_zero hF
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  have hsq : ω ^ 2 = 1 + ω := by
    calc ω ^ 2 = ω ^ 2 + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
      _ = 1 + ω + 2 * ω ^ 2 := by ring
      _ = 1 + ω := by rw [h2, zero_mul, add_zero]
  have h4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hcases : x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω ^ 2 := by
    have hu := (psiLinearEquiv hF hω 1).surjective (fun _ : Fin 1 ↦ x)
    obtain ⟨u, hu⟩ := hu
    have h0 := congrFun hu 0
    rw [psiLinearEquiv_apply] at h0
    have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hc (u 0) with ha | ha <;> rcases hc (u 1) with hb | hb
    · left
      simp [← h0, ha, hb]
    · right; right; left
      simp [← h0, ha, hb]
    · right; right; right
      have hx : x = 1 + ω := by simp [← h0, ha, hb]
      rw [hx, hsq]
    · right; left
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      simp [← h0, ha, hb, h11]
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp [htrω2, htrω]
  · rw [grayWeightElem_root hF hω, ← pow_succ, hω3, htr1, ← sq, htrω2]
    simp
  · rw [grayWeightElem_root_sq hF hω, ← pow_add, show 2 + 2 = 4 by norm_num, h4,
      ← pow_succ', hω3, htrω, htr1]
    simp

/-- **Gray isometry (`acc_code.tex`, lines 394–395)**: The inverse map `ϕ = Ψ⁻¹` sends Gray weight
on `Fin n → F` to Hamming weight on `Fin (2 * n) → ZMod 2`. -/
theorem hammingNorm_psiLinearEquiv_symm {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ}
    (c : Fin n → F) :
    hammingNorm ((psiLinearEquiv hF hω n).symm c) = grayWeight c := by
  rw [TauCeti.hammingNorm_eq_ncard_support, grayWeight_def]
  let g : ℕ → ℕ := fun k ↦
    if h : k < 2 * n then if (psiLinearEquiv hF hω n).symm c ⟨k, h⟩ ≠ 0 then 1 else 0 else 0
  have hcard : (Function.support ((psiLinearEquiv hF hω n).symm c)).ncard =
      ∑ j : Fin (2 * n), g j := by
    have hset : Function.support ((psiLinearEquiv hF hω n).symm c) =
        ↑(Finset.univ.filter fun j : Fin (2 * n) ↦ (psiLinearEquiv hF hω n).symm c j ≠ 0) := by
      ext j
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.2]
  rw [hcard, Fin.sum_univ_eq_sum_range g, show 2 * n = n + n by omega, Finset.sum_range_add]
  have h1 : (∑ k ∈ Finset.range n, g k) =
      ∑ i : Fin n, if Algebra.trace (ZMod 2) F (ω ^ 2 * c i) ≠ 0 then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [g, i.2, show (i : ℕ) < 2 * n by omega, psiLinearEquiv_symm_apply]
  have h2 : (∑ k ∈ Finset.range n, g (n + k)) =
      ∑ i : Fin n, if Algebra.trace (ZMod 2) F (ω * c i) ≠ 0 then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (n + k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnlt : ¬ n + (i : ℕ) < n := by omega
    have hlt2 : n + (i : ℕ) < 2 * n := by omega
    simp [g, hlt2, hnlt, psiLinearEquiv_symm_apply]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (grayWeightElem_eq_card_traces hF hω (c i)).symm

/-- The inverse map `ϕ = Ψ⁻¹` is a metric isometry from Gray distance on `Fin n → F` to Hamming
distance on `Fin (2 * n) → ZMod 2`. -/
theorem hammingDist_psiLinearEquiv_symm {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ}
    (c d : Fin n → F) :
    hammingDist ((psiLinearEquiv hF hω n).symm c) ((psiLinearEquiv hF hω n).symm d) =
      grayDist c d := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, ← map_sub,
    hammingNorm_psiLinearEquiv_symm hF hω, grayDist_def]

/-- Minimum Gray distance of `C` equals the minimum Hamming distance of `Ψ⁻¹(C)`. -/
theorem hammingMinDist_image_psiLinearEquiv_symm {F : Type*} [Field F] [Algebra (ZMod 2) F]
    [DecidableEq F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ}
    (C : Set (Fin n → F)) :
    Set.hammingMinDist ((psiLinearEquiv hF hω n).symm '' C) = minGrayDist C := by
  rw [Set.hammingMinDist_def, minGrayDist]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, hne, rfl⟩
    refine ⟨c, hc, c', hc', fun hcc' ↦ hne (congrArg _ hcc'), ?_⟩
    exact (hammingDist_psiLinearEquiv_symm hF hω c c').symm
  · rintro ⟨c, hc, c', hc', hne, rfl⟩
    refine ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, ?_, hammingDist_psiLinearEquiv_symm hF hω c c'⟩
    exact fun h ↦ hne ((psiLinearEquiv hF hω n).symm.injective h)

end GrayWeight

/-! ### Trace codes of ACC codes and the combined projection `Φ = Tr ∘ Ψ` -/

noncomputable section TraceCodes

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The binary trace code `Tr(C) = {Tr(c) : c ∈ C}` of an additive code
`C : Submodule (ZMod 2) (Fin n → F)`. -/
def traceCode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  C.map (traceVecLinearMap (F := F) n)

/-- Defining equation for `traceCode`. -/
theorem traceCode_def {n : ℕ} (C : Submodule (ZMod 2) (Fin n → F)) :
    traceCode C = C.map (traceVecLinearMap (F := F) n) := rfl

/-- Membership characterization for `traceCode`. -/
@[simp, grind =]
theorem mem_traceCode {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)} {y : Fin n → ZMod 2} :
    y ∈ traceCode C ↔ ∃ c ∈ C, traceVec c = y := Iff.rfl

/-- Cyclic shift commutes with coordinatewise trace up to conjucyclic shift:
`σ (Tr c) = Tr (T c)`. -/
theorem cyclicShift_traceVec (hF : Nat.card F = 4) (n : ℕ) (c : Fin n → F) :
    TauCeti.cyclicShift (ZMod 2) n (traceVec c) = traceVec (conjucyclicShift hF n c) := by
  ext i
  rw [TauCeti.cyclicShift_apply, traceVec_apply, traceVec_apply, conjucyclicShift_apply]
  split_ifs with hi
  · exact (trace_conj hF _).symm
  · rfl

/-- **Proposition (`\label{acccyclic}`)**: If `C` is an additive conjucyclic code of length `n`
over a field `F` of order four, then `Tr(C)` is a binary cyclic code of length `n`. -/
theorem isCyclicCode_traceCode (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) :
    TauCeti.IsCyclicCode (traceCode C) := by
  rw [TauCeti.isCyclicCode_iff]
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨conjucyclicShift hF n c, (isConjucyclicCode_iff hF).mp hC c hc,
    (cyclicShift_traceVec hF n c).symm⟩

/-- Componentwise inclusion `(Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → F)` via `algebraMap`. -/
def embedZModTwoLinearMap (n : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → F) where
  toFun v i := algebraMap (ZMod 2) F (v i)
  map_add' u v := funext fun i ↦ map_add (algebraMap (ZMod 2) F) (u i) (v i)
  map_smul' c v := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def]

/-- Coordinate evaluation of `embedZModTwoLinearMap`. -/
@[simp, grind =]
theorem embedZModTwoLinearMap_apply (n : ℕ) (v : Fin n → ZMod 2) (i : Fin n) :
    embedZModTwoLinearMap (F := F) n v i = algebraMap (ZMod 2) F (v i) := rfl

/-- Embedding `Tr(c)` into `F^n` equals `c + conjVec hF c`. -/
theorem embedZModTwo_traceVec_eq_add_conjVec (hF : Nat.card F = 4) {n : ℕ} (c : Fin n → F) :
    embedZModTwoLinearMap (F := F) n (traceVec c) = c + conjVec hF c := by
  ext i
  rw [embedZModTwoLinearMap_apply, traceVec_apply, Pi.add_apply, conjVec_apply,
    add_conj_eq_algebraMap_trace hF]

/-- **Proposition (`\label{trrrwc}`)**: For every additive conjucyclic code `C` of length `n`
over `F`, `Tr(C) ⊆ C` (under the canonical subfield embedding `ZMod 2 ↪ F`). -/
theorem map_traceCode_le_of_isConjucyclicCode (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) :
    (traceCode C).map (embedZModTwoLinearMap (F := F) n) ≤ C := by
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  rw [traceVecLinearMap_apply, embedZModTwo_traceVec_eq_add_conjVec hF]
  exact C.add_mem hc (hC.conjVec_mem hF hc)

/-- The combined `ZMod 2`-linear projection `Φ : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)`
sending `(a_0, …, a_{2n-1})` to `(a_0 + a_n, …, a_{n-1} + a_{2n-1})`. -/
def phiLinearMap (n : ℕ) : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun a i := a ⟨i, by omega⟩ + a ⟨i + n, by omega⟩
  map_add' a b := funext fun i ↦ by
    simp only [Pi.add_apply]
    ring
  map_smul' c a := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Defining equation for `phiLinearMap`. -/
theorem phiLinearMap_def (n : ℕ) :
    ⇑(phiLinearMap n) =
      fun (a : Fin (2 * n) → ZMod 2) (i : Fin n) ↦ a ⟨i, by omega⟩ + a ⟨i + n, by omega⟩ := rfl

/-- Coordinate evaluation of `phiLinearMap`. -/
@[simp, grind =]
theorem phiLinearMap_apply (n : ℕ) (a : Fin (2 * n) → ZMod 2) (i : Fin n) :
    phiLinearMap n a i = a ⟨i, by omega⟩ + a ⟨i + n, by omega⟩ := rfl

/-- `Φ = Tr ∘ Ψ` (`acc_code.tex`, line 419). -/
theorem traceVecLinearMap_comp_psiLinearEquiv (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    traceVecLinearMap (F := F) n ∘ₗ (psiLinearEquiv hF hω n).toLinearMap = phiLinearMap n := by
  refine LinearMap.ext fun a ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, traceVecLinearMap_apply,
    traceVec_apply, psiLinearEquiv_apply, phiLinearMap_apply]
  rw [← Algebra.smul_def, map_add, trace_algebraMap_eq_zero hF, zero_add, map_smul,
    smul_eq_mul, trace_root_eq_one hF hω, mul_one]

/-- For every binary linear code `D` of length `2 * n`, `Tr(Ψ(D)) = Φ(D)`. -/
theorem traceCode_map_psiLinearEquiv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} (D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))) :
    traceCode (D.map (psiLinearEquiv hF hω n).toLinearMap) = D.map (phiLinearMap n) := by
  rw [traceCode_def, ← Submodule.map_comp, traceVecLinearMap_comp_psiLinearEquiv hF hω]

/-- `Φ : (Fin (2 * n) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` is surjective (`acc_code.tex`,
line 420). -/
theorem phiLinearMap_surjective (n : ℕ) : Function.Surjective (phiLinearMap n) := by
  intro y
  refine ⟨fun j : Fin (2 * n) ↦ if h : (j : ℕ) < n then y ⟨j, h⟩ else 0, ?_⟩
  ext i
  have hlt : (⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 < n := i.2
  have hnlt : ¬ (⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1 < n := by simp
  have hidx : (⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1, hlt⟩ : Fin n) = i := Fin.ext rfl
  simp [phiLinearMap_apply, hlt, hnlt, hidx]

/-- **Theorem (`acc_code.tex`, lines 421–423)**: If `D` is a binary cyclic code of length `2 * n`,
then `Φ(D)` is a binary cyclic code of length `n`. -/
theorem isCyclicCode_map_phiLinearMap {n : ℕ}
    {D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))} (hD : TauCeti.IsCyclicCode D) :
    TauCeti.IsCyclicCode (D.map (phiLinearMap n)) := by
  have hF : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hω : TauCeti.Hexacode.omega ^ 2 + TauCeti.Hexacode.omega + 1 = 0 :=
    TauCeti.Hexacode.omega_sq_add_omega_add_one
  rw [← traceCode_map_psiLinearEquiv hF hω D]
  exact isCyclicCode_traceCode hF ((isConjucyclicCode_map_psiLinearEquiv_iff hF hω D).mpr hD)

/-! ### Polynomial representation of `Φ` and generator polynomials -/

/-- The polynomial `Φ_p(p) ∈ (ZMod 2)[X]` associated to `p` at length `n`: the codeword
polynomial of `Φ(polyToCodeword (2 * n) p)`. -/
def phiPoly (n : ℕ) (p : (ZMod 2)[X]) : (ZMod 2)[X] :=
  TauCeti.codewordToPoly (phiLinearMap n (TauCeti.polyToCodeword (2 * n) p))

/-- Defining equation for `phiPoly`. -/
theorem phiPoly_def (n : ℕ) (p : (ZMod 2)[X]) :
    phiPoly n p = TauCeti.codewordToPoly (phiLinearMap n (TauCeti.polyToCodeword (2 * n) p)) := rfl

private lemma poly_mod_mod_of_dvd {a b : (ZMod 2)[X]} (f : (ZMod 2)[X]) (h : a ∣ b) :
    (f % b) % a = f % a := by
  have h0 : (b * (f / b)) % a = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_left h _)
  have hdiv : (b * (f / b) + f % b) % a = f % a := by
    rw [EuclideanDomain.div_add_mod]
  rw [← hdiv, Polynomial.add_mod, h0, zero_add]

/-- For every word `a : Fin (2 * n) → ZMod 2` (`n ≠ 0`),
`codewordToPoly (Φ a) = codewordToPoly a % (X ^ n - 1)`. -/
theorem codewordToPoly_phiLinearMap {n : ℕ} [NeZero n] (a : Fin (2 * n) → ZMod 2) :
    TauCeti.codewordToPoly (phiLinearMap n a) = TauCeti.codewordToPoly a % (X ^ n - 1) := by
  set p := TauCeti.codewordToPoly (phiLinearMap n a)
  set q : (ZMod 2)[X] :=
    ∑ i : Fin n, Polynomial.monomial (i : ℕ) (a ⟨(i : ℕ) + n, by omega⟩)
  have hq_coeff_at : ∀ m : ℕ,
      q.coeff m = if h : m < n then a ⟨m + n, by omega⟩ else 0 := by
    intro m
    change (Polynomial.lcoeff (ZMod 2) m) q = _
    dsimp only [q]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hi
        have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hm, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (i : ℕ) ≠ m := by omega
      simp [hne]
  have hsplit : TauCeti.codewordToPoly a = p + (X ^ n - 1) * q := by
    ext k
    rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    by_cases hk1 : k < n
    · have hk2 : k < 2 * n := by omega
      have hnot_le : ¬ n ≤ k := by omega
      have hp_coeff : p.coeff k = a ⟨k, hk2⟩ + a ⟨k + n, by omega⟩ :=
        (TauCeti.coeff_codewordToPoly (phiLinearMap n a) ⟨k, hk1⟩).trans
          (phiLinearMap_apply n a ⟨k, hk1⟩)
      have hq_coeff : q.coeff k = a ⟨k + n, by omega⟩ := by
        rw [hq_coeff_at]
        simp only [hk1, ↓reduceDIte]
      have ha_coeff : (TauCeti.codewordToPoly a).coeff k = a ⟨k, hk2⟩ :=
        TauCeti.coeff_codewordToPoly a ⟨k, hk2⟩
      rw [ha_coeff, hp_coeff, hq_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)]
      ring
    · have hle : n ≤ k := Nat.le_of_not_lt hk1
      have hp_coeff : p.coeff k = 0 := TauCeti.coeff_codewordToPoly_of_ge _ hle
      have hq_coeff : q.coeff k = 0 := by
        rw [hq_coeff_at]
        simp only [hk1, ↓reduceDIte]
      by_cases hk2 : k < 2 * n
      · have hkn : k - n < n := by omega
        have hq_sub : q.coeff (k - n) = a ⟨k, hk2⟩ := by
          rw [hq_coeff_at]
          simp only [hkn, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp; omega)
        have ha_coeff : (TauCeti.codewordToPoly a).coeff k = a ⟨k, hk2⟩ :=
          TauCeti.coeff_codewordToPoly a ⟨k, hk2⟩
        rw [ha_coeff, hp_coeff, hq_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hq_sub]
        ring
      · have hge2 : 2 * n ≤ k := Nat.le_of_not_lt hk2
        have hnot_sub : ¬ k - n < n := by omega
        have hq_sub : q.coeff (k - n) = 0 := by
          rw [hq_coeff_at]
          simp only [hnot_sub, ↓reduceDIte]
        rw [TauCeti.coeff_codewordToPoly_of_ge a hge2, hp_coeff, hq_coeff,
          ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hq_sub]
        ring
  have hXn0 : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)).ne_zero
  have hXn_deg : (X ^ n - 1 : (ZMod 2)[X]).degree = (n : WithBot ℕ) := by
    rw [← Polynomial.C_1]
    exact Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ZMod 2)
  have hmul0 : ((X ^ n - 1) * q) % (X ^ n - 1) = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
  rw [hsplit, Polynomial.add_mod, hmul0, add_zero,
    (Polynomial.mod_eq_self_iff hXn0).mpr
      ((TauCeti.degree_codewordToPoly_lt _).trans_eq hXn_deg.symm)]

/-- For any polynomial `p : (ZMod 2)[X]` of degree `< 2 * n` (`n ≠ 0`),
`phiPoly n p % (X ^ n - 1) = p % (X ^ n - 1)`. -/
theorem phiPoly_mod_X_pow_sub_one {n : ℕ} [NeZero n] {p : (ZMod 2)[X]}
    (hp : p.natDegree < 2 * n) :
    phiPoly n p % (X ^ n - 1) = p % (X ^ n - 1) := by
  have hXn0 : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)).ne_zero
  have hdeg_phi : (phiPoly n p).degree < (X ^ n - 1 : (ZMod 2)[X]).degree := by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (NeZero.pos n)]
    exact TauCeti.degree_codewordToPoly_lt _
  rw [(Polynomial.mod_eq_self_iff hXn0).mpr hdeg_phi,
    phiPoly_def, codewordToPoly_phiLinearMap,
    TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hp]

/-- **Generator polynomial of `Φ(D)` (`acc_code.tex`, line 427)**: For a proper divisor
`g ∣ X ^ (2 * n) - 1` (`n ≠ 0`, `g.natDegree < 2 * n`),
`Φ(cyclicCodeOfGenPoly (2 * n) g) = cyclicCodeOfGenPoly n (gcd (phiPoly n g) (X ^ n - 1))`. -/
theorem map_phiLinearMap_cyclicCodeOfGenPoly {n : ℕ} [NeZero n]
    {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1) (hg_deg : g.natDegree < 2 * n) :
    (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (phiLinearMap n) =
      TauCeti.cyclicCodeOfGenPoly n (EuclideanDomain.gcd (phiPoly n g) (X ^ n - 1)) := by
  set r := EuclideanDomain.gcd (phiPoly n g) (X ^ n - 1)
  have hr_dvd_Xn : r ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_right _ _
  have hr_dvd_phi : r ∣ phiPoly n g := EuclideanDomain.gcd_dvd_left _ _
  have hr_dvd_g : r ∣ g := by
    rw [← EuclideanDomain.dvd_mod_iff hr_dvd_Xn, ← phiPoly_mod_X_pow_sub_one hg_deg,
      EuclideanDomain.dvd_mod_iff hr_dvd_Xn]
    exact hr_dvd_phi
  ext y
  rw [Submodule.mem_map, TauCeti.mem_cyclicCodeOfGenPoly]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [TauCeti.mem_cyclicCodeOfGenPoly] at ha
    rw [codewordToPoly_phiLinearMap, EuclideanDomain.mod_eq_sub_mul_div]
    exact dvd_sub (dvd_trans hr_dvd_g ha) (dvd_mul_of_dvd_left hr_dvd_Xn _)
  · intro hy
    obtain ⟨q, hq⟩ := hy
    have hbez : r = phiPoly n g * EuclideanDomain.gcdA (phiPoly n g) (X ^ n - 1) +
        (X ^ n - 1) * EuclideanDomain.gcdB (phiPoly n g) (X ^ n - 1) :=
      EuclideanDomain.gcd_eq_gcd_ab (phiPoly n g) (X ^ n - 1)
    set u := EuclideanDomain.gcdA (phiPoly n g) (X ^ n - 1)
    set v := EuclideanDomain.gcdB (phiPoly n g) (X ^ n - 1)
    let p : (ZMod 2)[X] := (u * q * g) % (X ^ (2 * n) - 1)
    have hXn2_ne : (X ^ (2 * n) - 1 : (ZMod 2)[X]) ≠ 0 := by
      rw [← Polynomial.C_1]
      exact (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (by have := NeZero.ne n; omega)).ne_zero
    have hp_deg : p.degree < ((2 * n : ℕ) : WithBot ℕ) := by
      have hlt : p.degree < (X ^ (2 * n) - 1 : (ZMod 2)[X]).degree :=
        EuclideanDomain.mod_lt (u * q * g) hXn2_ne
      rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C (by have := NeZero.pos n; omega)] at hlt
    refine ⟨TauCeti.polyToCodeword (2 * n) p, ?_, ?_⟩
    · rw [TauCeti.mem_cyclicCodeOfGenPoly,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hp_deg]
      dsimp only [p]
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact dvd_sub (dvd_mul_left g _) (dvd_mul_of_dvd_left hg _)
    · apply TauCeti.codewordToPoly_injective
      have hXn_dvd_Xn2 : (X ^ n - 1 : (ZMod 2)[X]) ∣ X ^ (2 * n) - 1 :=
        ⟨X ^ n + 1, by rw [two_mul, pow_add]; ring⟩
      have hXn0 : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 := by
        rw [← Polynomial.C_1]
        exact (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)).ne_zero
      have hXn_deg : (X ^ n - 1 : (ZMod 2)[X]).degree = (n : WithBot ℕ) := by
        rw [← Polynomial.C_1]
        exact Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ZMod 2)
      rw [codewordToPoly_phiLinearMap,
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hp_deg]
      dsimp only [p]
      rw [poly_mod_mod_of_dvd (u * q * g) hXn_dvd_Xn2]
      have hmod_g : (u * q * g) % (X ^ n - 1) = (u * q * phiPoly n g) % (X ^ n - 1) := by
        rw [Polynomial.mul_mod, ← phiPoly_mod_X_pow_sub_one hg_deg, ← Polynomial.mul_mod]
      rw [hmod_g]
      have hmod_r : (u * q * phiPoly n g) % (X ^ n - 1) = (r * q) % (X ^ n - 1) := by
        have heq : u * q * phiPoly n g =
            r * q + (X ^ n - 1) * (-(v * q)) := by
          rw [hbez]
          ring
        have hmul0 : ((X ^ n - 1) * (-(v * q))) % (X ^ n - 1) = 0 :=
          EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
        rw [heq, Polynomial.add_mod, hmul0, add_zero]
      rw [hmod_r, ← hq,
        (Polynomial.mod_eq_self_iff hXn0).mpr
          ((TauCeti.degree_codewordToPoly_lt y).trans_eq hXn_deg.symm)]

/-- **Generator polynomial of `Φ(D^\perp)` (`acc_code.tex`, line 427)**: For `g ∣ X ^ (2 * n) - 1`
(`n ≠ 0`, `g ≠ 1`) and `h = (X ^ (2 * n) - 1) / g`,
`Φ(D^\perp) = cyclicCodeOfGenPoly n (gcd (phiPoly n h.reverse) (X ^ n - 1))`. -/
theorem map_phiLinearMap_euclideanDual_cyclicCodeOfGenPoly {n : ℕ} [NeZero n]
    {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1) (hg_one : g ≠ 1) :
    (Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly (2 * n) g)).map (phiLinearMap n) =
      TauCeti.cyclicCodeOfGenPoly n
        (EuclideanDomain.gcd (phiPoly n ((X ^ (2 * n) - 1) / g).reverse) (X ^ n - 1)) := by
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hmul : ((X ^ (2 * n) - 1) / g) * g = X ^ (2 * n) - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hg0 hg
  have hh_dvd : (X ^ (2 * n) - 1) / g ∣ X ^ (2 * n) - 1 := ⟨g, hmul.symm⟩
  have hh0 : (X ^ (2 * n) - 1) / g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : g.coeff 0 ≠ 0 := fun h ↦ hg0 (by rw [hc, h, map_zero])
    have hc1 : g.coeff 0 = 1 := by
      have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hcases (g.coeff 0) with h | h
      · exact absurd h hc0
      · exact h
    exact hg_one (by rw [hc, hc1, map_one])
  have hh_deg : ((X ^ (2 * n) - 1) / g).natDegree < 2 * n := by
    have hsum := Polynomial.natDegree_mul hh0 hg0
    rw [hmul, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C (1 : ZMod 2),
      Polynomial.C_1] at hsum
    omega
  have hh_rev_deg : ((X ^ (2 * n) - 1) / g).reverse.natDegree < 2 * n := by
    rwa [TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd]
  rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hg]
  exact map_phiLinearMap_cyclicCodeOfGenPoly (TauCeti.reverse_dvd_X_pow_sub_one hmul) hh_rev_deg

/-! ### Orthogonality under `Φ`, dual trace codes, and LCD trace codes -/

/-- Dot-product expansion for `Φ`:
`Φ(a) ⬝ᵥ Φ(b) = a ⬝ᵥ b + (σ^n a) ⬝ᵥ b` for all `a, b : Fin (2 * n) → ZMod 2`. -/
theorem phiLinearMap_dotProduct_eq_add (n : ℕ) (a b : Fin (2 * n) → ZMod 2) :
    phiLinearMap n a ⬝ᵥ phiLinearMap n b =
      a ⬝ᵥ b + ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a) ⬝ᵥ b := by
  let g : ℕ → ZMod 2 := fun k ↦ if h : k < 2 * n then a ⟨k, h⟩ * b ⟨k, h⟩ else 0
  have hab : a ⬝ᵥ b = ∑ i : Fin n, (a ⟨i, by omega⟩ * b ⟨i, by omega⟩ +
      a ⟨(i : ℕ) + n, by omega⟩ * b ⟨(i : ℕ) + n, by omega⟩) := by
    have hsum_g : (∑ i : Fin (2 * n), a i * b i) = ∑ i : Fin (2 * n), g (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]
    rw [dotProduct, hsum_g, Fin.sum_univ_eq_sum_range g]
    conv_lhs => rw [show 2 * n = n + n by omega, Finset.sum_range_add]
    have h1 : (∑ k ∈ Finset.range n, g k) = ∑ i : Fin n, a ⟨i, by omega⟩ * b ⟨i, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [g, show (i : ℕ) < 2 * n by omega]
    have h2 : (∑ k ∈ Finset.range n, g (n + k)) =
        ∑ i : Fin n, a ⟨(i : ℕ) + n, by omega⟩ * b ⟨(i : ℕ) + n, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (n + k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, show n + (i : ℕ) < 2 * n by omega, ↓reduceDIte]
      congr 2 <;> exact Fin.ext (by dsimp; omega)
    rw [h1, h2, ← Finset.sum_add_distrib]
  have hshift : ∀ i : Fin n,
      (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a ⟨i, by omega⟩ =
        a ⟨(i : ℕ) + n, by omega⟩ ∧
      (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a ⟨(i : ℕ) + n, by omega⟩ =
        a ⟨i, by omega⟩ := by
    intro i
    have hpow : ∀ (m : ℕ) (j : Fin (2 * n)),
        (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ m) a j =
          a (((TauCeti.cyclicShiftPerm (2 * n)).symm ^ m) j) := by
      intro m
      induction m with
      | zero => intro j; simp
      | succ m ih =>
        intro j
        rw [pow_succ', mul_apply_eq_comp, pow_succ, Equiv.Perm.mul_apply]
        change TauCeti.cyclicShift (ZMod 2) (2 * n) _ j = _
        rw [TauCeti.cyclicShift_apply, ih]
    have hperm_pow : ∀ (m : ℕ) (j : Fin (2 * n)),
        (((TauCeti.cyclicShiftPerm (2 * n)).symm ^ m) j : ℕ) =
          ((j : ℕ) + m * (2 * n - 1)) % (2 * n) := by
      intro m
      induction m with
      | zero =>
        intro j
        simp [Nat.mod_eq_of_lt j.2]
      | succ m ih =>
        intro j
        cases n with
        | zero => exact Fin.elim0 i
        | succ k =>
          have : NeZero (2 * (k + 1)) := ⟨by omega⟩
          rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val, ih]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          ring
    refine ⟨?_, ?_⟩
    · rw [hpow]
      congr 1
      ext
      rw [hperm_pow]
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        have hcalc : (i : ℕ) + (m + 1) * (2 * (m + 1) - 1) =
            ((i : ℕ) + (m + 1)) + m * (2 * (m + 1)) := by
          have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [this]
          ring
        rw [hcalc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hpow]
      congr 1
      ext
      rw [hperm_pow]
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        have hcalc : (i : ℕ) + (m + 1) + (m + 1) * (2 * (m + 1) - 1) =
            (i : ℕ) + (m + 1) * (2 * (m + 1)) := by
          have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [this]
          ring
        rw [hcalc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let g' : ℕ → ZMod 2 := fun k ↦
    if h : k < 2 * n then (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a ⟨k, h⟩ * b ⟨k, h⟩
    else 0
  have hsb : ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a) ⬝ᵥ b =
      ∑ i : Fin n, (a ⟨(i : ℕ) + n, by omega⟩ * b ⟨i, by omega⟩ +
        a ⟨i, by omega⟩ * b ⟨(i : ℕ) + n, by omega⟩) := by
    have hsum_g' :
        (∑ i : Fin (2 * n), (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ n) a i * b i) =
          ∑ i : Fin (2 * n), g' (i : ℕ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [g', i.2]
    rw [dotProduct, hsum_g', Fin.sum_univ_eq_sum_range g']
    conv_lhs => rw [show 2 * n = n + n by omega, Finset.sum_range_add]
    have h1 : (∑ k ∈ Finset.range n, g' k) =
        ∑ i : Fin n, a ⟨(i : ℕ) + n, by omega⟩ * b ⟨i, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range g']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g', show (i : ℕ) < 2 * n by omega, (hshift i).1]
    have h2 : (∑ k ∈ Finset.range n, g' (n + k)) =
        ∑ i : Fin n, a ⟨i, by omega⟩ * b ⟨(i : ℕ) + n, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g' (n + k))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (⟨n + (i : ℕ), by omega⟩ : Fin (2 * n)) = ⟨(i : ℕ) + n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [g', show n + (i : ℕ) < 2 * n by omega, hidx, (hshift i).2]
    rw [h1, h2, ← Finset.sum_add_distrib]
  rw [hab, hsb, ← Finset.sum_add_distrib, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [phiLinearMap_apply]
  ring

/-- **Lemma (`\label{ctc}`)**: If `D` is a binary cyclic code of length `2 * n`, then
`Φ(a) ⬝ᵥ Φ(b) = 0` for all `a ∈ D` and `b ∈ D^\perp`. -/
theorem phiLinearMap_dotProduct_eq_zero {n : ℕ}
    {D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))} (hD : TauCeti.IsCyclicCode D)
    {a b : Fin (2 * n) → ZMod 2} (ha : a ∈ D) (hb : b ∈ Submodule.euclideanDual D) :
    phiLinearMap n a ⬝ᵥ phiLinearMap n b = 0 := by
  have hshift_pow : ∀ k : ℕ, (TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ k) a ∈ D := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (TauCeti.isCyclicCode_iff.mp hD) _ ih
  rw [phiLinearMap_dotProduct_eq_add, Submodule.mem_euclideanDual.mp hb a ha,
    Submodule.mem_euclideanDual.mp hb _ (hshift_pow n), add_zero]

/-- **Corollary (`\label{tracedc}`)**: For any additive conjucyclic code `C` of length `n` over
`F`, `Tr(C^{\perp_{Tr}}) ⊆ Tr(C)^\perp`. -/
theorem traceCode_traceDual_le_euclideanDual_traceCode (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) :
    traceCode (traceDual C) ≤ Submodule.euclideanDual (traceCode C) := by
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  let D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)) :=
    C.map (psiLinearEquiv hF hω n).symm.toLinearMap
  have hC_eq : D.map (psiLinearEquiv hF hω n).toLinearMap = C := by
    ext x; simp [D]
  have hDcyc : TauCeti.IsCyclicCode D :=
    (isConjucyclicCode_map_psiLinearEquiv_iff hF hω D).mp (hC_eq.symm ▸ hC)
  have hdual_eq : traceDual C =
      (Submodule.euclideanDual D).map (psiLinearEquiv hF hω n).toLinearMap := by
    rw [← hC_eq, traceDual_map_psiLinearEquiv hF hω D]
  rw [hdual_eq, ← hC_eq, traceCode_map_psiLinearEquiv hF hω, traceCode_map_psiLinearEquiv hF hω]
  rintro _ ⟨b, hb, rfl⟩
  rw [Submodule.mem_euclideanDual]
  rintro _ ⟨a, ha, rfl⟩
  exact phiLinearMap_dotProduct_eq_zero hDcyc ha hb

/-- **Theorem (`\label{tdc}`)**: Let `C = Ψ(D)` be a length-`n` quaternary ACC code with
`D = cyclicCodeOfGenPoly (2 * n) g` (`g ∣ X ^ (2 * n) - 1`, `g.natDegree < 2 * n`, `g ≠ 1`,
`n ≠ 0`), `r(x) = gcd (phiPoly n g) (X ^ n - 1)`, and `t(x) = gcd (phiPoly n h*) (X ^ n - 1)` where
`h = (X ^ (2 * n) - 1) / g`. If `t(x) ∣ (X ^ n - 1) / r*(x)`, then
`Tr(C^{\perp_{Tr}}) = Tr(C)^\perp`. -/
theorem traceCode_traceDual_eq_euclideanDual_traceCode (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} [NeZero n] {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1)
    (hg_deg : g.natDegree < 2 * n) (hg_one : g ≠ 1)
    (hdvd : EuclideanDomain.gcd (phiPoly n ((X ^ (2 * n) - 1) / g).reverse) (X ^ n - 1) ∣
      (X ^ n - 1) / (EuclideanDomain.gcd (phiPoly n g) (X ^ n - 1)).reverse) :
    let C := (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap
    traceCode (traceDual C) = Submodule.euclideanDual (traceCode C) := by
  intro C
  have hC_acc : IsConjucyclicCode hF C :=
    (isConjucyclicCode_map_psiLinearEquiv_iff hF hω _).mpr
      (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg)
  refine le_antisymm (traceCode_traceDual_le_euclideanDual_traceCode hF hC_acc) ?_
  set r := EuclideanDomain.gcd (phiPoly n g) (X ^ n - 1)
  set t := EuclideanDomain.gcd (phiPoly n ((X ^ (2 * n) - 1) / g).reverse) (X ^ n - 1)
  have hr_dvd : r ∣ X ^ n - 1 := EuclideanDomain.gcd_dvd_right _ _
  have hr0 : r ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hr_dvd
  have hr_mul : r * ((X ^ n - 1) / r) = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hr0 hr_dvd
  have hrev_mul : r.reverse * ((X ^ n - 1) / r).reverse = X ^ n - 1 := by
    rw [← Polynomial.reverse_mul_of_domain, hr_mul, TauCeti.reverse_X_pow_sub_one]
    exact CharTwo.neg_eq _
  have hrev0 : r.reverse ≠ 0 := by
    intro h
    rw [h, zero_mul] at hrev_mul
    exact TauCeti.ne_zero_of_dvd_X_pow_sub_one (dvd_refl (X ^ n - 1)) hrev_mul.symm
  have hrev_eq : ((X ^ n - 1) / r).reverse = (X ^ n - 1) / r.reverse := by
    have h1 : (r.reverse * ((X ^ n - 1) / r).reverse) / r.reverse =
        (X ^ n - 1) / r.reverse :=
      congrArg (· / r.reverse) hrev_mul
    rwa [mul_div_cancel_left₀ _ hrev0] at h1
  have htrC : traceCode C = TauCeti.cyclicCodeOfGenPoly n r := by
    rw [show C = (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap
      from rfl, traceCode_map_psiLinearEquiv hF hω, map_phiLinearMap_cyclicCodeOfGenPoly hg hg_deg]
  have htrDual : traceCode (traceDual C) = TauCeti.cyclicCodeOfGenPoly n t := by
    rw [show C = (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap
      from rfl, traceDual_map_psiLinearEquiv hF hω, traceCode_map_psiLinearEquiv hF hω,
      map_phiLinearMap_euclideanDual_cyclicCodeOfGenPoly hg hg_one]
  rw [htrC, htrDual, TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hr_dvd, hrev_eq]
  intro v hv
  rw [TauCeti.mem_cyclicCodeOfGenPoly] at hv ⊢
  exact dvd_trans hdvd hv

/-- **Theorem (`acc_code.tex`, lines 467–474)**: Under the hypotheses of Theorem `\label{tdc}`, if
`C` is an additive complementary dual (ACD) conjucyclic code of length `n` over `F`, then `Tr(C)`
is a binary linear complementary dual (LCD) code of length `n`. -/
theorem isLCD_traceCode_of_isACD (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} [NeZero n] {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1)
    (hg_deg : g.natDegree < 2 * n) (hg_one : g ≠ 1)
    (hACD : IsACD
      ((TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap))
    (hdvd : EuclideanDomain.gcd (phiPoly n ((X ^ (2 * n) - 1) / g).reverse) (X ^ n - 1) ∣
      (X ^ n - 1) / (EuclideanDomain.gcd (phiPoly n g) (X ^ n - 1)).reverse) :
    (traceCode ((TauCeti.cyclicCodeOfGenPoly (2 * n) g).map
      (psiLinearEquiv hF hω n).toLinearMap)).IsLCD := by
  let C := (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap
  have hC_acc : IsConjucyclicCode hF C :=
    (isConjucyclicCode_map_psiLinearEquiv_iff hF hω _).mpr
      (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg)
  have hdual_acc : IsConjucyclicCode hF (traceDual C) := hC_acc.traceDual hF
  have htdc : traceCode (traceDual C) = Submodule.euclideanDual (traceCode C) :=
    traceCode_traceDual_eq_euclideanDual_traceCode hF hω hg hg_deg hg_one hdvd
  rw [Submodule.isLCD_iff_inf_eq_bot, eq_bot_iff]
  rintro y ⟨hy1, hy2⟩
  rw [← htdc] at hy2
  have hemb1 : embedZModTwoLinearMap (F := F) n y ∈ C :=
    map_traceCode_le_of_isConjucyclicCode hF hC_acc (Submodule.mem_map_of_mem hy1)
  have hemb2 : embedZModTwoLinearMap (F := F) n y ∈ traceDual C :=
    map_traceCode_le_of_isConjucyclicCode hF hdual_acc (Submodule.mem_map_of_mem hy2)
  have hemb0 : embedZModTwoLinearMap (F := F) n y = 0 :=
    (Submodule.mem_bot (ZMod 2)).mp ((isACD_def.mp hACD) ▸ ⟨hemb1, hemb2⟩)
  rw [Submodule.mem_bot]
  ext i
  have hi := congrFun hemb0 i
  rw [embedZModTwoLinearMap_apply, Pi.zero_apply] at hi
  exact RingHom.injective (algebraMap (ZMod 2) F) (hi.trans (map_zero _).symm)

end TraceCodes

end Papers.arxiv_2309_01983
