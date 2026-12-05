module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.RatEncoding
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.DotProduct
import Mathlib.Data.List.GetD

/-!
# `NP ∩ coNP` Complexity of Long-Run Average Polytopic RMDPs (Corollary 2)

This module formalizes Corollary 2 (`\label{cor:complexity}`, `main.tex:359-362`) of
`arXiv:2312.13912` directly in `Cslib.Complexity.NP` and `Cslib.Complexity.coNP`:
deciding whether `rmdpOptValLimAvg M ≥ v` for a rational polytopic RMDP `M` and `v ∈ ℚ`
belongs to `NP ∩ coNP` (`rmdpThresholdLang_mem_NP_inter_coNP`).

Polynomial witness size bounds are proved unconditionally from `Matrix.exists_int_mulVec_le`.
The discounted-sum counterpart (Remark 1 & Appendix C) is formalized in
`Papers.arxiv_2312_13912.ComplexityDisc`.
-/

public section

open scoped Nat
open Finset Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Mathlib.Tactic.Matrix

namespace Papers.arxiv_2312_13912

section DecisionProblems

/-- Instance of the long-run average polytopic RMDP threshold problem (`arXiv:2312.13912`,
Corollary 2, `main.tex:359-362`): a rational polytopic RMDP `rmdp` and rational threshold
`v = vNum / vDen`. -/
@[ext]
structure RMDPThresholdInstance where
  /-- The rational polytopic RMDP `M`. -/
  rmdp : RatPolytopicRMDP
  /-- Numerator of the rational threshold `v`. -/
  vNum : ℤ
  /-- Denominator of the rational threshold `v` (`vDen > 0` for valid instances). -/
  vDen : ℤ
  deriving DecidableEq

/-- Bitstring encoding of `RMDPThresholdInstance`. -/
enc_structure encRMDPThreshold : RMDPThresholdInstance where
  rmdp : encRatRMDP, vNum : encIntBin, vDen : encIntBin

/-- The decision language `{ (M, v) | M valid, vDen > 0, rmdpOptValLimAvg M ≥ v }`
(`arXiv:2312.13912`, Corollary 2, `main.tex:361`). -/
def rmdpThresholdLang : Set RMDPThresholdInstance :=
  {inst | ∃ (hM : inst.rmdp.isValid = true), 0 < inst.vDen ∧
    let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
    (inst.vNum : ℝ) / (inst.vDen : ℝ) ≤ rmdpOptValLimAvg (inst.rmdp.toPolytopicRMDP hM)}

/-- Membership characterization for `rmdpThresholdLang`. -/
theorem mem_rmdpThresholdLang (inst : RMDPThresholdInstance) :
    inst ∈ rmdpThresholdLang ↔
      ∃ (hM : inst.rmdp.isValid = true), 0 < inst.vDen ∧
        let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
        (inst.vNum : ℝ) / (inst.vDen : ℝ) ≤ rmdpOptValLimAvg (inst.rmdp.toPolytopicRMDP hM) :=
  Iff.rfl


/-- Witness type for `NP` membership of long-run average RMDP threshold decision. -/
abbrev RMDPNPWitness := List ℕ × (ℤ × (List ℤ × List ℤ))

/-- Witness type for `coNP` membership of long-run average RMDP threshold decision. -/
abbrev RMDPCoNPWitness := List (List ℕ) × (ℤ × (List ℤ × (List ℤ × ℤ)))


end DecisionProblems

section SharedHelpers

private lemma listDotProduct_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {l w : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encIntBin))
    (hw : ComputableInPolyTime w input (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ ListMatrix.dotProduct (n a) (l a) (w a)) input encIntBin :=
  listDotProduct.comp (hn.prod (hl.prod hw))

attribute [local fun_prop] listDotProduct_polyTime

private lemma dotProduct_eq_sum_fin {n : ℕ} (a w : List ℤ) :
    ListMatrix.dotProduct n a w = ∑ j : Fin n, a.getD j.1 0 * w.getD j.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range,
    Fin.sum_univ_eq_sum_range (fun i ↦ a.getD i 0 * w.getD i 0)]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

lemma sum_ite_eq_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι) (c : R) (v : ι → R) :
    (∑ j : ι, (if j = s then c else 0) * v j) = c * v s := by
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_ite_sub_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι) (c : R) (w v : ι → R) :
    (∑ j : ι, ((if j = s then c else 0) - w j) * v j) = c * v s - ∑ j : ι, w j * v j := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul]

lemma sum_sub_ite_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι) (c : R) (w v : ι → R) :
    (∑ j : ι, (w j - (if j = s then c else 0)) * v j) = (∑ j : ι, w j * v j) - c * v s := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul]

lemma length_encIntBin_le {z : ℤ} {E : ℕ} (hz : |z| ≤ ((2 ^ E : ℕ) : ℤ)) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ E := by
    have : (z.natAbs : ℤ) ≤ ((2 ^ E : ℕ) : ℤ) := by rwa [← Int.abs_eq_natAbs]
    exact_mod_cast this
  have h2 : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.2 (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

lemma length_encList_intBin_le {l : List ℤ} {E : ℕ}
    (hl : ∀ z ∈ l, |z| ≤ ((2 ^ E : ℕ) : ℤ)) :
    (encList encIntBin l).length ≤ l.length * (2 * E + 5) := by
  refine (length_encList_le encIntBin l (b := E + 2) fun z hz ↦
    length_encIntBin_le (hl z hz)).trans (le_of_eq ?_)
  ring

lemma length_encList_unary_le {l : List ℕ} {B : ℕ} (hl : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) :=
  length_encList_le encUnary l (b := B) fun a ha ↦ by simpa using hl a ha

lemma abs_le_two_pow_of_encIntBin_length {z : ℤ} {L : ℕ}
    (h : (encIntBin z).length ≤ L) : |z| ≤ ((2 ^ L : ℕ) : ℤ) := by
  rw [length_encIntBin] at h
  rw [Int.abs_eq_natAbs]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (h1.trans_le h2).le

lemma two_pow_mono_int {a b : ℕ} (h : a ≤ b) :
    ((2 ^ a : ℕ) : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num) h

lemma two_pow_add_two_pow_int (k : ℕ) :
    ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) := by
  exact_mod_cast (by rw [pow_succ, mul_two] : 2 ^ k + 2 ^ k = 2 ^ (k + 1))

lemma two_pow_mul_two_pow_int (a b : ℕ) :
    ((2 ^ a : ℕ) : ℤ) * ((2 ^ b : ℕ) : ℤ) = ((2 ^ (a + b) : ℕ) : ℤ) := by
  exact_mod_cast (pow_add 2 a b).symm

private lemma abs_zero_le_two_pow_int (k : ℕ) : |(0 : ℤ)| ≤ ((2 ^ k : ℕ) : ℤ) := by simp

lemma ratRMDP_entry_bounds {M : RatPolytopicRMDP} (hM : M.isValid = true) {L : ℕ}
    (hL : (encRatRMDP M).length ≤ L) :
    M.nStates ≤ L ∧
    M.nActions ≤ L ∧
    (∀ s : Fin M.nStates, ∀ a : Fin M.nActions,
      (M.vertsAt s.1 a.1).length ≤ L ∧
      |(M.rewardAt s.1 a.1).1| ≤ ((2 ^ L : ℕ) : ℤ) ∧
      |(M.rewardAt s.1 a.1).2| ≤ ((2 ^ L : ℕ) : ℤ) ∧
      ∀ w ∈ M.vertsAt s.1 a.1,
        (∀ x ∈ w, |x| ≤ ((2 ^ L : ℕ) : ℤ)) ∧
        |w.sum| ≤ ((2 ^ (2 * L) : ℕ) : ℤ)) := by
  have hn : M.nStates ≤ L := by simpa using (encRatRMDP_nStates_length_le M).trans hL
  have hm : M.nActions ≤ L := by simpa using (encRatRMDP_nActions_length_le M).trans hL
  refine ⟨hn, hm, fun s a ↦ ?_⟩
  have hs_rew : s.1 < M.rewards.length := by rw [M.rewards_length hM]; exact s.2
  have ha_rew : a.1 < M.rewards[s.1].length := by rw [M.rewards_row_length hM s]; exact a.2
  have hp_mem : M.rewardAt s.1 a.1 ∈ M.rewards[s.1] := by
    rw [M.rewardAt_eq_getElem hM s a]
    exact List.getElem_mem ha_rew
  have hp_len : (encPair encIntBin encIntBin (M.rewardAt s.1 a.1)).length ≤ L :=
    (length_le_encList_of_mem _ hp_mem).trans
      ((length_le_encList_of_mem _ (List.getElem_mem hs_rew)).trans
        ((encRatRMDP_rewards_length_le M).trans hL))
  have hr1 : |(M.rewardAt s.1 a.1).1| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length ((by rw [length_encPair]; omega :
      (encIntBin (M.rewardAt s.1 a.1).1).length ≤ _).trans hp_len)
  have hr2 : |(M.rewardAt s.1 a.1).2| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length ((by rw [length_encPair]; omega :
      (encIntBin (M.rewardAt s.1 a.1).2).length ≤ _).trans hp_len)
  have hs_v : s.1 < M.vertices.length := by rw [M.vertices_length hM]; exact s.2
  have ha_v : a.1 < M.vertices[s.1].length := by rw [M.vertices_row_length hM s]; exact a.2
  have hvs_mem : M.vertsAt s.1 a.1 ∈ M.vertices[s.1] := by
    rw [M.vertsAt_eq_getElem hM s a]
    exact List.getElem_mem ha_v
  have hvs_enc : (encList (encList encIntBin) (M.vertsAt s.1 a.1)).length ≤ L :=
    (length_le_encList_of_mem _ hvs_mem).trans
      ((length_le_encList_of_mem _ (List.getElem_mem hs_v)).trans
        ((encRatRMDP_vertices_length_le M).trans hL))
  refine ⟨(length_le_length_encList _ _).trans hvs_enc, hr1, hr2, fun w hw ↦ ?_⟩
  have hw_enc : (encList encIntBin w).length ≤ L := (length_le_encList_of_mem _ hw).trans hvs_enc
  have hx_b : ∀ x ∈ w, |x| ≤ ((2 ^ L : ℕ) : ℤ) := fun x hx ↦
    abs_le_two_pow_of_encIntBin_length ((length_le_encList_of_mem _ hx).trans hw_enc)
  have hsum_b : |w.sum| ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := by
    have hsum_le : ∀ l : List ℤ, (∀ x ∈ l, |x| ≤ ((2 ^ L : ℕ) : ℤ)) →
        |l.sum| ≤ (l.length : ℤ) * ((2 ^ L : ℕ) : ℤ) := by
      intro l hl; induction l with
      | nil => simp
      | cons y ys ih =>
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := add_le_add (hl y (List.mem_cons_self ..))
          (ih fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
        calc |y + ys.sum| ≤ |y| + |ys.sum| := abs_add_le _ _
          _ ≤ ((ys.length : ℤ) + 1) * ((2 ^ L : ℕ) : ℤ) := by linarith
    have hL2 : w.length ≤ 2 ^ L := ((length_le_length_encList _ _).trans hw_enc).trans
      Nat.lt_two_pow_self.le
    calc |w.sum| ≤ (w.length : ℤ) * ((2 ^ L : ℕ) : ℤ) := hsum_le w hx_b
      _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) := by gcongr
      _ = ((2 ^ (2 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int, two_mul]
  exact ⟨hx_b, hsum_b⟩

lemma getD_abs_le {w : List ℤ} {B : ℤ} (hB : 0 ≤ B) (hw : ∀ x ∈ w, |x| ≤ B) (j : ℕ) :
    |w.getD j 0| ≤ B := by
  by_cases hj : j < w.length
  · rw [List.getD_eq_getElem _ _ hj]; exact hw _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; exact hB

/-- Bit-length exponent bound for integer basic LP solutions of input size `L`. -/
@[expose] def lpBitExp (L : ℕ) : ℕ := (12 * L + 12) * (10 * L ^ 2 + 10)

/-- Polymorphic basic-solution bound over arbitrary `[Fintype ι] [Fintype κ]`. -/
theorem exists_bounded_int_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ℕ}
    {A : Matrix ι κ ℤ} {b : ι → ℤ}
    (hm : Fintype.card ι ≤ 3 * L ^ 2 + 2) (hn : Fintype.card κ ≤ 2 * L + 1)
    (hA : ∀ i j, |A i j| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ))
    (hb : ∀ i, |b i| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ))
    {x : κ → ℝ} (hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ)) :
    ∃ (d : ℤ) (p : κ → ℤ), 0 < d ∧ A *ᵥ p ≤ d • b ∧
      |d| ≤ ((2 ^ (lpBitExp L) : ℕ) : ℤ) ∧
      ∀ j, |p j| ≤ ((2 ^ (lpBitExp L) : ℕ) : ℤ) := by
  obtain ⟨d, p, hd, hAp, hdN, hpN⟩ := exists_int_mulVec_le hA hb hAx
  set m := Fintype.card ι
  set n := Fintype.card κ
  set k := 2 * n + m
  set B := 2 ^ (4 * L + 2)
  have hL1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hLsq : (L + 1) ^ 2 ≤ 2 ^ (2 * L) := by
    calc (L + 1) ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hL1 2
      _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
  have hk_le : k ≤ 10 * L ^ 2 + 10 := by
    have h4L : 4 * L ≤ 4 * L ^ 2 + 4 := by nlinarith
    omega
  have hk_pow : k ≤ 2 ^ (2 * L + 4) := by
    have h1 : 10 * L ^ 2 + 10 ≤ 16 * (L + 1) ^ 2 := by nlinarith
    calc k ≤ 16 * (L + 1) ^ 2 := hk_le.trans h1
      _ ≤ 2 ^ 4 * 2 ^ (2 * L) := Nat.mul_le_mul_left 16 hLsq
      _ = 2 ^ (2 * L + 4) := by rw [← pow_add, add_comm]
  have hB1 : B + 1 ≤ 2 ^ (4 * L + 3) := by
    have h1 : 1 ≤ B := Nat.one_le_two_pow
    change B + 1 ≤ 2 ^ (4 * L + 3)
    rw [pow_succ, mul_two]
    exact Nat.add_le_add_left h1 _
  have hBsq : (B + 1) ^ 2 ≤ 2 ^ (8 * L + 6) := by
    calc (B + 1) ^ 2 ≤ (2 ^ (4 * L + 3)) ^ 2 := Nat.pow_le_pow_left hB1 2
      _ = 2 ^ (8 * L + 6) := by rw [← pow_mul]; ring_nf
  have hbase : m * (B + 1) ^ 2 + 1 ≤ 2 ^ (10 * L + 8) := by
    have h1 : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : m * (B + 1) ^ 2 + 1 ≤ (m + 1) * (B + 1) ^ 2 := by nlinarith
    have h3 : m + 1 ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have h4 : m + 1 ≤ 2 ^ (2 * L + 2) := by
      calc m + 1 ≤ 4 * (L + 1) ^ 2 := h3
        _ ≤ 2 ^ 2 * 2 ^ (2 * L) := Nat.mul_le_mul_left 4 hLsq
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add, add_comm]
    calc m * (B + 1) ^ 2 + 1 ≤ (m + 1) * (B + 1) ^ 2 := h2
      _ ≤ 2 ^ (2 * L + 2) * 2 ^ (8 * L + 6) := Nat.mul_le_mul h4 hBsq
      _ = 2 ^ (10 * L + 8) := by rw [← pow_add]; ring_nf
  have hN_le : k ! * (m * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ (lpBitExp L) := by
    calc k ! * (m * (B + 1) ^ 2 + 1) ^ k
      _ ≤ (2 ^ (2 * L + 4)) ^ k * (2 ^ (10 * L + 8)) ^ k :=
          Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk_pow k))
            (Nat.pow_le_pow_left hbase k)
      _ = (2 ^ (2 * L + 4) * 2 ^ (10 * L + 8)) ^ k := (mul_pow _ _ _).symm
      _ = (2 ^ (12 * L + 12)) ^ k := by rw [← pow_add]; ring_nf
      _ = 2 ^ ((12 * L + 12) * k) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (lpBitExp L) := by
          unfold lpBitExp
          exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk_le)
  have hNE : ((k ! * (m * (B + 1) ^ 2 + 1) ^ k : ℕ) : ℤ) ≤ ((2 ^ (lpBitExp L) : ℕ) : ℤ) := by
    exact_mod_cast hN_le
  exact ⟨d, p, hd, hAp, by rw [abs_of_pos hd]; exact hdN.trans hNE, fun j ↦ (hpN j).trans hNE⟩

private noncomputable def npWitnessPoly : Polynomial ℕ :=
  let E : Polynomial ℕ := (12 * Polynomial.X + 12) * (10 * Polynomial.X ^ 2 + 10)
  2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1 +
    (2 * (E + 2) + 1 + (2 * (Polynomial.X * (2 * E + 5)) + 1 + Polynomial.X * (2 * E + 5)))

private noncomputable def conpWitnessPoly : Polynomial ℕ :=
  let E : Polynomial ℕ := (12 * Polynomial.X + 12) * (10 * Polynomial.X ^ 2 + 10)
  let Ppi : Polynomial ℕ := Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)
  2 * Ppi + 1 +
    (2 * (E + 2) + 1 +
      (2 * (Polynomial.X * (2 * E + 5)) + 1 +
        (2 * (Polynomial.X * (2 * E + 5)) + 1 + (E + 2)))) + 20

end SharedHelpers

section Corollary2LimAvg

private abbrev encNPWitness : RMDPNPWitness ↪ List Bool :=
  encPair (encList encUnary) (encPair encIntBin (encPair (encList encIntBin) (encList encIntBin)))

/-- Polynomial-time `NP` witness checker for the long-run average RMDP threshold problem
(`arXiv:2312.13912`, Corollary 2, `main.tex:359-362`). -/
def rmdpLimAvgNPCheck : RMDPThresholdInstance × RMDPNPWitness → Bool
  | (inst, (σ, (d, (g, h)))) =>
    let M := inst.rmdp
    M.isValid &&
    decide (0 < inst.vDen) &&
    decide (0 < d) &&
    decide (σ.length = M.nStates) &&
    σ.all (fun a ↦ decide (a < M.nActions)) &&
    decide (g.length = M.nStates) &&
    decide (h.length = M.nStates) &&
    decide (d * inst.vNum ≤ inst.vDen * g.getD M.init 0) &&
    (List.range M.nStates).all fun s ↦
      let a := σ.getD s 0
      let p := M.rewardAt s a
      (M.vertsAt s a).all fun w ↦
        let D := w.sum
        decide (D * g.getD s 0 ≤ ListMatrix.dotProduct M.nStates w g) &&
        decide (p.2 * D * (g.getD s 0 + h.getD s 0) ≤
          d * D * p.1 + p.2 * ListMatrix.dotProduct M.nStates w h)

private lemma computableInPolyTime_rmdpLimAvgNPCheck_loop :
    ComputableInPolyTime (fun x : RMDPThresholdInstance × RMDPNPWitness ↦
      (List.range x.1.rmdp.nStates).all fun s ↦
        let a := x.2.1.getD s 0
        let p := x.1.rmdp.rewardAt s a
        (x.1.rmdp.vertsAt s a).all fun w ↦
          let D := w.sum
          decide (D * x.2.2.2.1.getD s 0 ≤ ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1) &&
          decide (p.2 * D * (x.2.2.2.1.getD s 0 + x.2.2.2.2.getD s 0) ≤
            x.2.2.1 * D * p.1 + p.2 * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.2))
      (encPair encRMDPThreshold encNPWitness) encBool := by
  open Papers.arxiv_2312_13912 in
  apply allWithInput (encA := encUnary) (by fun_prop)
  have ha : ComputableInPolyTime (fun y : (RMDPThresholdInstance × RMDPNPWitness) × ℕ ↦
      y.1.2.1.getD y.2 0)
      (encPair (encPair encRMDPThreshold encNPWitness) encUnary) encUnary :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hvs := computableInPolyTime_vertsAt
    (encIn := encPair (encPair encRMDPThreshold encNPWitness) encUnary)
    (fM := fun y ↦ y.1.1.rmdp) (fs := fun y ↦ y.2) (fa := fun y ↦ y.1.2.1.getD y.2 0)
    (by fun_prop) (by fun_prop) ha
  apply allWithInput (encA := encList encIntBin) hvs
  let encZ := encPair (encPair (encPair encRMDPThreshold encNPWitness) encUnary) (encList encIntBin)
  have hM : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.1.1.rmdp)
      encZ encRatRMDP := by fun_prop
  have hs : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.2)
      encZ encUnary := by fun_prop
  have ha' : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.1.getD z.1.2 0)
      encZ encUnary := ha.comp (fst _ _)
  have hp := computableInPolyTime_rewardAt (encIn := encZ) hM hs ha'
  have hD : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.2.sum)
      encZ encIntBin := intBin_sum.comp (snd _ _)
  have hg : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.2.2.1)
      encZ (encList encIntBin) := by fun_prop
  have hh : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.2.2.2)
      encZ (encList encIntBin) := by fun_prop
  have hgs := listGetDWithInput hg hs 0
  have hhs := listGetDWithInput hh hs 0
  have hnS := encRatRMDP_nStates_polyTime hM
  have hw : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.2)
      encZ (encList encIntBin) := snd _ _
  have hd : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.2.1)
      encZ encIntBin := by fun_prop
  have hdotg := listDotProduct_polyTime hnS hw hg
  have hdoth := listDotProduct_polyTime hnS hw hh
  have hp1 := (fst encIntBin encIntBin).comp hp
  have hp2 := (snd encIntBin encIntBin).comp hp
  exact bool_and'
    (intBin_le.comp ((intBin_mul' hD hgs).prod hdotg))
    (intBin_le.comp
      ((intBin_mul' (intBin_mul' hp2 hD) (intBin_add' hgs hhs)).prod
        (intBin_add' (intBin_mul' (intBin_mul' hd hD) hp1) (intBin_mul' hp2 hdoth))))

private lemma computableInPolyTime_rmdpLimAvgNPCheck :
    ComputableInPolyTime rmdpLimAvgNPCheck (encPair encRMDPThreshold encNPWitness) encBool := by
  have h : rmdpLimAvgNPCheck = fun x ↦
      x.1.rmdp.isValid &&
      decide (0 < x.1.vDen) &&
      decide (0 < x.2.2.1) &&
      decide (x.2.1.length = x.1.rmdp.nStates) &&
      x.2.1.all (fun a ↦ decide (a < x.1.rmdp.nActions)) &&
      decide (x.2.2.2.1.length = x.1.rmdp.nStates) &&
      decide (x.2.2.2.2.length = x.1.rmdp.nStates) &&
      decide (x.2.2.1 * x.1.vNum ≤ x.1.vDen * x.2.2.2.1.getD x.1.rmdp.init 0) &&
      (List.range x.1.rmdp.nStates).all fun s ↦
        let a := x.2.1.getD s 0
        let p := x.1.rmdp.rewardAt s a
        (x.1.rmdp.vertsAt s a).all fun w ↦
          let D := w.sum
          decide (D * x.2.2.2.1.getD s 0 ≤ ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1) &&
          decide (p.2 * D * (x.2.2.2.1.getD s 0 + x.2.2.2.2.getD s 0) ≤
            x.2.2.1 * D * p.1 + p.2 * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.2) := rfl
  rw [h]
  open Papers.arxiv_2312_13912 in
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' (bool_and' ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) computableInPolyTime_rmdpLimAvgNPCheck_loop
  · exact computableInPolyTime_ratRMDP_isValid.comp (by fun_prop)
  · fun_prop
  · fun_prop
  · fun_prop
  · apply allWithInput (encA := encUnary) (by fun_prop); fun_prop
  · fun_prop
  · fun_prop
  · have hg0 : ComputableInPolyTime (fun x : RMDPThresholdInstance × RMDPNPWitness ↦
        x.2.2.2.1.getD x.1.rmdp.init 0)
        (encPair encRMDPThreshold encNPWitness) encIntBin :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact intBin_le.comp ((intBin_mul' (by fun_prop) (by fun_prop)).prod
      (intBin_mul' (by fun_prop) hg0))

private theorem rmdpLimAvgNPCheck_sound (inst : RMDPThresholdInstance) (w : RMDPNPWitness)
    (h : rmdpLimAvgNPCheck (inst, w) = true) : inst ∈ rmdpThresholdLang := by
  rcases w with ⟨σ, d, g, hlist⟩
  simp only [rmdpLimAvgNPCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hM, hvDen⟩, hd⟩, hσlen⟩, hσlt⟩, _⟩, _⟩, hthr⟩, hloop⟩ := h
  let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
  refine ⟨hM, hvDen, ?_⟩
  rw [rmdpOptValLimAvg_ge_iff_exists_bellman]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
  let σF : Fin inst.rmdp.nStates → Fin inst.rmdp.nActions := fun s ↦
    ⟨σ.getD s.1 0, by
      have hs : s.1 < σ.length := by rw [hσlen]; exact s.2
      rw [List.getD_eq_getElem _ _ hs]; exact hσlt σ[s.1] (List.getElem_mem hs)⟩
  refine ⟨σF, fun s ↦ (g.getD s.1 0 : ℝ) / d, fun s ↦ (hlist.getD s.1 0 : ℝ) / d, ?_,
    fun s dpmf hdpmf ↦ ?_⟩
  · rw [RatPolytopicRMDP.init_toPolytopicRMDP, div_le_div_iff₀ hvDenR hdR]
    have : (d : ℝ) * (inst.vNum : ℝ) ≤ (inst.vDen : ℝ) * (g.getD inst.rmdp.init 0 : ℝ) := by
      exact_mod_cast hthr
    linarith
  · rw [RatPolytopicRMDP.mem_vertices_toPolytopicRMDP] at hdpmf
    obtain ⟨wv, hwv, rfl⟩ := hdpmf
    have hvalid := inst.rmdp.vertsAt_valid hM s (σF s) hwv
    have hDpos : (0 : ℝ) < (wv.sum : ℝ) := by exact_mod_cast hvalid.2.2
    have hrDenPos : (0 : ℝ) < ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) := by
      exact_mod_cast inst.rmdp.rewardAt_den_pos hM s (σF s)
    obtain ⟨hgain, hbias⟩ := hloop s.1 s.2 wv hwv
    rw [dotProduct_eq_sum_fin] at hgain hbias
    have hsum_g : ∑ s' : Fin inst.rmdp.nStates,
        pmfToReal (ratWeightsToPMF inst.rmdp.nStates wv hvalid.1 hvalid.2.1 hvalid.2.2) s' *
          ((g.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * g.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_div_comm]; rw [← Finset.sum_div]; push_cast; rfl
    have hsum_h : ∑ s' : Fin inst.rmdp.nStates,
        pmfToReal (ratWeightsToPMF inst.rmdp.nStates wv hvalid.1 hvalid.2.1 hvalid.2.2) s' *
          ((hlist.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * hlist.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_div_comm]; rw [← Finset.sum_div]; push_cast; rfl
    constructor
    · rw [hsum_g, le_div_iff₀ (mul_pos hDpos hdR)]
      have h1 : (g.getD s.1 0 : ℝ) / d * ((wv.sum : ℝ) * d) = (wv.sum : ℝ) * g.getD s.1 0 := by
        field_simp
      rw [h1]; exact_mod_cast hgain
    · rw [hsum_h, RatPolytopicRMDP.reward_toPolytopicRMDP, ← sub_nonneg]
      have hbiasR : ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * wv.sum *
            ((g.getD s.1 0 : ℝ) + hlist.getD s.1 0) ≤
          (d : ℝ) * wv.sum * (inst.rmdp.rewardAt s.1 (σF s).1).1 +
          ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) *
            ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * hlist.getD s'.1 0 : ℤ) : ℝ) := by
        exact_mod_cast hbias
      have hid : ((inst.rmdp.rewardAt s.1 (σF s).1).1 : ℝ) / (inst.rmdp.rewardAt s.1 (σF s).1).2 +
            ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * hlist.getD s'.1 0 : ℤ) : ℝ) /
              ((wv.sum : ℝ) * d) - ((g.getD s.1 0 : ℝ) / d + (hlist.getD s.1 0 : ℝ) / d) =
          ((d : ℝ) * wv.sum * (inst.rmdp.rewardAt s.1 (σF s).1).1 +
            ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) *
              ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * hlist.getD s'.1 0 : ℤ) : ℝ) -
            ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * wv.sum *
              ((g.getD s.1 0 : ℝ) + hlist.getD s.1 0)) /
            (((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * wv.sum * d) := by field_simp
      rw [hid]; exact div_nonneg (by linarith) (by positivity)

private theorem rmdpLimAvgNPCheck_complete (inst : RMDPThresholdInstance)
    (hmem : inst ∈ rmdpThresholdLang) :
    ∃ w : RMDPNPWitness, rmdpLimAvgNPCheck (inst, w) = true ∧
      (encNPWitness w).length ≤ npWitnessPoly.eval (encRMDPThreshold inst).length := by
  set M := inst.rmdp
  set n := M.nStates
  obtain ⟨hM, hvDen, hval⟩ := hmem
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  rw [rmdpOptValLimAvg_ge_iff_exists_bellman] at hval
  obtain ⟨σ, g, h, hthr, hbell⟩ := hval
  set L := (encRMDPThreshold inst).length
  have hL_vNum : |inst.vNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPThreshold_vNum_length_le inst)
  have hL_vDen : |inst.vDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPThreshold_vDen_length_le inst)
  have hM' : M.isValid = true := hM
  obtain ⟨hnL, hmL, hentry⟩ := ratRMDP_entry_bounds hM' (encRMDPThreshold_rmdp_length_le inst)
  change n ≤ L at hnL
  let pairs : List (Fin n × List ℤ) :=
    (List.finRange n).flatMap fun s ↦ (M.vertsAt s.1 (σ s).1).map fun w ↦ (s, w)
  have hpairs_len : pairs.length ≤ L ^ 2 := by
    have hsum : ∀ (l : List (Fin n)), (l.map fun s ↦ (M.vertsAt s.1 (σ s).1).length).sum ≤
        l.length * L := fun l ↦ by
      induction l with
      | nil => simp
      | cons s ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have : (M.vertsAt s.1 (σ s).1).length ≤ L := (hentry s (σ s)).1; omega
    calc pairs.length = ((List.finRange n).map fun s ↦ (M.vertsAt s.1 (σ s).1).length).sum := by
          simp [pairs, List.length_flatMap]
      _ ≤ (List.finRange n).length * L := hsum _
      _ = n * L := by simp
      _ ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right L hnL
  have hpairs_mem : ∀ k : Fin pairs.length,
      (pairs[k.1]).2 ∈ M.vertsAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1 := fun k ↦ by
    have hmem := List.getElem_mem k.2
    simp only [pairs, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨s, _, w, hw, heq⟩ := hmem
    rw [← congrArg Prod.fst heq, ← congrArg Prod.snd heq]; exact hw
  let initF : Fin n := ⟨M.init, M.init_lt hM⟩
  -- Matrix indexed by `Unit ⊕ (Fin pairs.length × Bool)` × `(Fin n ⊕ Fin n)`
  let A : Matrix (Unit ⊕ (Fin pairs.length × Bool)) (Fin n ⊕ Fin n) ℤ := Matrix.of fun i j ↦
    match i, j with
    | Sum.inl (), Sum.inl s' => if s' = initF then -inst.vDen else 0
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr (k, false), Sum.inl s' =>
      let sw := pairs[k.1]
      (if s' = sw.1 then sw.2.sum else 0) - sw.2.getD s'.1 0
    | Sum.inr (_, false), Sum.inr _ => 0
    | Sum.inr (k, true), Sum.inl s' =>
      let sw := pairs[k.1]; let p := M.rewardAt sw.1.1 (σ sw.1).1
      if s' = sw.1 then p.2 * sw.2.sum else 0
    | Sum.inr (k, true), Sum.inr s' =>
      let sw := pairs[k.1]; let p := M.rewardAt sw.1.1 (σ sw.1).1
      (if s' = sw.1 then p.2 * sw.2.sum else 0) - p.2 * sw.2.getD s'.1 0
  let b : Unit ⊕ (Fin pairs.length × Bool) → ℤ
    | Sum.inl () => -inst.vNum
    | Sum.inr (_, false) => 0
    | Sum.inr (k, true) => (pairs[k.1]).2.sum * (M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).1
  have hA_b : ∀ i j, |A i j| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
    rintro (⟨⟩ | ⟨k, ⟨⟩ | ⟨⟩⟩) (s' | s') <;> simp only [A, Matrix.of_apply]
    · split_ifs
      · rw [abs_neg]; exact hL_vDen.trans (two_pow_mono_int (by omega))
      · exact abs_zero_le_two_pow_int _
    · exact abs_zero_le_two_pow_int _
    · obtain ⟨hx, hsum⟩ := (hentry _ _).2.2.2 _ (hpairs_mem k)
      have hget := (getD_abs_le (by positivity) hx s'.1).trans (two_pow_mono_int (b :=
        2 * L) (by omega))
      have ht1 : |(if s' = (pairs[k.1]).1 then (pairs[k.1]).2.sum else 0)| ≤
          ((2 ^ (2 * L) : ℕ) : ℤ) := by
            split_ifs <;> first | exact hsum | exact abs_zero_le_two_pow_int _
      calc _ ≤ ((2 ^ (2 * L) : ℕ) : ℤ) + ((2 ^ (2 * L) : ℕ) : ℤ) :=
            (abs_sub _ _).trans (add_le_add ht1 hget)
        _ = ((2 ^ (2 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
        _ ≤ _ := two_pow_mono_int (by omega)
    · exact abs_zero_le_two_pow_int _
    · obtain ⟨_, _, hr2, hw_b⟩ := hentry (pairs[k.1]).1 (σ (pairs[k.1]).1)
      obtain ⟨_, hsum⟩ := hw_b _ (hpairs_mem k)
      split_ifs
      · rw [abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
              mul_le_mul hr2 hsum (abs_nonneg _) (by positivity)
          _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
          _ ≤ _ := two_pow_mono_int (by omega)
      · exact abs_zero_le_two_pow_int _
    · obtain ⟨_, _, hr2, hw_b⟩ := hentry (pairs[k.1]).1 (σ (pairs[k.1]).1)
      obtain ⟨hx, hsum⟩ := hw_b _ (hpairs_mem k)
      have hget := getD_abs_le (by positivity) hx s'.1
      have hm1 : |(M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 * (pairs[k.1]).2.sum| ≤
          ((2 ^ (3 * L) : ℕ) : ℤ) := by
        rw [abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
              mul_le_mul hr2 hsum (abs_nonneg _) (by positivity)
          _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
      have hm2 : |(M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 *
          (pairs[k.1]).2.getD s'.1 0| ≤
          ((2 ^ (3 * L) : ℕ) : ℤ) := by
        rw [abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
              mul_le_mul hr2 hget (abs_nonneg _) (by positivity)
          _ = ((2 ^ (2 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int, two_mul]
          _ ≤ _ := two_pow_mono_int (by omega)
      have ht1 : |(if s' = (pairs[k.1]).1 then
          (M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 * (pairs[k.1]).2.sum else 0)| ≤
          ((2 ^ (3 * L) : ℕ) : ℤ) := by
            split_ifs <;> first | exact hm1 | exact abs_zero_le_two_pow_int _
      calc _ ≤ ((2 ^ (3 * L) : ℕ) : ℤ) + ((2 ^ (3 * L) : ℕ) : ℤ) :=
            (abs_sub _ _).trans (add_le_add ht1 hm2)
        _ = ((2 ^ (3 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
        _ ≤ _ := two_pow_mono_int (by omega)
  have hb_b : ∀ i, |b i| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
    rintro (⟨⟩ | ⟨k, ⟨⟩ | ⟨⟩⟩) <;> simp only [b]
    · rw [abs_neg]; exact hL_vNum.trans (two_pow_mono_int (by omega))
    · exact abs_zero_le_two_pow_int _
    · obtain ⟨_, hr1, _, hw_b⟩ := hentry (pairs[k.1]).1 (σ (pairs[k.1]).1)
      obtain ⟨_, hsum⟩ := hw_b _ (hpairs_mem k)
      rw [abs_mul]
      calc _ ≤ ((2 ^ (2 * L) : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
            mul_le_mul hsum hr1 (abs_nonneg _) (by positivity)
        _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
        _ ≤ _ := two_pow_mono_int (by omega)
  have hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim g h ≤ fun i ↦ (b i : ℝ) := by
    rintro (⟨⟩ | ⟨k, ⟨⟩ | ⟨⟩⟩)
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, A, b,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero, apply_ite Int.cast, Int.cast_neg, sum_ite_eq_mul]
      have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
      rw [RatPolytopicRMDP.init_toPolytopicRMDP] at hthr
      have := (div_le_iff₀ hvDenR).mp hthr; linarith
    · set sw := pairs[k.1]
      have hval := M.vertsAt_valid hM sw.1 (σ sw.1) (hpairs_mem k)
      have hDpos : (0 : ℝ) < (sw.2.sum : ℝ) := by exact_mod_cast hval.2.2
      have hgain := (hbell sw.1 _ ((M.mem_vertices_toPolytopicRMDP hM sw.1 (σ sw.1) _).mpr
        ⟨sw.2, hpairs_mem k, rfl⟩)).1
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hgain
      have hgain' := (le_div_iff₀ hDpos).mp hgain
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, A, b,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero, Int.cast_sub, apply_ite Int.cast, sum_ite_sub_mul]
      linarith
    · set sw := pairs[k.1]
      have hval := M.vertsAt_valid hM sw.1 (σ sw.1) (hpairs_mem k)
      have hDpos : (0 : ℝ) < (sw.2.sum : ℝ) := by exact_mod_cast hval.2.2
      have hrDenPos : (0 : ℝ) < ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) := by
        exact_mod_cast M.rewardAt_den_pos hM sw.1 (σ sw.1)
      have hbias := (hbell sw.1 _ ((M.mem_vertices_toPolytopicRMDP hM sw.1 (σ sw.1) _).mpr
        ⟨sw.2, hpairs_mem k, rfl⟩)).2
      rw [RatPolytopicRMDP.reward_toPolytopicRMDP] at hbias
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hbias
      have hmul := mul_le_mul_of_nonneg_left hbias (mul_pos hrDenPos hDpos).le
      have hrhs : ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * sw.2.sum *
          ((M.rewardAt sw.1.1 (σ sw.1).1).1 / (M.rewardAt sw.1.1 (σ sw.1).1).2 +
            (∑ s' : Fin n, (sw.2.getD s'.1 0 : ℝ) * h s') / sw.2.sum) =
          (sw.2.sum : ℝ) * (M.rewardAt sw.1.1 (σ sw.1).1).1 +
            ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) *
              ∑ s' : Fin n, (sw.2.getD s'.1 0 : ℝ) * h s' := by field_simp
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, A, b,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, Int.cast_mul, apply_ite Int.cast,
        Int.cast_zero, sum_ite_eq_mul, sum_ite_sub_mul]
      have hfac : ∑ j : Fin n,
          ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * (sw.2.getD j.1 0 : ℝ) * h j =
          ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) *
            ∑ j : Fin n, (sw.2.getD j.1 0 : ℝ) * h j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac]; linarith
  have hmCard : Fintype.card (Unit ⊕ (Fin pairs.length × Bool)) ≤ 3 * L ^ 2 + 2 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]; omega
  have hnCard : Fintype.card (Fin n ⊕ Fin n) ≤ 2 * L + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨d, p, hd, hAp, hdB, hpB⟩ :=
    exists_bounded_int_mulVec_le hmCard hnCard hA_b hb_b hAx
  let σL : List ℕ := List.ofFn fun s : Fin n ↦ (σ s).1
  let gL : List ℤ := List.ofFn fun s : Fin n ↦ p (Sum.inl s)
  let hL' : List ℤ := List.ofFn fun s : Fin n ↦ p (Sum.inr s)
  refine ⟨(σL, (d, (gL, hL'))), ?_, ?_⟩
  · simp only [rmdpLimAvgNPCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hM, hvDen⟩, hd⟩, List.length_ofFn⟩, ?_⟩, List.length_ofFn⟩, List.length_ofFn⟩,
      ?_⟩, ?_⟩
    · intro a ha; obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 ha; exact (σ s).2
    · have h0 := hAp (Sum.inl ())
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, sum_ite_eq_mul] at h0
      have hget : gL.getD M.init 0 = p (Sum.inl initF) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact M.init_lt hM)]; simp [gL,
          initF]
      rw [hget]; linarith
    · intro s hs w hw
      have hσs : σL.getD s 0 = (σ ⟨s, hs⟩).1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [σL]
      rw [hσs] at hw ⊢
      have hmem_p : (⟨s, hs⟩, w) ∈ pairs :=
        List.mem_flatMap.mpr ⟨⟨s, hs⟩, List.mem_finRange _, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
      obtain ⟨idx, hidx, hp_eq⟩ := List.getElem_of_mem hmem_p
      have h1 := hAp (Sum.inr (⟨idx, hidx⟩, false))
      have h2 := hAp (Sum.inr (⟨idx, hidx⟩, true))
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, A, b, Matrix.of_apply, hp_eq,
        Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        sum_ite_eq_mul, sum_ite_sub_mul] at h1 h2
      rw [dotProduct_eq_sum_fin, dotProduct_eq_sum_fin]
      have hgs : gL.getD s 0 = p (Sum.inl ⟨s, hs⟩) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [gL]
      have hhs : hL'.getD s 0 = p (Sum.inr ⟨s, hs⟩) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [hL']
      have hdg : ∑ j : Fin n, w.getD j.1 0 * gL.getD j.1 0 =
          ∑ j : Fin n, w.getD j.1 0 * p (Sum.inl j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [List.getD_eq_getElem gL _ (by rw [List.length_ofFn]; exact j.2)]; simp [gL]
      have hdh : ∑ j : Fin n, w.getD j.1 0 * hL'.getD j.1 0 =
          ∑ j : Fin n, w.getD j.1 0 * p (Sum.inr j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [List.getD_eq_getElem hL' _ (by rw [List.length_ofFn]; exact j.2)]; simp [hL']
      rw [hgs, hhs, hdg, hdh]
      have hfac : ∑ j : Fin n,
          (M.rewardAt s (σ ⟨s, hs⟩).1).2 * w.getD j.1 0 * p (Sum.inr j) =
          (M.rewardAt s (σ ⟨s, hs⟩).1).2 * ∑ j : Fin n, w.getD j.1 0 * p (Sum.inr j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac] at h2
      exact ⟨by linarith, by linarith⟩
  · set E := lpBitExp L
    have hσ_len : (encList encUnary σL).length ≤ L * (2 * L + 1) := by
      refine (length_encList_unary_le (B := L) fun a ha ↦ ?_).trans ?_
      · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 ha; exact (σ s).2.le.trans hmL
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
    have hd_len : (encIntBin d).length ≤ E + 2 := length_encIntBin_le hdB
    have hg_len : (encList encIntBin gL).length ≤ L * (2 * E + 5) := by
      refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
      · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB _
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
    have hh_len : (encList encIntBin hL').length ≤ L * (2 * E + 5) := by
      refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
      · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB _
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
    simp only [encNPWitness, length_encPair, npWitnessPoly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    change 2 * (encList encUnary σL).length + 1 + (2 * (encIntBin d).length + 1 +
      (2 * (encList encIntBin gL).length + 1 + (encList encIntBin hL').length)) ≤ _
    have hE : (12 * L + 12) * (10 * L ^ 2 + 10) = E := rfl
    rw [hE]; omega

/-- **Corollary 2 (`NP` half)** (`arXiv:2312.13912`, Section 3.3,
`main.tex:359-362`): deciding `rmdpOptValLimAvg M ≥ v` belongs to `Cslib.Complexity.NP`. -/
theorem rmdpThresholdLang_mem_NP : rmdpThresholdLang ∈ NP encRMDPThreshold :=
  mem_NP_of_check (.pair (.list .unary) (.pair .intBin (.pair (.list .intBin) (.list .intBin))))
    computableInPolyTime_rmdpLimAvgNPCheck rmdpLimAvgNPCheck_sound rmdpLimAvgNPCheck_complete

/-! ### `coNP` Half for Long-Run Average Polytopic RMDPs -/

private abbrev encCoNPWitness : RMDPCoNPWitness ↪ List Bool :=
  encPair (encList (encList encUnary))
    (encPair encIntBin (encPair (encList encIntBin) (encPair (encList encIntBin) encIntBin)))

/-- Polynomial-time `coNP` witness checker for `rmdpThresholdLangᶜ` (`arXiv:2312.13912`,
Corollary 2, `main.tex:359-362`). -/
def rmdpLimAvgCoNPCheck : RMDPThresholdInstance × RMDPCoNPWitness → Bool
  | (inst, (πIdx, (d, (G, (H, t))))) =>
    let M := inst.rmdp
    (!M.isValid || decide (inst.vDen ≤ 0)) ||
    (decide (0 < d) &&
     decide (d ≤ t) &&
     decide (G.length = M.nStates) &&
     decide (H.length = M.nStates) &&
     decide (inst.vDen * G.getD M.init 0 + d * inst.vDen ≤ t * inst.vNum) &&
     (List.range M.nStates).all fun s ↦
       (List.range M.nActions).all fun a ↦
         let vs := M.vertsAt s a
         let k := (πIdx.getD s []).getD a 0
         let w := vs.getD k []
         let D := w.sum
         let p := M.rewardAt s a
         decide (k < vs.length) &&
         decide (ListMatrix.dotProduct M.nStates w G ≤ D * G.getD s 0) &&
         decide (t * (D * p.1) + p.2 * ListMatrix.dotProduct M.nStates w H ≤
           p.2 * D * (G.getD s 0 + H.getD s 0)))

private lemma computableInPolyTime_rmdpLimAvgCoNPCheck_loop :
    ComputableInPolyTime (fun x : RMDPThresholdInstance × RMDPCoNPWitness ↦
      (List.range x.1.rmdp.nStates).all fun s ↦
        (List.range x.1.rmdp.nActions).all fun a ↦
          let vs := x.1.rmdp.vertsAt s a
          let k := (x.2.1.getD s []).getD a 0
          let w := vs.getD k []
          let D := w.sum
          let p := x.1.rmdp.rewardAt s a
          decide (k < vs.length) &&
          decide (ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1 ≤
            D * x.2.2.2.1.getD s 0) &&
          decide (x.2.2.2.2.2 * (D * p.1) +
            p.2 * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.2.1 ≤
            p.2 * D * (x.2.2.2.1.getD s 0 + x.2.2.2.2.1.getD s 0)))
      (encPair encRMDPThreshold encCoNPWitness) encBool := by
  open Papers.arxiv_2312_13912 in
  apply allWithInput (encA := encUnary) (by fun_prop)
  apply allWithInput (encA := encUnary) (by fun_prop)
  let encZ := encPair (encPair (encPair encRMDPThreshold encCoNPWitness) encUnary) encUnary
  have hM : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.1.1.1.rmdp)
      encZ encRatRMDP := by fun_prop
  have hs : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.1.2) encZ encUnary := by
    fun_prop
  have ha : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.2) encZ encUnary := by
    fun_prop
  have hvs := computableInPolyTime_vertsAt (encIn := encZ) hM hs ha
  have hp := computableInPolyTime_rewardAt (encIn := encZ) hM hs ha
  have hk : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦
        (z.1.1.2.1.getD z.1.2 []).getD z.2 0) encZ encUnary :=
    listGetDWithInput (listGetDWithInput (by fun_prop) hs []) ha 0
  have hw := listGetDWithInput hvs hk []
  have hD := intBin_sum.comp hw
  have hG : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.1.1.2.2.2.1)
      encZ (encList encIntBin) := by fun_prop
  have hH : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.1.1.2.2.2.2.1)
      encZ (encList encIntBin) := by fun_prop
  have ht : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦ z.1.1.2.2.2.2.2)
      encZ encIntBin := by fun_prop
  have hGs := listGetDWithInput hG hs 0
  have hHs := listGetDWithInput hH hs 0
  have hnS := encRatRMDP_nStates_polyTime hM
  have hdotG := listDotProduct_polyTime hnS hw hG
  have hdotH := listDotProduct_polyTime hnS hw hH
  have hp1 := (fst encIntBin encIntBin).comp hp
  have hp2 := (snd encIntBin encIntBin).comp hp
  have hvslen := (ComputableInPolyTime.length (encList encIntBin)
    (encL := encList (encList encIntBin))).comp hvs
  have hc0 : ComputableInPolyTime
      (fun z : ((RMDPThresholdInstance × RMDPCoNPWitness) × ℕ) × ℕ ↦
        decide (((z.1.1.2.1.getD z.1.2 []).getD z.2 0) < (z.1.1.1.rmdp.vertsAt z.1.2 z.2).length))
      encZ encBool := by fun_prop
  exact bool_and'
    (bool_and' hc0 (intBin_le.comp (hdotG.prod (intBin_mul' hD hGs))))
    (intBin_le.comp
      ((intBin_add' (intBin_mul' ht (intBin_mul' hD hp1)) (intBin_mul' hp2 hdotH)).prod
        (intBin_mul' (intBin_mul' hp2 hD) (intBin_add' hGs hHs))))

private lemma computableInPolyTime_rmdpLimAvgCoNPCheck :
    ComputableInPolyTime rmdpLimAvgCoNPCheck (encPair encRMDPThreshold encCoNPWitness) encBool := by
  have h : rmdpLimAvgCoNPCheck = fun x ↦
      (!x.1.rmdp.isValid || decide (x.1.vDen ≤ 0)) ||
      (decide (0 < x.2.2.1) &&
       decide (x.2.2.1 ≤ x.2.2.2.2.2) &&
       decide (x.2.2.2.1.length = x.1.rmdp.nStates) &&
       decide (x.2.2.2.2.1.length = x.1.rmdp.nStates) &&
       decide (x.1.vDen * x.2.2.2.1.getD x.1.rmdp.init 0 + x.2.2.1 * x.1.vDen ≤
         x.2.2.2.2.2 * x.1.vNum) &&
       (List.range x.1.rmdp.nStates).all fun s ↦
         (List.range x.1.rmdp.nActions).all fun a ↦
           let vs := x.1.rmdp.vertsAt s a
           let k := (x.2.1.getD s []).getD a 0
           let w := vs.getD k []
           let D := w.sum
           let p := x.1.rmdp.rewardAt s a
           decide (k < vs.length) &&
           decide (ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1 ≤
             D * x.2.2.2.1.getD s 0) &&
           decide (x.2.2.2.2.2 * (D * p.1) +
             p.2 * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.2.1 ≤
             p.2 * D * (x.2.2.2.1.getD s 0 + x.2.2.2.2.1.getD s 0))) := rfl
  rw [h]
  open Papers.arxiv_2312_13912 in
  refine bool_or' (bool_or'
    (bool_not.comp (computableInPolyTime_ratRMDP_isValid.comp (by fun_prop)))
    (by fun_prop)) ?_
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_) ?_)
    computableInPolyTime_rmdpLimAvgCoNPCheck_loop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · have hG0 : ComputableInPolyTime (fun x : RMDPThresholdInstance × RMDPCoNPWitness ↦
        x.2.2.2.1.getD x.1.rmdp.init 0)
        (encPair encRMDPThreshold encCoNPWitness) encIntBin :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact intBin_le.comp
      ((intBin_add' (intBin_mul' (by fun_prop) hG0) (intBin_mul' (by fun_prop) (by fun_prop))).prod
        (intBin_mul' (by fun_prop) (by fun_prop)))

private theorem rmdpLimAvgCoNPCheck_sound (inst : RMDPThresholdInstance) (w : RMDPCoNPWitness)
    (h : rmdpLimAvgCoNPCheck (inst, w) = true) : inst ∈ rmdpThresholdLangᶜ := by
  intro ⟨hM, hvDen, hval⟩
  let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
  rcases w with ⟨πIdx, d, G, H, t⟩
  simp only [rmdpLimAvgCoNPCheck, hM, Bool.not_true, show ¬ (inst.vDen ≤ 0) by omega,
    decide_false, Bool.or_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hd, hdt⟩, _⟩, _⟩, hthr⟩, hloop⟩ := h
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
  suffices hlt : rmdpOptValLimAvg (inst.rmdp.toPolytopicRMDP hM) <
      (inst.vNum : ℝ) / (inst.vDen : ℝ) from not_lt.mpr hval hlt
  rw [rmdpOptValLimAvg_lt_iff_exists_bellman]
  let πF : ∀ (s : Fin inst.rmdp.nStates) (a : Fin inst.rmdp.nActions),
      {v : PMF (Fin inst.rmdp.nStates) // v ∈ (inst.rmdp.toPolytopicRMDP hM).vertices s a} :=
    fun s a ↦
      have hk := (hloop s.1 s.2 a.1 a.2).1.1
      have hw_mem : (inst.rmdp.vertsAt s.1 a.1).getD ((πIdx.getD s.1 []).getD a.1 0) [] ∈
          inst.rmdp.vertsAt s.1 a.1 := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hval_w := inst.rmdp.vertsAt_valid hM s a hw_mem
      ⟨ratWeightsToPMF inst.rmdp.nStates _ hval_w.1 hval_w.2.1 hval_w.2.2,
        (inst.rmdp.mem_vertices_toPolytopicRMDP hM s a _).mpr ⟨_, hw_mem, rfl⟩⟩
  refine ⟨πF, fun s ↦ (G.getD s.1 0 : ℝ) / d, fun s ↦ (H.getD s.1 0 : ℝ) / d, (t : ℝ) / d,
    (one_le_div hdR).mpr (by exact_mod_cast hdt), ?_, fun s a ↦ ?_⟩
  · rw [RatPolytopicRMDP.init_toPolytopicRMDP, ← sub_nonneg]
    have hthrR : (inst.vDen : ℝ) * (G.getD inst.rmdp.init 0 : ℝ) + (d : ℝ) * inst.vDen ≤
        (t : ℝ) * inst.vNum := by exact_mod_cast hthr
    have hid : (t : ℝ) / d * ((inst.vNum : ℝ) / inst.vDen) -
        ((G.getD inst.rmdp.init 0 : ℝ) / d + 1) =
        ((t : ℝ) * inst.vNum - ((inst.vDen : ℝ) * G.getD inst.rmdp.init 0 + d * inst.vDen)) /
          ((d : ℝ) * inst.vDen) := by field_simp
    rw [hid]; exact div_nonneg (by linarith) (mul_pos hdR hvDenR).le
  · obtain ⟨⟨hk, hgain⟩, hbias⟩ := hloop s.1 s.2 a.1 a.2
    set wv := (inst.rmdp.vertsAt s.1 a.1).getD ((πIdx.getD s.1 []).getD a.1 0) []
    have hw_mem : wv ∈ inst.rmdp.vertsAt s.1 a.1 := by
      dsimp only [wv]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hval_w := inst.rmdp.vertsAt_valid hM s a hw_mem
    have hDpos : (0 : ℝ) < (wv.sum : ℝ) := by exact_mod_cast hval_w.2.2
    have hrDenPos : (0 : ℝ) < ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) := by
      exact_mod_cast inst.rmdp.rewardAt_den_pos hM s a
    rw [dotProduct_eq_sum_fin] at hgain hbias
    have hsum_G : ∑ s' : Fin inst.rmdp.nStates,
      pmfToReal (πF s a).1 s' * ((G.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * G.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [πF, pmfToReal_ratWeightsToPMF, div_mul_div_comm]
      rw [← Finset.sum_div]; push_cast; rfl
    have hsum_H : ∑ s' : Fin inst.rmdp.nStates,
      pmfToReal (πF s a).1 s' * ((H.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * H.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [πF, pmfToReal_ratWeightsToPMF, div_mul_div_comm]
      rw [← Finset.sum_div]; push_cast; rfl
    constructor
    · rw [hsum_G, div_le_iff₀ (mul_pos hDpos hdR)]
      have h1 : (G.getD s.1 0 : ℝ) / d * ((wv.sum : ℝ) * d) = (wv.sum : ℝ) * G.getD s.1 0 := by
        field_simp
      rw [h1]; exact_mod_cast hgain
    · rw [hsum_H, RatPolytopicRMDP.reward_toPolytopicRMDP, ← sub_nonneg]
      have hbiasR : (t : ℝ) * ((wv.sum : ℝ) * (inst.rmdp.rewardAt s.1 a.1).1) +
            ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) *
              ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * H.getD s'.1 0 : ℤ) : ℝ) ≤
          ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * wv.sum *
            ((G.getD s.1 0 : ℝ) + H.getD s.1 0) := by exact_mod_cast hbias
      have hid : ((G.getD s.1 0 : ℝ) / d + (H.getD s.1 0 : ℝ) / d) -
            ((t : ℝ) / d * ((inst.rmdp.rewardAt s.1 a.1).1 / (inst.rmdp.rewardAt s.1 a.1).2) +
              ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * H.getD s'.1 0 : ℤ) : ℝ) /
                ((wv.sum : ℝ) * d)) =
          (((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * wv.sum * ((G.getD s.1 0 : ℝ) + H.getD s.1 0) -
            ((t : ℝ) * ((wv.sum : ℝ) * (inst.rmdp.rewardAt s.1 a.1).1) +
              ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) *
                ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * H.getD s'.1 0 : ℤ) : ℝ))) /
            (((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * wv.sum * d) := by field_simp
      rw [hid]; exact div_nonneg (by linarith) (by positivity)

private theorem rmdpLimAvgCoNPCheck_complete (inst : RMDPThresholdInstance)
    (hmem : inst ∈ rmdpThresholdLangᶜ) :
    ∃ w : RMDPCoNPWitness, rmdpLimAvgCoNPCheck (inst, w) = true ∧
      (encCoNPWitness w).length ≤ conpWitnessPoly.eval (encRMDPThreshold inst).length := by
  set M := inst.rmdp
  set L := (encRMDPThreshold inst).length
  by_cases hvalid : M.isValid = true ∧ 0 < inst.vDen
  · obtain ⟨hM, hvDen⟩ := hvalid
    set n := M.nStates; set m := M.nActions
    let _ : Nonempty (Fin m) := ⟨⟨0, M.nActions_pos hM⟩⟩
    have hlt : rmdpOptValLimAvg (M.toPolytopicRMDP hM) < (inst.vNum : ℝ) / (inst.vDen : ℝ) := by
      by_contra hge; exact hmem ⟨hM, hvDen, not_lt.mp hge⟩
    rw [rmdpOptValLimAvg_lt_iff_exists_bellman] at hlt
    obtain ⟨π, G, H, t, ht1, hthr, hbell⟩ := hlt
    have hL_vNum : |inst.vNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPThreshold_vNum_length_le inst)
    have hL_vDen : |inst.vDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPThreshold_vDen_length_le inst)
    obtain ⟨hnL, hmL, hentry⟩ := ratRMDP_entry_bounds hM (encRMDPThreshold_rmdp_length_le inst)
    have hex_idx : ∀ (s : Fin n) (a : Fin m),
        ∃ k : Fin (M.vertsAt s.1 a.1).length,
          let wv := (M.vertsAt s.1 a.1)[k.1]
          let hv := M.vertsAt_valid hM s a (List.getElem_mem k.2)
          (π s a).1 = ratWeightsToPMF n wv hv.1 hv.2.1 hv.2.2 := fun s a ↦ by
      obtain ⟨wv, hwv, hEq⟩ := (M.mem_vertices_toPolytopicRMDP hM s a _).mp (π s a).2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwv
      exact ⟨⟨k, hk⟩, hEq⟩
    let kFn : Fin n → Fin m → ℕ := fun s a ↦ (hex_idx s a).choose.1
    have hkFn_lt : ∀ s a, kFn s a < (M.vertsAt s.1 a.1).length := fun s a ↦ (hex_idx s a).choose.2
    let wFn : Fin n → Fin m → List ℤ := fun s a ↦ (M.vertsAt s.1 a.1)[kFn s a]'(hkFn_lt s a)
    have hwFn_mem : ∀ s a, wFn s a ∈ M.vertsAt s.1 a.1 := fun s a ↦ List.getElem_mem (hkFn_lt s a)
    have hπ_eq : ∀ s a,
        let hv := M.vertsAt_valid hM s a (hwFn_mem s a)
        (π s a).1 = ratWeightsToPMF n (wFn s a) hv.1 hv.2.1 hv.2.2 :=
      fun s a ↦ (hex_idx s a).choose_spec
    let initF : Fin n := ⟨M.init, M.init_lt hM⟩
    -- Homogenized LP indexed by `Unit ⊕ Unit ⊕ (Fin n × Fin m × Bool)` × `Fin n ⊕ Fin n ⊕ Unit`
    let A : Matrix (Unit ⊕ Unit ⊕ (Fin n × Fin m × Bool)) (Fin n ⊕ Fin n ⊕ Unit) ℤ :=
      Matrix.of fun i j ↦
        match i, j with
        | Sum.inl (), Sum.inr (Sum.inr ()) => -1
        | Sum.inl (), _ => 0
        | Sum.inr (Sum.inl ()), Sum.inl s' => if s' = initF then inst.vDen else 0
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ()) => -inst.vNum
        | Sum.inr (Sum.inr (s, a, false)), Sum.inl s' =>
          (wFn s a).getD s'.1 0 - (if s' = s then (wFn s a).sum else 0)
        | Sum.inr (Sum.inr (_, _, false)), Sum.inr _ => 0
        | Sum.inr (Sum.inr (s, a, true)), Sum.inl s' =>
          if s' = s then -((M.rewardAt s.1 a.1).2 * (wFn s a).sum) else 0
        | Sum.inr (Sum.inr (s, a, true)), Sum.inr (Sum.inl s') =>
          (M.rewardAt s.1 a.1).2 * (wFn s a).getD s'.1 0 -
            (if s' = s then (M.rewardAt s.1 a.1).2 * (wFn s a).sum else 0)
        | Sum.inr (Sum.inr (s, a, true)), Sum.inr (Sum.inr ()) =>
          (wFn s a).sum * (M.rewardAt s.1 a.1).1
    let b : Unit ⊕ Unit ⊕ (Fin n × Fin m × Bool) → ℤ
      | Sum.inl () => -1
      | Sum.inr (Sum.inl ()) => -inst.vDen
      | Sum.inr (Sum.inr _) => 0
    have hA_b : ∀ i j, |A i j| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
      rintro (⟨⟩ | ⟨⟩ | ⟨s, a, ⟨⟩ | ⟨⟩⟩) (s' | s' | ⟨⟩) <;> simp only [A, Matrix.of_apply]
      · exact abs_zero_le_two_pow_int _
      · exact abs_zero_le_two_pow_int _
      · rw [abs_neg, abs_one]; exact two_pow_mono_int (a := 0) (by omega)
      · split_ifs
        · exact hL_vDen.trans (two_pow_mono_int (by omega))
        · exact abs_zero_le_two_pow_int _
      · exact abs_zero_le_two_pow_int _
      · rw [abs_neg]; exact hL_vNum.trans (two_pow_mono_int (by omega))
      · obtain ⟨hx, hsum⟩ := (hentry s a).2.2.2 _ (hwFn_mem s a)
        have hget := (getD_abs_le (by positivity) hx s'.1).trans
          (two_pow_mono_int (b := 2 * L) (by omega))
        have ht2 : |(if s' = s then (wFn s a).sum else 0)| ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := by
          split_ifs
          · exact hsum
          · exact abs_zero_le_two_pow_int _
        calc _ ≤ ((2 ^ (2 * L) : ℕ) : ℤ) + ((2 ^ (2 * L) : ℕ) : ℤ) :=
              (abs_sub _ _).trans (add_le_add hget ht2)
          _ = ((2 ^ (2 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
          _ ≤ _ := two_pow_mono_int (by omega)
      · exact abs_zero_le_two_pow_int _
      · exact abs_zero_le_two_pow_int _
      · obtain ⟨_, _, hr2, hw_b⟩ := hentry s a; obtain ⟨_, hsum⟩ := hw_b _ (hwFn_mem s a)
        split_ifs
        · rw [abs_neg, abs_mul]
          calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
                mul_le_mul hr2 hsum (abs_nonneg _) (by positivity)
            _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
            _ ≤ _ := two_pow_mono_int (by omega)
        · exact abs_zero_le_two_pow_int _
      · obtain ⟨_, _, hr2, hw_b⟩ := hentry s a; obtain ⟨hx, hsum⟩ := hw_b _ (hwFn_mem s a)
        have hget := getD_abs_le (by positivity) hx s'.1
        have hm1 : |(M.rewardAt s.1 a.1).2 * (wFn s a).getD s'.1 0| ≤ ((2 ^ (3 * L) : ℕ) : ℤ) := by
          rw [abs_mul]
          calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
                mul_le_mul hr2 hget (abs_nonneg _) (by positivity)
            _ = ((2 ^ (2 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int, two_mul]
            _ ≤ _ := two_pow_mono_int (by omega)
        have hm2 : |(M.rewardAt s.1 a.1).2 * (wFn s a).sum| ≤ ((2 ^ (3 * L) : ℕ) : ℤ) := by
          rw [abs_mul]
          calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
                mul_le_mul hr2 hsum (abs_nonneg _) (by positivity)
            _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
        have ht2 : |(if s' = s then (M.rewardAt s.1 a.1).2 * (wFn s a).sum else 0)| ≤
            ((2 ^ (3 * L) : ℕ) : ℤ) := by
              split_ifs <;> first | exact hm2 | exact abs_zero_le_two_pow_int _
        calc _ ≤ ((2 ^ (3 * L) : ℕ) : ℤ) + ((2 ^ (3 * L) : ℕ) : ℤ) :=
              (abs_sub _ _).trans (add_le_add hm1 ht2)
          _ = ((2 ^ (3 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
          _ ≤ _ := two_pow_mono_int (by omega)
      · obtain ⟨_, hr1, _, hw_b⟩ := hentry s a; obtain ⟨_, hsum⟩ := hw_b _ (hwFn_mem s a)
        rw [abs_mul]
        calc _ ≤ ((2 ^ (2 * L) : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
              mul_le_mul hsum hr1 (abs_nonneg _) (by positivity)
          _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by rw [two_pow_mul_two_pow_int]; congr 2; omega
          _ ≤ _ := two_pow_mono_int (by omega)
    have hb_b : ∀ i, |b i| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
      rintro (⟨⟩ | ⟨⟩ | _) <;> simp only [b]
      · rw [abs_neg, abs_one]; exact two_pow_mono_int (a := 0) (by omega)
      · rw [abs_neg]; exact hL_vDen.trans (two_pow_mono_int (by omega))
      · exact abs_zero_le_two_pow_int _
    let x : Fin n ⊕ Fin n ⊕ Unit → ℝ := Sum.elim G (Sum.elim H (fun _ ↦ t))
    have hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ) := by
      rintro (⟨⟩ | ⟨⟩ | ⟨s, a, ⟨⟩ | ⟨⟩⟩)
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, A, b, x]; linarith
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply,
          A, b, Matrix.of_apply, x, Sum.elim_inl, Sum.elim_inr, apply_ite Int.cast, Int.cast_zero,
          zero_mul, Finset.sum_const_zero, zero_add, Int.cast_neg, sum_ite_eq_mul]
        have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
        rw [RatPolytopicRMDP.init_toPolytopicRMDP] at hthr
        have hmul := mul_le_mul_of_nonneg_left hthr hvDenR.le
        have hrhs : (inst.vDen : ℝ) * (t * ((inst.vNum : ℝ) / inst.vDen)) = t * inst.vNum := by
          field_simp
        linarith
      · have hval := M.vertsAt_valid hM s a (hwFn_mem s a)
        have hDpos : (0 : ℝ) < ((wFn s a).sum : ℝ) := by exact_mod_cast hval.2.2
        have hgain := (hbell s a).1
        rw [hπ_eq s a] at hgain
        simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hgain
        have hgain' := (div_le_iff₀ hDpos).mp hgain
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
          A, b, Matrix.of_apply, x, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, apply_ite Int.cast,
          Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, sum_sub_ite_mul]
        linarith
      · have hval := M.vertsAt_valid hM s a (hwFn_mem s a)
        have hDpos : (0 : ℝ) < ((wFn s a).sum : ℝ) := by exact_mod_cast hval.2.2
        have hrDenPos : (0 : ℝ) < ((M.rewardAt s.1 a.1).2 : ℝ) := by
          exact_mod_cast M.rewardAt_den_pos hM s a
        have hbias := (hbell s a).2
        rw [hπ_eq s a, RatPolytopicRMDP.reward_toPolytopicRMDP] at hbias
        simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hbias
        have hmul := mul_le_mul_of_nonneg_left hbias (mul_pos hrDenPos hDpos).le
        have hlhs : ((M.rewardAt s.1 a.1).2 : ℝ) * (wFn s a).sum *
            (t * ((M.rewardAt s.1 a.1).1 / (M.rewardAt s.1 a.1).2) +
              (∑ s' : Fin n, ((wFn s a).getD s'.1 0 : ℝ) * H s') / (wFn s a).sum) =
            t * ((wFn s a).sum * (M.rewardAt s.1 a.1).1) +
              ((M.rewardAt s.1 a.1).2 : ℝ) * ∑ s' : Fin n, ((wFn s a).getD s'.1 0 : ℝ) * H s' := by
          field_simp
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply,
          A, b, Matrix.of_apply, x, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, Int.cast_neg,
          Int.cast_mul, apply_ite Int.cast, Int.cast_zero, sum_ite_eq_mul, sum_sub_ite_mul]
        have hfac : ∑ j : Fin n,
            ((M.rewardAt s.1 a.1).2 : ℝ) * ((wFn s a).getD j.1 0 : ℝ) * H j =
            ((M.rewardAt s.1 a.1).2 : ℝ) * ∑ j : Fin n, ((wFn s a).getD j.1 0 : ℝ) * H j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac]; linarith
    have hmCard : Fintype.card (Unit ⊕ Unit ⊕ (Fin n × Fin m × Bool)) ≤ 3 * L ^ 2 + 2 := by
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have hnm : n * m ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnL hmL
      have h2 : n * (m * 2) = 2 * (n * m) := by ring
      omega
    have hnCard : Fintype.card (Fin n ⊕ Fin n ⊕ Unit) ≤ 2 * L + 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    obtain ⟨d, p, hd, hAp, hdB, hpB⟩ :=
      exists_bounded_int_mulVec_le hmCard hnCard hA_b hb_b hAx
    let πL : List (List ℕ) := List.ofFn fun s : Fin n ↦ List.ofFn fun a : Fin m ↦ kFn s a
    let gList : List ℤ := List.ofFn fun s : Fin n ↦ p (Sum.inl s)
    let hList : List ℤ := List.ofFn fun s : Fin n ↦ p (Sum.inr (Sum.inl s))
    let tI : ℤ := p (Sum.inr (Sum.inr ()))
    refine ⟨(πL, (d, (gList, (hList, tI)))), ?_, ?_⟩
    · have hMi : inst.rmdp.isValid = true := hM
      simp only [rmdpLimAvgCoNPCheck, hMi, Bool.not_true, show ¬ (inst.vDen ≤ 0) by omega,
        decide_false, Bool.or_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨⟨⟨hd, ?_⟩, List.length_ofFn⟩, List.length_ofFn⟩, ?_⟩, ?_⟩
      · have h0 := hAp (Sum.inl ())
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
          zero_add] at h0
        dsimp only [tI]; linarith
      · have h1 := hAp (Sum.inr (Sum.inl ()))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
          zero_add, sum_ite_eq_mul] at h1
        have hG0 : gList.getD M.init 0 = p (Sum.inl initF) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact M.init_lt hM)]; simp [gList,
            initF]
        rw [hG0]; dsimp only [tI]; linarith
      · intro s hs a ha
        set sF : Fin n := ⟨s, hs⟩; set aF : Fin m := ⟨a, ha⟩
        have hk_eq : (πL.getD s []).getD a 0 = kFn sF aF := by
          rw [List.getD_eq_getElem πL _ (by rw [List.length_ofFn]; exact hs)]
          simp only [πL, List.getElem_ofFn]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ha), List.getElem_ofFn]
        rw [hk_eq]
        have hw_eq : (M.vertsAt s a).getD (kFn sF aF) [] = wFn sF aF := by
          rw [List.getD_eq_getElem _ _ (hkFn_lt sF aF)]
        rw [hw_eq]
        have h1 := hAp (Sum.inr (Sum.inr (sF, aF, false)))
        have h2 := hAp (Sum.inr (Sum.inr (sF, aF, true)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, zero_mul, mul_zero, Finset.sum_const_zero,
          add_zero, sum_ite_eq_mul, sum_sub_ite_mul] at h1 h2
        rw [dotProduct_eq_sum_fin, dotProduct_eq_sum_fin]
        have hGs : gList.getD s 0 = p (Sum.inl sF) := by
          rw [List.getD_eq_getElem gList _ (by rw [List.length_ofFn]; exact hs)]; simp [gList, sF]
        have hHs : hList.getD s 0 = p (Sum.inr (Sum.inl sF)) := by
          rw [List.getD_eq_getElem hList _ (by rw [List.length_ofFn]; exact hs)]; simp [hList, sF]
        have hdg : ∑ j : Fin n, (wFn sF aF).getD j.1 0 * gList.getD j.1 0 =
            ∑ j : Fin n, (wFn sF aF).getD j.1 0 * p (Sum.inl j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [List.getD_eq_getElem gList _ (by rw [List.length_ofFn]; exact j.2)]; simp [gList]
        have hdh : ∑ j : Fin n, (wFn sF aF).getD j.1 0 * hList.getD j.1 0 =
            ∑ j : Fin n, (wFn sF aF).getD j.1 0 * p (Sum.inr (Sum.inl j)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [List.getD_eq_getElem hList _ (by rw [List.length_ofFn]; exact j.2)]; simp [hList]
        rw [hGs, hHs, hdg, hdh]
        have hfac : ∑ j : Fin n,
            (M.rewardAt s a).2 * (wFn sF aF).getD j.1 0 * p (Sum.inr (Sum.inl j)) =
            (M.rewardAt s a).2 * ∑ j : Fin n, (wFn sF aF).getD j.1 0 * p (Sum.inr (Sum.inl j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        change _ ≤ 0 at h2
        rw [hfac] at h2
        dsimp only [tI]
        exact ⟨⟨hkFn_lt sF aF, by linarith⟩, by linarith⟩
    · set E := lpBitExp L
      have hπ_len : (encList (encList encUnary) πL).length ≤
          L * (2 * (L * (2 * L + 1)) + 1) := by
        refine (length_encList_le (encList encUnary) πL (b :=
          L * (2 * L + 1)) fun row hrow ↦ ?_).trans ?_
        · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hrow
          refine (length_encList_unary_le (B := L) fun k hk ↦ ?_).trans ?_
          · obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hk
            exact (hkFn_lt s a).le.trans (hentry s a).1
          · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hmL
        · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
      have hd_len : (encIntBin d).length ≤ E + 2 := length_encIntBin_le hdB
      have ht_len : (encIntBin tI).length ≤ E + 2 := length_encIntBin_le (hpB _)
      have hG_len : (encList encIntBin gList).length ≤ L * (2 * E + 5) := by
        refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
        · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB _
        · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
      have hH_len : (encList encIntBin hList).length ≤ L * (2 * E + 5) := by
        refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
        · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB _
        · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
      simp only [encCoNPWitness, length_encPair, conpWitnessPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      have hE : (12 * L + 12) * (10 * L ^ 2 + 10) = E := rfl
      rw [hE]; omega
  · refine ⟨([], (0, ([], ([], 0)))), ?_, ?_⟩
    · simp only [rmdpLimAvgCoNPCheck, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      left
      by_cases hM : M.isValid = true
      · right; have : ¬ (0 < inst.vDen) := fun hv ↦ hvalid ⟨hM, hv⟩; omega
      · left; exact Bool.eq_false_iff.mpr hM
    · simp only [encCoNPWitness, length_encPair, encList_nil, List.length_nil, length_encIntBin,
        Int.natAbs_zero, Nat.size_zero, conpWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega

/-- **Corollary 2 (`coNP` half)** (`arXiv:2312.13912`, Section 3.3,
`main.tex:359-362`): deciding `rmdpOptValLimAvg M ≥ v` belongs to `Cslib.Complexity.coNP`. -/
theorem rmdpThresholdLang_mem_coNP : rmdpThresholdLang ∈ coNP encRMDPThreshold :=
  mem_NP_of_check
    (.pair (.list (.list .unary))
      (.pair .intBin (.pair (.list .intBin) (.pair (.list .intBin) .intBin))))
    computableInPolyTime_rmdpLimAvgCoNPCheck rmdpLimAvgCoNPCheck_sound rmdpLimAvgCoNPCheck_complete

/-- **Corollary 2 (`NP ∩ coNP`)** (`arXiv:2312.13912`, Section 3.3,
`main.tex:359-362`): given a polytopic RMDP `M` under long-run average objective and a rational
threshold `v ∈ ℚ`, deciding whether `val*(M) ≥ v` belongs to `NP ∩ coNP`. -/
theorem rmdpThresholdLang_mem_NP_inter_coNP :
    rmdpThresholdLang ∈ NP encRMDPThreshold ∩ coNP encRMDPThreshold :=
  ⟨rmdpThresholdLang_mem_NP, rmdpThresholdLang_mem_coNP⟩

end Corollary2LimAvg

end Papers.arxiv_2312_13912
