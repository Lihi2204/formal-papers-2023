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

public import Papers.arxiv_2312_13912.Complexity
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
# `NP ∩ coNP` Complexity of Discounted-Sum Polytopic RMDPs (Remark 1 & Appendix C)

This module formalizes the discounted-sum counterpart of Corollary 2 from Remark 1 & Appendix C
(`main.tex:373-376, 818-823`) of `arXiv:2312.13912` directly in `Cslib.Complexity.NP` and
`Cslib.Complexity.coNP`: deciding whether `rmdpOptValDisc M γ ≥ v` for rational `γ ∈ [0, 1)`
and `v ∈ ℚ` belongs to `NP ∩ coNP` (`rmdpDiscThresholdLang_mem_NP_inter_coNP`), using the
two-level Bellman LP characterization without irrational `√γ`.
-/

public section

open scoped Nat
open Finset Matrix Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Mathlib.Tactic.Matrix

namespace Papers.arxiv_2312_13912

private lemma abs_zero_le_two_pow_int (k : ℕ) : |(0 : ℤ)| ≤ ((2 ^ k : ℕ) : ℤ) := by simp

section DiscDecisionProblem

/-- Instance of the discounted-sum polytopic RMDP threshold problem (`arXiv:2312.13912`, Remark 1
& Appendix C, `main.tex:373-376, 818-823`). -/
@[ext]
structure RMDPDiscThresholdInstance where
  /-- The rational polytopic RMDP `M`. -/
  rmdp : RatPolytopicRMDP
  /-- Numerator of the rational discount factor `γ ∈ [0, 1)`. -/
  γNum : ℤ
  /-- Denominator of the rational discount factor `γ`. -/
  γDen : ℤ
  /-- Numerator of the rational threshold `v`. -/
  vNum : ℤ
  /-- Denominator of the rational threshold `v`. -/
  vDen : ℤ
  deriving DecidableEq

/-- Bitstring encoding of `RMDPDiscThresholdInstance`. -/
enc_structure encRMDPDiscThreshold : RMDPDiscThresholdInstance where
  rmdp : encRatRMDP, γNum : encIntBin, γDen : encIntBin, vNum : encIntBin, vDen : encIntBin

/-- The discounted-sum polytopic RMDP decision language
`{ (M, γ, v) | M valid, 0 ≤ γ < 1, vDen > 0, rmdpOptValDisc M γ ≥ v }`. -/
def rmdpDiscThresholdLang : Set RMDPDiscThresholdInstance :=
  {inst | ∃ (hM : inst.rmdp.isValid = true),
    0 ≤ inst.γNum ∧ inst.γNum < inst.γDen ∧ 0 < inst.vDen ∧
    let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
    (inst.vNum : ℝ) / (inst.vDen : ℝ) ≤
      rmdpOptValDisc (inst.rmdp.toPolytopicRMDP hM) ((inst.γNum : ℝ) / (inst.γDen : ℝ))}

/-- Membership characterization for `rmdpDiscThresholdLang`. -/
theorem mem_rmdpDiscThresholdLang (inst : RMDPDiscThresholdInstance) :
    inst ∈ rmdpDiscThresholdLang ↔
      ∃ (hM : inst.rmdp.isValid = true),
        0 ≤ inst.γNum ∧ inst.γNum < inst.γDen ∧ 0 < inst.vDen ∧
        let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
        (inst.vNum : ℝ) / (inst.vDen : ℝ) ≤
          rmdpOptValDisc (inst.rmdp.toPolytopicRMDP hM) ((inst.γNum : ℝ) / (inst.γDen : ℝ)) :=
  Iff.rfl


/-- Witness type for `NP` membership of discounted-sum RMDP threshold decision. -/
abbrev RMDPDiscNPWitness := List ℕ × (ℤ × List ℤ)

/-- Witness type for `coNP` membership of discounted-sum RMDP threshold decision. -/
abbrev RMDPDiscCoNPWitness := List (List ℕ) × (ℤ × (List ℤ × ℤ))


end DiscDecisionProblem

section DiscLocalHelpers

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

end DiscLocalHelpers

section Corollary2Discounted

private abbrev encDiscNPWitness : RMDPDiscNPWitness ↪ List Bool :=
  encPair (encList encUnary) (encPair encIntBin (encList encIntBin))

/-- Polynomial-time `NP` witness checker for discounted-sum polytopic RMDPs (Remark 1 & Appendix C,
`main.tex:373-376, 818-823`). -/
def rmdpDiscNPCheck : RMDPDiscThresholdInstance × RMDPDiscNPWitness → Bool
  | (inst, (σ, (d, u))) =>
    let M := inst.rmdp
    M.isValid &&
    decide (0 ≤ inst.γNum) &&
    decide (inst.γNum < inst.γDen) &&
    decide (0 < inst.vDen) &&
    decide (0 < d) &&
    decide (σ.length = M.nStates) &&
    σ.all (fun a ↦ decide (a < M.nActions)) &&
    decide (u.length = M.nStates) &&
    decide (d * inst.vNum ≤ inst.vDen * u.getD M.init 0) &&
    (List.range M.nStates).all fun s ↦
      let a := σ.getD s 0
      let p := M.rewardAt s a
      (M.vertsAt s a).all fun w ↦
        let D := w.sum
        decide (p.2 * inst.γDen * D * u.getD s 0 ≤
          d * inst.γDen * D * p.1 +
            p.2 * inst.γNum * ListMatrix.dotProduct M.nStates w u)

private lemma computableInPolyTime_rmdpDiscNPCheck_loop :
    ComputableInPolyTime (fun x : RMDPDiscThresholdInstance × RMDPDiscNPWitness ↦
      (List.range x.1.rmdp.nStates).all fun s ↦
        let a := x.2.1.getD s 0
        let p := x.1.rmdp.rewardAt s a
        (x.1.rmdp.vertsAt s a).all fun w ↦
          let D := w.sum
          decide (p.2 * x.1.γDen * D * x.2.2.2.getD s 0 ≤
            x.2.2.1 * x.1.γDen * D * p.1 +
              p.2 * x.1.γNum * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2))
      (encPair encRMDPDiscThreshold encDiscNPWitness) encBool := by
  open Papers.arxiv_2312_13912 in
  apply allWithInput (encA := encUnary) (by fun_prop)
  have ha : ComputableInPolyTime (fun y : (RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ ↦
      y.1.2.1.getD y.2 0)
      (encPair (encPair encRMDPDiscThreshold encDiscNPWitness) encUnary) encUnary :=
    listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hvs := computableInPolyTime_vertsAt
    (encIn := encPair (encPair encRMDPDiscThreshold encDiscNPWitness) encUnary)
    (fM := fun y ↦ y.1.1.rmdp) (fs := fun y ↦ y.2) (fa := fun y ↦ y.1.2.1.getD y.2 0)
    (by fun_prop) (by fun_prop) ha
  apply allWithInput (encA := encList encIntBin) hvs
  let encZ := encPair (encPair (encPair encRMDPDiscThreshold encDiscNPWitness) encUnary)
    (encList encIntBin)
  have hM : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.1.1.rmdp)
      encZ encRatRMDP := by fun_prop
  have hs : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.2)
      encZ encUnary := by fun_prop
  have ha' : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦
        z.1.1.2.1.getD z.1.2 0) encZ encUnary := ha.comp (fst _ _)
  have hp := computableInPolyTime_rewardAt (encIn := encZ) hM hs ha'
  have hD : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.2.sum)
      encZ encIntBin := intBin_sum.comp (snd _ _)
  have hu : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.2.2)
      encZ (encList encIntBin) := by fun_prop
  have hus := listGetDWithInput hu hs 0
  have hnS := encRatRMDP_nStates_polyTime hM
  have hw : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.2)
      encZ (encList encIntBin) := snd _ _
  have hd : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.1.2.2.1)
      encZ encIntBin := by fun_prop
  have hγN : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.1.1.γNum)
      encZ encIntBin := by fun_prop
  have hγD : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscNPWitness) × ℕ) × List ℤ ↦ z.1.1.1.γDen)
      encZ encIntBin := by fun_prop
  have hdotu := listDotProduct_polyTime hnS hw hu
  have hp1 := (fst encIntBin encIntBin).comp hp
  have hp2 := (snd encIntBin encIntBin).comp hp
  exact intBin_le.comp
    ((intBin_mul' (intBin_mul' (intBin_mul' hp2 hγD) hD) hus).prod
      (intBin_add' (intBin_mul' (intBin_mul' (intBin_mul' hd hγD) hD) hp1)
        (intBin_mul' (intBin_mul' hp2 hγN) hdotu)))

private lemma computableInPolyTime_rmdpDiscNPCheck :
    ComputableInPolyTime rmdpDiscNPCheck
      (encPair encRMDPDiscThreshold encDiscNPWitness) encBool := by
  have h : rmdpDiscNPCheck = fun x ↦
      x.1.rmdp.isValid && decide (0 ≤ x.1.γNum) && decide (x.1.γNum < x.1.γDen) &&
      decide (0 < x.1.vDen) && decide (0 < x.2.2.1) && decide (x.2.1.length = x.1.rmdp.nStates) &&
      x.2.1.all (fun a ↦ decide (a < x.1.rmdp.nActions)) &&
      decide (x.2.2.2.length = x.1.rmdp.nStates) &&
      decide (x.2.2.1 * x.1.vNum ≤ x.1.vDen * x.2.2.2.getD x.1.rmdp.init 0) &&
      (List.range x.1.rmdp.nStates).all fun s ↦
        let a := x.2.1.getD s 0
        let p := x.1.rmdp.rewardAt s a
        (x.1.rmdp.vertsAt s a).all fun w ↦
          let D := w.sum
          decide (p.2 * x.1.γDen * D * x.2.2.2.getD s 0 ≤
            x.2.2.1 * x.1.γDen * D * p.1 +
              p.2 * x.1.γNum * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2) := rfl
  rw [h]
  open Papers.arxiv_2312_13912 in
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) computableInPolyTime_rmdpDiscNPCheck_loop
  · exact computableInPolyTime_ratRMDP_isValid.comp (by fun_prop)
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · apply allWithInput (encA := encUnary) (by fun_prop); fun_prop
  · fun_prop
  · have hu0 : ComputableInPolyTime (fun x : RMDPDiscThresholdInstance × RMDPDiscNPWitness ↦
        x.2.2.2.getD x.1.rmdp.init 0)
        (encPair encRMDPDiscThreshold encDiscNPWitness) encIntBin :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact intBin_le.comp ((intBin_mul' (by fun_prop) (by fun_prop)).prod
      (intBin_mul' (by fun_prop) hu0))

private theorem rmdpDiscNPCheck_sound (inst : RMDPDiscThresholdInstance) (w : RMDPDiscNPWitness)
    (h : rmdpDiscNPCheck (inst, w) = true) : inst ∈ rmdpDiscThresholdLang := by
  rcases w with ⟨σ, d, u⟩
  simp only [rmdpDiscNPCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hγ0⟩, hγ1⟩, hvDen⟩, hd⟩, hσlen⟩, hσlt⟩, _⟩, hthr⟩, hloop⟩ := h
  let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
  have hγDen : (0 : ℝ) < (inst.γDen : ℝ) := by exact_mod_cast (lt_of_le_of_lt hγ0 hγ1)
  have hγ0R : (0 : ℝ) ≤ (inst.γNum : ℝ) / inst.γDen := div_nonneg (by exact_mod_cast hγ0) hγDen.le
  have hγ1R : (inst.γNum : ℝ) / inst.γDen < 1 := (div_lt_one hγDen).mpr (by exact_mod_cast hγ1)
  refine ⟨hM, hγ0, hγ1, hvDen, ?_⟩
  rw [rmdpOptValDisc_ge_iff_exists_bellman _ hγ0R hγ1R]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
  let σF : Fin inst.rmdp.nStates → Fin inst.rmdp.nActions := fun s ↦
    ⟨σ.getD s.1 0, by
      have hs : s.1 < σ.length := by rw [hσlen]; exact s.2
      rw [List.getD_eq_getElem _ _ hs]; exact hσlt σ[s.1] (List.getElem_mem hs)⟩
  refine ⟨σF, fun s ↦ (u.getD s.1 0 : ℝ) / d, ?_, fun s dpmf hdpmf ↦ ?_⟩
  · rw [RatPolytopicRMDP.init_toPolytopicRMDP, div_le_div_iff₀ hvDenR hdR]
    have : (d : ℝ) * inst.vNum ≤ (inst.vDen : ℝ) * u.getD inst.rmdp.init 0 := by exact_mod_cast hthr
    linarith
  · rw [RatPolytopicRMDP.mem_vertices_toPolytopicRMDP] at hdpmf
    obtain ⟨wv, hwv, rfl⟩ := hdpmf
    have hval := inst.rmdp.vertsAt_valid hM s (σF s) hwv
    have hDpos : (0 : ℝ) < (wv.sum : ℝ) := by exact_mod_cast hval.2.2
    have hrDenPos : (0 : ℝ) < ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) := by
      exact_mod_cast inst.rmdp.rewardAt_den_pos hM s (σF s)
    have hstep := hloop s.1 s.2 wv hwv
    rw [dotProduct_eq_sum_fin] at hstep
    have hsum_u : ∑ s' : Fin inst.rmdp.nStates,
        pmfToReal (ratWeightsToPMF inst.rmdp.nStates wv hval.1 hval.2.1 hval.2.2) s' *
          ((u.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * u.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_div_comm]; rw [← Finset.sum_div]; push_cast; rfl
    rw [hsum_u, RatPolytopicRMDP.reward_toPolytopicRMDP, ← sub_nonneg]
    have hstepR : ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * inst.γDen * wv.sum * u.getD s.1 0 ≤
        (d : ℝ) * inst.γDen * wv.sum * (inst.rmdp.rewardAt s.1 (σF s).1).1 +
          ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * inst.γNum *
            ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * u.getD s'.1 0 : ℤ) : ℝ) := by
      exact_mod_cast hstep
    have hid : ((inst.rmdp.rewardAt s.1 (σF s).1).1 : ℝ) / (inst.rmdp.rewardAt s.1 (σF s).1).2 +
          (inst.γNum : ℝ) / inst.γDen *
            (((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * u.getD s'.1 0 : ℤ) : ℝ) /
              ((wv.sum : ℝ) * d)) - (u.getD s.1 0 : ℝ) / d =
        ((d : ℝ) * inst.γDen * wv.sum * (inst.rmdp.rewardAt s.1 (σF s).1).1 +
          ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * inst.γNum *
            ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * u.getD s'.1 0 : ℤ) : ℝ) -
          ((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * inst.γDen * wv.sum * u.getD s.1 0) /
          (((inst.rmdp.rewardAt s.1 (σF s).1).2 : ℝ) * inst.γDen * wv.sum * d) := by field_simp
    rw [hid]; exact div_nonneg (by linarith) (by positivity)

private theorem rmdpDiscNPCheck_complete (inst : RMDPDiscThresholdInstance)
    (hmem : inst ∈ rmdpDiscThresholdLang) :
    ∃ w : RMDPDiscNPWitness, rmdpDiscNPCheck (inst, w) = true ∧
      (encDiscNPWitness w).length ≤ npWitnessPoly.eval (encRMDPDiscThreshold inst).length := by
  set M := inst.rmdp; set n := M.nStates; set L := (encRMDPDiscThreshold inst).length
  obtain ⟨hM, hγ0, hγ1, hvDen, hval⟩ := hmem
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  have hγDen : (0 : ℝ) < (inst.γDen : ℝ) := by exact_mod_cast (lt_of_le_of_lt hγ0 hγ1)
  have hγ0R : (0 : ℝ) ≤ (inst.γNum : ℝ) / inst.γDen :=
    div_nonneg (by exact_mod_cast hγ0) hγDen.le
  have hγ1R : (inst.γNum : ℝ) / inst.γDen < 1 := (div_lt_one hγDen).mpr (by exact_mod_cast hγ1)
  rw [rmdpOptValDisc_ge_iff_exists_bellman _ hγ0R hγ1R] at hval
  obtain ⟨σ, u, hthr, hbell⟩ := hval
  have hL_vNum : |inst.vNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_vNum_length_le inst)
  have hL_vDen : |inst.vDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_vDen_length_le inst)
  have hL_γNum : |inst.γNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_γNum_length_le inst)
  have hL_γDen : |inst.γDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
    abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_γDen_length_le inst)
  have hM' : M.isValid = true := hM
  obtain ⟨hnL, hmL, hentry⟩ := ratRMDP_entry_bounds hM' (encRMDPDiscThreshold_rmdp_length_le inst)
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
  let A : Matrix (Unit ⊕ Fin pairs.length) (Fin n) ℤ := Matrix.of fun i j ↦
    match i with
    | Sum.inl () => if j = initF then -inst.vDen else 0
    | Sum.inr k =>
      let sw := pairs[k.1]; let p := M.rewardAt sw.1.1 (σ sw.1).1
      (if j = sw.1 then p.2 * inst.γDen * sw.2.sum else 0) - p.2 * inst.γNum * sw.2.getD j.1 0
  let b : Unit ⊕ Fin pairs.length → ℤ
    | Sum.inl () => -inst.vNum
    | Sum.inr k =>
      inst.γDen * (pairs[k.1]).2.sum * (M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).1
  have hA_b : ∀ i j, |A i j| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
    rintro (⟨⟩ | k) j <;> simp only [A, Matrix.of_apply]
    · split_ifs
      · rw [abs_neg]; exact hL_vDen.trans (two_pow_mono_int (by omega))
      · exact abs_zero_le_two_pow_int _
    · obtain ⟨_, _, hr2, hw_b⟩ := hentry (pairs[k.1]).1 (σ (pairs[k.1]).1)
      obtain ⟨hx, hsum⟩ := hw_b _ (hpairs_mem k)
      have hget := getD_abs_le (by positivity) hx j.1
      have hm1 : |(M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 * inst.γDen *
          (pairs[k.1]).2.sum| ≤ ((2 ^ (4 * L) : ℕ) : ℤ) := by
        rw [abs_mul, abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
              mul_le_mul (mul_le_mul hr2 hL_γDen (abs_nonneg _) (by positivity))
                hsum (abs_nonneg _) (by positivity)
          _ = ((2 ^ (4 * L) : ℕ) : ℤ) := by
            rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
      have hm2 : |(M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 * inst.γNum *
          (pairs[k.1]).2.getD j.1 0| ≤ ((2 ^ (4 * L) : ℕ) : ℤ) := by
        rw [abs_mul, abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
              mul_le_mul (mul_le_mul hr2 hL_γNum (abs_nonneg _) (by positivity))
                hget (abs_nonneg _) (by positivity)
          _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by
            rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
          _ ≤ _ := two_pow_mono_int (by omega)
      have ht1 : |(if j = (pairs[k.1]).1 then
          (M.rewardAt (pairs[k.1]).1.1 (σ (pairs[k.1]).1).1).2 * inst.γDen * (pairs[k.1]).2.sum
          else 0)| ≤ ((2 ^ (4 * L) : ℕ) : ℤ) := by
            split_ifs <;> first | exact hm1 | exact abs_zero_le_two_pow_int _
      calc _ ≤ ((2 ^ (4 * L) : ℕ) : ℤ) + ((2 ^ (4 * L) : ℕ) : ℤ) :=
            (abs_sub _ _).trans (add_le_add ht1 hm2)
        _ = ((2 ^ (4 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
        _ ≤ _ := two_pow_mono_int (by omega)
  have hb_b : ∀ i, |b i| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
    rintro (⟨⟩ | k) <;> simp only [b]
    · rw [abs_neg]; exact hL_vNum.trans (two_pow_mono_int (by omega))
    · obtain ⟨_, hr1, _, hw_b⟩ := hentry (pairs[k.1]).1 (σ (pairs[k.1]).1)
      obtain ⟨_, hsum⟩ := hw_b _ (hpairs_mem k)
      rw [abs_mul, abs_mul]
      calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
            mul_le_mul (mul_le_mul hL_γDen hsum (abs_nonneg _) (by positivity))
              hr1 (abs_nonneg _) (by positivity)
        _ = ((2 ^ (4 * L) : ℕ) : ℤ) := by
          rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
        _ ≤ _ := two_pow_mono_int (by omega)
  have hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ u ≤ fun i ↦ (b i : ℝ) := by
    rintro (⟨⟩ | k)
    · simp only [mulVec, dotProduct, Matrix.map_apply, A, b, Matrix.of_apply,
        apply_ite Int.cast, Int.cast_neg, Int.cast_zero, sum_ite_eq_mul]
      have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
      rw [RatPolytopicRMDP.init_toPolytopicRMDP] at hthr
      have := (div_le_iff₀ hvDenR).mp hthr; linarith
    · set sw := pairs[k.1]
      have hval := M.vertsAt_valid hM sw.1 (σ sw.1) (hpairs_mem k)
      have hDpos : (0 : ℝ) < (sw.2.sum : ℝ) := by exact_mod_cast hval.2.2
      have hrDenPos : (0 : ℝ) < ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) := by
        exact_mod_cast M.rewardAt_den_pos hM sw.1 (σ sw.1)
      have hstep := hbell sw.1 _ ((M.mem_vertices_toPolytopicRMDP hM sw.1 (σ sw.1) _).mpr
        ⟨sw.2, hpairs_mem k, rfl⟩)
      rw [RatPolytopicRMDP.reward_toPolytopicRMDP] at hstep
      simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep (by positivity :
        0 ≤ ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * inst.γDen * sw.2.sum)
      have hrhs : ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * inst.γDen * sw.2.sum *
          ((M.rewardAt sw.1.1 (σ sw.1).1).1 / (M.rewardAt sw.1.1 (σ sw.1).1).2 +
            (inst.γNum : ℝ) *
              ((∑ s' : Fin n, (sw.2.getD s'.1 0 : ℝ) * u s') / sw.2.sum) / inst.γDen) =
          (inst.γDen : ℝ) * sw.2.sum * (M.rewardAt sw.1.1 (σ sw.1).1).1 +
            ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * inst.γNum *
              ∑ s' : Fin n, (sw.2.getD s'.1 0 : ℝ) * u s' := by field_simp
      simp only [mulVec, dotProduct, Matrix.map_apply, A, b, Matrix.of_apply, Int.cast_sub,
        Int.cast_mul, apply_ite Int.cast, Int.cast_zero, sum_ite_sub_mul]
      have hfac : ∑ j : Fin n,
          ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * inst.γNum * (sw.2.getD j.1 0 : ℝ) * u j =
          ((M.rewardAt sw.1.1 (σ sw.1).1).2 : ℝ) * inst.γNum *
            ∑ j : Fin n, (sw.2.getD j.1 0 : ℝ) * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac]; linarith
  have hmCard : Fintype.card (Unit ⊕ Fin pairs.length) ≤ 3 * L ^ 2 + 2 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
  have hnCard : Fintype.card (Fin n) ≤ 2 * L + 1 := by simp only [Fintype.card_fin]; omega
  obtain ⟨d, p, hd, hAp, hdB, hpB⟩ :=
    exists_bounded_int_mulVec_le hmCard hnCard hA_b hb_b hAx
  let σL : List ℕ := List.ofFn fun s : Fin n ↦ (σ s).1
  let uL : List ℤ := List.ofFn p
  refine ⟨(σL, (d, uL)), ?_, ?_⟩
  · simp only [rmdpDiscNPCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hγ0⟩, hγ1⟩, hvDen⟩, hd⟩, List.length_ofFn⟩, ?_⟩, List.length_ofFn⟩, ?_⟩, ?_⟩
    · intro a ha; obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 ha; exact (σ s).2
    · have h0 := hAp (Sum.inl ())
      simp only [mulVec, dotProduct, A, b, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        sum_ite_eq_mul] at h0
      have hu0 : uL.getD M.init 0 = p initF := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact M.init_lt hM)]; simp [uL,
          initF]
      rw [hu0]; linarith
    · intro s hs w hw
      have hσs : σL.getD s 0 = (σ ⟨s, hs⟩).1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [σL]
      rw [hσs] at hw ⊢
      have hmem_p : (⟨s, hs⟩, w) ∈ pairs :=
        List.mem_flatMap.mpr ⟨⟨s, hs⟩, List.mem_finRange _, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
      obtain ⟨idx, hidx, hp_eq⟩ := List.getElem_of_mem hmem_p
      have h1 := hAp (Sum.inr ⟨idx, hidx⟩)
      simp only [mulVec, dotProduct, A, b, Matrix.of_apply, hp_eq, Pi.smul_apply, smul_eq_mul,
        sum_ite_sub_mul] at h1
      rw [dotProduct_eq_sum_fin]
      have hus : uL.getD s 0 = p ⟨s, hs⟩ := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [uL]
      have hdot : ∑ j : Fin n, w.getD j.1 0 * uL.getD j.1 0 = ∑ j : Fin n, w.getD j.1 0 * p j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [List.getD_eq_getElem uL _ (by rw [List.length_ofFn]; exact j.2)]; simp [uL]
      rw [hus, hdot]
      have hfac : ∑ j : Fin n,
          (M.rewardAt s (σ ⟨s, hs⟩).1).2 * inst.γNum * w.getD j.1 0 * p j =
          (M.rewardAt s (σ ⟨s, hs⟩).1).2 * inst.γNum * ∑ j : Fin n, w.getD j.1 0 * p j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac] at h1; linarith
  · set E := lpBitExp L
    have hσ_len : (encList encUnary σL).length ≤ L * (2 * L + 1) := by
      refine (length_encList_unary_le (B := L) fun a ha ↦ ?_).trans ?_
      · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 ha; exact (σ s).2.le.trans hmL
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
    have hd_len : (encIntBin d).length ≤ E + 2 := length_encIntBin_le hdB
    have hu_len : (encList encIntBin uL).length ≤ L * (2 * E + 5) := by
      refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
      · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB s
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
    simp only [encDiscNPWitness, length_encPair, npWitnessPoly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    have hE : (12 * L + 12) * (10 * L ^ 2 + 10) = E := rfl
    rw [hE]; omega

private abbrev encDiscCoNPWitness : RMDPDiscCoNPWitness ↪ List Bool :=
  encPair (encList (encList encUnary)) (encPair encIntBin (encPair (encList encIntBin) encIntBin))

/-- Polynomial-time `coNP` witness checker for discounted-sum polytopic RMDPs (Remark 1 &
Appendix C, `main.tex:373-376, 818-823`). -/
def rmdpDiscCoNPCheck : RMDPDiscThresholdInstance × RMDPDiscCoNPWitness → Bool
  | (inst, (πIdx, (d, (U, t)))) =>
    let M := inst.rmdp
    (!M.isValid || decide (inst.γNum < 0) || decide (inst.γDen ≤ inst.γNum) ||
      decide (inst.vDen ≤ 0)) ||
    (decide (0 < d) &&
     decide (d ≤ t) &&
     decide (U.length = M.nStates) &&
     decide (inst.vDen * U.getD M.init 0 + d * inst.vDen ≤ t * inst.vNum) &&
     (List.range M.nStates).all fun s ↦
       (List.range M.nActions).all fun a ↦
         let vs := M.vertsAt s a
         let k := (πIdx.getD s []).getD a 0
         let w := vs.getD k []
         let D := w.sum
         let p := M.rewardAt s a
         decide (k < vs.length) &&
         decide (t * (inst.γDen * D * p.1) +
           p.2 * inst.γNum * ListMatrix.dotProduct M.nStates w U ≤
           p.2 * inst.γDen * D * U.getD s 0))

private lemma computableInPolyTime_rmdpDiscCoNPCheck_loop :
    ComputableInPolyTime (fun x : RMDPDiscThresholdInstance × RMDPDiscCoNPWitness ↦
      (List.range x.1.rmdp.nStates).all fun s ↦
        (List.range x.1.rmdp.nActions).all fun a ↦
          let vs := x.1.rmdp.vertsAt s a
          let k := (x.2.1.getD s []).getD a 0
          let w := vs.getD k []
          let D := w.sum
          let p := x.1.rmdp.rewardAt s a
          decide (k < vs.length) &&
          decide (x.2.2.2.2 * (x.1.γDen * D * p.1) +
            p.2 * x.1.γNum * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1 ≤
            p.2 * x.1.γDen * D * x.2.2.2.1.getD s 0))
      (encPair encRMDPDiscThreshold encDiscCoNPWitness) encBool := by
  open Papers.arxiv_2312_13912 in
  apply allWithInput (encA := encUnary) (by fun_prop)
  apply allWithInput (encA := encUnary) (by fun_prop)
  let encZ := encPair (encPair (encPair encRMDPDiscThreshold encDiscCoNPWitness) encUnary) encUnary
  have hM : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.1.1.rmdp)
      encZ encRatRMDP := by fun_prop
  have hs : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.2)
      encZ encUnary := by fun_prop
  have ha : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.2)
      encZ encUnary := by fun_prop
  have hvs := computableInPolyTime_vertsAt (encIn := encZ) hM hs ha
  have hp := computableInPolyTime_rewardAt (encIn := encZ) hM hs ha
  have hk : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦
        (z.1.1.2.1.getD z.1.2 []).getD z.2 0) encZ encUnary :=
    listGetDWithInput (listGetDWithInput (by fun_prop) hs []) ha 0
  have hw := listGetDWithInput hvs hk []
  have hD := intBin_sum.comp hw
  have hU : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.1.2.2.2.1)
      encZ (encList encIntBin) := by fun_prop
  have ht : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.1.2.2.2.2)
      encZ encIntBin := by fun_prop
  have hγN : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.1.1.γNum)
      encZ encIntBin := by fun_prop
  have hγD : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦ z.1.1.1.γDen)
      encZ encIntBin := by fun_prop
  have hUs := listGetDWithInput hU hs 0
  have hnS := encRatRMDP_nStates_polyTime hM
  have hdotU := listDotProduct_polyTime hnS hw hU
  have hp1 := (fst encIntBin encIntBin).comp hp
  have hp2 := (snd encIntBin encIntBin).comp hp
  have hvslen := (ComputableInPolyTime.length (encList encIntBin)
    (encL := encList (encList encIntBin))).comp hvs
  have hc0 : ComputableInPolyTime
      (fun z : ((RMDPDiscThresholdInstance × RMDPDiscCoNPWitness) × ℕ) × ℕ ↦
        decide (((z.1.1.2.1.getD z.1.2 []).getD z.2 0) < (z.1.1.1.rmdp.vertsAt z.1.2 z.2).length))
      encZ encBool := by fun_prop
  exact bool_and' hc0 (intBin_le.comp
    ((intBin_add' (intBin_mul' ht (intBin_mul' (intBin_mul' hγD hD) hp1))
        (intBin_mul' (intBin_mul' hp2 hγN) hdotU)).prod
      (intBin_mul' (intBin_mul' (intBin_mul' hp2 hγD) hD) hUs)))

private lemma computableInPolyTime_rmdpDiscCoNPCheck :
    ComputableInPolyTime rmdpDiscCoNPCheck
      (encPair encRMDPDiscThreshold encDiscCoNPWitness) encBool := by
  have h : rmdpDiscCoNPCheck = fun x ↦
      (!x.1.rmdp.isValid || decide (x.1.γNum < 0) || decide (x.1.γDen ≤ x.1.γNum) ||
        decide (x.1.vDen ≤ 0)) ||
      (decide (0 < x.2.2.1) && decide (x.2.2.1 ≤ x.2.2.2.2) &&
       decide (x.2.2.2.1.length = x.1.rmdp.nStates) &&
       decide (x.1.vDen * x.2.2.2.1.getD x.1.rmdp.init 0 + x.2.2.1 * x.1.vDen ≤
         x.2.2.2.2 * x.1.vNum) &&
       (List.range x.1.rmdp.nStates).all fun s ↦
         (List.range x.1.rmdp.nActions).all fun a ↦
           let vs := x.1.rmdp.vertsAt s a
           let k := (x.2.1.getD s []).getD a 0
           let w := vs.getD k []
           let D := w.sum
           let p := x.1.rmdp.rewardAt s a
           decide (k < vs.length) &&
           decide (x.2.2.2.2 * (x.1.γDen * D * p.1) +
             p.2 * x.1.γNum * ListMatrix.dotProduct x.1.rmdp.nStates w x.2.2.2.1 ≤
             p.2 * x.1.γDen * D * x.2.2.2.1.getD s 0)) := rfl
  rw [h]
  open Papers.arxiv_2312_13912 in
  refine bool_or' (bool_or' (bool_or'
    (bool_or' (bool_not.comp (computableInPolyTime_ratRMDP_isValid.comp (by fun_prop)))
      (by fun_prop)) (by fun_prop)) (by fun_prop)) ?_
  refine bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_)
    computableInPolyTime_rmdpDiscCoNPCheck_loop
  · fun_prop
  · fun_prop
  · fun_prop
  · have hU0 : ComputableInPolyTime (fun x : RMDPDiscThresholdInstance × RMDPDiscCoNPWitness ↦
        x.2.2.2.1.getD x.1.rmdp.init 0)
        (encPair encRMDPDiscThreshold encDiscCoNPWitness) encIntBin :=
      listGetDWithInput (by fun_prop) (by fun_prop) 0
    exact intBin_le.comp
      ((intBin_add' (intBin_mul' (by fun_prop) hU0) (intBin_mul' (by fun_prop) (by fun_prop))).prod
        (intBin_mul' (by fun_prop) (by fun_prop)))

private theorem rmdpDiscCoNPCheck_sound (inst : RMDPDiscThresholdInstance) (w : RMDPDiscCoNPWitness)
    (h : rmdpDiscCoNPCheck (inst, w) = true) : inst ∈ rmdpDiscThresholdLangᶜ := by
  intro ⟨hM, hγ0, hγ1, hvDen, hval⟩
  let _ : Nonempty (Fin inst.rmdp.nActions) := ⟨⟨0, inst.rmdp.nActions_pos hM⟩⟩
  rcases w with ⟨πIdx, d, U, t⟩
  have hγDen : (0 : ℝ) < (inst.γDen : ℝ) := by exact_mod_cast (lt_of_le_of_lt hγ0 hγ1)
  have hγ0R : (0 : ℝ) ≤ (inst.γNum : ℝ) / inst.γDen := div_nonneg (by exact_mod_cast hγ0) hγDen.le
  have hγ1R : (inst.γNum : ℝ) / inst.γDen < 1 := (div_lt_one hγDen).mpr (by exact_mod_cast hγ1)
  simp only [rmdpDiscCoNPCheck, hM, Bool.not_true, show ¬ (inst.γNum < 0) by omega,
    show ¬ (inst.γDen ≤ inst.γNum) by omega, show ¬ (inst.vDen ≤ 0) by omega,
    decide_false, Bool.or_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hd, hdt⟩, _⟩, hthr⟩, hloop⟩ := h
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
  suffices hlt : rmdpOptValDisc (inst.rmdp.toPolytopicRMDP hM) ((inst.γNum : ℝ) / inst.γDen) <
      (inst.vNum : ℝ) / inst.vDen from not_lt.mpr hval hlt
  rw [rmdpOptValDisc_lt_iff_exists_bellman _ hγ0R hγ1R]
  let πF : ∀ (s : Fin inst.rmdp.nStates) (a : Fin inst.rmdp.nActions),
      {v : PMF (Fin inst.rmdp.nStates) // v ∈ (inst.rmdp.toPolytopicRMDP hM).vertices s a} :=
    fun s a ↦
      have hk := (hloop s.1 s.2 a.1 a.2).1
      have hw_mem : (inst.rmdp.vertsAt s.1 a.1).getD ((πIdx.getD s.1 []).getD a.1 0) [] ∈
          inst.rmdp.vertsAt s.1 a.1 := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hval_w := inst.rmdp.vertsAt_valid hM s a hw_mem
      ⟨ratWeightsToPMF inst.rmdp.nStates _ hval_w.1 hval_w.2.1 hval_w.2.2,
        (inst.rmdp.mem_vertices_toPolytopicRMDP hM s a _).mpr ⟨_, hw_mem, rfl⟩⟩
  refine ⟨πF, fun s ↦ (U.getD s.1 0 : ℝ) / d, (t : ℝ) / d,
    (one_le_div hdR).mpr (by exact_mod_cast hdt), ?_, fun s a ↦ ?_⟩
  · rw [RatPolytopicRMDP.init_toPolytopicRMDP, ← sub_nonneg]
    have hthrR : (inst.vDen : ℝ) * U.getD inst.rmdp.init 0 + d * inst.vDen ≤
        (t : ℝ) * inst.vNum := by exact_mod_cast hthr
    have hid : (t : ℝ) / d * ((inst.vNum : ℝ) / inst.vDen) -
        ((U.getD inst.rmdp.init 0 : ℝ) / d + 1) =
        ((t : ℝ) * inst.vNum - ((inst.vDen : ℝ) * U.getD inst.rmdp.init 0 + d * inst.vDen)) /
          ((d : ℝ) * inst.vDen) := by field_simp
    rw [hid]; exact div_nonneg (by linarith) (mul_pos hdR hvDenR).le
  · obtain ⟨hk, hstep⟩ := hloop s.1 s.2 a.1 a.2
    set wv := (inst.rmdp.vertsAt s.1 a.1).getD ((πIdx.getD s.1 []).getD a.1 0) []
    have hw_mem : wv ∈ inst.rmdp.vertsAt s.1 a.1 := by
      dsimp only [wv]; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hval_w := inst.rmdp.vertsAt_valid hM s a hw_mem
    have hDpos : (0 : ℝ) < (wv.sum : ℝ) := by exact_mod_cast hval_w.2.2
    have hrDenPos : (0 : ℝ) < ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) := by
      exact_mod_cast inst.rmdp.rewardAt_den_pos hM s a
    rw [dotProduct_eq_sum_fin] at hstep
    have hsum_U : ∑ s' : Fin inst.rmdp.nStates,
      pmfToReal (πF s a).1 s' * ((U.getD s'.1 0 : ℝ) / d) =
        ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * U.getD s'.1 0 : ℤ) : ℝ) /
          ((wv.sum : ℝ) * d) := by
      simp_rw [πF, pmfToReal_ratWeightsToPMF, div_mul_div_comm]
      rw [← Finset.sum_div]; push_cast; rfl
    rw [hsum_U, RatPolytopicRMDP.reward_toPolytopicRMDP, ← sub_nonneg]
    have hstepR : (t : ℝ) * ((inst.γDen : ℝ) * wv.sum * (inst.rmdp.rewardAt s.1 a.1).1) +
          ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * inst.γNum *
            ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * U.getD s'.1 0 : ℤ) : ℝ) ≤
        ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * inst.γDen * wv.sum * U.getD s.1 0 := by
      exact_mod_cast hstep
    have hid : (U.getD s.1 0 : ℝ) / d -
          ((t : ℝ) / d * ((inst.rmdp.rewardAt s.1 a.1).1 / (inst.rmdp.rewardAt s.1 a.1).2) +
            (inst.γNum : ℝ) / inst.γDen *
              (((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * U.getD s'.1 0 : ℤ) : ℝ) /
                ((wv.sum : ℝ) * d))) =
        (((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * inst.γDen * wv.sum * U.getD s.1 0 -
          ((t : ℝ) * ((inst.γDen : ℝ) * wv.sum * (inst.rmdp.rewardAt s.1 a.1).1) +
            ((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * inst.γNum *
              ((∑ s' : Fin inst.rmdp.nStates, wv.getD s'.1 0 * U.getD s'.1 0 : ℤ) : ℝ))) /
          (((inst.rmdp.rewardAt s.1 a.1).2 : ℝ) * inst.γDen * wv.sum * d) := by field_simp
    rw [hid]; exact div_nonneg (by linarith) (by positivity)

private theorem rmdpDiscCoNPCheck_complete (inst : RMDPDiscThresholdInstance)
    (hmem : inst ∈ rmdpDiscThresholdLangᶜ) :
    ∃ w : RMDPDiscCoNPWitness, rmdpDiscCoNPCheck (inst, w) = true ∧
      (encDiscCoNPWitness w).length ≤ conpWitnessPoly.eval (encRMDPDiscThreshold inst).length := by
  set M := inst.rmdp; set L := (encRMDPDiscThreshold inst).length
  by_cases hvalid : M.isValid = true ∧ 0 ≤ inst.γNum ∧ inst.γNum < inst.γDen ∧ 0 < inst.vDen
  · obtain ⟨hM, hγ0, hγ1, hvDen⟩ := hvalid
    set n := M.nStates; set m := M.nActions
    let _ : Nonempty (Fin m) := ⟨⟨0, M.nActions_pos hM⟩⟩
    have hγDen : (0 : ℝ) < (inst.γDen : ℝ) := by exact_mod_cast (lt_of_le_of_lt hγ0 hγ1)
    have hγ0R : (0 : ℝ) ≤ (inst.γNum : ℝ) / inst.γDen :=
      div_nonneg (by exact_mod_cast hγ0) hγDen.le
    have hγ1R : (inst.γNum : ℝ) / inst.γDen < 1 := (div_lt_one hγDen).mpr (by exact_mod_cast hγ1)
    have hlt : rmdpOptValDisc (M.toPolytopicRMDP hM) ((inst.γNum : ℝ) / inst.γDen) <
        (inst.vNum : ℝ) / inst.vDen := by
      by_contra hge; exact hmem ⟨hM, hγ0, hγ1, hvDen, not_lt.mp hge⟩
    rw [rmdpOptValDisc_lt_iff_exists_bellman _ hγ0R hγ1R] at hlt
    obtain ⟨π, U, t, ht1, hthr, hbell⟩ := hlt
    have hL_vNum : |inst.vNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_vNum_length_le inst)
    have hL_vDen : |inst.vDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_vDen_length_le inst)
    have hL_γNum : |inst.γNum| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_γNum_length_le inst)
    have hL_γDen : |inst.γDen| ≤ ((2 ^ L : ℕ) : ℤ) :=
      abs_le_two_pow_of_encIntBin_length (encRMDPDiscThreshold_γDen_length_le inst)
    obtain ⟨hnL, hmL, hentry⟩ := ratRMDP_entry_bounds hM (encRMDPDiscThreshold_rmdp_length_le inst)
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
    let A : Matrix (Unit ⊕ Unit ⊕ (Fin n × Fin m)) (Fin n ⊕ Unit) ℤ := Matrix.of fun i j ↦
      match i, j with
      | Sum.inl (), Sum.inr () => -1
      | Sum.inl (), Sum.inl _ => 0
      | Sum.inr (Sum.inl ()), Sum.inl s' => if s' = initF then inst.vDen else 0
      | Sum.inr (Sum.inl ()), Sum.inr () => -inst.vNum
      | Sum.inr (Sum.inr (s, a)), Sum.inl s' =>
        (M.rewardAt s.1 a.1).2 * inst.γNum * (wFn s a).getD s'.1 0 -
          (if s' = s then (M.rewardAt s.1 a.1).2 * inst.γDen * (wFn s a).sum else 0)
      | Sum.inr (Sum.inr (s, a)), Sum.inr () =>
        inst.γDen * (wFn s a).sum * (M.rewardAt s.1 a.1).1
    let b : Unit ⊕ Unit ⊕ (Fin n × Fin m) → ℤ
      | Sum.inl () => -1
      | Sum.inr (Sum.inl ()) => -inst.vDen
      | Sum.inr (Sum.inr _) => 0
    have hA_b : ∀ i j, |A i j| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
      rintro (⟨⟩ | ⟨⟩ | ⟨s, a⟩) (s' | ⟨⟩) <;> simp only [A, Matrix.of_apply]
      · exact abs_zero_le_two_pow_int _
      · rw [abs_neg, abs_one]; exact two_pow_mono_int (a := 0) (by omega)
      · split_ifs
        · exact hL_vDen.trans (two_pow_mono_int (by omega))
        · exact abs_zero_le_two_pow_int _
      · rw [abs_neg]; exact hL_vNum.trans (two_pow_mono_int (by omega))
      · obtain ⟨_, _, hr2, hw_b⟩ := hentry s a; obtain ⟨hx, hsum⟩ := hw_b _ (hwFn_mem s a)
        have hget := getD_abs_le (by positivity) hx s'.1
        have hm1 : |(M.rewardAt s.1 a.1).2 * inst.γNum * (wFn s a).getD s'.1 0| ≤
            ((2 ^ (4 * L) : ℕ) : ℤ) := by
          rw [abs_mul, abs_mul]
          calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
                mul_le_mul (mul_le_mul hr2 hL_γNum (abs_nonneg _) (by positivity))
                  hget (abs_nonneg _) (by positivity)
            _ = ((2 ^ (3 * L) : ℕ) : ℤ) := by
              rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
            _ ≤ _ := two_pow_mono_int (by omega)
        have hm2 : |(M.rewardAt s.1 a.1).2 * inst.γDen * (wFn s a).sum| ≤
            ((2 ^ (4 * L) : ℕ) : ℤ) := by
          rw [abs_mul, abs_mul]
          calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) :=
                mul_le_mul (mul_le_mul hr2 hL_γDen (abs_nonneg _) (by positivity))
                  hsum (abs_nonneg _) (by positivity)
            _ = ((2 ^ (4 * L) : ℕ) : ℤ) := by
              rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
        have ht2 : |(if s' = s then (M.rewardAt s.1 a.1).2 * inst.γDen * (wFn s a).sum else 0)| ≤
            ((2 ^ (4 * L) : ℕ) : ℤ) := by
              split_ifs <;> first | exact hm2 | exact abs_zero_le_two_pow_int _
        calc _ ≤ ((2 ^ (4 * L) : ℕ) : ℤ) + ((2 ^ (4 * L) : ℕ) : ℤ) :=
              (abs_sub _ _).trans (add_le_add hm1 ht2)
          _ = ((2 ^ (4 * L + 1) : ℕ) : ℤ) := two_pow_add_two_pow_int _
          _ ≤ _ := two_pow_mono_int (by omega)
      · obtain ⟨_, hr1, _, hw_b⟩ := hentry s a; obtain ⟨_, hsum⟩ := hw_b _ (hwFn_mem s a)
        rw [abs_mul, abs_mul]
        calc _ ≤ ((2 ^ L : ℕ) : ℤ) * ((2 ^ (2 * L) : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
              mul_le_mul (mul_le_mul hL_γDen hsum (abs_nonneg _) (by positivity))
                hr1 (abs_nonneg _) (by positivity)
          _ = ((2 ^ (4 * L) : ℕ) : ℤ) := by
            rw [two_pow_mul_two_pow_int, two_pow_mul_two_pow_int]; congr 2; omega
          _ ≤ _ := two_pow_mono_int (by omega)
    have hb_b : ∀ i, |b i| ≤ ((2 ^ (4 * L + 2) : ℕ) : ℤ) := by
      rintro (⟨⟩ | ⟨⟩ | _) <;> simp only [b]
      · rw [abs_neg, abs_one]; exact two_pow_mono_int (a := 0) (by omega)
      · rw [abs_neg]; exact hL_vDen.trans (two_pow_mono_int (by omega))
      · exact abs_zero_le_two_pow_int _
    have hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim U (fun _ ↦ t) ≤ fun i ↦ (b i : ℝ) := by
      rintro (⟨⟩ | ⟨⟩ | ⟨s, a⟩)
      · simp [mulVec, dotProduct, Fintype.sum_sum_type, A, b]; linarith
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply,
          A, b, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, apply_ite Int.cast, Int.cast_zero,
          Int.cast_neg, sum_ite_eq_mul]
        have hvDenR : (0 : ℝ) < (inst.vDen : ℝ) := by exact_mod_cast hvDen
        rw [RatPolytopicRMDP.init_toPolytopicRMDP] at hthr
        have hmul := mul_le_mul_of_nonneg_left hthr hvDenR.le
        have hrhs : (inst.vDen : ℝ) * (t * ((inst.vNum : ℝ) / inst.vDen)) = t * inst.vNum := by
          field_simp
        linarith
      · have hval := M.vertsAt_valid hM s a (hwFn_mem s a)
        have hDpos : (0 : ℝ) < ((wFn s a).sum : ℝ) := by exact_mod_cast hval.2.2
        have hrDenPos : (0 : ℝ) < ((M.rewardAt s.1 a.1).2 : ℝ) := by
          exact_mod_cast M.rewardAt_den_pos hM s a
        have hstep := hbell s a
        rw [hπ_eq s a, RatPolytopicRMDP.reward_toPolytopicRMDP] at hstep
        simp_rw [pmfToReal_ratWeightsToPMF, div_mul_eq_mul_div, ← Finset.sum_div] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity :
          0 ≤ ((M.rewardAt s.1 a.1).2 : ℝ) * inst.γDen * (wFn s a).sum)
        have hlhs : ((M.rewardAt s.1 a.1).2 : ℝ) * inst.γDen * (wFn s a).sum *
            (t * ((M.rewardAt s.1 a.1).1 / (M.rewardAt s.1 a.1).2) +
              (inst.γNum : ℝ) *
                ((∑ s' : Fin n, ((wFn s a).getD s'.1 0 : ℝ) * U s') / (wFn s a).sum) /
                  inst.γDen) =
            t * ((inst.γDen : ℝ) * (wFn s a).sum * (M.rewardAt s.1 a.1).1) +
              ((M.rewardAt s.1 a.1).2 : ℝ) * inst.γNum *
                ∑ s' : Fin n, ((wFn s a).getD s'.1 0 : ℝ) * U s' := by field_simp
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply,
          A, b, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Int.cast_sub, Int.cast_mul,
          apply_ite Int.cast, Int.cast_zero, sum_sub_ite_mul]
        have hfac : ∑ j : Fin n,
            ((M.rewardAt s.1 a.1).2 : ℝ) * inst.γNum * ((wFn s a).getD j.1 0 : ℝ) * U j =
            ((M.rewardAt s.1 a.1).2 : ℝ) * inst.γNum *
              ∑ j : Fin n, ((wFn s a).getD j.1 0 : ℝ) * U j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac]; linarith
    have hmCard : Fintype.card (Unit ⊕ Unit ⊕ (Fin n × Fin m)) ≤ 3 * L ^ 2 + 2 := by
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
      have : n * m ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnL hmL
      omega
    have hnCard : Fintype.card (Fin n ⊕ Unit) ≤ 2 * L + 1 := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    obtain ⟨d, p, hd, hAp, hdB, hpB⟩ :=
      exists_bounded_int_mulVec_le hmCard hnCard hA_b hb_b hAx
    let πL : List (List ℕ) := List.ofFn fun s : Fin n ↦ List.ofFn fun a : Fin m ↦ kFn s a
    let UL : List ℤ := List.ofFn fun s : Fin n ↦ p (Sum.inl s)
    let tI : ℤ := p (Sum.inr ())
    refine ⟨(πL, (d, (UL, tI))), ?_, ?_⟩
    · have hMi : inst.rmdp.isValid = true := hM
      simp only [rmdpDiscCoNPCheck, hMi, Bool.not_true, show ¬ (inst.γNum < 0) by omega,
        show ¬ (inst.γDen ≤ inst.γNum) by omega, show ¬ (inst.vDen ≤ 0) by omega,
        decide_false, Bool.or_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨⟨hd, ?_⟩, List.length_ofFn⟩, ?_⟩, ?_⟩
      · have h0 := hAp (Sum.inl ())
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
          zero_add] at h0
        dsimp only [tI]; linarith
      · have h1 := hAp (Sum.inr (Sum.inl ()))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, sum_ite_eq_mul] at h1
        have hU0 : UL.getD M.init 0 = p (Sum.inl initF) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact M.init_lt hM)]; simp [UL,
            initF]
        rw [hU0]; dsimp only [tI]; linarith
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
        have h1 := hAp (Sum.inr (Sum.inr (sF, aF)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, b,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sum_sub_ite_mul] at h1
        rw [dotProduct_eq_sum_fin]
        have hUs : UL.getD s 0 = p (Sum.inl sF) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hs)]; simp [UL, sF]
        have hdu : ∑ j : Fin n, (wFn sF aF).getD j.1 0 * UL.getD j.1 0 =
            ∑ j : Fin n, (wFn sF aF).getD j.1 0 * p (Sum.inl j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [List.getD_eq_getElem UL _ (by rw [List.length_ofFn]; exact j.2)]; simp [UL]
        rw [hUs, hdu]
        have hfac : ∑ j : Fin n,
            (M.rewardAt s a).2 * inst.γNum * (wFn sF aF).getD j.1 0 * p (Sum.inl j) =
            (M.rewardAt s a).2 * inst.γNum *
              ∑ j : Fin n, (wFn sF aF).getD j.1 0 * p (Sum.inl j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        change _ ≤ 0 at h1
        rw [hfac] at h1
        dsimp only [tI]
        exact ⟨hkFn_lt sF aF, by linarith⟩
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
      have hU_len : (encList encIntBin UL).length ≤ L * (2 * E + 5) := by
        refine (length_encList_intBin_le (E := E) fun z hz ↦ ?_).trans ?_
        · obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).1 hz; exact hpB _
        · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hnL
      simp only [encDiscCoNPWitness, length_encPair, conpWitnessPoly, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      have hE : (12 * L + 12) * (10 * L ^ 2 + 10) = E := rfl
      rw [hE]; omega
  · refine ⟨([], (0, ([], 0))), ?_, ?_⟩
    · simp only [rmdpDiscCoNPCheck, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      left
      by_cases hM : M.isValid = true
      · by_cases hγ0 : 0 ≤ inst.γNum
        · by_cases hγ1 : inst.γNum < inst.γDen
          · right; have : ¬ (0 < inst.vDen) := fun hv ↦ hvalid ⟨hM, hγ0, hγ1, hv⟩; omega
          · left; right; omega
        · left; left; right; omega
      · left; left; left; exact Bool.eq_false_iff.mpr hM
    · simp only [encDiscCoNPWitness, length_encPair, encList_nil, List.length_nil, length_encIntBin,
        Int.natAbs_zero, Nat.size_zero, conpWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
      omega

/-- **Discounted Corollary 2 (`NP ∩ coNP`)** (`arXiv:2312.13912`, Remark 1 & Appendix C,
`main.tex:373-376, 818-823`): deciding `rmdpOptValDisc M γ ≥ v` for rational `γ ∈ [0, 1)` and
`v ∈ ℚ` belongs to `NP ∩ coNP`. -/
theorem rmdpDiscThresholdLang_mem_NP_inter_coNP :
    rmdpDiscThresholdLang ∈ NP encRMDPDiscThreshold ∩ coNP encRMDPDiscThreshold :=
  ⟨mem_NP_of_check (.pair (.list .unary) (.pair .intBin (.list .intBin)))
      computableInPolyTime_rmdpDiscNPCheck rmdpDiscNPCheck_sound rmdpDiscNPCheck_complete,
   mem_NP_of_check (.pair (.list (.list .unary)) (.pair .intBin (.pair (.list .intBin) .intBin)))
      computableInPolyTime_rmdpDiscCoNPCheck rmdpDiscCoNPCheck_sound rmdpDiscCoNPCheck_complete⟩

end Corollary2Discounted

end Papers.arxiv_2312_13912
