module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03529.MatrixParams

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-Box Matrix Streaming SIS Collision-Avoidance Reduction (Section 4)

Reduces white-box low-rank SIS collisions under the joint random oracle `(H, ω)` (`MatOracle`) to
Lemma 2.5 (`lem_mat`) under Assumption 2.3 (`Assumption2_3`), using strict monotonicity of
`matSketchRows k` and PPT fair-bit sampling for `ω` (`whiteBox_no_lowRank_collision_gen`).
-/

open Filter Topology
open scoped NNReal ENNReal BigOperators Matrix
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

section WhiteBoxMatReduction

private theorem matStreamVec_eq_sum_map {n : ℕ} (s : List (TurnstileUpdate n)) (j : Fin n) :
    streamVec s j =
      ((s.map encodeTurnstileUpdate).map fun u ↦ if u.1 = j.val then u.2 else 0).sum := by
  induction s using List.reverseRecOn with
  | nil => simp [streamVec_nil]
  | append_singleton s u ih =>
    rw [streamVec_concat_apply, ih]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      encodeTurnstileUpdate_apply]
    congr 1
    by_cases h : j = u.idx
    · subst h; simp
    · have hv : u.idx.val ≠ j.val := fun hv ↦ h (Fin.ext hv.symm)
      simp [h, hv]

private theorem matLength_encList_le {α : Type} (enc : α ↪ List Bool) (B : ℕ) (l : List α)
    (hl : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hl a (by simp)
    have has := ih fun b hb ↦ hl b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem encList_turnstile_mat_length_le {n B β : ℕ}
    {s : List (TurnstileUpdate n)}
    (hn : n ≤ B) (hupd : ∀ u ∈ s, |u.delta| ≤ (β : ℤ)) :
    (encList (encPair encUnary encIntBin) (s.map encodeTurnstileUpdate)).length ≤
      s.length * (4 * B + 2 * (β + 4) + 12) + 2 := by
  have helem : ∀ p ∈ s.map encodeTurnstileUpdate,
      (encPair encUnary encIntBin p).length ≤ 2 * B + (β + 4) + 2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rw [encPair_apply, List.length_append, length_frame, encodeTurnstileUpdate_apply]
    have h1 : (encUnary u.idx.val).length ≤ B := by
      simp only [encUnary_apply, List.length_replicate]
      exact le_trans (Nat.le_of_lt u.idx.isLt) hn
    have h2 : (encIntBin u.delta).length ≤ β + 4 := by
      have habs : u.delta.natAbs ≤ β :=
        Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hupd u hu)
      have hsz : u.delta.natAbs.size ≤ u.delta.natAbs := Nat.size_le_self _
      have hlen : (encIntBin u.delta).length = u.delta.natAbs.size + 1 := by
        simp [encIntBin, encNat_apply, Nat.size_eq_bits_len]
      omega
    dsimp only; omega
  have hle := matLength_encList_le (encPair encUnary encIntBin) (2 * B + (β + 4) + 2)
    (s.map encodeTurnstileUpdate) helem
  rw [List.length_map] at hle
  calc _ ≤ s.length * (2 * (2 * B + (β + 4) + 2) + 2) := hle
    _ ≤ s.length * (4 * B + 2 * (β + 4) + 12) + 2 := by
        have : 2 * (2 * B + (β + 4) + 2) + 2 ≤ 4 * B + 2 * (β + 4) + 12 := by omega
        exact (Nat.mul_le_mul_left s.length this).trans (Nat.le_add_right _ 2)

private theorem matCast_collision_witness {r m n q β k : ℕ} (hmn : m = n)
    (h2β : 2 * β < q)
    (H_full : Matrix (Fin r) (Fin (m * m)) (ZMod q))
    (H_n : Matrix (Fin r) (Fin (n * n)) (ZMod q))
    (hH_eq : ∀ (row : Fin r) (col : Fin (n * n)),
      H_n row col = H_full row (Fin.cast (by subst hmn; rfl) col))
    {X : Matrix (Fin n) (Fin n) ℤ} (hXb : MatInEntryBound β X)
    {X_cast : Matrix (Fin m) (Fin m) ℤ}
    (hX_eq : ∀ j : Fin (m * m), matToVec X_cast j = matToVec X (Fin.cast (by subst hmn; rfl) j))
    (hcol : HasLowRankCollision H_n β k X) :
    ∃ Y' : Matrix (Fin m) (Fin m) ℤ,
      MatInEntryBound β Y' ∧ matRank Y' ≤ k ∧
      (Int.cast ∘ matToVec X_cast : Fin (m * m) → ZMod q) ≠ Int.cast ∘ matToVec Y' ∧
      ajtaiHash H_full (matToVec X_cast) = ajtaiHash H_full (matToVec Y') := by
  subst hmn
  have hH : H_n = H_full := by ext row col; exact hH_eq row col
  have hXc : X_cast = X := matToVec_injective (funext hX_eq)
  subst hH; subst hXc
  obtain ⟨Y, hYb, hYr, hYne, hYhash⟩ := hcol
  refine ⟨Y, hYb, hYr, ?_, hYhash⟩
  intro hmod
  exact hYne (matToVec_injective ((intCast_eq_iff_of_two_mul_lt h2β
    (matInEntryBound_iff_matToVec.mp hXb) (matInEntryBound_iff_matToVec.mp hYb)).mp hmod).symm)

private theorem sigma_matOracle_eq {k β_in : ℕ → ℕ} {m n : ℕ} (hmn : m = n)
    (H_full : Matrix (Fin (matSketchRows k n)) (Fin (m * m))
      (ZMod ((matSISParams k β_in).q (matSketchRows k n))))
    (hrm : matSketchRows k m = matSketchRows k n)
    (w_bits : List Bool) :
    (⟨m, (fun row col ↦
      ZMod.castHom (dvd_of_eq (congrArg (matSISParams k β_in).q hrm))
        (ZMod ((matSISParams k β_in).q (matSketchRows k m)))
        (H_full (Fin.cast hrm row) col),
      decodeBernoulliBits (matRIPRows k m) m w_bits)⟩ : Σ d : ℕ, MatOracle k β_in d) =
    ⟨n, (fun row col ↦ H_full row (Fin.cast (by subst hmn; rfl) col),
      decodeBernoulliBits (matRIPRows k n) n w_bits)⟩ := by
  subst hmn
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  ext row col
  simp [ZMod.castHom_apply]

private def matMaxLenCap (k maxLen : ℕ → ℕ) (κ : ℕ) : ℕ :=
  if matSketchRows k (matInvDim k κ) = κ then maxLen (matInvDim k κ) else 0

private def matBernLen (k : ℕ → ℕ) (κ : ℕ) : ℕ :=
  if matSketchRows k (matInvDim k κ) = κ then
    matRIPRows k (matInvDim k κ) * (matInvDim k κ * matInvDim k κ)
  else 0

private def matPrepare (k β_in : ℕ → ℕ)
    (ctx : (matSISParams k β_in).Input × (ℕ × List Bool)) : Σ n : ℕ, MatOracle k β_in n :=
  let κ := ctx.1.secParam
  let n := matInvDim k κ
  if h : matSketchRows k n = κ then
    ⟨n, (fun row col ↦
      ZMod.castHom (dvd_of_eq (congrArg (matSISParams k β_in).q h))
        (ZMod ((matSISParams k β_in).q (matSketchRows k n)))
        (ctx.1.matrix (Fin.cast h row) col),
      decodeBernoulliBits (matRIPRows k n) n ctx.2.2)⟩
  else
    ⟨0, (0, fun _ p ↦ Fin.elim0 p.1)⟩

private def matPostList (k β_in maxLen : ℕ → ℕ)
    (inp : ((matSISParams k β_in).Input × (ℕ × List Bool)) × List (ℕ × ℤ)) : List ℤ :=
  let κ := inp.1.1.secParam
  let n := matInvDim k κ
  let round_idx := inp.1.2.1
  let sList := inp.2
  if matSketchRows k n = κ ∧ round_idx < maxLen n then
    let pref := (List.range (min (round_idx + 1) sList.length)).map fun t ↦ sList.getD t (0, 0)
    let xVec := (List.range (n * n)).map fun j ↦
      (pref.map fun u ↦ if u.1 = j then u.2 else 0).sum
    if xVec.all fun v ↦ decide (-(β_in n : ℤ) ≤ v ∧ v ≤ (β_in n : ℤ)) then
      xVec
    else List.replicate (n * n) 0
  else List.replicate (n * n) 0

private noncomputable def matGenP (k β_in maxLen : ℕ → ℕ)
    (streamGen : (n : ℕ) → MatOracle k β_in n → ProbComp (List (TurnstileUpdate (n * n))))
    (κ : ℕ)
    (H_full : Matrix (Fin ((matSISParams k β_in).n κ)) (Fin ((matSISParams k β_in).m κ))
      (ZMod ((matSISParams k β_in).q κ))) :
    ProbComp (Matrix (Fin (matInvDim k κ)) (Fin (matInvDim k κ)) ℤ) := do
  let round_idx ← ProbComp.sampleDyadicIndex (matMaxLenCap k maxLen κ)
  let w_bits ← BitString.sampleList (matBernLen k κ)
  let p := matPrepare k β_in (⟨κ, H_full⟩, (round_idx, w_bits))
  let s ← streamGen p.1 p.2
  let xList := matPostList k β_in maxLen
    ((⟨κ, H_full⟩, (round_idx, w_bits)), s.map encodeTurnstileUpdate)
  return vecToMat fun j : Fin (matInvDim k κ * matInvDim k κ) ↦ xList.getD j.val 0

private theorem matPostList_len (k β_in maxLen : ℕ → ℕ)
    (inp : ((matSISParams k β_in).Input × (ℕ × List Bool)) × List (ℕ × ℤ)) :
    (matPostList k β_in maxLen inp).length = (matSISParams k β_in).m inp.1.1.secParam := by
  dsimp only [matPostList]
  rw [matSISParams_m]
  split_ifs <;> simp

private theorem matPostList_bound (k β_in maxLen : ℕ → ℕ)
    (inp : ((matSISParams k β_in).Input × (ℕ × List Bool)) × List (ℕ × ℤ))
    (idx : Fin ((matSISParams k β_in).m inp.1.1.secParam)) :
    |(matPostList k β_in maxLen inp).getD idx.val 0| ≤
      (matInvBeta k β_in inp.1.1.secParam : ℤ) := by
  dsimp only [matPostList]
  let n := matInvDim k inp.1.1.secParam
  let xVec : List ℤ := (List.range (n * n)).map fun j ↦
    (((List.range (min (inp.1.2.1 + 1) inp.2.length)).map
        fun t ↦ inp.2.getD t (0, 0)).map
      fun u ↦ if u.1 = j then u.2 else 0).sum
  change |(if matSketchRows k n = inp.1.1.secParam ∧ inp.1.2.1 < maxLen n then
      if xVec.all fun v ↦ decide (-(β_in n : ℤ) ≤ v ∧ v ≤ (β_in n : ℤ)) then
        xVec
      else List.replicate (n * n) 0
    else List.replicate (n * n) 0).getD idx.val 0| ≤ (matInvBeta k β_in inp.1.1.secParam : ℤ)
  have hrep : ∀ l : ℕ, |((List.replicate l (0 : ℤ)).getD idx.val 0)| ≤
      (matInvBeta k β_in inp.1.1.secParam : ℤ) := fun l ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  split_ifs with hcond hall
  · have hj_lt : idx.val < xVec.length := by
      have h1 : idx.val < n * n := idx.isLt
      simp [xVec, h1]
    have hmem : xVec.getD idx.val 0 ∈ xVec := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      exact List.getElem_mem hj_lt
    have hv := List.all_eq_true.mp hall _ hmem
    simp only [decide_eq_true_eq] at hv
    have hβeq : matInvBeta k β_in inp.1.1.secParam = β_in n := matInvBeta_of_hit hcond.1
    rw [hβeq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hrep _
  · exact hrep _

private theorem matGenP_bound {k β_in maxLen : ℕ → ℕ}
    (streamGen : (n : ℕ) → MatOracle k β_in n → ProbComp (List (TurnstileUpdate (n * n))))
    (κ : ℕ)
    (H_full : Matrix (Fin ((matSISParams k β_in).n κ)) (Fin ((matSISParams k β_in).m κ))
      (ZMod ((matSISParams k β_in).q κ)))
    (X : Matrix (Fin (matInvDim k κ)) (Fin (matInvDim k κ)) ℤ)
    (hX : X ∈ (ProbComp.eval (matGenP k β_in maxLen streamGen κ H_full)).support) :
    MatInEntryBound (matInvBeta k β_in κ) X := by
  simp only [matGenP, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hX
  rcases hX with ⟨round_idx, _, w_bits, _, s, _, rfl⟩
  rw [matInEntryBound_iff_matToVec, matToVec_vecToMat]
  intro j
  exact matPostList_bound k β_in maxLen
    ((⟨κ, H_full⟩, (round_idx, w_bits)), s.map encodeTurnstileUpdate) j

private theorem computableInPolyTime_matPostList {k β_in maxLen : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hmaxLen_comp : ComputableInPolyTime maxLen encUnary encUnary) :
    ComputableInPolyTime (matPostList k β_in maxLen)
      (encPair (encPair (matSISParams k β_in).encInput (encPair encUnary encBits))
        (encList (encPair encUnary encIntBin)))
      (encList encIntBin) := by
  let P := matSISParams k β_in
  let encCtx := encPair P.encInput (encPair encUnary encBits)
  let encPost := encPair encCtx (encList (encPair encUnary encIntBin))
  have hr_comp := computableInPolyTime_matSketchRows hk_comp
  have hd_comp := computableInPolyTime_matInvDim hk_comp
  have hPm_comp : ComputableInPolyTime P.m encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hd_comp hd_comp
  have hp := ComputableInPolyTime.id' (encIn := encPost)
  have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'.fst'
  have hn := hd_comp.comp hsec
  have hm := hPm_comp.comp hsec
  have hround := hp.fst'.snd'.fst'
  have hsList := hp.snd'
  have hzero := ComputableInPolyTime.replicate hm
    (ComputableInPolyTime.const (encOut := encIntBin) (0 : ℤ))
  have hc1 := ComputableInPolyTime.unary_eq' (hr_comp.comp hn) hsec
  have hc2 := ComputableInPolyTime.unary_lt' hround (hmaxLen_comp.comp hn)
  have hcond := ComputableInPolyTime.bool_and' hc1 hc2
  have hprefLen := ComputableInPolyTime.unary_min.comp
    ((ComputableInPolyTime.unary_add' hround (ComputableInPolyTime.const 1)).prod
      ((ComputableInPolyTime.length_list (encPair encUnary encIntBin)).comp hsList))
  let getEntry : ((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) → ℕ → ℕ × ℤ := fun a t ↦
    a.2.getD t (0, 0)
  have hgetEntry : ComputableInPolyTime
      (fun b : (((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) × ℕ) ↦ getEntry b.1 b.2)
      (encPair encPost encUnary) (encPair encUnary encIntBin) := by
    have hb := ComputableInPolyTime.id' (encIn := encPair encPost encUnary)
    exact ComputableInPolyTime.listGetDWithInput (hsList.comp hb.fst') hb.snd' (0, 0)
  have hpref := ComputableInPolyTime.mapWithInput (f := getEntry)
    (ComputableInPolyTime.range.comp hprefLen) hgetEntry
  let coordFn : ((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) → ℕ → ℤ := fun a j ↦
    let pref := (List.range (min (a.1.2.1 + 1) a.2.length)).map fun t ↦ a.2.getD t (0, 0)
    (pref.map fun u ↦ if u.1 = j then u.2 else 0).sum
  have hcoord : ComputableInPolyTime
      (fun b : (((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) × ℕ) ↦ coordFn b.1 b.2)
      (encPair encPost encUnary) encIntBin := by
    let encB := encPair encPost encUnary
    have hb := ComputableInPolyTime.id' (encIn := encB)
    have hterm : ComputableInPolyTime
        (fun c : ((((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) × ℕ) × (ℕ × ℤ)) ↦
          if c.2.1 = c.1.2 then c.2.2 else 0)
        (encPair encB (encPair encUnary encIntBin)) encIntBin := by
      have hc := ComputableInPolyTime.id' (encIn := encPair encB (encPair encUnary encIntBin))
      have heq := ComputableInPolyTime.unary_eq' hc.snd'.fst' (hb.snd'.comp hc.fst')
      exact (heq.ite_decide hc.snd'.snd' (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq
        fun _ ↦ rfl
    have hmapped := ComputableInPolyTime.mapWithInput
      (f := fun (b : ((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) × ℕ) (u : ℕ × ℤ) ↦
        if u.1 = b.2 then u.2 else 0)
      (hpref.comp hb.fst') hterm
    exact (ComputableInPolyTime.intBin_sum.comp hmapped).of_enc_eq fun _ ↦ rfl
  have hxVec := ComputableInPolyTime.mapWithInput (f := coordFn)
    (ComputableInPolyTime.range.comp hm) hcoord
  let boundTest : ((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) → ℤ → Bool := fun a v ↦
    decide (-(β_in (matInvDim k a.1.1.secParam) : ℤ) ≤ v ∧
      v ≤ (β_in (matInvDim k a.1.1.secParam) : ℤ))
  have hboundTest : ComputableInPolyTime
      (fun b : (((P.Input × (ℕ × List Bool)) × List (ℕ × ℤ)) × ℤ) ↦ boundTest b.1 b.2)
      (encPair encPost encIntBin) encBool := by
    have hb := ComputableInPolyTime.id' (encIn := encPair encPost encIntBin)
    have hβz := ComputableInPolyTime.intBin_natCast_unary.comp (hβ_in_comp.comp (hn.comp hb.fst'))
    have hneg := ComputableInPolyTime.intBin_neg.comp hβz
    have h1 := ComputableInPolyTime.intBin_le' hneg hb.snd'
    have h2 := ComputableInPolyTime.intBin_le' hb.snd' hβz
    exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun _ ↦ by
      simp [boundTest]
  have hall := ComputableInPolyTime.allWithInput (test := boundTest) hxVec hboundTest
  have hinner := ComputableInPolyTime.ite hall hxVec hzero
  refine (ComputableInPolyTime.ite hcond hinner hzero).of_enc_eq fun inp ↦ ?_
  congr 1
  dsimp only [matPostList, coordFn, getEntry, boundTest, Function.comp_apply]
  by_cases h1 : matSketchRows k (matInvDim k inp.1.1.secParam) = inp.1.1.secParam ∧
      inp.1.2.1 < maxLen (matInvDim k inp.1.1.secParam)
  · simp only [h1, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  · have hb0 : (decide (matSketchRows k (matInvDim k inp.1.1.secParam) = inp.1.1.secParam) &&
        decide (inp.1.2.1 < maxLen (matInvDim k inp.1.1.secParam))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases ha : matSketchRows k (matInvDim k inp.1.1.secParam) = inp.1.1.secParam
      · exact Or.inr fun hb ↦ h1 ⟨ha, hb⟩
      · exact Or.inl ha
    simp only [h1, hb0, Bool.false_eq_true, ↓reduceIte, P, matSISParams_m]

private theorem matPrepare_valid_comp {k β_in : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime
      (fun c : { ctx : (matSISParams k β_in).Input × (ℕ × List Bool) //
          ctx.2.2.length = matBernLen k ctx.1.secParam } ↦ matPrepare k β_in c.1)
      (Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩
        (encPair (matSISParams k β_in).encInput (encPair encUnary encBits)))
      (encMatOracle k β_in) := by
  let P := matSISParams k β_in
  let encCtx := encPair P.encInput (encPair encUnary encBits)
  let ValidCtx :=
    { ctx : P.Input × (ℕ × List Bool) // ctx.2.2.length = matBernLen k ctx.1.secParam }
  let encValidCtx : ValidCtx ↪ List Bool :=
    Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encCtx
  have hr_comp := computableInPolyTime_matSketchRows hk_comp
  have hd_comp := computableInPolyTime_matInvDim hk_comp
  have hmatBits : ComputableInPolyTime (fun x : P.Input ↦ SIS.encodeMatrix x.matrix)
      P.encInput encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.of_eq
        (f := fun x : P.Input ↦ (x.secParam, SIS.encodeMatrix x.matrix))
        (encIn := P.encInput) (encOut := encPair encUnary encBits) fun x ↦ by
          simp [SISParams.encInput, SISParams.Input.words, encPair, encBits])
  let prepareBits : P.Input × (ℕ × List Bool) → List Bool := fun ctx ↦
    if matSketchRows k (matInvDim k ctx.1.secParam) = ctx.1.secParam then
      encPair encUnary (encPair encBits encBits)
        (matInvDim k ctx.1.secParam, (SIS.encodeMatrix ctx.1.matrix, ctx.2.2))
    else encMatOracle k β_in ⟨0, (0, fun _ p ↦ Fin.elim0 p.1)⟩
  have hprepBits : ComputableInPolyTime prepareBits encCtx encBits := by
    have hc := ComputableInPolyTime.id' (encIn := encCtx)
    have hsec := SISParams.computableInPolyTime_secParam.comp hc.fst'
    have hn := hd_comp.comp hsec
    have hcond := ComputableInPolyTime.unary_eq' (hr_comp.comp hn) hsec
    have hgood := (ComputableInPolyTime.of_eq
      (f := fun p ↦ encPair encUnary (encPair encBits encBits) p)
      (encIn := encPair encUnary (encPair encBits encBits)) (encOut := encBits)
      (fun _ ↦ rfl)).comp (hn.prod ((hmatBits.comp hc.fst').prod hc.snd'.snd'))
    have hdef := ComputableInPolyTime.const (encIn := encCtx) (encOut := encBits)
      (encMatOracle k β_in ⟨0, (0, fun _ p ↦ Fin.elim0 p.1)⟩)
    exact (hcond.ite_decide hgood hdef).of_enc_eq fun _ ↦ rfl
  have hcomp := hprepBits.comp
    (ComputableInPolyTime.of_eq (f := (Subtype.val : ValidCtx → P.Input × (ℕ × List Bool)))
      (encIn := encValidCtx) (encOut := encCtx) fun _ ↦ rfl)
  refine hcomp.of_enc_eq fun c ↦ ?_
  dsimp only [Function.comp_apply, encBits, Function.Embedding.refl_apply, prepareBits, matPrepare]
  symm
  by_cases h : matSketchRows k (matInvDim k c.1.1.secParam) = c.1.1.secParam
  · rw [ite_eq_left h, dite_eq_left h, encMatOracle_apply]
    refine congrArg (encPair encUnary (encPair encBits encBits)) (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [SIS.encodeMatrix]
      congr 1
      apply List.ext_getElem (by simp [P, matSISParams_n, h])
      intro i _ _; simp only [List.getElem_ofFn]
      apply List.ext_getElem (by simp [P, matSISParams_m])
      intro j _ _; simp only [List.getElem_ofFn]
      have hcast_val : ∀ {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) (z : ZMod b),
          (ZMod.castHom (dvd_of_eq hab) (ZMod a) z).val = z.val := fun hab z ↦ by subst hab; simp
      exact (hcast_val (congrArg P.q h) _).symm
    · exact (encodeBernoulliBits_decodeBernoulliBits (by simpa [matBernLen, h] using c.2)).symm
  · rw [ite_eq_right h, dite_eq_right h]; rfl

private theorem matSISInput_length_le (P : SISParams) (x : P.Input) :
    (P.encInput x).length ≤
      2 * x.secParam + 2 + P.n x.secParam *
        (2 * (P.m x.secParam * (2 * (P.q x.secParam + 1) + 2)) + 2) + 4 := by
  have hrow_len : ∀ i : Fin (P.n x.secParam),
      (encList encNat (List.ofFn fun j ↦ (x.matrix i j).val)).length ≤
        P.m x.secParam * (2 * (P.q x.secParam + 1) + 2) := fun i ↦ by
    simpa only [List.length_ofFn] using
      matLength_encList_le encNat (P.q x.secParam + 1) (List.ofFn fun j ↦ (x.matrix i j).val)
        fun v hv ↦ by
          rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
          have hlt : (x.matrix i j).val < P.q x.secParam := ZMod.val_lt _
          have hsz := Nat.size_le_self (x.matrix i j).val
          simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢; omega
  have hmat_len : (SIS.encodeMatrix x.matrix).length ≤
      P.n x.secParam * (2 * (P.m x.secParam * (2 * (P.q x.secParam + 1) + 2)) + 2) := by
    unfold SIS.encodeMatrix
    simpa only [List.length_ofFn] using
      matLength_encList_le (encList encNat) (P.m x.secParam * (2 * (P.q x.secParam + 1) + 2))
        (List.ofFn fun i ↦ List.ofFn fun j ↦ (x.matrix i j).val) fun row hr ↦ by
          rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact hrow_len i
  rw [SISParams.encInput_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate]
  omega

/-- Subexponential time bound for `matGenP`, factored out for modular kernel verification. -/
private theorem matGenP_computesInTime
    {k β_in maxLen : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hmaxLen_poly : PolynomiallyBounded maxLen)
    (hmaxLen_comp : ComputableInPolyTime maxLen encUnary encUnary)
    (streamGen : (n : ℕ) → MatOracle k β_in n → ProbComp (List (TurnstileUpdate (n * n))))
    (hGen_supp : ∀ n O s, s ∈ (ProbComp.eval (streamGen n O)).support →
      s.length ≤ maxLen n ∧ ∀ u ∈ s, |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : IsLittleOOf t_adv (fun n ↦ 2 ^ (matSketchRows k n)))
    (hGen_time : ComputesInTimeOn (encMatOracle k β_in)
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$> streamGen p.1 p.2)) :
    ∃ t_gen : ℕ → ℕ, IsSubexpStep t_gen ∧
      ComputesInTimeOn (matSISParams k β_in).encInput encBits (fun x ↦ t_gen x.secParam)
        (fun x ↦ (fun X ↦ SIS.encodeVec (m := (matSISParams k β_in).m x.secParam)
          (fun idx ↦ matToVec X (Fin.cast rfl idx))) <$>
            matGenP k β_in maxLen streamGen x.secParam x.matrix) := by
  let P := matSISParams k β_in
  let r := matSketchRows k
  let d := matInvDim k
  let βInv := matInvBeta k β_in
  have hP := isPolySISParams_matSISParams (k := k) hβ_in_poly
  have hr_comp := computableInPolyTime_matSketchRows hk_comp
  have hd_comp := computableInPolyTime_matInvDim hk_comp
  have hβInv_poly := polynomiallyBounded_matInvBeta (k := k) hβ_in_poly
  have hPm_comp : ComputableInPolyTime P.m encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hd_comp hd_comp
  have hmaxLenCap_comp : ComputableInPolyTime (matMaxLenCap k maxLen) encUnary encUnary :=
    ((ComputableInPolyTime.unary_eq' (hr_comp.comp hd_comp)
      (ComputableInPolyTime.id' (encIn := encUnary))).ite_decide
      (hmaxLen_comp.comp hd_comp) (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦ rfl
  have hmaxLenCap_poly : PolynomiallyBounded (matMaxLenCap k maxLen) := by
    obtain ⟨C, e, hC⟩ := polynomiallyBounded_iff_le.mp hmaxLen_poly
    refine polynomiallyBounded_iff_le.mpr ⟨C, e, fun κ ↦ ?_⟩
    dsimp only [matMaxLenCap]; split_ifs
    · have hdm : d κ ≤ κ := matInvDim_le k κ
      exact (hC (d κ)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) e))
    · exact Nat.zero_le _
  have hbernLen_comp : ComputableInPolyTime (matBernLen k) encUnary encUnary :=
    ((ComputableInPolyTime.unary_eq' (hr_comp.comp hd_comp)
      (ComputableInPolyTime.id' (encIn := encUnary))).ite_decide
      (ComputableInPolyTime.unary_mul' ((computableInPolyTime_matRIPRows hk_comp).comp hd_comp)
        hPm_comp) (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦ rfl
  have hbernLen_poly : PolynomiallyBounded (matBernLen k) := by
    have hrip_poly : PolynomiallyBounded (fun κ ↦ matRIPRows k (d κ)) :=
      polynomiallyBounded_of_le
        ((PolynomiallyBounded.const bernoulliRIPConst).mul
          ((((PolynomiallyBounded.const 5).mul PolynomiallyBounded.id).mul
            (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 1))).add
            (PolynomiallyBounded.id.add (.const 1))))
        fun κ ↦ by
          rw [matRIPRows_eq_mul]
          refine Nat.mul_le_mul_left _ ?_
          have hdm : d κ ≤ κ := matInvDim_le k κ
          have hmin : min (5 * k (d κ)) (d κ) ≤ 5 * κ :=
            (min_le_right _ _).trans (by omega)
          have h2 : 2 * d κ + 1 ≤ 2 * κ + 1 := by omega
          have h3 := Nat.mul_le_mul hmin h2
          omega
    exact polynomiallyBounded_of_le (hrip_poly.mul hP.m_poly) fun κ ↦ by
      dsimp only [matBernLen]; split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
  let encCtx := encPair P.encInput (encPair encUnary encBits)
  let step1 : P.Input → ProbComp (P.Input × (ℕ × List Bool)) := fun x ↦ do
    let round_idx ← ProbComp.sampleDyadicIndex (matMaxLenCap k maxLen x.secParam)
    let w_bits ← BitString.sampleList (matBernLen k x.secParam)
    return (x, (round_idx, w_bits))
  have hstep1_ppt : IsPPTOn P.encInput encCtx step1 := by
    have hr_ppt : IsPPTOn P.encInput encUnary
        (fun x ↦ ProbComp.sampleDyadicIndex (matMaxLenCap k maxLen x.secParam)) :=
      isPPTOn_sampleDyadicIndex (hmaxLenCap_comp.comp SISParams.computableInPolyTime_secParam)
    have hw_ppt : IsPPTOn (encPair P.encInput encUnary) encBits
        (fun a : P.Input × ℕ ↦ BitString.sampleList (matBernLen k a.1.secParam)) :=
      ComputableInPolyTime.sampleList (hbernLen_comp.comp
        (SISParams.computableInPolyTime_secParam.comp (ComputableInPolyTime.fst _ _)))
    have hreassoc : ComputableInPolyTime
        (fun a : (P.Input × ℕ) × List Bool ↦ (a.1.1, (a.1.2, a.2)))
        (encPair (encPair P.encInput encUnary) encBits) encCtx := by
      have ha := ComputableInPolyTime.id'
        (encIn := encPair (encPair P.encInput encUnary) encBits)
      exact ha.fst'.fst'.prod (ha.fst'.snd'.prod ha.snd')
    refine ((hr_ppt.keep_input.bind hw_ppt.keep_input).map hreassoc).congr fun x ↦ ?_
    simp [step1]
  obtain ⟨t1, ht1_poly, ht1_comp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hstep1_ppt
  let B_in : ℕ → ℕ := fun κ ↦
    2 * κ + 2 + P.n κ * (2 * (P.m κ * (2 * (P.q κ + 1) + 2)) + 2) + 4
  have hB_in_poly : PolynomiallyBounded B_in := by
    have hq1 := ((PolynomiallyBounded.const 2).mul (hP.q_poly.add (.const 1))).add (.const 2)
    have hrow := ((PolynomiallyBounded.const 2).mul (hP.m_poly.mul hq1)).add (.const 2)
    exact ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 2)).add
      (PolynomiallyBounded.id.mul hrow)).add (.const 4)
  have hB_in : ∀ x : P.Input, (P.encInput x).length ≤ B_in x.secParam := matSISInput_length_le P
  let ValidCtx : Type :=
    { ctx : P.Input × (ℕ × List Bool) // ctx.2.2.length = matBernLen k ctx.1.secParam }
  let encValidCtx : ValidCtx ↪ List Bool :=
    Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encCtx
  obtain ⟨Tprep, _, hTprep, _, hprepO⟩ :=
    (matPrepare_valid_comp (β_in := β_in) hk_comp).exists_computableInO
  obtain ⟨c_prep, hprep_ts, _⟩ := hprepO
  obtain ⟨ck, dk, hstep2_keep⟩ := computesInTimeOn_keep_input (hGen_time.preprocess hprep_ts)
  have hpost_valid : ComputableInPolyTime
      (fun a : ValidCtx × List (ℕ × ℤ) ↦ matPostList k β_in maxLen (a.1.1, a.2))
      (encPair encValidCtx (encList (encPair encUnary encIntBin))) (encList encIntBin) :=
    (computableInPolyTime_matPostList hk_comp hβ_in_comp hmaxLen_comp).comp
      (ComputableInPolyTime.of_eq fun _ ↦ rfl)
  obtain ⟨Tpost, _, hTpost, _, hpostO⟩ := hpost_valid.exists_computableInO
  obtain ⟨c_post, hpost_ts, _⟩ := hpostO
  let B_ctx : ℕ → ℕ := fun κ ↦
    2 * B_in κ + 2 + 2 * (2 * (matMaxLenCap k maxLen κ + 1)) + 2 + matBernLen k κ
  have hB_ctx_poly : PolynomiallyBounded B_ctx :=
    (((((PolynomiallyBounded.const 2).mul hB_in_poly).add (.const 2)).add
      ((PolynomiallyBounded.const 2).mul
        ((PolynomiallyBounded.const 2).mul (hmaxLenCap_poly.add (.const 1))))).add (.const 2)).add
      hbernLen_poly
  have hctx_len : ∀ (c : ValidCtx),
      c.1.2.1 < dyadicSize (matMaxLenCap k maxLen c.1.1.secParam) →
      (encValidCtx c).length ≤ B_ctx c.1.1.secParam := by
    intro c hr_lt
    simp only [encValidCtx, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      encCtx, encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, encBits, Function.Embedding.refl_apply]
    have h1 := hB_in c.1.1
    have h2 : c.1.2.1 ≤ 2 * (matMaxLenCap k maxLen c.1.1.secParam + 1) :=
      le_trans (Nat.le_of_lt hr_lt) (dyadicSize_le _)
    have h3 : c.1.2.2.length = matBernLen k c.1.1.secParam := c.2
    dsimp only [B_ctx]; omega
  let B_str : ℕ → ℕ := fun κ ↦
    matMaxLenCap k maxLen κ * (4 * P.m κ + 2 * (βInv κ + 4) + 12) + 2 +
      (maxLen 0 * (2 * (β_in 0 + 4) + 12) + 2)
  have hB_str_poly : PolynomiallyBounded B_str :=
    ((hmaxLenCap_poly.mul
      ((((PolynomiallyBounded.const 4).mul hP.m_poly).add
        ((PolynomiallyBounded.const 2).mul (hβInv_poly.add (.const 4)))).add (.const 12))).add
      (.const 2)).add (.const _)
  let B_post : ℕ → ℕ := fun κ ↦ 2 * B_ctx κ + 2 + B_str κ
  have hB_post_poly : PolynomiallyBounded B_post :=
    (((PolynomiallyBounded.const 2).mul hB_ctx_poly).add (.const 2)).add hB_str_poly
  obtain ⟨c1, d1, ht1_le⟩ := ht1_poly.exists_le
  obtain ⟨c2, d2, hprep_le⟩ := hTprep.exists_le
  obtain ⟨c3, d3, hpost_le⟩ := hTpost.exists_le
  let T_wrap : ℕ → ℕ := fun κ ↦ t_adv 0 + if r (d κ) = κ then t_adv (d κ) else 0
  have hT_wrap_ge : ∀ c : ValidCtx, t_adv (matPrepare k β_in c.1).1 ≤ T_wrap c.1.1.secParam :=
    fun c ↦ by
      by_cases h : r (d c.1.1.secParam) = c.1.1.secParam <;>
        · simp only [matPrepare, r, d, T_wrap] at h ⊢
          simp only [h, ↓reduceDIte, ↓reduceIte]; omega
  have hT_wrap_subexp : IsSubexpStep T_wrap := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_adv (ε / 2) hε2)
    let N₁ := max N₀ 1
    let K₀ := (N₁ + 1) * (N₁ + 1) * (Nat.clog 2 (N₁ + 2)) ^ 2 + 1
    have h2tend : Tendsto (fun κ : ℕ ↦ ((2 ^ κ : ℕ) : ℝ)) atTop atTop := by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    filter_upwards [eventually_ge_atTop K₀,
      h2tend.eventually_ge_atTop ((t_adv 0 : ℝ) / (ε / 2))] with κ hκK hκ0
    have hmain_le : ((if r (d κ) = κ then t_adv (d κ) else 0 : ℕ) : ℝ) ≤
        (ε / 2) * ((2 ^ κ : ℕ) : ℝ) := by
      split_ifs with hrn
      · have hn_ge : N₁ ≤ d κ := by
          by_contra hlt; push Not at hlt
          have hkn : k (d κ) + 1 ≤ N₁ + 1 := by have := hk_le (d κ); omega
          have hdn : d κ + 1 ≤ N₁ + 1 := by omega
          have hclog : Nat.clog 2 (d κ + 2) ≤ Nat.clog 2 (N₁ + 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hr_small : r (d κ) ≤ (N₁ + 1) * (N₁ + 1) * (Nat.clog 2 (N₁ + 2)) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hkn hdn) (Nat.pow_le_pow_left hclog 2)
          omega
        have h1 := hN₀ (d κ) (le_trans (le_max_left _ _) hn_ge)
        dsimp only at h1
        rwa [show matSketchRows k (d κ) = κ from hrn] at h1
      · simp only [Nat.cast_zero]; positivity
    have ht0_le : (t_adv 0 : ℝ) ≤ (ε / 2) * ((2 ^ κ : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hκ0 hε2.le
      rwa [mul_div_cancel₀ _ hε2.ne'] at this
    dsimp only [T_wrap]; rw [Nat.cast_add]; linarith
  let poly_s2 : ℕ → ℕ := fun κ ↦
    ck * (B_ctx κ + 1) ^ dk + (2 * (c_prep * (c2 * (B_ctx κ + 1) ^ d2 + 1)) + 4)
  let poly_s3 : ℕ → ℕ := fun κ ↦ c_post * (c3 * (B_post κ + 1) ^ d3 + 1)
  let poly_s1 : ℕ → ℕ := fun κ ↦ c1 * (B_in κ + 1) ^ d1
  let t_gen : ℕ → ℕ := fun κ ↦
    2 * poly_s1 κ + (2 * (poly_s2 κ + T_wrap κ) + poly_s3 κ + 4) + 4
  have ht_gen_subexp : IsSubexpStep t_gen := by
    have hpoly_part :
        PolynomiallyBounded (fun κ ↦ 2 * poly_s1 κ + 2 * poly_s2 κ + poly_s3 κ + 8) := by
      have hp1 := (PolynomiallyBounded.const c1).mul ((hB_in_poly.add (.const 1)).pow d1)
      have hp2 := ((PolynomiallyBounded.const ck).mul ((hB_ctx_poly.add (.const 1)).pow dk)).add
        (((PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.const c_prep).mul
          (((PolynomiallyBounded.const c2).mul ((hB_ctx_poly.add (.const 1)).pow d2)).add
            (.const 1)))).add (.const 4))
      have hp3 := (PolynomiallyBounded.const c_post).mul
        (((PolynomiallyBounded.const c3).mul ((hB_post_poly.add (.const 1)).pow d3)).add
          (.const 1))
      exact ((((PolynomiallyBounded.const 2).mul hp1).add
        ((PolynomiallyBounded.const 2).mul hp2)).add hp3).add (.const 8)
    have hpoly_sub : IsSubexpStep (fun κ ↦ 2 * poly_s1 κ + 2 * poly_s2 κ + poly_s3 κ + 8) := by
      have h0 : IsLittleOOf (fun _ ↦ 0) id := fun c hc ↦
        Eventually.of_forall fun n ↦ by simp only [CharP.cast_eq_zero]; positivity
      exact isLittleOOf_mono (Eventually.of_forall fun κ ↦ by simp)
        (isSubexpStep_two_pow_mul_poly h0 hpoly_part)
    exact isLittleOOf_mono (Eventually.of_forall fun κ ↦ by dsimp only [t_gen]; omega)
      (isLittleOOf_add hpoly_sub (isLittleOOf_const_mul 2 hT_wrap_subexp))
  let step1Valid : P.Input → ProbComp ValidCtx := fun x ↦ do
    let round_idx ← ProbComp.sampleDyadicIndex (matMaxLenCap k maxLen x.secParam)
    let w_bits ← BitString.sampleList (matBernLen k x.secParam)
    return if h : w_bits.length = matBernLen k x.secParam then
        ⟨(x, (round_idx, w_bits)), h⟩
      else
        ⟨(x, (round_idx, List.replicate (matBernLen k x.secParam) false)), List.length_replicate⟩
  have hstep1Valid_comp : ComputesInTimeOn P.encInput encValidCtx t1 step1Valid := by
    rw [computesInTimeOn_iff_encoded] at ht1_comp ⊢
    refine ht1_comp.congr fun x ↦ ?_
    simp only [step1, step1Valid, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun _ _ ↦
      PMF.bind_congr_on_support _ _ _ fun w hw ↦ ?_
    rw [BitString.eval_sampleList] at hw
    have hlen := BitString.length_of_mem_support_uniformList hw
    simp [hlen, encValidCtx]
  have hstep23 : ComputesInTimeOn encValidCtx (encList encIntBin)
      (fun c ↦ 2 * (ck * ((encValidCtx c).length + 1) ^ dk +
        (2 * (c_prep * (Tprep c + 1)) + t_adv (matPrepare k β_in c.1).1 + 4)) +
        c_post * (c3 * (2 * (encValidCtx c).length + 2 + B_str c.1.1.secParam + 1) ^ d3 + 1) + 4)
      (fun c ↦ (fun a : ValidCtx × List (ℕ × ℤ) ↦ matPostList k β_in maxLen (a.1.1, a.2)) <$>
        (fun sList ↦ (c, sList)) <$>
        (List.map encodeTurnstileUpdate) <$>
          streamGen (matPrepare k β_in c.1).1 (matPrepare k β_in c.1).2) := by
    refine hstep2_keep.map hpost_ts
      (tf' := fun c ↦
        c_post * (c3 * (2 * (encValidCtx c).length + 2 + B_str c.1.1.secParam + 1) ^ d3 + 1))
      fun c b hb ↦ ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨sList, hsList, rfl⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hsList
    rcases hsList with ⟨s, hs, rfl⟩
    obtain ⟨hslen, hsupd⟩ := hGen_supp (matPrepare k β_in c.1).1 (matPrepare k β_in c.1).2 s hs
    have hstr_len : (encList (encPair encUnary encIntBin)
        (s.map encodeTurnstileUpdate)).length ≤ B_str c.1.1.secParam := by
      by_cases hhit : r (d c.1.1.secParam) = c.1.1.secParam
      · have hpeq : (matPrepare k β_in c.1).1 = d c.1.1.secParam := by
          simp [matPrepare, r, d] at hhit ⊢; simp [hhit]
        have hslen' : s.length ≤ matMaxLenCap k maxLen c.1.1.secParam :=
          hslen.trans_eq (by simp [matMaxLenCap, hpeq, r, d, hhit])
        have hsupd' : ∀ u ∈ s, |u.delta| ≤ (βInv c.1.1.secParam : ℤ) := fun u hu ↦
          (hsupd u hu).trans_eq (by
            rw [hpeq]
            exact congrArg (Nat.cast (R := ℤ)) (matInvBeta_of_hit (β_in := β_in) hhit).symm)
        have h1 := encList_turnstile_mat_length_le (B := P.m c.1.1.secParam)
          (β := βInv c.1.1.secParam) (s := s) (by simp [P, matSISParams_m, d, hpeq]) hsupd'
        have h2 := h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hslen') 2)
        dsimp only [B_str]; omega
      · have hpeq : (matPrepare k β_in c.1).1 = 0 := by
          simp [matPrepare, r, d] at hhit ⊢; simp [hhit]
        have hslen' : s.length ≤ maxLen 0 := hslen.trans_eq (by simp [hpeq])
        have hsupd' : ∀ u ∈ s, |u.delta| ≤ (β_in 0 : ℤ) := fun u hu ↦
          (hsupd u hu).trans_eq (by simp [hpeq])
        have h1 := encList_turnstile_mat_length_le (B := 0) (β := β_in 0) (s := s)
          (by simp [hpeq]) hsupd'
        have h2 := h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hslen') 2)
        simp only [mul_zero, zero_add] at h2; dsimp only [B_str]; omega
    have hpost_in_le :
        (encPair encValidCtx (encList (encPair encUnary encIntBin))
          (c, s.map encodeTurnstileUpdate)).length ≤
          2 * (encValidCtx c).length + 2 + B_str c.1.1.secParam := by
      simp only [encPair_apply, List.length_append, length_frame]; omega
    have hTle : Tpost (c, s.map encodeTurnstileUpdate) ≤
        c3 * (2 * (encValidCtx c).length + 2 + B_str c.1.1.secParam + 1) ^ d3 :=
      (hpost_le _).trans (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left (by omega) d3))
    exact Nat.mul_le_mul_left c_post (Nat.add_le_add_right hTle 1)
  have hbind := hstep1Valid_comp.bind hstep23
    (t₂' := fun x ↦ 2 * (poly_s2 x.secParam + T_wrap x.secParam) + poly_s3 x.secParam + 4)
    (fun x c hc ↦ by
      simp only [step1Valid, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, ProbComp.eval_sampleDyadicIndex, PMF.mem_support_map_iff,
        BitString.eval_sampleList] at hc
      rcases hc with ⟨_, ⟨ri, _, rfl⟩, w, hw, rfl⟩
      have hlen := BitString.length_of_mem_support_uniformList hw
      rw [dite_eq_left hlen]
      have hcl : (encValidCtx ⟨(x, (ri.val, w)), hlen⟩).length ≤ B_ctx x.secParam :=
        hctx_len ⟨(x, (ri.val, w)), hlen⟩ ri.isLt
      have h1 : ck * ((encValidCtx ⟨(x, (ri.val, w)), hlen⟩).length + 1) ^ dk ≤
          ck * (B_ctx x.secParam + 1) ^ dk :=
        Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk)
      have h2 : c_prep * (Tprep ⟨(x, (ri.val, w)), hlen⟩ + 1) ≤
          c_prep * (c2 * (B_ctx x.secParam + 1) ^ d2 + 1) :=
        Nat.mul_le_mul_left c_prep (Nat.add_le_add_right
          ((hprep_le _).trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left
            (by change (encValidCtx ⟨(x, (ri.val, w)), hlen⟩).length + 1 ≤ _; omega) d2))) 1)
      have h3 : t_adv (matPrepare k β_in (x, (ri.val, w))).1 ≤ T_wrap x.secParam :=
        hT_wrap_ge ⟨(x, (ri.val, w)), hlen⟩
      have h4 : c_post * (c3 * (2 * (encValidCtx ⟨(x, (ri.val, w)), hlen⟩).length + 2 +
            B_str x.secParam + 1) ^ d3 + 1) ≤ poly_s3 x.secParam :=
        Nat.mul_le_mul_left c_post (Nat.add_le_add_right
          (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left (by dsimp only [B_post]; omega) d3)) 1)
      dsimp only [poly_s2]; omega)
  refine ⟨t_gen, ht_gen_subexp, ?_⟩
  have hmono : ComputesInTimeOn P.encInput (encList encIntBin) (fun x ↦ t_gen x.secParam)
      (fun x ↦ do
        let c ← step1Valid x
        (fun a : ValidCtx × List (ℕ × ℤ) ↦ matPostList k β_in maxLen (a.1.1, a.2)) <$>
          (fun sList ↦ (c, sList)) <$>
          (List.map encodeTurnstileUpdate) <$>
            streamGen (matPrepare k β_in c.1).1 (matPrepare k β_in c.1).2) :=
    hbind.mono fun x ↦ by
      have h1 : t1 x ≤ poly_s1 x.secParam :=
        (ht1_le x).trans
          (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (by have := hB_in x; omega) d1))
      dsimp only [t_gen]; omega
  rw [computesInTimeOn_iff_encoded] at hmono
  refine hmono.congr fun x ↦ ?_
  cases x with
  | mk κ H_full =>
    simp only [matGenP, step1Valid, bind_assoc, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ri _ ↦
      PMF.bind_congr_on_support _ _ _ fun w hw ↦ ?_
    rw [BitString.eval_sampleList] at hw
    have hlen := BitString.length_of_mem_support_uniformList hw
    rw [dite_eq_left hlen]
    refine PMF.bind_congr_on_support _ _ _ fun s _ ↦ ?_
    refine congrArg PMF.pure (congrArg (encList encIntBin) ?_)
    have hplen := matPostList_len k β_in maxLen
      ((⟨κ, H_full⟩, (ri, w)), s.map encodeTurnstileUpdate)
    apply List.ext_getElem (by rw [List.length_ofFn, hplen])
    intro j hj₁ _
    simp only [List.getElem_ofFn, matToVec_vecToMat]
    change (matPostList k β_in maxLen
      ((⟨κ, H_full⟩, (ri, w)), s.map encodeTurnstileUpdate))[j] =
      (matPostList k β_in maxLen
        ((⟨κ, H_full⟩, (ri, w)), s.map encodeTurnstileUpdate)).getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]
    rfl

/-- Pointwise success-probability bound comparing stream low-rank collisions at `n` against the
`lem_mat` experiment on `matGenP` at `κ = matSketchRows k n` (factored out for shallow kernel
proof terms). -/
private theorem matGenP_succProb_bound
    {k β_in maxLen : ℕ → ℕ}
    (hk_mono : Monotone k)
    (streamGen : (n : ℕ) → MatOracle k β_in n → ProbComp (List (TurnstileUpdate (n * n))))
    (n κ : ℕ) (hκ : κ = matSketchRows k n) :
    (∑ i ∈ Finset.range (maxLen n),
      Game.succProbability (ProbComp.eval do
        let O ← ProbComp.uniform (MatOracle k β_in n)
        let s ← streamGen n O
        return @decide (StreamInEntryBound (β_in n) s ∧
          HasLowRankCollision O.1 (β_in n) (k n) (vecToMat (streamVec (s.take (i + 1)))))
          (Classical.propDecidable _))) ≤
      (dyadicSize (maxLen n) : ℝ≥0) *
        Game.succProbability (ProbComp.eval do
          let H_full ← ProbComp.uniform (Matrix (Fin ((matSISParams k β_in).n κ))
            (Fin ((matSISParams k β_in).m κ)) (ZMod ((matSISParams k β_in).q κ)))
          let X ← matGenP k β_in maxLen streamGen κ H_full
          return @decide (∃ Y : Matrix (Fin (matInvDim k κ)) (Fin (matInvDim k κ)) ℤ,
            MatInEntryBound (matInvBeta k β_in κ) Y ∧ matRank Y ≤ matInvRank k κ ∧
            (Int.cast ∘ fun idx : Fin ((matSISParams k β_in).m κ) ↦
                matToVec X (Fin.cast rfl idx) :
              Fin ((matSISParams k β_in).m κ) → ZMod ((matSISParams k β_in).q κ)) ≠
              (Int.cast ∘ fun idx : Fin ((matSISParams k β_in).m κ) ↦
                matToVec Y (Fin.cast rfl idx)) ∧
            ajtaiHash H_full (fun idx ↦ matToVec X (Fin.cast rfl idx)) =
              ajtaiHash H_full (fun idx ↦ matToVec Y (Fin.cast rfl idx)))
            (Classical.propDecidable _)) := by
  classical
  subst hκ
  let P := matSISParams k β_in
  let r := matSketchRows k
  let d := matInvDim k
  let κ := r n
  have hd_eq : d κ = n := matInvDim_matSketchRows hk_mono n
  have hhit : r (d κ) = κ := by rw [hd_eq]
  have hmaxCap : matMaxLenCap k maxLen κ = maxLen n := by
    dsimp only [matMaxLenCap]; rw [ite_eq_left hhit, show matInvDim k κ = n from hd_eq]
  have hbern_eq : matBernLen k κ = matRIPRows k n * (n * n) := by
    dsimp only [matBernLen]; rw [ite_eq_left hhit, show matInvDim k κ = n from hd_eq]
  have hdy_ne0 : (dyadicSize (maxLen n) : ENNReal) ≠ 0 := by
    exact_mod_cast (dyadicSize_pos _).ne'
  have hdy_top : (dyadicSize (maxLen n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsample_eq : ∀ {M m : ℕ} (hm : m < dyadicSize M),
      ProbComp.eval (ProbComp.sampleDyadicIndex M) m = (dyadicSize M : ENNReal)⁻¹ := by
    intro M m hm
    rw [ProbComp.eval_sampleDyadicIndex, PMF.map_apply,
      tsum_eq_single (⟨m, hm⟩ : Fin (dyadicSize M))]
    · simp [PMF.uniformOfFintype_apply]
    · intro j hj; simp [show m ≠ j.val from fun heq ↦ hj (Fin.ext heq.symm)]
  let castH : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) ≃
      Matrix (Fin (r n)) (Fin (n * n)) (ZMod (P.q (r n))) :=
    { toFun := fun H row col ↦ H row (Fin.cast (by simp [P, matSISParams_m, d, hd_eq]) col)
      invFun := fun H row col ↦ H row (Fin.cast (by simp [P, matSISParams_m, d, hd_eq]) col)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let evSIS : PMF Bool := ProbComp.eval do
    let H_full ← ProbComp.uniform (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)))
    let X ← matGenP k β_in maxLen streamGen κ H_full
    return @decide (∃ Y : Matrix (Fin (d κ)) (Fin (d κ)) ℤ,
      MatInEntryBound (matInvBeta k β_in κ) Y ∧ matRank Y ≤ matInvRank k κ ∧
      (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec X (Fin.cast rfl idx) :
        Fin (P.m κ) → ZMod (P.q κ)) ≠
        (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec Y (Fin.cast rfl idx)) ∧
      ajtaiHash H_full (fun idx ↦ matToVec X (Fin.cast rfl idx)) =
        ajtaiHash H_full (fun idx ↦ matToVec Y (Fin.cast rfl idx)))
      (Classical.propDecidable _)
  let evStream : ℕ → PMF Bool := fun i ↦ ProbComp.eval do
    let O ← ProbComp.uniform (MatOracle k β_in n)
    let s ← streamGen n O
    return @decide (StreamInEntryBound (β_in n) s ∧
      HasLowRankCollision O.1 (β_in n) (k n) (vecToMat (streamVec (s.take (i + 1)))))
      (Classical.propDecidable _)
  have henn :
      (dyadicSize (maxLen n) : ENNReal)⁻¹ *
        (∑ i ∈ Finset.range (maxLen n), evStream i true) ≤ evSIS true := by
    have hLHS_eq : ∀ i ∈ Finset.range (maxLen n),
        evStream i true =
          ∑' H_full : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)),
            PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))) H_full *
              ∑' w_bits : List Bool,
                ProbComp.eval (BitString.sampleList (matBernLen k κ)) w_bits *
                  ∑' s : List (TurnstileUpdate (n * n)),
                    ProbComp.eval (streamGen n
                      (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)) s *
                      (if StreamInEntryBound (β_in n) s ∧
                          HasLowRankCollision (castH H_full) (β_in n) (k n)
                            (vecToMat (streamVec (s.take (i + 1)))) then 1 else 0) := by
      intro i _
      have hunif_H : PMF.uniformOfFintype (Matrix (Fin (r n)) (Fin (n * n)) (ZMod (P.q (r n)))) =
          (PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)))).map
            castH := (PMF.uniformOfFintype_map_equiv castH).symm
      have hunif_ω : PMF.uniformOfFintype (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool) =
          (ProbComp.eval (BitString.sampleList (matBernLen k κ))).map
            (decodeBernoulliBits (matRIPRows k n) n) := by
        rw [hbern_eq]; exact (eval_decodeBernoulliBits_sampleList _ _).symm
      simp only [evStream, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [← PMF.uniformOfFintype_prod, hunif_H, hunif_ω]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.bind_apply, PMF.pure_apply, Function.comp_apply]
      refine tsum_congr fun H_full ↦ congrArg _ (tsum_congr fun w_bits ↦ congrArg _
        (tsum_congr fun s ↦ congrArg _ ?_))
      by_cases hc : StreamInEntryBound (β_in n) s ∧
          HasLowRankCollision (castH H_full) (β_in n) (k n)
            (vecToMat (streamVec (s.take (i + 1)))) <;> simp [hc]
    calc (dyadicSize (maxLen n) : ENNReal)⁻¹ *
          ∑ i ∈ Finset.range (maxLen n), evStream i true
        = ∑' H_full : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)),
            PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))) H_full *
              ∑ i ∈ Finset.range (maxLen n),
                (dyadicSize (maxLen n) : ENNReal)⁻¹ *
                  ∑' w_bits : List Bool,
                    ProbComp.eval (BitString.sampleList (matBernLen k κ)) w_bits *
                      ∑' s : List (TurnstileUpdate (n * n)),
                        ProbComp.eval (streamGen n
                          (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)) s *
                          (if StreamInEntryBound (β_in n) s ∧
                              HasLowRankCollision (castH H_full) (β_in n) (k n)
                                (vecToMat (streamVec (s.take (i + 1)))) then 1 else 0) := by
          rw [Finset.sum_congr rfl hLHS_eq, ← Summable.tsum_finsetSum
            (fun _ _ ↦ CompleteLattice.summable), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun H_full ↦ ?_
          rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
      _ ≤ evSIS true := by
          simp only [evSIS, matGenP, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_apply, PMF.pure_apply, ProbComp.eval_uniform]
          refine tsum_le_tsum fun H_full ↦ mul_le_mul_right ?_ _
          refine le_trans ?_ (sum_le_tsum (Finset.range (maxLen n)))
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < maxLen n := Finset.mem_range.mp hi
          have hi_dy : i < dyadicSize (matMaxLenCap k maxLen κ) := by
            rw [hmaxCap]; exact lt_of_lt_of_le hi_lt (Nat.le_of_lt (lt_dyadicSize _))
          rw [hsample_eq hi_dy, hmaxCap]
          refine mul_le_mul_right ?_ _
          refine tsum_le_tsum fun w_bits ↦ mul_le_mul_right ?_ _
          have hprep_eq : matPrepare k β_in (⟨κ, H_full⟩, (i, w_bits)) =
              ⟨n, (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)⟩ := by
            dsimp only [matPrepare]
            rw [dite_eq_left hhit]
            exact sigma_matOracle_eq hd_eq H_full hhit w_bits
          generalize hp : matPrepare k β_in (⟨κ, H_full⟩, (i, w_bits)) = p_eq
          have hp' : p_eq = ⟨n, (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)⟩ :=
            hp.symm.trans hprep_eq
          subst hp'
          refine tsum_le_tsum fun s ↦ ?_
          by_cases hs_supp : s ∈ (streamGen n
              (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)).eval.support
          · refine mul_le_mul_right ?_ _
            by_cases hgood : StreamInEntryBound (β_in n) s ∧
                HasLowRankCollision (castH H_full) (β_in n) (k n)
                  (vecToMat (streamVec (s.take (i + 1))))
            · rw [ite_eq_left hgood]
              obtain ⟨hvalid, hcol_n⟩ := hgood
              let X := vecToMat (streamVec (s.take (i + 1)))
              have hX_entry : MatInEntryBound (β_in n) X := by
                rw [matInEntryBound_iff_matToVec, matToVec_vecToMat]
                by_cases hil : i + 1 ≤ s.length
                · exact hvalid (i + 1) hil
                · push Not at hil
                  rw [List.take_of_length_le hil.le]
                  simpa [List.take_of_length_le le_rfl] using hvalid s.length le_rfl
              have hpost_eq : ∀ j : Fin (d κ * d κ),
                  (matPostList k β_in maxLen
                    ((⟨κ, H_full⟩, (i, w_bits)), s.map encodeTurnstileUpdate)).getD j.val 0 =
                    matToVec X (Fin.cast (by simp [hd_eq]) j) := by
                intro j
                have hpref_eq :
                    ((List.range (min (i + 1) (s.map encodeTurnstileUpdate).length)).map fun t ↦
                      (s.map encodeTurnstileUpdate).getD t (0, 0)) =
                    (s.take (i + 1)).map encodeTurnstileUpdate := by
                  apply List.ext_getElem (by simp)
                  intro t ht₁ _
                  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp at ht₁ ⊢; omega), Option.getD_some,
                    List.getElem_map]
                have hall_true :
                    (((List.range (d κ * d κ)).map fun m ↦
                      (((List.range (min (i + 1) (s.map encodeTurnstileUpdate).length)).map
                          fun t ↦ (s.map encodeTurnstileUpdate).getD t (0, 0)).map
                        fun u ↦ if u.1 = m then u.2 else 0).sum).all fun v ↦
                          decide (-(β_in (d κ) : ℤ) ≤ v ∧ v ≤ (β_in (d κ) : ℤ))) = true := by
                  rw [List.all_eq_true]
                  intro v hv
                  rcases List.mem_map.mp hv with ⟨m, hm, rfl⟩
                  have hmlt : m < d κ * d κ := List.mem_range.mp hm
                  rw [hpref_eq, ← matStreamVec_eq_sum_map (s.take (i + 1))
                    ⟨m, by rw [← hd_eq]; exact hmlt⟩]
                  simp only [decide_eq_true_eq, hd_eq]
                  have hb := matInEntryBound_iff_matToVec.mp hX_entry
                    ⟨m, by rw [← hd_eq]; exact hmlt⟩
                  rw [matToVec_vecToMat] at hb
                  exact abs_le.mp hb
                dsimp only [matPostList]
                have hcond_ok : r (d κ) = κ ∧ i < maxLen (d κ) := ⟨hhit, by rwa [hd_eq]⟩
                rw [ite_eq_left hcond_ok, ite_eq_left hall_true, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range j.isLt]
                simp only [Option.map_some, Option.getD_some, hpref_eq]
                rw [← matStreamVec_eq_sum_map (s.take (i + 1))
                  ⟨j.val, by rw [← hd_eq]; exact j.isLt⟩]
                simp only [X, matToVec_vecToMat]; rfl
              let X_cast : Matrix (Fin (d κ)) (Fin (d κ)) ℤ :=
                vecToMat fun j : Fin (d κ * d κ) ↦
                  (matPostList k β_in maxLen
                    ((⟨κ, H_full⟩, (i, w_bits)), s.map encodeTurnstileUpdate)).getD j.val 0
              have hX_eq : ∀ j : Fin (d κ * d κ),
                  matToVec X_cast j = matToVec X (Fin.cast (by simp [hd_eq]) j) := fun j ↦ by
                simp only [X_cast, matToVec_vecToMat]; exact hpost_eq j
              have h2β_κ : 2 * β_in n < P.q κ := by
                have h1 := two_mul_lt_matSISParams_q k β_in κ
                rwa [matInvBeta_matSketchRows hk_mono β_in n] at h1
              have hex_raw := matCast_collision_witness hd_eq h2β_κ H_full (castH H_full)
                (fun _ _ ↦ rfl) hX_entry hX_eq hcol_n
              have hβInv_eq : matInvBeta k β_in κ = β_in n :=
                matInvBeta_matSketchRows hk_mono β_in n
              have hkInv_eq : matInvRank k κ = k n := matInvRank_matSketchRows hk_mono n
              have hex : ∃ Y' : Matrix (Fin (d κ)) (Fin (d κ)) ℤ,
                  MatInEntryBound (matInvBeta k β_in κ) Y' ∧ matRank Y' ≤ matInvRank k κ ∧
                  (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec X_cast (Fin.cast rfl idx) :
                    Fin (P.m κ) → ZMod (P.q κ)) ≠
                  (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec Y' (Fin.cast rfl idx)) ∧
                  ajtaiHash H_full (fun idx ↦ matToVec X_cast (Fin.cast rfl idx)) =
                  ajtaiHash H_full (fun idx ↦ matToVec Y' (Fin.cast rfl idx)) := by
                rw [hβInv_eq, hkInv_eq]; exact hex_raw
              refine le_trans ?_ (le_tsum _ X_cast)
              have hdec : (true = @decide (∃ Y' : Matrix (Fin (d κ)) (Fin (d κ)) ℤ,
                  MatInEntryBound (matInvBeta k β_in κ) Y' ∧ matRank Y' ≤ matInvRank k κ ∧
                  (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec X_cast (Fin.cast rfl idx) :
                    Fin (P.m κ) → ZMod (P.q κ)) ≠
                  (Int.cast ∘ fun idx : Fin (P.m κ) ↦ matToVec Y' (Fin.cast rfl idx)) ∧
                  ajtaiHash H_full (fun idx ↦ matToVec X_cast (Fin.cast rfl idx)) =
                  ajtaiHash H_full (fun idx ↦ matToVec Y' (Fin.cast rfl idx)))
                  (Classical.propDecidable _)) := by
                rw [eq_comm, decide_eq_true_eq]; exact hex
              have hself : X_cast = vecToMat fun j : Fin (d κ * d κ) ↦
                  (matPostList k β_in maxLen
                    ((⟨κ, H_full⟩, (i, w_bits)), s.map encodeTurnstileUpdate)).getD j.val 0 := rfl
              rw [ite_eq_left hself, ite_eq_left hdec, mul_one]
            · rw [ite_eq_right hgood]; exact zero_le
          · have h0 : (streamGen n
                (castH H_full, decodeBernoulliBits (matRIPRows k n) n w_bits)).eval s = 0 := by
              by_contra hne; exact hs_supp ((PMF.mem_support_iff _ _).mpr hne)
            rw [h0, zero_mul, zero_mul]
  have hmul_enn :
      (∑ i ∈ Finset.range (maxLen n), evStream i true) ≤
        (dyadicSize (maxLen n) : ENNReal) * evSIS true := by
    have h1 := mul_le_mul_right henn (dyadicSize (maxLen n) : ENNReal)
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hdy_ne0 hdy_top, one_mul] at h1
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hmul_enn
  rw [ENNReal.toNNReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toNNReal_mul,
    ENNReal.toNNReal_natCast] at hnn
  exact hnn

/-- Elementary bound `n ^ (n * k n) ≤ 2 ^ (matSketchRows k n)` for every `k : ℕ → ℕ` and `n`. -/
theorem pow_mul_le_two_pow_matSketchRows (k : ℕ → ℕ) (n : ℕ) :
    n ^ (n * k n) ≤ 2 ^ (matSketchRows k n) := by
  have hle2 : n ≤ 2 ^ Nat.clog 2 (n + 2) :=
    le_trans (Nat.le_add_right _ 2) (Nat.le_pow_clog one_lt_two _)
  have hp : n ^ (n * k n) ≤ 2 ^ (Nat.clog 2 (n + 2) * (n * k n)) := by
    calc n ^ (n * k n) ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (n * k n) := Nat.pow_le_pow_left hle2 _
      _ = 2 ^ (Nat.clog 2 (n + 2) * (n * k n)) := (pow_mul _ _ _).symm
  have hexp : Nat.clog 2 (n + 2) * (n * k n) ≤ matSketchRows k n := by
    have hL2 : Nat.clog 2 (n + 2) ≤ (Nat.clog 2 (n + 2)) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    have hnk : n * k n ≤ (k n + 1) * (n + 1) := by nlinarith
    rw [matSketchRows_eq_mul]
    calc Nat.clog 2 (n + 2) * (n * k n) = (n * k n) * Nat.clog 2 (n + 2) := Nat.mul_comm _ _
      _ ≤ (k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2 := Nat.mul_le_mul hnk hL2
  exact hp.trans (Nat.pow_le_pow_right (by norm_num) hexp)

/-- Any `o(n^{n k(n)})`-time schedule is `o(2^{matSketchRows k n})`. -/
theorem isLittleOOf_two_pow_matSketchRows {k t : ℕ → ℕ}
    (ht : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, (t n : ℝ) ≤ c * (n : ℝ) ^ (n * k n)) :
    IsLittleOOf t (fun n ↦ 2 ^ (matSketchRows k n)) := by
  intro c hc
  filter_upwards [ht c hc] with n hn
  have hpow : (n : ℝ) ^ (n * k n) ≤ ((2 ^ (matSketchRows k n) : ℕ) : ℝ) := by
    exact_mod_cast pow_mul_le_two_pow_matSketchRows k n
  exact hn.trans (mul_le_mul_of_nonneg_left hpow hc.le)

/-- Every polynomially bounded function is `o(2^{matSketchRows k n})`. -/
theorem polynomiallyBounded_isLittleOOf_two_pow_matSketchRows (k : ℕ → ℕ) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    IsLittleOOf f (fun n ↦ 2 ^ (matSketchRows k n)) := by
  have h0 : IsLittleOOf (fun _ ↦ 0) id := fun c hc ↦
    Eventually.of_forall fun n ↦ by simp only [CharP.cast_eq_zero]; positivity
  have hsub : IsSubexpStep f :=
    isLittleOOf_mono (Eventually.of_forall fun n ↦ by simp; omega)
      (isSubexpStep_two_pow_mul_poly h0 hf)
  exact isLittleOOf_trans_le
    (Eventually.of_forall fun n ↦ Nat.pow_le_pow_right (by norm_num) (le_matSketchRows k n)) hsub

/-- **Master white-box low-rank SIS collision-avoidance reduction**: under `Assumption2_3` and
Lemma 2.5 (`lem_mat`), for any `Monotone` rank schedule `k(n) ≤ n`, polynomially bounded `β_in`
and `maxLen`, and any `o(2^{matSketchRows k n})`-time stream generator `streamGen` given the joint
oracle `(H, ω)`, the sum over prefixes `i < maxLen n` of the probability of emitting a valid stream
whose `(i + 1)`-prefix matrix has a low-rank SIS collision is `Negligible`. -/
theorem whiteBox_no_lowRank_collision_gen
    (hAsm : Assumption2_3)
    {k β_in maxLen : ℕ → ℕ}
    (hk_mono : Monotone k)
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hmaxLen_poly : PolynomiallyBounded maxLen)
    (hmaxLen_comp : ComputableInPolyTime maxLen encUnary encUnary)
    (streamGen : (n : ℕ) → MatOracle k β_in n → ProbComp (List (TurnstileUpdate (n * n))))
    (hGen_supp : ∀ n O s, s ∈ (ProbComp.eval (streamGen n O)).support →
      s.length ≤ maxLen n ∧ ∀ u ∈ s, |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : IsLittleOOf t_adv (fun n ↦ 2 ^ (matSketchRows k n)))
    (hGen_time : ComputesInTimeOn (encMatOracle k β_in)
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$> streamGen p.1 p.2)) :
    Negligible fun n ↦
      ∑ i ∈ Finset.range (maxLen n),
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform (MatOracle k β_in n)
          let s ← streamGen n O
          return @decide (StreamInEntryBound (β_in n) s ∧
            HasLowRankCollision O.1 (β_in n) (k n) (vecToMat (streamVec (s.take (i + 1)))))
            (Classical.propDecidable _)) := by
  let P := matSISParams k β_in
  have hP := isPolySISParams_matSISParams (k := k) hβ_in_poly
  have hSIS : ExponentialSISHardness P := hAsm P hP
  have hd_comp := computableInPolyTime_matInvDim hk_comp
  have hkInv_comp := computableInPolyTime_matInvRank hk_comp
  have hβInv_comp := computableInPolyTime_matInvBeta hk_comp hβ_in_comp
  have hβInv_poly := polynomiallyBounded_matInvBeta (k := k) hβ_in_poly
  have hPm_comp : ComputableInPolyTime P.m encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hd_comp hd_comp
  have hPβ_comp : ComputableInPolyTime P.β encUnary encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hPm_comp (ComputableInPolyTime.const 1))))
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hβInv_comp (ComputableInPolyTime.const 1)))
  have hPq_comp : ComputableInPolyTime P.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
            (ComputableInPolyTime.const 1)))
        hPβ_comp)
      (ComputableInPolyTime.const 1)
  obtain ⟨t_gen, ht_gen_subexp, hGenP_time⟩ := matGenP_computesInTime hk_le hk_comp
    hβ_in_poly hβ_in_comp hmaxLen_poly hmaxLen_comp streamGen hGen_supp ht_adv hGen_time
  have hlem := lem_mat P hP hSIS hPm_comp hPq_comp hPβ_comp (fun _ ↦ rfl) hd_comp
    hβInv_poly hβInv_comp hkInv_comp (matInvRank_mul_dim_log_o hk_le) (matSISParams_norm_le k β_in)
    (matGenP k β_in maxLen streamGen) (matGenP_bound streamGen) ht_gen_subexp hGenP_time
  have hr_tend : Tendsto (matSketchRows k) atTop atTop :=
    tendsto_atTop_mono (le_matSketchRows k) tendsto_id
  have hcoll_r := hlem.comp_of_polynomial_bound hr_tend PolynomiallyBounded.id
    (Eventually.of_forall (le_matSketchRows k))
  refine negligible_of_le
    (hcoll_r.polynomiallyBounded_mul (dyadicSize_polynomiallyBounded.comp hmaxLen_poly))
    fun n ↦ (matGenP_succProb_bound hk_mono streamGen n (matSketchRows k n) rfl).trans
      (le_of_eq ?_)
  refine congrArg ((dyadicSize (maxLen n) : ℝ≥0) * ·)
    (congrArg (fun p ↦ Game.succProbability (ProbComp.eval p)) ?_)
  congr 1

end WhiteBoxMatReduction

end

end Papers.arxiv_2307_03529
