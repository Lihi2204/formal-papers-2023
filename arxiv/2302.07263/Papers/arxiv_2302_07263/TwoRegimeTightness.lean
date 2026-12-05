module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07263.GeneralizationBounds
public import Papers.arxiv_2302_07263.HashInterpolation
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.MainResults
public import Papers.arxiv_2302_07263.OracleLanguage
public import Papers.arxiv_2302_07263.TwoRegimeModel

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Tightness of Agnostic MDL Generalization via Two-Regime Mixture Sources

Proves the tightness claim of Section  (`paper_tightness.tex:12`,
`arXiv:2302.07263v1`): for every `(LStar, LTarget)` with `LStar ≤ LTarget ≤ ellSamp LStar`,
there exists a two-regime mixture source `D = twoRegimeSource α β hα hβ` whose Bayes error is
`LStar`, whose quenched prefix length is subexponential, and whose expected MDL error converges to
`2 * α * β * (1 - β) = LTarget`.

## Main declarations
* `twoRegime_limsup_expected_mdlLength_div`, `twoRegime_kl_lower_bound`
* `tendsto_ruleError_twoRegimeSource`, `exists_two_regime_source_tendsto`

## Source correspondence
`paper_tightness.tex` (, line 12,
`arXiv:2302.07263v1`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Boundary cases (`α = 0`, `α = 1`, `β = 0`) via `cor_limit_random_label_noise` -/

section TwoRegimeBoundary

/-- When `β = 0`, `twoRegimeSource α 0` has zero random label noise around
`twoRegimeBayesProg`. -/
theorem hasRandomLabelNoise_twoRegimeSource_beta_zero (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) :
    HasRandomLabelNoise (twoRegimeSource α 0 hα h0) (evalProgBool twoRegimeBayesProg) 0 := by
  refine (hasRandomLabelNoise_def _ _ _).mpr ⟨h0, measurable_evalProgBool _, ?_⟩
  rw [fst_twoRegimeSource, twoRegimeSource_def]
  let η₀ := ProbabilityTheory.bernoulliMeasure true false ⟨0, h0⟩
  let μ := (twoRegimeMarginal α hα).prod η₀
  have hη₀_true : η₀ {true} = 0 := by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨0, h0⟩ (measurableSet_singleton true) rfl
        Bool.false_ne_true]
    simp
  have hae : ∀ᵐ p ∂μ, p.2 = false := ae_iff.2 <| by
    rw [show {p : (ℕ → Bool) × Bool | ¬p.2 = false} = (univ : Set (ℕ → Bool)) ×ˢ {true} by
      ext ⟨x, y⟩; cases y <;> simp, Measure.prod_prod, hη₀_true, mul_zero]
  refine Measure.map_congr (hae.mono fun p hp ↦ ?_)
  simp [hp, evalProgBool_twoRegimeBayesProg]

/-- When `α = 1`, `twoRegimeSource 1 β` has random label noise `β` around `defaultProg`. -/
theorem hasRandomLabelNoise_twoRegimeSource_alpha_one (β : ℝ) (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    HasRandomLabelNoise (twoRegimeSource 1 β h1 hβ) (evalProgBool defaultProg) β := by
  refine (hasRandomLabelNoise_def _ _ _).mpr ⟨hβ, measurable_evalProgBool _, ?_⟩
  rw [fst_twoRegimeSource, twoRegimeSource_def]
  let ηβ := ProbabilityTheory.bernoulliMeasure true false ⟨β, hβ⟩
  let μ := (twoRegimeMarginal 1 h1).prod ηβ
  have hmarg_false : twoRegimeMarginal 1 h1 {x : ℕ → Bool | x 0 = false} = 0 := by
    simpa using (twoRegimeMarginal_bit0 1 h1 false).1
  have hae : ∀ᵐ p ∂μ, p.1 0 = true := ae_iff.2 <| by
    rw [show {p : (ℕ → Bool) × Bool | ¬p.1 0 = true} = {x | x 0 = false} ×ˢ (univ : Set Bool) by
      ext ⟨x, y⟩; cases hx : x 0 <;> simp [hx], Measure.prod_prod, hmarg_false, zero_mul]
  refine Measure.map_congr (hae.mono fun p hp ↦ ?_)
  simp [hp, evalProgBool_defaultProg]

/-- When `α = 0`, `twoRegimeSource 0 β` has zero random label noise around
`twoRegimeBayesProg`. -/
theorem hasRandomLabelNoise_twoRegimeSource_alpha_zero (β : ℝ) (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    HasRandomLabelNoise (twoRegimeSource 0 β h0 hβ) (evalProgBool twoRegimeBayesProg) 0 := by
  refine (hasRandomLabelNoise_def _ _ _).mpr ⟨h0, measurable_evalProgBool _, ?_⟩
  rw [fst_twoRegimeSource, twoRegimeSource_def]
  let μ₀ := twoRegimeMarginal 0 h0
  let ηβ := ProbabilityTheory.bernoulliMeasure true false ⟨β, hβ⟩
  let η₀ := ProbabilityTheory.bernoulliMeasure true false ⟨0, h0⟩
  let g : (ℕ → Bool) → (ℕ → Bool) × Bool := fun x ↦ (x, x 1)
  have hg : Measurable g := measurable_id.prodMk (measurable_pi_apply 1)
  have hmarg_true : μ₀ {x : ℕ → Bool | x 0 = true} = 0 := by
    simpa using (twoRegimeMarginal_bit0 0 h0 true).1
  have hae_β : ∀ᵐ p ∂(μ₀.prod ηβ), p.1 0 = false := ae_iff.2 <| by
    rw [show {p : (ℕ → Bool) × Bool | ¬p.1 0 = false} = {x | x 0 = true} ×ˢ (univ : Set Bool) by
      ext ⟨x, y⟩; cases hx : x 0 <;> simp [hx], Measure.prod_prod, hmarg_true, zero_mul]
  have hη₀_true : η₀ {true} = 0 := by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      bernoulliMeasure_real_apply_of_mem_of_notMem ⟨0, h0⟩ (measurableSet_singleton true) rfl
        Bool.false_ne_true]
    simp
  have hae_0 : ∀ᵐ p ∂(μ₀.prod η₀), p.1 0 = false ∧ p.2 = false := ae_iff.2 <| by
    have h1 : ∀ᵐ p ∂(μ₀.prod η₀), p.1 0 = false := ae_iff.2 <| by
      rw [show {p : (ℕ → Bool) × Bool | ¬p.1 0 = false} = {x | x 0 = true} ×ˢ (univ : Set Bool) by
        ext ⟨x, y⟩; cases hx : x 0 <;> simp [hx], Measure.prod_prod, hmarg_true, zero_mul]
    have h2 : ∀ᵐ p ∂(μ₀.prod η₀), p.2 = false := ae_iff.2 <| by
      rw [show {p : (ℕ → Bool) × Bool | ¬p.2 = false} = (univ : Set (ℕ → Bool)) ×ˢ {true} by
        ext ⟨x, y⟩; cases y <;> simp, Measure.prod_prod, hη₀_true, mul_zero]
    exact ae_iff.1 (h1.and h2)
  have hmap₁ : (μ₀.prod ηβ).map (fun p ↦ (p.1, if p.1 0 = false then p.1 1 else p.2)) =
      μ₀.map g := by
    rw [Measure.map_congr (hae_β.mono fun p hp ↦ show _ = (g ∘ Prod.fst) p by simp [g, hp]),
      ← Measure.map_map hg measurable_fst,
      show (μ₀.prod ηβ).map Prod.fst = (μ₀.prod ηβ).fst from rfl, Measure.fst_prod]
  have hmap₂ : (μ₀.prod η₀).map (fun p ↦ (p.1, xor (evalProgBool twoRegimeBayesProg p.1) p.2)) =
      μ₀.map g := by
    rw [Measure.map_congr (hae_0.mono fun p ⟨hp0, hp2⟩ ↦ show _ = (g ∘ Prod.fst) p by
        simp [g, hp0, hp2, evalProgBool_twoRegimeBayesProg]),
      ← Measure.map_map hg measurable_fst,
      show (μ₀.prod η₀).map Prod.fst = (μ₀.prod η₀).fst from rfl, Measure.fst_prod]
  exact hmap₁.trans hmap₂.symm

end TwoRegimeBoundary

/-! ### 2. Gated oracle program and upper bound for `0 < α < 1`, `0 < β ≤ 1 / 2` -/

section TwoRegimeUpper

private def twoRegime_simStep (c : Nat.Partrec.Code) (arg w : List Bool) (s : ℕ) : Option Bool :=
  match c.evaln s.unpair.2 (Encodable.encode (arg, w.take s.unpair.1)) with
  | none => none
  | some n => match Encodable.decode (α := Option Bool) n with
    | some (some ans) => some ans | _ => none

private def twoRegime_gatePrefixFn (q : List Bool × List Bool) : Option Bool :=
  match q.2[0]? with
  | none => none
  | some false => q.2[1]?
  | some true => (decodePrefixBinNat q.1).bind fun (lenC, r1) ↦ if lenC ≤ r1.length then
      twoRegime_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (r1.take lenC)))
        (r1.drop lenC) q.2 (q.2.length - 1) else none

private lemma twoRegime_primrec_gatePrefixFn : Primrec twoRegime_gatePrefixFn := by
  let A := (List Bool × List Bool) × (ℕ × List Bool)
  have hs : Primrec fun a : A ↦ a.1.2.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const 1)
  have hev := Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.snd.comp (Primrec.unpair.comp hs)).pair
      ((Primrec.ofNat Nat.Partrec.Code).comp (primrec_ofBits.comp (Primrec.list_take.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))).pair
    (Primrec.encode_iff.2 ((Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).pair (Primrec.list_take.comp
      (Primrec.fst.comp (Primrec.unpair.comp hs)) (Primrec.snd.comp Primrec.fst)))))
  have hdec : Primrec fun n : ℕ ↦ match Encodable.decode (α := Option Bool) n with
      | some (some ans) => some ans | _ => none := (Primrec.option_casesOn
    (Primrec.decode (α := Option Bool)) (Primrec.const none) Primrec₂.right).of_eq fun n ↦ by
      rcases Encodable.decode (α := Option Bool) n with _ | _ | _ <;> rfl
  have hsim : Primrec fun a : A ↦
      twoRegime_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (a.2.2.take a.2.1)))
        (a.2.2.drop a.2.1) a.1.2 (a.1.2.length - 1) :=
    (Primrec.option_bind hev (hdec.comp Primrec.snd).to₂).of_eq fun a ↦ by
      dsimp only [twoRegime_simStep]
      rcases Nat.Partrec.Code.evaln _ _ _ with _ | n <;> rfl
  have htrue : Primrec fun q : List Bool × List Bool ↦
      (decodePrefixBinNat q.1).bind fun p ↦ if p.1 ≤ p.2.length then
        twoRegime_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (p.2.take p.1)))
          (p.2.drop p.1) q.2 (q.2.length - 1) else none :=
    Primrec.option_bind (primrec_decodePrefixBinNat.comp Primrec.fst)
      (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
        hsim (Primrec.const none)).to₂
  have hfalse : Primrec fun q : (List Bool × List Bool) × Bool ↦ q.1.2[1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)
  refine (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
    (Primrec.const none) (Primrec.cond Primrec.snd (htrue.comp Primrec.fst) hfalse).to₂).of_eq
    fun q ↦ by dsimp only [twoRegime_gatePrefixFn]; rcases q.2[0]? with _ | (_ | _) <;> rfl

private noncomputable def twoRegime_gateCode : Nat.Partrec.Code :=
  ofComputablePrefixFn twoRegime_primrec_gatePrefixFn.to_comp

private noncomputable def twoRegime_gateProg (p : List Bool) : List Bool :=
  match parseOracleProg p with
  | some (_, c, arg) => encodeCompactProg twoRegime_gateCode
      (prefixBinNat (Encodable.encode c).bits.length ++ (Encodable.encode c).bits ++ arg)
  | none => defaultProg

private noncomputable def twoRegime_gateOverhead : ℕ :=
  1 + (prefixBinNat (Encodable.encode twoRegime_gateCode).bits.length).length +
    (Encodable.encode twoRegime_gateCode).bits.length + 6

private lemma twoRegime_gateProg_spec {p : List Bool} (hp : IsTotalProg p) :
    twoRegime_gateProg p ∈ ValidOracleProg ∧
      (twoRegime_gateProg p).length ≤ p.length + 3 * Nat.log2 p.length + twoRegime_gateOverhead ∧
      (∀ z : ℕ → Bool, z 0 = false → evalOracleProg (twoRegime_gateProg p) z = Part.some (z 1)) ∧
      (∀ z : ℕ → Bool, z 0 = true →
        evalOracleProg (twoRegime_gateProg p) z = evalOracleProg p z) := by
  rcases Option.isSome_iff_exists.mp (mem_validOracleProg_iff.mp hp.mem_valid) with
    ⟨⟨tag, c, arg⟩, hparse⟩
  let data := prefixBinNat (Encodable.encode c).bits.length ++ (Encodable.encode c).bits ++ arg
  have hdef : twoRegime_gateProg p = encodeCompactProg twoRegime_gateCode data := by
    simp [twoRegime_gateProg, hparse, data]
  have hdata_le : data.length ≤ p.length := by
    rw [parseOracleProg_eq_some_iff.mp hparse]; cases tag <;> simp only [Bool.cond_false,
      Bool.cond_true, length_encodeCompactProg, length_encodeGeneralProg, data,
      List.length_append] <;> omega
  have hlen : (twoRegime_gateProg p).length ≤
      p.length + 3 * Nat.log2 p.length + twoRegime_gateOverhead := by
    rw [hdef, length_encodeCompactProg]
    have := length_prefixBinNat_le data.length
    have := Nat.log2_le_self (Nat.log2 data.length + 1)
    have h3 : Nat.log2 data.length ≤ Nat.log2 p.length := by
      rcases Nat.eq_zero_or_pos data.length with h0 | hpos <;>
        [simp [h0]; exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hpos.ne').trans hdata_le)]
    dsimp [twoRegime_gateOverhead]; omega
  refine ⟨by rw [hdef]; exact encodeCompactProg_mem_validOracleProg _ _, hlen,
    fun z hz0 ↦ ?_, fun z hz1 ↦ ?_⟩
  · rw [hdef, twoRegime_gateCode, evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
    let f (b : ℕ) := twoRegime_gatePrefixFn (data, prefixBits b z)
    have hf2 : f 2 = some (z 1) := by simp [f, twoRegime_gatePrefixFn, prefixBits_def, hz0]
    have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨2, z 1, hf2⟩
    refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
    rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨_ | _ | b, hb⟩
    · rw [Option.mem_def] at hb; simp [f, twoRegime_gatePrefixFn, prefixBits_def] at hb
    · rw [Option.mem_def] at hb; simp [f, twoRegime_gatePrefixFn, prefixBits_def, hz0] at hb
    · rw [Option.mem_def] at hb
      have hb' : f (b + 2) = some (z 1) := by
        simp [f, twoRegime_gatePrefixFn, prefixBits_def, hz0]
      exact Option.some.inj (hb.symm.trans hb')
  · have hp_ev := evalOracleProg_eq_some_evalTotalProg p hp z; set ans := evalTotalProg p hp z
    have hmem : ans ∈ Nat.rfindOpt (evalOracleStep c arg z) :=
      Part.eq_some_iff.mp (by rwa [evalOracleProg_def, hparse] at hp_ev)
    simp only [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hmem
    rcases hmem with ⟨s₀, hs₀_min, hs₀_eq⟩
    rw [hdef, twoRegime_gateCode, evalOracleProg_encodeCompactProg_ofComputablePrefixFn, hp_ev]
    let f (b : ℕ) := twoRegime_gatePrefixFn (data, prefixBits b z)
    have hf_ge {b} (hb : 1 ≤ b) : f b = evalOracleStep c arg z (b - 1) := by
      have htk : (List.ofFn fun i : Fin b ↦ z i).take (b - 1).unpair.1 =
          prefixBits (b - 1).unpair.1 z :=
        List.ext_getElem (by simp; have := Nat.unpair_left_le (b - 1); omega) fun j _ _ ↦ by
          simp [prefixBits_def]
      simp only [f, twoRegime_gatePrefixFn, prefixBits_def, hz1, data, List.append_assoc,
        List.getElem?_ofFn, List.length_ofFn, decodePrefixBinNat_prefixBinNat_append,
        Option.bind_some, ofBits_bits, Denumerable.ofNat_encode, List.take_left', List.drop_left',
        show 0 < b by omega, ↓reduceDIte, show (Encodable.encode c).bits.length ≤
          ((Encodable.encode c).bits ++ arg).length from by simp, ↓reduceIte]
      dsimp only [twoRegime_simStep]; rw [evalOracleStep_def, htk]; rfl
    have hdom : (Nat.rfindOpt f).Dom :=
      Nat.rfindOpt_dom.mpr ⟨s₀ + 1, ans, by rwa [hf_ge (by omega), Nat.add_sub_cancel]⟩
    refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
    have hmem' := Part.get_mem hdom
    simp only [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hmem'
    rcases hmem' with ⟨_ | b, hb_min, hb⟩
    · simp [f, twoRegime_gatePrefixFn, prefixBits_def] at hb
    · rw [hf_ge (by omega), Nat.add_sub_cancel] at hb
      have hb_le : b ≤ s₀ := not_lt.1 fun hgt ↦ by
        have hm : false ∈ (Part.some (f (s₀ + 1)).isSome : Part Bool) :=
          Nat.rfind_min hb_min (by omega : s₀ + 1 < b + 1)
        rw [Part.mem_some_iff, hf_ge (by omega), Nat.add_sub_cancel, hs₀_eq] at hm; cases hm
      have hs_le : s₀ ≤ b := not_lt.1 fun hlt ↦ by
        cases hgt : evalOracleStep c arg z b with
        | none => rw [hgt] at hb; cases hb
        | some _ => exact absurd (Nat.rfind_min hs₀_min hlt) (by simp [hgt])
      have hb_eq : b = s₀ := le_antisymm hb_le hs_le
      rw [hb_eq, hs₀_eq] at hb; exact (Option.some.inj hb).symm

private lemma twoRegime_mdlLength_le_gated {m : ℕ} (hm : 1 ≤ m)
    {S : Fin m → (ℕ → Bool) × Bool} (hS : SampleConsistent S)
    (h0 : ∀ i : Fin m, (S i).1 0 = false → (S i).2 = (S i).1 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    let m₁ := (Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true)).card
    let k₁ := (Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true ∧ (S i).2 = true)).card
    (mdlLength S : ℝ) ≤ (1 + η) * ((m₁ : ℝ) * binEntropyBits ((k₁ : ℝ) / m₁) +
      C_short * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1)) +
      ((twoRegimeBayesProg.length : ℝ) + (twoRegime_gateOverhead : ℝ) +
        6 * (1 - Real.log (η / 6))) := by
  classical
  intro m₁ k₁; let I₁ := Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true)
  have hlog_nn : 0 ≤ 6 * (1 - Real.log (η / 6)) := by
    linarith [Real.log_nonpos (by positivity : 0 ≤ η / 6) (by linarith : η / 6 ≤ 1)]
  by_cases hm₁ : m₁ = 0
  · have hAll0 (i : Fin m) : (S i).1 0 = false := Bool.eq_false_iff.2 fun h ↦
      Nat.not_lt.2 hm₁.le
        (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
    have hmdl : (mdlLength S : ℝ) ≤ twoRegimeBayesProg.length := by
      rw [mdlLength_def]
      exact_mod_cast mdlProgram_length_le twoRegimeBayesProg_mem_validOracleProg
        fun i ↦ by simp [evalOracleProg_twoRegimeBayesProg, hAll0 i, h0 i (hAll0 i)]
    have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
    have hlogd_nn : 0 ≤ Real.logb 2 (disambigPrefixLen S : ℝ) := by
      rcases Nat.eq_zero_or_pos (disambigPrefixLen S) with hz | hpos <;>
        [simp [hz]; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)]
    rw [show (m₁ : ℝ) = 0 by simp [hm₁], zero_mul, zero_add]
    nlinarith [mul_nonneg C_short_nonneg (by linarith :
      0 ≤ Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1),
      Nat.cast_nonneg (α := ℝ) twoRegime_gateOverhead]
  · let b := max (disambigPrefixLen S) 1
    have hdis := disambiguates_iff.mp
      ((disambiguates_disambigPrefixLen hS).mono (le_max_left _ 1))
    let w : I₁ → (Fin b → Bool) := fun i j ↦ (S i.1).1 j.1
    let U : Finset (Fin b → Bool) := Finset.univ.image w; let m' := U.card
    have hm'_pos : 1 ≤ m' := by
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hm₁) with ⟨i₁, hi₁⟩
      exact Finset.card_pos.mpr ⟨w ⟨i₁, hi₁⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hm'_le : m' ≤ m₁ := Finset.card_image_le.trans_eq (by simp [m₁, I₁])
    have hm₁_le : m₁ ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    let e : Fin m' ≃ U := U.equivFin.symm; let x' : Fin m' → (Fin b → Bool) := fun u ↦ (e u).1
    have hx'_inj : Function.Injective x' := fun _ _ h ↦ e.injective (Subtype.ext h)
    let rep : Fin m' → I₁ := fun u ↦ (Finset.mem_image.mp (e u).2).choose
    have hrep_w (u : Fin m') : w (rep u) = x' u := (Finset.mem_image.mp (e u).2).choose_spec.2
    have hrep_inj : Function.Injective rep :=
      fun _ _ h ↦ hx'_inj (by rw [← hrep_w _, ← hrep_w _, h])
    let y' : Fin m' → Bool := fun u ↦ (S (rep u).1).2
    let k' := (Finset.univ.filter (fun u : Fin m' ↦ y' u = true)).card
    have hk₁_le : k₁ ≤ m₁ := Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    have hent_le : (m' : ℝ) * binEntropyBits ((k' : ℝ) / m') ≤
        (m₁ : ℝ) * binEntropyBits ((k₁ : ℝ) / m₁) := by
      let R : Finset (Fin m) := Finset.univ.image fun u ↦ (rep u).1
      have hri : Function.Injective (fun u : Fin m' ↦ (rep u).1) :=
        fun _ _ h ↦ hrep_inj (Subtype.ext h)
      have hRs : R ⊆ I₁ := Finset.image_subset_iff.mpr fun u _ ↦ (rep u).2
      have hRc : R.card = m' := (Finset.card_image_of_injective _ hri).trans (Finset.card_fin m')
      have hRt : (R.filter (fun i ↦ (S i).2 = true)).card = k' := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hri]
      have hIf : (I₁.filter (fun i ↦ (S i).2 = true)).card = k₁ := by
        dsimp [k₁, I₁]; rw [Finset.filter_filter]
      have hkk : k' ≤ k₁ := by
        rw [← hRt, ← hIf]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hRs)
      have hnk : m' - k' ≤ m₁ - k₁ := by
        have hRsum := Finset.card_filter_add_card_filter_not (s := R) (fun i ↦ (S i).2 = true)
        have hIsum := Finset.card_filter_add_card_filter_not (s := I₁) (fun i ↦ (S i).2 = true)
        have hnot :=
          Finset.card_le_card (Finset.filter_subset_filter (fun i ↦ ¬(S i).2 = true) hRs)
        rw [hRt, hRc] at hRsum
        rw [hIf, show I₁.card = m₁ from rfl] at hIsum
        omega
      have hkm : k' ≤ m' := hRt ▸ (Finset.card_filter_le _ _).trans_eq hRc
      have hrem := removing_duplicates_entropy_le hk₁_le (by omega : k₁ - k' ≤ k₁)
        (by omega : (m₁ - k₁) - (m' - k') ≤ m₁ - k₁) (by omega)
      rwa [show m₁ - ((k₁ - k') + ((m₁ - k₁) - (m' - k'))) = m' by omega,
        show k₁ - (k₁ - k') = k' by omega] at hrem
    rcases short_hash_table m' b x' y' hx'_inj with ⟨pTilde, htotTilde, hinterpTilde, hlenTilde⟩
    rcases twoRegime_gateProg_spec htotTilde with ⟨hq_val, hq_len, hq_false, hq_true⟩
    have hmdl_le_q : mdlLength S ≤ (twoRegime_gateProg pTilde).length := by
      rw [mdlLength_def]; refine mdlProgram_length_le hq_val fun i ↦ ?_
      cases hbit : (S i).1 0; · rw [hq_false _ hbit, h0 i hbit]
      · have hi₁ : i ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbit⟩
        let u : Fin m' := e.symm ⟨w ⟨i, hi₁⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
        have hxu : x' u = w ⟨i, hi₁⟩ := by simp [x', u]
        have hSi : S (rep u).1 = S i := hdis (rep u).1 i <| by
          simp only [prefixBits_def, List.ofFn_inj]; funext j
          have := congrFun (hrep_w u) j; rwa [hxu] at this
        rw [hq_true _ hbit, hinterpTilde (S i).1 u (by simp [prefixBits_def, hxu, w]),
          show y' u = (S i).2 by dsimp [y']; rw [hSi]]
    have hlogm : Real.logb 2 (m' : ℝ) ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le
      (by norm_num) (by exact_mod_cast hm'_pos) (by exact_mod_cast hm'_le.trans hm₁_le)
    have hlogb : Real.logb 2 (b : ℝ) ≤ Real.logb 2 (disambigPrefixLen S : ℝ) := by
      rcases Nat.eq_zero_or_pos (disambigPrefixLen S) with h0 | hpos <;>
        [simp [b, h0]; rw [show b = disambigPrefixLen S from max_eq_left hpos]]
    have hpTilde_le : (pTilde.length : ℝ) ≤ (m₁ : ℝ) * binEntropyBits ((k₁ : ℝ) / m₁) +
        C_short * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1) := by
      nlinarith [C_short_nonneg]
    have hlog3 : 3 * (Nat.log2 pTilde.length : ℝ) ≤
        η * (pTilde.length : ℝ) + 6 * (1 - Real.log (η / 6)) := by
      rcases Nat.eq_zero_or_pos pTilde.length with h0 | hL; · simp [h0, hlog_nn]
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hl1 : (Nat.log2 pTilde.length : ℝ) * Real.log 2 ≤ Real.log (pTilde.length : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le hL.ne')
      have hl2 := Real.log_le_sub_one_of_pos
        (mul_pos (by positivity : 0 < η / 6) (Nat.cast_pos.mpr hL : (0 : ℝ) < pTilde.length))
      rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr hL).ne'] at hl2
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log2 pTilde.length)]
    have hq_real : (mdlLength S : ℝ) ≤ (pTilde.length : ℝ) + 3 * (Nat.log2 pTilde.length : ℝ) +
        (twoRegime_gateOverhead : ℝ) := by exact_mod_cast hmdl_le_q.trans hq_len
    nlinarith [Nat.cast_nonneg (α := ℝ) twoRegimeBayesProg.length]

private lemma twoRegime_filter_count_var (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (E : Set ((ℕ → Bool) × Bool)) (hE : MeasurableSet E)
    [DecidablePred (· ∈ E)] (m : ℕ) (hm : 1 ≤ m) :
    let D := twoRegimeSource α β hα hβ
    let P := iidSampleMeasure D m; let pE := D.real E
    let X : (Fin m → (ℕ → Bool) × Bool) → ℝ :=
      fun S ↦ ((Finset.univ.filter (fun i : Fin m ↦ S i ∈ E)).card : ℝ) / m
    Measurable X ∧ Integrable (fun S ↦ (X S - pE) ^ 2) P ∧
      ∫ S, (X S - pE) ^ 2 ∂P = pE * (1 - pE) / m := by
  intro D P pE X; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let I (i : Fin m) (S : Fin m → (ℕ → Bool) × Bool) : ℝ := E.indicator (fun _ ↦ 1) (S i)
  let Z (i : Fin m) (S : Fin m → (ℕ → Bool) × Bool) : ℝ := I i S - pE
  have hI_meas (i : Fin m) : Measurable (I i) := ((measurable_const :
    Measurable fun _ : (ℕ → Bool) × Bool ↦ (1 : ℝ)).indicator hE).comp (measurable_pi_apply i)
  have hI_int (i : Fin m) : Integrable (I i) P := Integrable.of_bound
    (hI_meas i).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ by by_cases h : S i ∈ E <;> simp [I, h])
  have hX_eq : X = fun S ↦ (∑ i : Fin m, I i S) / m := funext fun S ↦ by
    dsimp only [X, I]; rw [Finset.card_filter]; push_cast; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : S i ∈ E <;> simp [Set.indicator, h]
  have hI_exp (i : Fin m) : ∫ S, I i S ∂P = pE := by
    have hmap := integral_map (μ := P) (φ := fun S : Fin m → (ℕ → Bool) × Bool ↦ S i)
      (measurable_pi_apply i).aemeasurable ((measurable_const :
        Measurable fun _ : (ℕ → Bool) × Bool ↦ (1 : ℝ)).indicator hE).aestronglyMeasurable
    rw [map_eval_iidSampleMeasure i] at hmap
    rw [← hmap, integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
  have hZ_int (i : Fin m) : Integrable (Z i) P := (hI_int i).sub (integrable_const pE)
  have hZ_exp (i : Fin m) : ∫ S, Z i S ∂P = 0 := by
    rw [integral_sub (hI_int i) (integrable_const pE), hI_exp i, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hZ_sq_int (i j : Fin m) : Integrable (fun S ↦ Z i S * Z j S) P := Integrable.of_bound
    (((hI_meas i).sub measurable_const).mul
      ((hI_meas j).sub measurable_const)).aestronglyMeasurable
    1 (ae_of_all _ fun S ↦ by
      have hpE : pE ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hz (k : Fin m) : |Z k S| ≤ 1 := abs_le.2 (by
        have hI : I k S ∈ Icc (0 : ℝ) 1 := by by_cases h : S k ∈ E <;> simp [I, h]
        have hp_nn : 0 ≤ pE := measureReal_nonneg
        exact ⟨by linarith [hI.1, hpE], by linarith [hI.2, hp_nn]⟩)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hz i, hz j, abs_nonneg (Z i S), abs_nonneg (Z j S)])
  have hZ_diag (i : Fin m) : ∫ S, Z i S * Z i S ∂P = pE * (1 - pE) := by
    simp_rw [show ∀ S, Z i S * Z i S = (1 - 2 * pE) * I i S + pE ^ 2 from fun S ↦ by
      dsimp only [Z, I]; by_cases h : S i ∈ E <;> simp [h] <;> ring]
    rw [integral_add ((hI_int i).const_mul _) (integrable_const _), integral_const_mul,
      hI_exp i, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hZ_off (i j : Fin m) (hij : i ≠ j) : ∫ S, Z i S * Z j S ∂P = 0 := by
    have hind : IndepFun (Z i) (Z j) P :=
      ((iIndepFun_eval_iidSampleMeasure (D := D) m).indepFun hij).comp
        ((measurable_const.indicator hE).sub measurable_const)
        ((measurable_const.indicator hE).sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral (hZ_int i).aestronglyMeasurable
      (hZ_int j).aestronglyMeasurable, hZ_exp i, hZ_exp j, mul_zero]
  have hvar_eq : (fun S ↦ (X S - pE) ^ 2) =
      fun S ↦ (∑ i : Fin m, ∑ j : Fin m, Z i S * Z j S) / (m : ℝ) ^ 2 := funext fun S ↦ by
    have hsub : X S - pE = (∑ i : Fin m, Z i S) / m := by
      rw [hX_eq]; dsimp [Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    rw [hsub, div_pow, sq (∑ i : Fin m, Z i S), Finset.sum_mul_sum]
  refine ⟨hX_eq ▸ (Finset.measurable_sum Finset.univ (f := I) fun i _ ↦ hI_meas i).div_const m,
    hvar_eq ▸ (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hZ_sq_int i j).div_const _, ?_⟩
  rw [hvar_eq, integral_div, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hZ_sq_int i j]
  simp_rw [fun i : Fin m ↦ show ∫ S, ∑ j : Fin m, Z i S * Z j S ∂P = pE * (1 - pE) by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hZ_sq_int i j, Finset.sum_eq_single i]
    exacts [hZ_diag i, fun j _ hji ↦ hZ_off i j hji.symm, fun hi ↦ absurd (Finset.mem_univ i) hi],
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hm_ne]

private lemma tendsto_logb_lin_div_tight (a b : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (a * Real.logb 2 (m : ℝ) + b) / m) Filter.atTop (nhds 0) := by
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (a / Real.log 2)).add
    (by simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul b)
  simp only [mul_zero, add_zero] at h
  exact h.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ by simp [Real.logb]; ring⟩)

/-- Asymptotic upper bound on expected MDL description length per sample under
`twoRegimeSource α β hα hβ` for `0 < α < 1` and `0 < β ≤ 1 / 2`:
eventually `E[mdlLength S] / m ≤ α * H(β) + ε`. -/
theorem twoRegime_limsup_expected_mdlLength_div (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    let hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.trans (by norm_num)⟩
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      (∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m)) / m ≤
        α * binEntropyBits β + ε := by
  classical
  intro hα hβ ε hε
  let D := twoRegimeSource α β hα hβ
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * binEntropyBits (p.2 / p.1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (ContinuousAt.mul continuousAt_fst
    (continuous_binEntropyBits.continuousAt.comp (continuousAt_snd.div continuousAt_fst
      hα0.ne')) : ContinuousAt φ (α, α * β)) (ε / 4) (by linarith)
  let η := min 1 (ε / 4); have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let Cη : ℝ := (twoRegimeBayesProg.length : ℝ) + (twoRegime_gateOverhead : ℝ) +
    6 * (1 - Real.log (η / 6))
  let E₁ : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true}
  let E₂ : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true ∧ xy.2 = true}
  have hE₁ : MeasurableSet E₁ := twoRegime_mset_xy0 true
  have hE₂ : MeasurableSet E₂ := hE₁.inter (measurable_snd (measurableSet_singleton true))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp <| (Metric.tendsto_nhds.mp
    (twoRegime_tendsto_logb_quenchedPrefixLen_div α β hα hβ)) (ε / (16 * (C_short + 1)))
    (by have := C_short_nonneg; positivity)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp <| (Metric.tendsto_nhds.mp
    (tendsto_logb_lin_div_tight (2 * C_short) (2 * C_short + Cη))) (ε / 4) (by linarith)
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_logb_lin_div_tight 0 (4 * ((δ / 2) ^ 2)⁻¹))) (ε / 8) (by linarith))
  refine ⟨max 1 (max M₁ (max M₂ M₃)), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  let P := iidSampleMeasure D m
  let m₁Fn (S : Fin m → (ℕ → Bool) × Bool) := (Finset.univ.filter (fun i ↦ S i ∈ E₁)).card
  let k₁Fn (S : Fin m → (ℕ → Bool) × Bool) := (Finset.univ.filter (fun i ↦ S i ∈ E₂)).card
  let X₁ (S : Fin m → (ℕ → Bool) × Bool) : ℝ := (m₁Fn S : ℝ) / m
  let X₂ (S : Fin m → (ℕ → Bool) × Bool) : ℝ := (k₁Fn S : ℝ) / m
  let a := (1 + η) * m; let b := (1 + η) * C_short
  let K := (1 + η) * (C_short * (Real.logb 2 m + 1)) + Cη
  have hS_det0 : ∀ᵐ S ∂P, ∀ i : Fin m, (S i).1 0 = false → (S i).2 = (S i).1 1 :=
    ae_all_iff.2 fun i ↦ ae_iff.2 <| by
      have hmeas_bad : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.2 ≠ xy.1 1} :=
        (twoRegime_mset_xy0 false).inter ((measurable_snd.prodMk
          ((measurable_pi_apply 1).comp measurable_fst))
          (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2}))
      rw [show {S : Fin m → (ℕ → Bool) × Bool | ¬((S i).1 0 = false → (S i).2 = (S i).1 1)} =
          Function.eval i ⁻¹' {xy | xy.1 0 = false ∧ xy.2 ≠ xy.1 1} by ext; simp [not_imp],
        ← Measure.map_apply (measurable_pi_apply i) hmeas_bad, map_eval_iidSampleMeasure i]
      have hmap : Measurable fun p : (ℕ → Bool) × Bool ↦
          (p.1, if p.1 0 = false then p.1 1 else p.2) :=
        measurable_fst.prodMk <| Measurable.ite (twoRegime_mset_xy0 false)
          ((measurable_pi_apply 1).comp measurable_fst) measurable_snd
      rw [show D = twoRegimeSource α β hα hβ from rfl, twoRegimeSource_def,
        Measure.map_apply hmap hmeas_bad]
      have hpre_empty : (fun p : (ℕ → Bool) × Bool ↦
          (p.1, if p.1 0 = false then p.1 1 else p.2)) ⁻¹'
          {xy | xy.1 0 = false ∧ xy.2 ≠ xy.1 1} = ∅ := by
        ext ⟨x, z⟩; simp (config := {contextual := true})
      rw [hpre_empty, measure_empty]
  have hae_bd : ∀ᵐ S ∂P, (mdlLength S : ℝ) ≤
      a * φ (X₁ S, X₂ S) + b * Real.logb 2 (disambigPrefixLen S : ℝ) + K := by
    filter_upwards [ae_sampleConsistent_of_labelConsistent
      (labelConsistent_twoRegimeSource α β hα hβ) m, hS_det0] with S hSc hS0
    have hraw := twoRegime_mdlLength_le_gated hm1 hSc hS0 hη_pos hη_le1
    have hφ_eq : (m : ℝ) * φ (X₁ S, X₂ S) =
        (m₁Fn S : ℝ) * binEntropyBits ((k₁Fn S : ℝ) / m₁Fn S) := by
      dsimp only [φ, X₁, X₂]; by_cases hm₁ : m₁Fn S = 0; · simp [hm₁]
      · have : (m₁Fn S : ℝ) ≠ 0 := by positivity
        rw [div_div_div_cancel_right₀ hm_pos.ne']; field_simp [hm_pos.ne']
    dsimp only [m₁Fn, k₁Fn, E₁, E₂] at hφ_eq; simp only [Set.mem_ofPred_eq] at hφ_eq
    dsimp only at hraw; rw [← hφ_eq] at hraw; exact hraw.trans_eq (by dsimp [a, b, K, Cη]; ring)
  have hφ_bd (S : Fin m → (ℕ → Bool) × Bool) : 0 ≤ φ (X₁ S, X₂ S) ∧ φ (X₁ S, X₂ S) ≤ 1 := by
    dsimp only [φ, X₁, X₂]; by_cases hm₁ : m₁Fn S = 0; · simp [hm₁]
    · have hk_le : k₁Fn S ≤ m₁Fn S := Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      have hm_le : m₁Fn S ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      have h1 : (k₁Fn S : ℝ) / m / ((m₁Fn S : ℝ) / m) ≤ 1 := by
        rw [div_div_div_cancel_right₀ hm_pos.ne']; exact div_le_one_of_le₀
          (by exact_mod_cast hk_le) (by positivity)
      exact ⟨mul_nonneg (by positivity) (binEntropyBits_nonneg (by positivity) h1),
        ((mul_le_mul_of_nonneg_left (binEntropyBits_le_one _) (by positivity)).trans_eq
          (mul_one _)).trans (div_le_one_of_le₀ (by exact_mod_cast hm_le) (by positivity))⟩
  obtain ⟨hX₁_m, hvar₁_int, hvar₁_eq⟩ := twoRegime_filter_count_var α β hα hβ E₁ hE₁ m hm1
  obtain ⟨hX₂_m, hvar₂_int, hvar₂_eq⟩ := twoRegime_filter_count_var α β hα hβ E₂ hE₂ m hm1
  have hD₁ : D.real E₁ = α := by simpa [D, E₁] using twoRegime_real_x0 α β hα hβ true
  have hD₂ : D.real E₂ = α * β := by simpa [D, E₂] using twoRegime_real_true_univ α β hα hβ true
  rw [hD₁] at hvar₁_int hvar₁_eq
  rw [hD₂] at hvar₂_int hvar₂_eq
  have hφ_int : Integrable (fun S ↦ φ (X₁ S, X₂ S)) P := Integrable.of_bound
    (hX₁_m.mul
      (continuous_binEntropyBits.measurable.comp (hX₂_m.div hX₁_m))).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ (Real.norm_of_nonneg (hφ_bd S).1).trans_le (hφ_bd S).2)
  have hdiff_bd (S : Fin m → (ℕ → Bool) × Bool) : φ (X₁ S, X₂ S) ≤ α * binEntropyBits β +
      ε / 4 + (2 / (δ / 2) ^ 2) * ((X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2) := by
    by_cases hclose : dist (X₁ S, X₂ S) (α, α * β) < δ
    · have hlt : dist (φ (X₁ S, X₂ S)) (φ (α, α * β)) < ε / 4 := hδ hclose
      have hpt : φ (α, α * β) = α * binEntropyBits β := by
        dsimp [φ]; rw [mul_div_cancel_left₀ β hα0.ne']
      rw [Real.dist_eq, hpt] at hlt
      linarith [(abs_lt.mp hlt).2, show 0 ≤ (2 / (δ / 2) ^ 2) *
        ((X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2) by positivity]
    · have hdist : δ ≤ max |X₁ S - α| |X₂ S - α * β| := by
        simpa [Prod.dist_eq, Real.dist_eq] using not_lt.mp hclose
      have hsq : δ ^ 2 ≤ (X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2 := by
        rcases le_max_iff.mp hdist with h | h <;> nlinarith [sq_abs (X₁ S - α),
          sq_abs (X₂ S - α * β), sq_nonneg (X₁ S - α), sq_nonneg (X₂ S - α * β)]
      have h8 : (2 / (δ / 2) ^ 2) * δ ^ 2 = 8 := by field_simp [hδ_pos.ne']; ring
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / (δ / 2) ^ 2)
      linarith [(hφ_bd S).2, mul_nonneg hα0.le (binEntropyBits_nonneg hβ.1 hβ.2)]
  have hφ_exp_le : ∫ S, φ (X₁ S, X₂ S) ∂P ≤ α * binEntropyBits β + 3 * ε / 8 := by
    let c₀ := α * binEntropyBits β + ε / 4; let kV := 2 / (δ / 2) ^ 2
    have hv12 : Integrable (fun S ↦ (X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2) P :=
      hvar₁_int.add hvar₂_int
    have hv_int : Integrable (fun S ↦ kV * ((X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2)) P :=
      hv12.const_mul kV
    have hsum_int : Integrable (fun S ↦ c₀ + kV * ((X₁ S - α) ^ 2 + (X₂ S - α * β) ^ 2)) P :=
      (integrable_const c₀).add hv_int
    have hmono := integral_mono hφ_int hsum_int hdiff_bd
    rw [integral_add (integrable_const c₀) hv_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_add hvar₁_int hvar₂_int, hvar₁_eq, hvar₂_eq] at hmono
    have hbd : 4 * ((δ / 2) ^ 2)⁻¹ * (m : ℝ)⁻¹ ≤ ε / 8 := by
      have h := (hM₃ m (by omega)).le
      rw [Real.dist_eq, zero_mul, zero_add, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv] using h
    have hv1_le : α * (1 - α) ≤ 1 := by nlinarith
    have hv2_le : (α * β) * (1 - α * β) ≤ 1 := by
      have hαβ_nn : 0 ≤ α * β := mul_nonneg hα.1 hβ.1
      have hαβ_le : α * β ≤ 1 := (mul_le_of_le_one_right hα.1 hβ.2).trans hα.2
      nlinarith
    have htail_le : kV * (α * (1 - α) / m + (α * β) * (1 - α * β) / m) ≤ ε / 8 := by
      have hsum_le : α * (1 - α) / m + (α * β) * (1 - α * β) / m ≤ 2 * (m : ℝ)⁻¹ := by
        rw [← add_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hkv_le := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ kV)
      have heq : kV * (2 * (m : ℝ)⁻¹) = 4 * ((δ / 2) ^ 2)⁻¹ * (m : ℝ)⁻¹ := by
        dsimp [kV]; field_simp [hδ_pos.ne', hm_pos.ne']; ring
      linarith
    dsimp only [c₀] at hmono; linarith
  have hlog_int := twoRegime_integrable_logb_disambigPrefixLen α β hα hβ hm1
  have hmdl_int := integrable_mdlLength (labelConsistent_twoRegimeSource α β hα hβ) hm1 hlog_int
  have h12_int : Integrable
      (fun S ↦ a * φ (X₁ S, X₂ S) + b * Real.logb 2 (disambigPrefixLen S : ℝ)) P :=
    (hφ_int.const_mul a).add (hlog_int.const_mul b)
  have hadd_int : Integrable (fun S ↦ a * φ (X₁ S, X₂ S) +
      b * Real.logb 2 (disambigPrefixLen S : ℝ) + K) P := h12_int.add (integrable_const K)
  have hdiv_le : (∫ S, (mdlLength S : ℝ) ∂P) / m ≤ (1 + η) * (∫ S, φ (X₁ S, X₂ S) ∂P) +
      b * (Real.logb 2 (quenchedPrefixLen D m) / m) + b * (Real.logb 2 m + 1) / m + Cη / m := by
    rw [div_le_iff₀ hm_pos]; refine (integral_mono_ae hmdl_int hadd_int hae_bd).trans_eq ?_
    rw [integral_add h12_int (integrable_const K),
      integral_add (hφ_int.const_mul a) (hlog_int.const_mul b),
      integral_const_mul, integral_const_mul, ← logb_quenchedPrefixLen, integral_const,
      probReal_univ, smul_eq_mul, one_mul]; dsimp only [a, b, K]; field_simp [hm_pos.ne']; ring
  have hb_le : b ≤ 2 * C_short := by dsimp [b]; nlinarith [C_short_nonneg]
  have hq_bd : b * (Real.logb 2 (quenchedPrefixLen D m) / m) ≤ ε / 8 := by
    have hq := (le_abs_self _).trans (by
      have := (hM₁ m (by omega)).le; rwa [Real.dist_eq, sub_zero] at this)
    have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg (by linarith : 0 ≤ 1 + η) C_short_nonneg)
    have h2 : b * (ε / (16 * (C_short + 1))) ≤ 2 * (C_short + 1) * (ε / (16 * (C_short + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by have := C_short_nonneg; positivity)
    have hcs : C_short + 1 ≠ 0 := by linarith [C_short_nonneg]
    exact (h1.trans h2).trans_eq (by field_simp [hcs]; ring)
  have hrem_bd : b * (Real.logb 2 m + 1) / m + Cη / m ≤ ε / 4 := by
    have hm_abs := (le_abs_self _).trans (by
      have := (hM₂ m (by omega)).le; rwa [Real.dist_eq, sub_zero] at this)
    have hcs_nn : 0 ≤ (Real.logb 2 (m : ℝ) + 1) / m := div_nonneg (add_nonneg
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)) zero_le_one) hm_pos.le
    calc b * (Real.logb 2 m + 1) / m + Cη / m = b * ((Real.logb 2 m + 1) / m) + Cη / m := by ring
      _ ≤ (2 * C_short) * ((Real.logb 2 m + 1) / m) + Cη / m :=
          add_le_add (mul_le_mul_of_nonneg_right hb_le hcs_nn) le_rfl
      _ = (2 * C_short * Real.logb 2 (m : ℝ) + (2 * C_short + Cη)) / m := by ring
      _ ≤ ε / 4 := hm_abs
  have hphi_nn : 0 ≤ ∫ S, φ (X₁ S, X₂ S) ∂P := integral_nonneg fun S ↦ (hφ_bd S).1
  have hphi_le1 : ∫ S, φ (X₁ S, X₂ S) ∂P ≤ 1 := by
    simpa using integral_mono hφ_int (integrable_const (1 : ℝ)) fun S ↦ (hφ_bd S).2
  nlinarith [hφ_exp_le, min_le_right 1 (ε / 4)]

end TwoRegimeUpper

/-! ### 3. Variational KL lower bound and convergence for `0 < α < 1`, `0 < β ≤ 1 / 2` -/

section TwoRegimeLower

/-- Normalized regime-0 error rate
`P(X 0 = false ∧ evalProgBool w X ≠ X 1) / (1 - α)` under `twoRegimeMarginal α hα`. -/
noncomputable def twoRegime_d0 (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) : ℝ :=
  (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ evalProgBool w x ≠ x 1} / (1 - α)

lemma twoRegime_d0_def (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    twoRegime_d0 α hα w =
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ evalProgBool w x ≠ x 1} /
        (1 - α) := by rfl

/-- Normalized regime-1 `true` prediction rate
`P(X 0 = true ∧ evalProgBool w X = true) / α` under `twoRegimeMarginal α hα`. -/
noncomputable def twoRegime_d1 (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) : ℝ :=
  (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = true ∧ evalProgBool w x = true} / α

lemma twoRegime_d1_def (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    twoRegime_d1 α hα w =
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = true ∧ evalProgBool w x = true} /
        α := by rfl

/-- `twoRegime_d0 α hα w` lies in `[0, 1]` for all `α ∈ [0, 1]` and `w : List Bool`. -/
lemma twoRegime_d0_mem_Icc {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    twoRegime_d0 α hα w ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp [twoRegime_d0_def]
  · have h1α : 0 < 1 - α := sub_pos.2 hα1
    refine ⟨div_nonneg measureReal_nonneg h1α.le, (div_le_one h1α).2 ?_⟩
    have hs : {x : ℕ → Bool | x 0 = false ∧ evalProgBool w x ≠ x 1} ⊆
        {x | x 0 = false} := fun _ h ↦ h.1
    have hle := (measureReal_mono hs (measure_ne_top _ _)).trans_eq
      (twoRegimeMarginal_bit0 α hα false).2
    simpa using hle

/-- `twoRegime_d1 α hα w` lies in `[0, 1]` for all `α ∈ [0, 1]` and `w : List Bool`. -/
lemma twoRegime_d1_mem_Icc {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    twoRegime_d1 α hα w ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp [twoRegime_d1_def]
  · refine ⟨div_nonneg measureReal_nonneg hα0.le, (div_le_one hα0).2 ?_⟩
    have hs : {x : ℕ → Bool | x 0 = true ∧ evalProgBool w x = true} ⊆
        {x | x 0 = true} := fun _ h ↦ h.1
    have hle := (measureReal_mono hs (measure_ne_top _ _)).trans_eq
      (twoRegimeMarginal_bit0 α hα true).2
    simpa using hle

private lemma twoRegime_popError_eq_d0_d1 {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    popError (twoRegimeSource α β hα hβ) w =
      (1 - α) * twoRegime_d0 α hα w + α * (1 - 2 * β) * twoRegime_d1 α hα w + α * β := by
  intro hα
  rw [twoRegime_popError_eq, twoRegime_d0_def, twoRegime_d1_def]
  field_simp [(sub_pos.2 hα1).ne', hα0.ne']

private lemma twoRegime_prob_agree_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (w : List Bool) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    (twoRegimeSource α β hα hβ).real {xy | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2} =
      (1 - α) * (1 - twoRegime_d0 α hα w) ∧
    (twoRegimeSource α β hα hβ).real
        {xy | xy.1 0 = true ∧ xy.2 = false ∧ evalProgBool w xy.1 = xy.2} =
      α * (1 - β) * (1 - twoRegime_d1 α hα w) ∧
    (twoRegimeSource α β hα hβ).real
        {xy | xy.1 0 = true ∧ xy.2 = true ∧ evalProgBool w xy.1 = xy.2} =
      α * β * twoRegime_d1 α hα w := by
  intro hα
  let S₀ (f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = false ∧ xy.1 ∈ {x | evalProgBool w x = f0} ∧ xy.2 = y}
  let S₁ (f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = true ∧ xy.1 ∈ {x | evalProgBool w x = f0} ∧ xy.2 = y}
  have hm (b : Bool) : MeasurableSet {x : ℕ → Bool | evalProgBool w x = b} :=
    (measurable_evalProgBool w) (measurableSet_singleton b)
  have hS₀tt : MeasurableSet (S₀ true true) := by
    rw [show S₀ true true = {xy | xy.1 0 = false} ∩
        (Prod.fst ⁻¹' {x | evalProgBool w x = true} ∩ Prod.snd ⁻¹' {true}) by
      ext ⟨x, z⟩; simp [S₀]]
    exact (twoRegime_mset_xy0 false).inter
      ((measurable_fst (hm true)).inter (measurable_snd (measurableSet_singleton true)))
  have hd : Disjoint (S₀ false false) (S₀ true true) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by simp_all [S₀]
  have hs0 : {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2} =
      S₀ false false ∪ S₀ true true := by
    ext ⟨x, y⟩; cases y <;> cases hw : evalProgBool w x <;> simp [S₀, hw]
  have hs1 (y : Bool) : {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y ∧
      evalProgBool w xy.1 = xy.2} = S₁ y y := by
    ext ⟨x, y'⟩; cases y <;> cases y' <;> cases hw : evalProgBool w x <;> simp [S₁, hw]
  refine ⟨?_, ?_, ?_⟩
  · have hP : Measurable fun x : ℕ → Bool ↦ decide (evalProgBool w x = x 1) :=
      (Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ decide (q.1 = q.2)).comp
        ((measurable_evalProgBool w).prodMk (measurable_pi_apply 1))
    have hsp := twoRegime_split_bit α hα false hP
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] at hsp
    have hd_m : Disjoint
        {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ evalProgBool w x = false}
        {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ evalProgBool w x = true} :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ by simp_all
    have hm_t :
        MeasurableSet {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ evalProgBool w x = true} := by
      rw [show {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ evalProgBool w x = true} =
          {x | x 0 = false} ∩ ({x | x 1 = true} ∩ {x | evalProgBool w x = true}) by ext x; simp]
      exact (twoRegime_mset_bit0 false).inter
        ((((measurable_pi_apply 1 : Measurable fun x : ℕ → Bool ↦ x 1)
          (measurableSet_singleton true))).inter (hm true))
    have hu : (twoRegimeMarginal α hα).real
          {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ evalProgBool w x = false} +
        (twoRegimeMarginal α hα).real
          {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ evalProgBool w x = true} =
        (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ evalProgBool w x = x 1} := by
      rw [← measureReal_union hd_m hm_t]
      congr 1; ext x
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hw : evalProgBool w x <;> simp_all
    rw [hs0, measureReal_union hd hS₀tt, twoRegime_real_false α β hα hβ (hm false) false,
      twoRegime_real_false α β hα hβ (hm true) true]
    simp only [mem_ofPred_eq] at hu ⊢
    rw [twoRegime_d0_def, mul_sub, mul_one, mul_div_cancel₀ _ (sub_pos.2 hα1).ne']
    linarith [hu, hsp]
  · have hsp := twoRegime_split_bit α hα true (measurable_evalProgBool w)
    simp only [↓reduceIte] at hsp
    rw [hs1 false, twoRegime_real_true α β hα hβ (hm false) false]
    simp only [Bool.false_eq_true, ↓reduceIte, show ({x : ℕ → Bool | x 0 = true} ∩
      {x | evalProgBool w x = false}) = {x | x 0 = true ∧ evalProgBool w x = false} by ext; simp]
    rw [twoRegime_d1_def,
      show (twoRegimeMarginal α hα).real {x | x 0 = true ∧ evalProgBool w x = false} =
        α - (twoRegimeMarginal α hα).real {x | x 0 = true ∧ evalProgBool w x = true} by linarith]
    field_simp [hα0.ne']
  · rw [hs1 true, twoRegime_real_true α β hα hβ (hm true) true]
    simp only [↓reduceIte, show ({x : ℕ → Bool | x 0 = true} ∩ {x | evalProgBool w x = true}) =
      {x | x 0 = true ∧ evalProgBool w x = true} by ext; simp]
    rw [twoRegime_d1_def]; field_simp [hα0.ne']

/-- Expected normalized regime-0 error rate `E[twoRegime_d0 (mdlProgram S)]` over an i.i.d.
sample of size `m` from `twoRegimeSource α β hα hβ`. -/
noncomputable def twoRegime_dBar0 (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) : ℝ :=
  ∫ S, twoRegime_d0 α hα (mdlProgram S) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m)

lemma twoRegime_dBar0_def (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    twoRegime_dBar0 α β hα hβ m =
      ∫ S, twoRegime_d0 α hα (mdlProgram S)
        ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) := by
  rfl

/-- Expected normalized regime-1 `true` rate `E[twoRegime_d1 (mdlProgram S)]` over an i.i.d.
sample of size `m` from `twoRegimeSource α β hα hβ`. -/
noncomputable def twoRegime_dBar1 (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) : ℝ :=
  ∫ S, twoRegime_d1 α hα (mdlProgram S) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m)

lemma twoRegime_dBar1_def (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    twoRegime_dBar1 α β hα hβ m =
      ∫ S, twoRegime_d1 α hα (mdlProgram S)
        ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) := by
  rfl

private lemma twoRegime_d_int {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    Integrable (fun S : Fin m → (ℕ → Bool) × Bool ↦ f (mdlProgram S))
      (iidSampleMeasure (twoRegimeSource α β hα hβ) m) :=
  Integrable.of_bound ((Measurable.of_discrete (α := List Bool) (f := f)).comp
    measurable_mdlProgram).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ by rw [Real.norm_of_nonneg (hf _).1]; exact (hf _).2)

private lemma twoRegime_dBar_mem_Icc {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    ∫ S, f (mdlProgram S) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun _ ↦ (hf _).1, by
    simpa using integral_mono (twoRegime_d_int hα hβ f hf m) (integrable_const 1)
      fun _ ↦ (hf _).2⟩

/-- `twoRegime_dBar0 α β hα hβ m` lies in `[0, 1]`. -/
lemma twoRegime_dBar0_mem_Icc {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (m : ℕ) : twoRegime_dBar0 α β hα hβ m ∈ Icc (0 : ℝ) 1 := by
  rw [twoRegime_dBar0_def]
  exact twoRegime_dBar_mem_Icc hα hβ (twoRegime_d0 α hα) (twoRegime_d0_mem_Icc hα) m

/-- `twoRegime_dBar1 α β hα hβ m` lies in `[0, 1]`. -/
lemma twoRegime_dBar1_mem_Icc {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (m : ℕ) : twoRegime_dBar1 α β hα hβ m ∈ Icc (0 : ℝ) 1 := by
  rw [twoRegime_dBar1_def]
  exact twoRegime_dBar_mem_Icc hα hβ (twoRegime_d1 α hα) (twoRegime_d1_mem_Icc hα) m

private lemma twoRegime_ae_d_eq {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {m : ℕ} (d : List Bool → ℝ) (hd : ∀ w, d w ∈ Icc (0 : ℝ) 1) (c : ℝ) (hc : c = 0 ∨ c = 1)
    (hint : ∫ S, d (mdlProgram S) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) = c) :
    ∀ᵐ S ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m), d (mdlProgram S) = c := by
  have hm_int := twoRegime_d_int hα hβ d hd m
  rcases hc with rfl | rfl
  · exact (integral_eq_zero_iff_of_nonneg (fun S ↦ (hd _).1) hm_int).1 hint
  · refine ((integral_eq_zero_iff_of_nonneg (fun S ↦ sub_nonneg.2 (hd _).2)
      ((integrable_const 1).sub hm_int)).1 ?_).mono fun _ h ↦ by dsimp at h; linarith
    rw [integral_sub (integrable_const 1) hm_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hint, sub_self]

private lemma twoRegime_not_ae_false_agree_null {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hα1 : α < 1) (hβ : β ∈ Icc (0 : ℝ) 1) {m : ℕ} (i₀ : Fin m)
    (hae : ∀ᵐ S ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m),
      twoRegimeMarginal α hα {x : ℕ → Bool | x 0 = false ∧ evalProgBool (mdlProgram S) x = x 1}
        = 0) :
    False := by
  let D := twoRegimeSource α β hα hβ; let P := iidSampleMeasure D m
  have haeI := (isInterpolatingRule_iff.1
    (isInterpolatingRule_mdlProgram (labelConsistent_twoRegimeSource α β hα hβ) m)).2
  let Bad := ⋃ w : {w | twoRegimeMarginal α hα {x | x 0 = false ∧ evalProgBool w x = x 1} = 0},
    {S : Fin m → (ℕ → Bool) × Bool | (S i₀).1 0 = false ∧ evalProgBool w.1 (S i₀).1 = (S i₀).1 1}
  have hBad_null : P Bad = 0 := measure_iUnion_null fun w ↦ by
    have hmap : P.map (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) =
        twoRegimeMarginal α hα := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i₀), map_eval_iidSampleMeasure i₀]
      exact fst_twoRegimeSource α β hα hβ
    have hm_set : MeasurableSet
        ({x : ℕ → Bool | x 0 = false} ∩ {x | evalProgBool w.1 x = x 1}) :=
      (twoRegime_mset_bit0 false).inter (((measurable_evalProgBool w.1).prodMk
        (measurable_pi_apply 1))
        (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2}))
    rw [show {S | (S i₀).1 0 = false ∧ evalProgBool w.1 (S i₀).1 = (S i₀).1 1} =
        (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) ⁻¹'
          ({x : ℕ → Bool | x 0 = false} ∩ {x | evalProgBool w.1 x = x 1}) by ext S; simp,
      ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply i₀)) hm_set, hmap]
    exact w.2
  have hae_not : ∀ᵐ S ∂P, S ∉ Bad := ae_iff.2 (by convert hBad_null using 2; ext S; simp)
  have hae0 : ∀ᵐ S ∂P, ¬((S i₀).1 0 = false ∧ (S i₀).2 = (S i₀).1 1) := by
    filter_upwards [hae, hae_not, haeI] with S hgw hnot hI
    rintro ⟨hx, hy⟩
    exact hnot (mem_iUnion.2 ⟨⟨mdlProgram S, hgw⟩, hx, by rw [hI.evalProgBool_eq i₀, hy]⟩)
  have hmfib : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.2 = xy.1 1} :=
    (twoRegime_mset_xy0 false).inter ((measurable_snd.prodMk
      ((measurable_pi_apply 1).comp measurable_fst))
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2}))
  have hD_zero : D {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.2 = xy.1 1} = 0 := by
    rw [← map_eval_iidSampleMeasure (D := D) i₀,
      Measure.map_apply (measurable_pi_apply i₀) hmfib]
    simpa using ae_iff.1 hae0
  have hD_eq : D {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.2 = xy.1 1} =
      twoRegimeMarginal α hα {x : ℕ → Bool | x 0 = false} := by
    have hmap : Measurable fun p : (ℕ → Bool) × Bool ↦
        (p.1, if p.1 0 = false then p.1 1 else p.2) :=
      measurable_fst.prodMk <| Measurable.ite (twoRegime_mset_xy0 false)
        ((measurable_pi_apply 1).comp measurable_fst) measurable_snd
    have hpre : (fun p : (ℕ → Bool) × Bool ↦
        (p.1, if p.1 0 = false then p.1 1 else p.2)) ⁻¹'
        {xy | xy.1 0 = false ∧ xy.2 = xy.1 1} =
        {x : ℕ → Bool | x 0 = false} ×ˢ (univ : Set Bool) :=
      by ext ⟨x, z⟩; simp (config := {contextual := true})
    rw [show D = twoRegimeSource α β hα hβ from rfl, twoRegimeSource_def,
      Measure.map_apply hmap hmfib, hpre, Measure.prod_prod, measure_univ, mul_one]
  rw [hD_eq, (twoRegimeMarginal_bit0 α hα false).1] at hD_zero
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_eq_zero] at hD_zero; linarith

private lemma twoRegime_not_ae_true_fiber_null {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (i₀ : Fin m) (y : Bool)
    (hae : ∀ᵐ S ∂(iidSampleMeasure (twoRegimeSource α β ⟨hα0.le, hα1.le⟩ ⟨hβ0.le, hβ1.le⟩) m),
      twoRegimeMarginal α ⟨hα0.le, hα1.le⟩
        {x : ℕ → Bool | x 0 = true ∧ evalProgBool (mdlProgram S) x = y} = 0) :
    False := by
  let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  let hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.le⟩
  let D := twoRegimeSource α β hα hβ; let P := iidSampleMeasure D m
  have haeI := (isInterpolatingRule_iff.1
    (isInterpolatingRule_mdlProgram (labelConsistent_twoRegimeSource α β hα hβ) m)).2
  let Bad := ⋃ w : {w | twoRegimeMarginal α hα {x | x 0 = true ∧ evalProgBool w x = y} = 0},
    {S : Fin m → (ℕ → Bool) × Bool | (S i₀).1 0 = true ∧ evalProgBool w.1 (S i₀).1 = y}
  have hBad_null : P Bad = 0 := measure_iUnion_null fun w ↦ by
    have hmap : P.map (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) =
        twoRegimeMarginal α hα := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i₀), map_eval_iidSampleMeasure i₀]
      exact fst_twoRegimeSource α β hα hβ
    rw [show {S | (S i₀).1 0 = true ∧ evalProgBool w.1 (S i₀).1 = y} =
        (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) ⁻¹'
          ({x : ℕ → Bool | x 0 = true} ∩ evalProgBool w.1 ⁻¹' {y}) by ext S; simp,
      ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply i₀))
        ((twoRegime_mset_bit0 true).inter
          ((measurable_evalProgBool w.1) (measurableSet_singleton y))),
      hmap]
    exact w.2
  have hae_not : ∀ᵐ S ∂P, S ∉ Bad := ae_iff.2 (by convert hBad_null using 2; ext S; simp)
  have hae0 : ∀ᵐ S ∂P, ¬((S i₀).1 0 = true ∧ (S i₀).2 = y) := by
    filter_upwards [hae, hae_not, haeI] with S hgw hnot hI
    rintro ⟨hx, hy⟩
    exact hnot (mem_iUnion.2 ⟨⟨mdlProgram S, hgw⟩, hx, by rw [hI.evalProgBool_eq i₀, hy]⟩)
  have hmfib : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y} := by
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y} =
        {xy : (ℕ → Bool) × Bool | xy.1 0 = true} ∩ Prod.snd ⁻¹' {y} by ext ⟨x, z⟩; simp]
    exact (twoRegime_mset_xy0 true).inter (measurable_snd (measurableSet_singleton y))
  have hD_zero : D {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y} = 0 := by
    rw [← map_eval_iidSampleMeasure (D := D) i₀,
      Measure.map_apply (measurable_pi_apply i₀) hmfib]
    simpa using ae_iff.1 hae0
  have hev := twoRegime_apply_true α β hα hβ MeasurableSet.univ y
  rw [inter_univ, (twoRegimeMarginal_bit0 α hα true).1] at hev
  rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y} =
      {xy | xy.1 0 = true ∧ xy.1 ∈ univ ∧ xy.2 = y} by ext; simp, hev] at hD_zero
  rcases mul_eq_zero.mp hD_zero with h | h
  · simp only [↓reduceIte, ENNReal.ofReal_eq_zero] at h; linarith
  · cases y <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_eq_zero] at h <;> linarith

private lemma twoRegime_dBar_strict_bounds {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (hm : 1 ≤ m) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    let hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.le⟩
    twoRegime_dBar0 α β hα hβ m < 1 ∧ 0 < twoRegime_dBar1 α β hα hβ m ∧
      twoRegime_dBar1 α β hα hβ m < 1 := by
  intro hα hβ
  have hd0_mem := twoRegime_dBar0_mem_Icc hα hβ m
  have hd1_mem := twoRegime_dBar1_mem_Icc hα hβ m
  refine ⟨hd0_mem.2.lt_of_ne fun h ↦
      twoRegime_not_ae_false_agree_null hα hα1 hβ ⟨0, hm⟩
        ((twoRegime_ae_d_eq hα hβ (twoRegime_d0 α hα) (twoRegime_d0_mem_Icc hα) 1 (.inr rfl)
          (by rwa [twoRegime_dBar0_def] at h)).mono
          fun S hS ↦ (measureReal_eq_zero_iff (μ := twoRegimeMarginal α hα)
            (measure_ne_top _ _)).1 <| by
            rw [twoRegime_d0_def] at hS
            have h1α : 0 < 1 - α := sub_pos.2 hα1
            have heq : (twoRegimeMarginal α hα).real
                {x | x 0 = false ∧ evalProgBool (mdlProgram S) x ≠ x 1} = 1 - α :=
              (div_eq_one_iff_eq h1α.ne').1 hS
            have hP :
                Measurable fun x : ℕ → Bool ↦ decide (evalProgBool (mdlProgram S) x = x 1) :=
              (Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ decide (q.1 = q.2)).comp
                ((measurable_evalProgBool (mdlProgram S)).prodMk (measurable_pi_apply 1))
            have hsp := twoRegime_split_bit α hα false hP
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
              decide_eq_true_eq] at hsp
            have hnn : 0 ≤ (twoRegimeMarginal α hα).real
                {x | x 0 = false ∧ evalProgBool (mdlProgram S) x = x 1} := measureReal_nonneg
            linarith),
    hd1_mem.1.lt_of_ne' fun h ↦
      twoRegime_not_ae_true_fiber_null hα0 hα1 hβ0 hβ1 ⟨0, hm⟩ true
        ((twoRegime_ae_d_eq hα hβ (twoRegime_d1 α hα) (twoRegime_d1_mem_Icc hα) 0 (.inl rfl)
          (by rwa [twoRegime_dBar1_def] at h)).mono
          fun S hS ↦ (measureReal_eq_zero_iff (μ := twoRegimeMarginal α hα)
            (measure_ne_top _ _)).1 <| by
            rw [twoRegime_d1_def] at hS
            exact (div_eq_zero_iff.1 hS).resolve_right hα0.ne'),
    hd1_mem.2.lt_of_ne fun h ↦
      twoRegime_not_ae_true_fiber_null hα0 hα1 hβ0 hβ1 ⟨0, hm⟩ false
        ((twoRegime_ae_d_eq hα hβ (twoRegime_d1 α hα) (twoRegime_d1_mem_Icc hα) 1 (.inr rfl)
          (by rwa [twoRegime_dBar1_def] at h)).mono
          fun S hS ↦ (measureReal_eq_zero_iff (μ := twoRegimeMarginal α hα)
            (measure_ne_top _ _)).1 <| by
            rw [twoRegime_d1_def] at hS
            have heq : (twoRegimeMarginal α hα).real
                {x | x 0 = true ∧ evalProgBool (mdlProgram S) x = true} = α :=
              (div_eq_one_iff_eq hα0.ne').1 hS
            have hsp := twoRegime_split_bit α hα true (measurable_evalProgBool (mdlProgram S))
            simp only [↓reduceIte] at hsp
            have hnn : 0 ≤ (twoRegimeMarginal α hα).real
                {x | x 0 = true ∧ evalProgBool (mdlProgram S) x = false} := measureReal_nonneg
            linarith)⟩

private lemma twoRegime_integral_rBool (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (f0 f1F f1T : ℝ) :
    let rBool (q : Bool × Bool) : ℝ :=
      if q.1 = false then f0 else if q.2 = false then f1F else f1T
    ∫ xy : (ℕ → Bool) × Bool, rBool (xy.1 0, xy.2) ∂(twoRegimeSource α β hα hβ) =
      (1 - α) * f0 + α * (1 - β) * f1F + α * β * f1T := by
  intro rBool
  let D := twoRegimeSource α β hα hβ
  let E₀ : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = false}
  let E₁F : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true ∧ xy.2 = false}
  let E₁T : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true ∧ xy.2 = true}
  have hE₀ : MeasurableSet E₀ := twoRegime_mset_xy0 false
  have hE₁F : MeasurableSet E₁F := by
    rw [show E₁F = {xy : (ℕ → Bool) × Bool | xy.1 0 = true} ∩ Prod.snd ⁻¹' {false} by
      ext ⟨x, z⟩; simp [E₁F]]
    exact (twoRegime_mset_xy0 true).inter (measurable_snd (measurableSet_singleton false))
  have hE₁T : MeasurableSet E₁T := by
    rw [show E₁T = {xy : (ℕ → Bool) × Bool | xy.1 0 = true} ∩ Prod.snd ⁻¹' {true} by
      ext ⟨x, z⟩; simp [E₁T]]
    exact (twoRegime_mset_xy0 true).inter (measurable_snd (measurableSet_singleton true))
  have hsum : (fun xy : (ℕ → Bool) × Bool ↦ rBool (xy.1 0, xy.2)) = fun xy ↦
      E₀.indicator (fun _ ↦ f0) xy +
        (E₁F.indicator (fun _ ↦ f1F) xy + E₁T.indicator (fun _ ↦ f1T) xy) := by
    ext ⟨x, y⟩; cases hx : x 0 <;> cases y <;> simp [rBool, E₀, E₁F, E₁T, hx]
  have hi₀ : Integrable (E₀.indicator fun _ ↦ f0) D := (integrable_const f0).indicator hE₀
  have hi₁F : Integrable (E₁F.indicator fun _ ↦ f1F) D := (integrable_const f1F).indicator hE₁F
  have hi₁T : Integrable (E₁T.indicator fun _ ↦ f1T) D := (integrable_const f1T).indicator hE₁T
  have hi23 : Integrable (fun xy ↦
      E₁F.indicator (fun _ ↦ f1F) xy + E₁T.indicator (fun _ ↦ f1T) xy) D := hi₁F.add hi₁T
  change ∫ xy : (ℕ → Bool) × Bool, rBool (xy.1 0, xy.2) ∂D = _
  rw [hsum, integral_add hi₀ hi23, integral_add hi₁F hi₁T,
    integral_indicator_const _ hE₀, integral_indicator_const _ hE₁F,
    integral_indicator_const _ hE₁T, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hr₀ : D.real E₀ = 1 - α := by simpa [D, E₀] using twoRegime_real_x0 α β hα hβ false
  have hr₁F : D.real E₁F = α * (1 - β) := by
    simpa [D, E₁F] using twoRegime_real_true_univ α β hα hβ false
  have hr₁T : D.real E₁T = α * β := by
    simpa [D, E₁T] using twoRegime_real_true_univ α β hα hβ true
  rw [hr₀, hr₁F, hr₁T]; ring

private lemma twoRegime_integral_d0_d1 {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) (k0 a0 a1 : ℝ) :
    ∫ S, (k0 + a0 * twoRegime_d0 α hα (mdlProgram S) + a1 * twoRegime_d1 α hα (mdlProgram S))
      ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) =
      k0 + a0 * twoRegime_dBar0 α β hα hβ m + a1 * twoRegime_dBar1 α β hα hβ m := by
  let P := iidSampleMeasure (twoRegimeSource α β hα hβ) m
  have hm0 := (twoRegime_d_int hα hβ (twoRegime_d0 α hα) (twoRegime_d0_mem_Icc hα) m).const_mul a0
  have hm1 := (twoRegime_d_int hα hβ (twoRegime_d1 α hα) (twoRegime_d1_mem_Icc hα) m).const_mul a1
  have h01 : Integrable (fun S ↦ k0 + a0 * twoRegime_d0 α hα (mdlProgram S)) P :=
    (integrable_const k0).add hm0
  rw [integral_add h01 hm1, integral_add (integrable_const k0) hm0, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]
  rw [twoRegime_dBar0_def, twoRegime_dBar1_def]

/-- Variational KL lower bound on expected MDL description length per sample under
`twoRegimeSource α β hα hβ` for `0 < α < 1` and `0 < β ≤ 1 / 2`. -/
theorem twoRegime_kl_lower_bound {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    let hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.trans (by norm_num)⟩
    (1 - α) * (-Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m)) +
        α * (binEntropyBits β +
          (binaryKLBits ⟨β, hβ⟩ ⟨twoRegime_dBar1 α β hα hβ m,
            twoRegime_dBar1_mem_Icc hα hβ m⟩).toReal) ≤
      (∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m)) / m := by
  classical
  intro hα hβ
  have hβ_lt : β < 1 := hβ1.trans_lt (by norm_num)
  let D := twoRegimeSource α β hα hβ; let P := iidSampleMeasure D m
  have hA := isInterpolatingRule_mdlProgram (labelConsistent_twoRegimeSource α β hα hβ) m
  obtain ⟨hA_meas, hA_ae⟩ := isInterpolatingRule_iff.1 hA
  have hint_len : Integrable (fun S ↦ ((mdlProgram S).length : ℝ)) P := by
    simpa only [mdlLength_def] using integrable_mdlLength
      (labelConsistent_twoRegimeSource α β hα hβ) hm
      (twoRegime_integrable_logb_disambigPrefixLen α β hα hβ hm)
  have hfin_id := mutualInfoRV_id_ne_top_of_isInterpolatingRule hA hint_len
  have hsum_le := sum_mutualInfoRV_eval_le_id (D := D) hA_meas
  have hcoord_fin (i : Fin m) : mutualInfoRV (Function.eval i) (mdlProgram (m := m)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin_id
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hsum_le)
  obtain ⟨hd0_lt, hd1_pos, hd1_lt⟩ := twoRegime_dBar_strict_bounds hα0 hα1 hβ0 hβ_lt hm
  set μ0 : ℝ := 1 - twoRegime_dBar0 α β hα hβ m
  set μ1 : ℝ := twoRegime_dBar1 α β hα hβ m
  have hμ0_pos : 0 < μ0 := sub_pos.2 hd0_lt; have h1μ1_pos : 0 < 1 - μ1 := sub_pos.2 hd1_lt
  let c0 := μ0⁻¹; let c1F := (1 - μ1)⁻¹; let c1T := μ1⁻¹
  have hc0_pos : 0 < c0 := inv_pos.2 hμ0_pos; have hc1F_pos : 0 < c1F := inv_pos.2 h1μ1_pos
  have hc1T_pos : 0 < c1T := inv_pos.2 hd1_pos
  let cMin := min c0 (min c1F c1T); let cMax := max c0 (max c1F c1T)
  let m₀ : ℝ := α * min β (1 - β)
  have hm₀_pos : 0 < m₀ := mul_pos hα0 (lt_min hβ0 (sub_pos.2 hβ_lt))
  let Z (w : List Bool) : ℝ := (1 - α) * (1 - twoRegime_d0 α hα w) * c0 +
    α * (1 - β) * (1 - twoRegime_d1 α hα w) * c1F + α * β * twoRegime_d1 α hα w * c1T
  have hZ_bounds (w : List Bool) : Z w ∈ Icc (cMin * m₀) cMax := by
    obtain ⟨hd0_0, hd0_1⟩ := twoRegime_d0_mem_Icc hα w
    obtain ⟨hd1_0, hd1_1⟩ := twoRegime_d1_mem_Icc hα w
    let k₀ := (1 - α) * (1 - twoRegime_d0 α hα w)
    let k₁F := α * (1 - β) * (1 - twoRegime_d1 α hα w)
    let k₁T := α * β * twoRegime_d1 α hα w
    have hk₀ : 0 ≤ k₀ := mul_nonneg (sub_nonneg.2 hα1.le) (sub_nonneg.2 hd0_1)
    have hk₁F : 0 ≤ k₁F :=
      mul_nonneg (mul_nonneg hα0.le (sub_nonneg.2 hβ_lt.le)) (sub_nonneg.2 hd1_1)
    have hk₁T : 0 ≤ k₁T := mul_nonneg (mul_nonneg hα0.le hβ0.le) hd1_0
    have hcoeff_lo : m₀ ≤ k₀ + k₁F + k₁T := by
      have h1 : α * min β (1 - β) * (1 - twoRegime_d1 α hα w) ≤ k₁F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hα0.le)
          (sub_nonneg.2 hd1_1)
      have h2 : α * min β (1 - β) * twoRegime_d1 α hα w ≤ k₁T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hα0.le) hd1_0
      dsimp [m₀]; linarith
    have hcoeff_hi : k₀ + k₁F + k₁T ≤ 1 := by
      have h1 : k₀ ≤ 1 - α := mul_le_of_le_one_right (sub_nonneg.2 hα1.le) (by linarith)
      have h2 : (1 - β) * (1 - twoRegime_d1 α hα w) + β * twoRegime_d1 α hα w ≤ 1 := by
        nlinarith [hβ0.le, hβ_lt.le]
      have h3 : k₁F + k₁T ≤ α := by
        rw [show k₁F + k₁T = α * ((1 - β) * (1 - twoRegime_d1 α hα w) +
            β * twoRegime_d1 α hα w) by dsimp [k₁F, k₁T]; ring]
        exact mul_le_of_le_one_right hα0.le h2
      linarith
    have hcMin_le0 : cMin ≤ c0 := min_le_left _ _
    have hcMin_le1F : cMin ≤ c1F := (min_le_right _ _).trans (min_le_left _ _)
    have hcMin_le1T : cMin ≤ c1T := (min_le_right _ _).trans (min_le_right _ _)
    have hcMax_ge0 : c0 ≤ cMax := le_max_left _ _
    have hcMax_ge1F : c1F ≤ cMax := (le_max_left _ _).trans (le_max_right _ _)
    have hcMax_ge1T : c1T ≤ cMax := (le_max_right _ _).trans (le_max_right _ _)
    have hcMin_nn : 0 ≤ cMin := le_min hc0_pos.le (le_min hc1F_pos.le hc1T_pos.le)
    refine ⟨?_, ?_⟩
    · calc cMin * m₀ ≤ cMin * (k₀ + k₁F + k₁T) := mul_le_mul_of_nonneg_left hcoeff_lo hcMin_nn
        _ = k₀ * cMin + k₁F * cMin + k₁T * cMin := by ring
        _ ≤ k₀ * c0 + k₁F * c1F + k₁T * c1T :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcMin_le0 hk₀)
              (mul_le_mul_of_nonneg_left hcMin_le1F hk₁F))
              (mul_le_mul_of_nonneg_left hcMin_le1T hk₁T)
    · calc k₀ * c0 + k₁F * c1F + k₁T * c1T ≤ k₀ * cMax + k₁F * cMax + k₁T * cMax :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcMax_ge0 hk₀)
              (mul_le_mul_of_nonneg_left hcMax_ge1F hk₁F))
              (mul_le_mul_of_nonneg_left hcMax_ge1T hk₁T)
        _ = (k₀ + k₁F + k₁T) * cMax := by ring
        _ ≤ 1 * cMax := mul_le_mul_of_nonneg_right hcoeff_hi (hc0_pos.le.trans hcMax_ge0)
        _ = cMax := one_mul _
  have hcMin_pos : 0 < cMin * m₀ := mul_pos (lt_min hc0_pos (lt_min hc1F_pos hc1T_pos)) hm₀_pos
  have hZ_pos (w : List Bool) : 0 < Z w := lt_of_lt_of_le hcMin_pos (hZ_bounds w).1
  have hZm : Measurable fun S ↦ Z (mdlProgram S) :=
    (Measurable.of_discrete (α := List Bool) (f := Z)).comp hA_meas
  have hZ_int : Integrable (fun S ↦ Z (mdlProgram S)) P := Integrable.of_bound
    hZm.aestronglyMeasurable cMax (ae_of_all _ fun _ ↦
      (Real.norm_of_nonneg (hZ_pos _).le).trans_le (hZ_bounds _).2)
  have hZ_log_int : Integrable (fun S ↦ Real.log (Z (mdlProgram S))) P := Integrable.of_bound
    (Real.measurable_log.comp hZm).aestronglyMeasurable
    (max |Real.log (cMin * m₀)| |Real.log cMax|)
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs, abs_le]; exact
      ⟨(neg_abs_le _ |>.trans' <| neg_le_neg (le_max_left _ _)).trans (Real.log_le_log hcMin_pos
        (hZ_bounds _).1), (Real.log_le_log (hZ_pos _) (hZ_bounds _).2).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hlogZ_le : ∫ S, Real.log (Z (mdlProgram S)) ∂P ≤ 0 := by
    have hZ_exp : ∫ S, Z (mdlProgram S) ∂P = 1 := by
      rw [show (fun S ↦ Z (mdlProgram S)) = fun S ↦ ((1 - α) * c0 + α * (1 - β) * c1F) +
          (-(1 - α) * c0) * twoRegime_d0 α hα (mdlProgram S) +
          (α * β * c1T - α * (1 - β) * c1F) * twoRegime_d1 α hα (mdlProgram S) from
          funext fun S ↦ by dsimp [Z]; ring,
        twoRegime_integral_d0_d1, show twoRegime_dBar0 α β hα hβ m = 1 - μ0 by dsimp [μ0]; ring,
        show twoRegime_dBar1 α β hα hβ m = μ1 from rfl]
      dsimp only [c0, c1F, c1T]; field_simp [hμ0_pos.ne', hd1_pos.ne', h1μ1_pos.ne']; ring
    have hZ_sub : Integrable (fun S ↦ Z (mdlProgram S) - 1) P := hZ_int.sub (integrable_const 1)
    refine
      (integral_mono hZ_log_int hZ_sub fun S ↦ Real.log_le_sub_one_of_pos (hZ_pos _)).trans_eq
      (by rw [integral_sub hZ_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hZ_exp, sub_self])
  let rBool (q : Bool × Bool) : ℝ := if q.1 = false then c0 else if q.2 = false then c1F else c1T
  have hrBool_pos (q : Bool × Bool) : 0 < rBool q := by dsimp [rBool]; split_ifs <;> assumption
  have hcoord_lb (i : Fin m) : (1 - α) * (-Real.log μ0) + α * (1 - β) * (-Real.log (1 - μ1)) +
        α * β * (-Real.log μ1) ≤
      (mutualInfoRV (Function.eval i) (mdlProgram (m := m)) P).toReal := by
    let joint (S : Fin m → (ℕ → Bool) × Bool) := (S i, mdlProgram S); let P_i := P.map joint
    have hjoint : Measurable joint := (measurable_pi_apply i).prodMk hA_meas
    let g (xy : (ℕ → Bool) × Bool) (w : List Bool) : ℝ≥0 :=
      if evalProgBool w xy.1 = xy.2 then Real.toNNReal (rBool (xy.1 0, xy.2) / Z w) else 0
    have hg_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ g p.1 p.2 := fun s hs ↦ by
      rw [show (fun p : ((ℕ → Bool) × Bool) × List Bool ↦ g p.1 p.2) ⁻¹' s =
          ⋃ w : List Bool, ((fun xy ↦ g xy w) ⁻¹' s) ×ˢ {w} by ext ⟨xy, w⟩; simp]
      exact MeasurableSet.iUnion fun w ↦ MeasurableSet.prod (Measurable.ite
        ((((measurable_evalProgBool w).comp measurable_fst).prodMk measurable_snd)
          (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2}))
        (((Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦ rBool q / Z w)).comp
          ((measurable_pi_apply 0 |>.comp measurable_fst).prodMk measurable_snd)).real_toNNReal)
        measurable_const hs) (measurableSet_singleton w)
    have hg_norm (w : List Bool) : ∫⁻ xy, (g xy w : ℝ≥0∞) ∂P_i.fst ≤ 1 := by
      rw [Measure.fst_map_prodMk₀ (measurable_pi_apply i).aemeasurable hA_meas.aemeasurable,
        map_eval_iidSampleMeasure i]
      have hag := (((measurable_evalProgBool w).comp measurable_fst).prodMk measurable_snd)
        (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2})
      let A0 := {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2}
      let A1 (y : Bool) :=
        {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y ∧ evalProgBool w xy.1 = xy.2}
      have ht {S : Set _} (hS : MeasurableSet S) {a b : ℝ} (ha : 0 ≤ a) (hm : D.real S = b) :
          ∫⁻ xy, S.indicator (fun _ ↦ ENNReal.ofReal a) xy ∂D = ENNReal.ofReal (a * b) := by
        rw [lintegral_indicator_const hS, ← ofReal_measureReal (measure_ne_top _ S), hm,
          ENNReal.ofReal_mul ha]
      obtain ⟨hp0, hp1F, hp1T⟩ := twoRegime_prob_agree_eq hα0 hα1 hβ w
      obtain ⟨_, _⟩ := twoRegime_d0_mem_Icc hα w; obtain ⟨_, _⟩ := twoRegime_d1_mem_Icc hα w
      have hZw := hZ_pos w
      have hA0 : MeasurableSet A0 := by
        rw [show A0 = {xy : (ℕ → Bool) × Bool | xy.1 0 = false} ∩
            {xy : (ℕ → Bool) × Bool | evalProgBool w xy.1 = xy.2} by ext ⟨x, z⟩; simp [A0]]
        exact (twoRegime_mset_xy0 false).inter hag
      have hA1 (y : Bool) : MeasurableSet (A1 y) := by
        rw [show A1 y = {xy : (ℕ → Bool) × Bool | xy.1 0 = true} ∩ (Prod.snd ⁻¹' {y} ∩
            {xy : (ℕ → Bool) × Bool | evalProgBool w xy.1 = xy.2}) by ext ⟨x, z⟩; simp [A1]]
        exact (twoRegime_mset_xy0 true).inter
          ((measurable_snd (measurableSet_singleton y)).inter hag)
      rw [show (fun xy : (ℕ → Bool) × Bool ↦ (g xy w : ℝ≥0∞)) = fun xy ↦
            A0.indicator (fun _ ↦ ENNReal.ofReal (c0 / Z w)) xy +
            ((A1 false).indicator (fun _ ↦ ENNReal.ofReal (c1F / Z w)) xy +
             (A1 true).indicator (fun _ ↦ ENNReal.ofReal (c1T / Z w)) xy) by
          ext ⟨x, y⟩; by_cases he : evalProgBool w x = y
          · cases y <;> by_cases h0 : x 0 = false <;>
              simp [g, rBool, A0, A1, he, h0, ENNReal.ofReal]
          · simp [g, A0, A1, he],
        lintegral_add_left (measurable_const.indicator hA0),
        lintegral_add_left (measurable_const.indicator (hA1 false)),
        ht hA0 (by positivity) hp0, ht (hA1 false) (by positivity) hp1F,
        ht (hA1 true) (by positivity) hp1T, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show c0 / Z w * ((1 - α) * (1 - twoRegime_d0 α hα w)) +
            (c1F / Z w * (α * (1 - β) * (1 - twoRegime_d1 α hα w)) +
             c1T / Z w * (α * β * twoRegime_d1 α hα w)) = Z w / Z w by dsimp [Z]; ring,
        div_self hZw.ne', ENNReal.ofReal_one]
    have hg_pos : ∀ᵐ p ∂P_i, 0 < g p.1 p.2 := (ae_map_iff hjoint.aemeasurable
      (hg_meas isOpen_Ioi.measurableSet)).2 <| hA_ae.mono fun S hI ↦ by simp [joint, g,
        hI.evalProgBool_eq i, Real.toNNReal_pos, div_pos (hrBool_pos _) (hZ_pos (mdlProgram S))]
    have hlog_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ Real.log (g p.1 p.2) :=
      Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hg_meas)
    have hlog_ae : (fun S ↦ Real.log (g (joint S).1 (joint S).2)) =ᵐ[P]
        fun S ↦ Real.log (rBool ((S i).1 0, (S i).2)) - Real.log (Z (mdlProgram S)) :=
      hA_ae.mono fun S hI ↦ by simp only [joint, g, hI.evalProgBool_eq i, ↓reduceIte,
        Real.coe_toNNReal _ (div_nonneg (hrBool_pos _).le (hZ_pos _).le),
        Real.log_div (hrBool_pos _).ne' (hZ_pos _).ne']
    have hψ_meas : Measurable fun xy : (ℕ → Bool) × Bool ↦ Real.log (rBool (xy.1 0, xy.2)) :=
      (Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦ Real.log (rBool q))).comp
        (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
    have hnum_int : Integrable (fun S ↦ Real.log (rBool ((S i).1 0, (S i).2))) P :=
      Integrable.of_bound (hψ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (max |Real.log c0| (max |Real.log c1F| |Real.log c1T|)) (ae_of_all _ fun S ↦ by
          rw [Real.norm_eq_abs]; dsimp [rBool]; split_ifs <;> simp [le_max_of_le_right])
    have hg_int : Integrable (fun p ↦ Real.log (g p.1 p.2)) P_i :=
      (integrable_map_measure hlog_meas.aestronglyMeasurable hjoint.aemeasurable).2
        ((hnum_int.sub hZ_log_int).congr hlog_ae.symm)
    have hkl := kl_conditional_bound_toReal P_i hg_meas hg_norm hg_pos hg_int
      (by rw [← mutualInfoRV_def]; exact hcoord_fin i)
    rw [integral_map hjoint.aemeasurable hlog_meas.aestronglyMeasurable,
      integral_congr_ae hlog_ae, integral_sub hnum_int hZ_log_int] at hkl
    have hnum_exp : ∫ S, Real.log (rBool ((S i).1 0, (S i).2)) ∂P = (1 - α) * (-Real.log μ0) +
        α * (1 - β) * (-Real.log (1 - μ1)) + α * β * (-Real.log μ1) := by
      have hmap := integral_map (μ := P) (φ := fun S : Fin m → (ℕ → Bool) × Bool ↦ S i)
        (measurable_pi_apply i).aemeasurable hψ_meas.aestronglyMeasurable
      rw [map_eval_iidSampleMeasure i] at hmap
      rw [← hmap, show (fun xy : (ℕ → Bool) × Bool ↦ Real.log (rBool (xy.1 0, xy.2))) = fun xy ↦
          if xy.1 0 = false then Real.log c0 else if xy.2 = false then Real.log c1F
          else Real.log c1T from funext fun xy ↦ by dsimp [rBool]; split_ifs <;> rfl]
      simpa [c0, c1F, c1T, Real.log_inv] using
        twoRegime_integral_rBool α β hα hβ (Real.log c0) (Real.log c1F) (Real.log c1T)
    rw [hnum_exp] at hkl; dsimp only [P_i, joint] at hkl; rw [← mutualInfoRV_def] at hkl; linarith
  have hsum_real : (m : ℝ) * ((1 - α) * (-Real.log μ0) + α * (1 - β) * (-Real.log (1 - μ1)) +
      α * β * (-Real.log μ1)) ≤ (mutualInfoRV id (mdlProgram (m := m)) P).toReal :=
    ((by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] : (m : ℝ) * _ =
        ∑ _i : Fin m, _).trans_le (Finset.sum_le_sum fun i _ ↦ hcoord_lb i)).trans
      ((ENNReal.toReal_sum fun i _ ↦ hcoord_fin i).symm.trans_le
        (ENNReal.toReal_mono hfin_id hsum_le))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbkl : (binaryKLBits ⟨β, hβ⟩ ⟨twoRegime_dBar1 α β hα hβ m,
      twoRegime_dBar1_mem_Icc hα hβ m⟩).toReal =
      (β * Real.log (β / μ1) + (1 - β) * Real.log ((1 - β) / (1 - μ1))) / Real.log 2 := by
    have g1 := Real.one_sub_inv_le_log_of_pos (div_pos hβ0 hd1_pos)
    have g2 := Real.one_sub_inv_le_log_of_pos (div_pos (sub_pos.2 hβ_lt) h1μ1_pos)
    rw [inv_div] at g1 g2
    have hnn : 0 ≤ β * Real.log (β / μ1) + (1 - β) * Real.log ((1 - β) / (1 - μ1)) := by
      have hm1 := mul_le_mul_of_nonneg_left g1 hβ0.le
      have hm2 := mul_le_mul_of_nonneg_left g2 (sub_pos.2 hβ_lt).le
      have hc1 : β * (1 - μ1 / β) = β - μ1 := by field_simp [hβ0.ne']
      have hc2 : (1 - β) * (1 - (1 - μ1) / (1 - β)) = μ1 - β := by
        field_simp [(sub_pos.2 hβ_lt).ne']; ring
      linarith
    rw [binaryKLBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog2_pos.le,
      binaryKL_of_pos_of_lt_one ⟨β, hβ⟩ hd1_pos hd1_lt, ENNReal.toReal_ofReal hnn]
  calc (1 - α) * (-Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m)) +
          α * (binEntropyBits β + (binaryKLBits ⟨β, hβ⟩ ⟨twoRegime_dBar1 α β hα hβ m,
            twoRegime_dBar1_mem_Icc hα hβ m⟩).toReal)
      = ((1 - α) * (-Real.log μ0) + α * (1 - β) * (-Real.log (1 - μ1)) +
          α * β * (-Real.log μ1)) / Real.log 2 := by
        rw [hbkl, binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog_def]
        rw [show 1 - twoRegime_dBar0 α β hα hβ m = μ0 from rfl, Real.logb,
          Real.log_div hβ0.ne' hd1_pos.ne',
          Real.log_div (sub_pos.2 hβ_lt).ne' h1μ1_pos.ne']; ring
    _ ≤ (mutualInfoRV id (mdlProgram (m := m)) P).toReal / Real.log 2 / m := by
        rw [le_div_iff₀ hm_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]
        linarith
    _ ≤ (∫ S, (mdlLength S : ℝ) ∂P) / m := by
        simpa only [mdlLength_def] using
          div_le_div_of_nonneg_right (toReal_mutualInfoRV_id_div_log_two_le hA hint_len) hm_pos.le

/-- Convergence of `ruleError` to `2 * α * β * (1 - β)` in the strict interior
`0 < α < 1`, `0 < β ≤ 1 / 2`. -/
theorem twoRegime_tendsto_ruleError_interior {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) :
    let hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    let hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.trans (by norm_num)⟩
    Filter.Tendsto (fun m : ℕ ↦ ruleError (twoRegimeSource α β hα hβ) (mdlProgram (m := m)))
      Filter.atTop (nhds (2 * α * β * (1 - β))) := by
  intro hα hβ
  have hβ_lt : β < 1 := hβ1.trans_lt (by norm_num)
  have hd_tend (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ m ≥ M,
      |twoRegime_dBar0 α β hα hβ m| < ε ∧ |twoRegime_dBar1 α β hα hβ m - β| < ε := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1α : 0 < 1 - α := sub_pos.2 hα1
    let η : ℝ := min ((1 - α) * (ε / (2 * Real.log 2))) (α * (ε ^ 2 / (2 * Real.log 2)))
    obtain ⟨M, hM⟩ := twoRegime_limsup_expected_mdlLength_div α β hα0 hα1 hβ0 hβ1 η
      (by positivity)
    refine ⟨max 1 M, fun m hm ↦ ?_⟩; have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hlow := twoRegime_kl_lower_bound hα0 hα1 hβ0 hβ1 hm1
    have hhigh := hM m ((le_max_right _ _).trans hm)
    obtain ⟨hd0_lt, hd1_pos, hd1_lt⟩ := twoRegime_dBar_strict_bounds hα0 hα1 hβ0 hβ_lt hm1
    have hd0_mem := twoRegime_dBar0_mem_Icc hα hβ m
    have hd1_mem := twoRegime_dBar1_mem_Icc hα hβ m
    let q0 : unitInterval := ⟨twoRegime_dBar1 α β hα hβ m, hd1_mem⟩
    have hneglog_nn : 0 ≤ -Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m) :=
      neg_nonneg.2
        (Real.logb_nonpos (by norm_num) (sub_pos.2 hd0_lt).le (by linarith [hd0_mem.1]))
    have hkl_nn : 0 ≤ (binaryKLBits ⟨β, hβ⟩ q0).toReal := ENNReal.toReal_nonneg
    have hsum_le : (1 - α) * (-Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m)) +
        α * (binaryKLBits ⟨β, hβ⟩ q0).toReal ≤ η := by
      dsimp only at hlow; linarith
    refine ⟨?_, ?_⟩
    · have h0_le : -Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m) ≤ η / (1 - α) := by
        rw [le_div_iff₀ h1α]; nlinarith [mul_nonneg hα0.le hkl_nn]
      have h0_le' : η / (1 - α) ≤ ε / (2 * Real.log 2) :=
        (div_le_iff₀ h1α).2 (by rw [mul_comm]; exact min_le_left _ _)
      rw [abs_of_nonneg hd0_mem.1]
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : -(ε / (2 * Real.log 2)) ≤ Real.logb 2 (1 - twoRegime_dBar0 α β hα hβ m))
      rw [Real.rpow_logb (by norm_num) (by norm_num) (sub_pos.2 hd0_lt),
        show (2 : ℝ) ^ (-(ε / (2 * Real.log 2))) = Real.exp (-(ε / 2)) by
          rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; field_simp [hlog2.ne']] at hr
      linarith [Real.add_one_le_exp (-(ε / 2))]
    · have hp' := ENNReal.div_le_div_right (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL
        ⟨β, hβ⟩ q0) (ENNReal.ofReal (Real.log 2))
      rw [← binaryKLBits_def, ← ENNReal.ofReal_div_of_pos hlog2] at hp'
      have hbits_fin : binaryKLBits ⟨β, hβ⟩ q0 ≠ ∞ := by
        rw [binaryKLBits_def, InformationTheory.binaryKL_of_pos_of_lt_one _ hd1_pos hd1_lt]
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by positivity)
      have hkl_le : (binaryKLBits ⟨β, hβ⟩ q0).toReal ≤ η / α := by
        rw [le_div_iff₀ hα0]; nlinarith [mul_nonneg h1α.le hneglog_nn]
      have hη_le : η / α ≤ ε ^ 2 / (2 * Real.log 2) :=
        (div_le_iff₀ hα0).2 (by rw [mul_comm]; exact min_le_right _ _)
      have hsq : (twoRegime_dBar1 α β hα hβ m - β) ^ 2 ≤ (ε / 2) ^ 2 := by
        have := (div_le_iff₀ hlog2).1 (((ENNReal.ofReal_le_iff_le_toReal hbits_fin).1 hp').trans
          (hkl_le.trans hη_le))
        have hmul : (ε ^ 2 / (2 * Real.log 2)) * Real.log 2 = ε ^ 2 / 2 := by
          field_simp [hlog2.ne']
        dsimp only [q0] at this
        nlinarith [show (β - twoRegime_dBar1 α β hα hβ m) ^ 2 =
          (twoRegime_dBar1 α β hα hβ m - β) ^ 2 by ring]
      exact abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_pos_of_pos hε]) hε.le)
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := hd_tend (ε / 2) (by linarith)
  refine ⟨M, fun m hm ↦ ?_⟩; obtain ⟨h0, h1⟩ := hM m hm
  have hrule_eq : ruleError (twoRegimeSource α β hα hβ) (mdlProgram (m := m)) =
      (1 - α) * twoRegime_dBar0 α β hα hβ m +
        α * (1 - 2 * β) * twoRegime_dBar1 α β hα hβ m + α * β := by
    rw [ruleError_def, integral_congr_ae (ae_of_all _ fun S ↦ show popError
        (twoRegimeSource α β hα hβ) (mdlProgram S) = α * β +
        (1 - α) * twoRegime_d0 α hα (mdlProgram S) +
        (α * (1 - 2 * β)) * twoRegime_d1 α hα (mdlProgram S) by
          rw [twoRegime_popError_eq_d0_d1 hα0 hα1 hβ]; ring),
      twoRegime_integral_d0_d1]; ring
  have hdiff : ruleError (twoRegimeSource α β hα hβ) (mdlProgram (m := m)) -
      2 * α * β * (1 - β) = (1 - α) * twoRegime_dBar0 α β hα hβ m +
      α * (1 - 2 * β) * (twoRegime_dBar1 α β hα hβ m - β) := by
    rw [hrule_eq]; ring
  have h12β_abs : |α * (1 - 2 * β)| ≤ 1 := abs_le.2
    ⟨by nlinarith [hα0.le, hα1.le, hβ0.le, hβ1], by nlinarith [hα0.le, hα1.le, hβ0.le, hβ1]⟩
  have hterm0 : |(1 - α) * twoRegime_dBar0 α β hα hβ m| ≤ |twoRegime_dBar0 α β hα hβ m| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hα1.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hterm1 : |α * (1 - 2 * β) * (twoRegime_dBar1 α β hα hβ m - β)| ≤
      |twoRegime_dBar1 α β hα hβ m - β| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h12β_abs
  rw [Real.dist_eq, hdiff]
  exact (abs_add_le _ _).trans_lt (by linarith)

end TwoRegimeLower

/-! ### 4. Combined tightness theorems (`paper_tightness.tex:12`) -/

section TwoRegimeMain

/-- **Asymptotic MDL error under the two-regime mixture source** (`paper_tightness.tex:12`): for
every `α ∈ [0, 1]` and `β ∈ [0, 1 / 2]`, `ruleError (twoRegimeSource α β hα hβ) mdlProgram`
converges to `2 * α * β * (1 - β)` as `m → ∞`. -/
theorem tendsto_ruleError_twoRegimeSource {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) :
    let hβ1 : β ∈ Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
    Filter.Tendsto
      (fun m : ℕ ↦ ruleError (twoRegimeSource α β hα hβ1) (mdlProgram (m := m)))
      Filter.atTop (nhds (2 * α * β * (1 - β))) := by
  intro hβ1
  rcases hα.1.eq_or_lt with rfl | hα0
  · simpa [ellSamp_def] using cor_limit_random_label_noise
      (labelConsistent_twoRegimeSource 0 β hα hβ1)
      (fun m hm ↦ twoRegime_integrable_logb_disambigPrefixLen 0 β hα hβ1 hm)
      (twoRegime_tendsto_logb_quenchedPrefixLen_div 0 β hα hβ1)
      isTotalProg_twoRegimeBayesProg
      (hasRandomLabelNoise_twoRegimeSource_alpha_zero β hα hβ1)
  · rcases hα.2.eq_or_lt with rfl | hα1
    · simpa [ellSamp_def] using cor_limit_random_label_noise
        (labelConsistent_twoRegimeSource 1 β hα hβ1)
        (fun m hm ↦ twoRegime_integrable_logb_disambigPrefixLen 1 β hα hβ1 hm)
        (twoRegime_tendsto_logb_quenchedPrefixLen_div 1 β hα hβ1)
        isTotalProg_defaultProg
        (hasRandomLabelNoise_twoRegimeSource_alpha_one β hα hβ1)
    · rcases hβ.1.eq_or_lt with rfl | hβ0
      · simpa [ellSamp_def] using cor_limit_random_label_noise
          (labelConsistent_twoRegimeSource α 0 hα hβ1)
          (fun m hm ↦ twoRegime_integrable_logb_disambigPrefixLen α 0 hα hβ1 hm)
          (twoRegime_tendsto_logb_quenchedPrefixLen_div α 0 hα hβ1)
          isTotalProg_twoRegimeBayesProg
          (hasRandomLabelNoise_twoRegimeSource_beta_zero α hα hβ1)
      · exact twoRegime_tendsto_ruleError_interior hα0 hα1 hβ0 hβ.2

/-- **Tightness of the agnostic MDL generalization guarantee** (`paper_tightness.tex:12`): for
any target error pair `LStar ≤ LTarget ≤ ellSamp LStar`, there exists a two-regime mixture source
`D = twoRegimeSource α β hα hβ` (`α ∈ (0, 1]`, `β ∈ [0, 1 / 2]`) that is a label-consistent
non-atomic probability distribution with subexponential quenched disambiguation prefix length,
`bayesError D = LStar`, and `ruleError D mdlProgram → LTarget` as `m → ∞`. -/
theorem exists_two_regime_source_tendsto {LStar LTarget : ℝ} (hlow : LStar ≤ LTarget)
    (hhigh : LTarget ≤ ellSamp LStar) :
    ∃ α ∈ Ioc (0 : ℝ) 1, ∃ β ∈ Icc (0 : ℝ) (1 / 2),
      ∃ hα : α ∈ Icc (0 : ℝ) 1, ∃ hβ : β ∈ Icc (0 : ℝ) 1,
        let D := twoRegimeSource α β hα hβ
        IsProbabilityMeasure D ∧ NonAtomicMarginal D ∧ LabelConsistent D ∧
          bayesError D = LStar ∧
          (∀ m : ℕ, 1 ≤ m → Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ))
            (iidSampleMeasure D m)) ∧
          Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen D m) / m)
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun m : ℕ ↦ ruleError D (mdlProgram (m := m)))
            Filter.atTop (nhds LTarget) := by
  obtain ⟨_, α, hα_mem, β, hβ_mem, hLStar, hLTarget⟩ := exists_two_regime_error_params hlow hhigh
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨hα_mem.1.le, hα_mem.2⟩
  have hβ : β ∈ Icc (0 : ℝ) 1 := ⟨hβ_mem.1, hβ_mem.2.trans (by norm_num)⟩
  refine ⟨α, hα_mem, β, hβ_mem, hα, hβ, inferInstance,
    nonAtomicMarginal_twoRegimeSource α β hα hβ,
    labelConsistent_twoRegimeSource α β hα hβ,
    by rw [bayesError_twoRegimeSource α β hα hβ hβ_mem.2, hLStar],
    fun m hm ↦ twoRegime_integrable_logb_disambigPrefixLen α β hα hβ hm,
    twoRegime_tendsto_logb_quenchedPrefixLen_div α β hα hβ, ?_⟩
  rw [← hLTarget]; exact tendsto_ruleError_twoRegimeSource hα hβ_mem

end TwoRegimeMain

end Papers.arxiv_2302_07263

end
