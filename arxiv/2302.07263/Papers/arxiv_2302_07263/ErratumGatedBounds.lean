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

public import Papers.arxiv_2302_07263.ErratumAsymmetricModel
public import Papers.arxiv_2302_07263.HashInterpolation
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Gated Description-Length Upper Bounds for Asymmetric-Noise MDL

Constructs the `X₀`-gated oracle wrapper `erratum_gateProg` and proves the asymptotic upper
bound `limsup E[mdlLength S] / m ≤ (1 / 2) * binEntropyBits (1 / 4)` under
`asymmetricNoiseSource`.

## Main declarations
* `erratum_limsup_expected_mdlLength_div`

## Source correspondence
`paper_results.tex` (, lines 72–74,
`arXiv:2302.07263v1`).

## Formalization Notes
* Supports `erratum_cor_limit_disproof` in `Papers/arxiv_2302_07263/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set

section ErratumGatedBounds

private def erratum_simStep (c : Nat.Partrec.Code) (arg w : List Bool) (s : ℕ) : Option Bool :=
  match c.evaln s.unpair.2 (Encodable.encode (arg, w.take s.unpair.1)) with
  | none => none | some n => match Encodable.decode (α := Option Bool) n with
    | some (some ans) => some ans | _ => none

private def erratum_gatePrefixFn (q : List Bool × List Bool) : Option Bool :=
  match q.2[0]? with
  | none => none | some false => some false
  | some true => (decodePrefixBinNat q.1).bind fun (lenC, r1) ↦ if lenC ≤ r1.length then
      erratum_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (r1.take lenC)))
        (r1.drop lenC) q.2 (q.2.length - 1) else none

private lemma erratum_primrec_gatePrefixFn : Primrec erratum_gatePrefixFn := by
  let A := (List Bool × List Bool) × (ℕ × List Bool)
  have hs : Primrec fun a : A ↦ a.1.2.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  have hev := Nat.Partrec.Code.primrec_evaln.comp (((Primrec.snd.comp (Primrec.unpair.comp hs)).pair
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
      erratum_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (a.2.2.take a.2.1)))
        (a.2.2.drop a.2.1) a.1.2 (a.1.2.length - 1) :=
    (Primrec.option_bind hev (hdec.comp Primrec.snd).to₂).of_eq fun a ↦ by
      dsimp only [erratum_simStep]
      rcases Nat.Partrec.Code.evaln _ _ _ with _ | n <;> rfl
  have htrue : Primrec fun q : List Bool × List Bool ↦
      (decodePrefixBinNat q.1).bind fun p ↦ if p.1 ≤ p.2.length then
        erratum_simStep (Denumerable.ofNat Nat.Partrec.Code (ofBits (p.2.take p.1)))
          (p.2.drop p.1) q.2 (q.2.length - 1) else none :=
    Primrec.option_bind (primrec_decodePrefixBinNat.comp Primrec.fst)
      (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
        hsim (Primrec.const none)).to₂
  refine (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
    (Primrec.const none) (Primrec.cond Primrec.snd (htrue.comp Primrec.fst)
      (Primrec.const (some false))).to₂).of_eq fun q ↦ by
    dsimp only [erratum_gatePrefixFn]
    rcases q.2[0]? with _ | (_ | _) <;> rfl

private noncomputable def erratum_gateCode : Nat.Partrec.Code :=
  ofComputablePrefixFn erratum_primrec_gatePrefixFn.to_comp

private noncomputable def erratum_gateProg (p : List Bool) : List Bool :=
  match parseOracleProg p with
  | some (_, c, arg) => encodeCompactProg erratum_gateCode
      (prefixBinNat (Encodable.encode c).bits.length ++ (Encodable.encode c).bits ++ arg)
  | none => defaultProg

private noncomputable def erratum_gateOverhead : ℕ :=
  1 + (prefixBinNat (Encodable.encode erratum_gateCode).bits.length).length +
    (Encodable.encode erratum_gateCode).bits.length + 6

private lemma erratum_gateProg_spec {p : List Bool} (hp : IsTotalProg p) :
    erratum_gateProg p ∈ ValidOracleProg ∧
      (erratum_gateProg p).length ≤ p.length + 3 * Nat.log2 p.length + erratum_gateOverhead ∧
      (∀ z : ℕ → Bool, z 0 = false → evalOracleProg (erratum_gateProg p) z = Part.some false) ∧
      (∀ z : ℕ → Bool, z 0 = true →
        evalOracleProg (erratum_gateProg p) z = evalOracleProg p z) := by
  rcases Option.isSome_iff_exists.mp (mem_validOracleProg_iff.mp hp.mem_valid) with
    ⟨⟨tag, c, arg⟩, hparse⟩
  let data := prefixBinNat (Encodable.encode c).bits.length ++ (Encodable.encode c).bits ++ arg
  have hdef : erratum_gateProg p = encodeCompactProg erratum_gateCode data := by
    simp [erratum_gateProg, hparse, data]
  have hdata_le : data.length ≤ p.length := by
    rw [parseOracleProg_eq_some_iff.mp hparse]; cases tag <;> simp only [Bool.cond_false,
      Bool.cond_true, length_encodeCompactProg, length_encodeGeneralProg, data, List.length_append]
      <;> omega
  have hlen : (erratum_gateProg p).length ≤
      p.length + 3 * Nat.log2 p.length + erratum_gateOverhead := by
    rw [hdef, length_encodeCompactProg]
    have := length_prefixBinNat_le data.length; have := Nat.log2_le_self (Nat.log2 data.length + 1)
    have h3 : Nat.log2 data.length ≤ Nat.log2 p.length := by
      rcases Nat.eq_zero_or_pos data.length with h0 | hpos <;>
        [simp [h0]; exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hpos.ne').trans hdata_le)]
    dsimp [erratum_gateOverhead]; omega
  refine ⟨by rw [hdef]; exact encodeCompactProg_mem_validOracleProg _ _, hlen,
    fun z hz0 ↦ ?_, fun z hz1 ↦ ?_⟩
  · rw [hdef, erratum_gateCode, evalOracleProg_encodeCompactProg_ofComputablePrefixFn]
    let f (b : ℕ) := erratum_gatePrefixFn (data, prefixBits b z)
    have hf1 : ∀ b ≥ 1, f b = some false := fun b hb ↦ by
      simp [f, erratum_gatePrefixFn, prefixBits_def, hz0, show 0 < b from hb]
    have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨1, false, hf1 1 le_rfl⟩
    refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
    rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨_ | b, hb⟩
    · simp [f, erratum_gatePrefixFn, prefixBits_def] at hb
    · rw [hf1 (b + 1) (by omega)] at hb; exact (Option.some.inj (Option.mem_def.mp hb)).symm
  · have hp_ev := evalOracleProg_eq_some_evalTotalProg p hp z; set ans := evalTotalProg p hp z
    have hmem : ans ∈ Nat.rfindOpt (evalOracleStep c arg z) :=
      Part.eq_some_iff.mp (by rwa [evalOracleProg_def, hparse] at hp_ev)
    simp only [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hmem
    rcases hmem with ⟨s₀, hs₀_min, hs₀_eq⟩
    rw [hdef, erratum_gateCode, evalOracleProg_encodeCompactProg_ofComputablePrefixFn, hp_ev]
    let f (b : ℕ) := erratum_gatePrefixFn (data, prefixBits b z)
    have hf_ge {b} (hb : 1 ≤ b) : f b = evalOracleStep c arg z (b - 1) := by
      have htk : (List.ofFn fun i : Fin b ↦ z i).take (b - 1).unpair.1 =
          prefixBits (b - 1).unpair.1 z :=
        List.ext_getElem (by simp; have := Nat.unpair_left_le (b - 1); omega) fun j _ _ ↦ by
          simp [prefixBits_def]
      simp only [f, erratum_gatePrefixFn, prefixBits_def, hz1, data, List.append_assoc,
        List.getElem?_ofFn, List.length_ofFn, decodePrefixBinNat_prefixBinNat_append,
        Option.bind_some, ofBits_bits, Denumerable.ofNat_encode, List.take_left', List.drop_left',
        show 0 < b by omega, ↓reduceDIte, show (Encodable.encode c).bits.length ≤
          ((Encodable.encode c).bits ++ arg).length from by simp, ↓reduceIte]
      dsimp only [erratum_simStep]; rw [evalOracleStep_def, htk]; rfl
    have hdom : (Nat.rfindOpt f).Dom :=
      Nat.rfindOpt_dom.mpr ⟨s₀ + 1, ans, by rwa [hf_ge (by omega), Nat.add_sub_cancel]⟩
    refine Part.eq_some_iff.mpr ⟨hdom, ?_⟩
    have hmem' := Part.get_mem hdom
    simp only [Nat.rfindOpt, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hmem'
    rcases hmem' with ⟨_ | b, hb_min, hb⟩
    · simp [f, erratum_gatePrefixFn, prefixBits_def] at hb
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

private lemma erratum_mdlLength_le_gated {m : ℕ} (hm : 1 ≤ m)
    {S : Fin m → (ℕ → Bool) × Bool} (hS : SampleConsistent S)
    (h0 : ∀ i : Fin m, (S i).1 0 = false → (S i).2 = false) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    let m₁ := (Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true)).card
    let k₁ := (Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true ∧ (S i).2 = true)).card
    (mdlLength S : ℝ) ≤ (1 + η) * ((m₁ : ℝ) * binEntropyBits ((k₁ : ℝ) / m₁) +
      C_short * (Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1)) +
      ((defaultProg.length : ℝ) + (erratum_gateOverhead : ℝ) + 6 * (1 - Real.log (η / 6))) := by
  classical
  intro m₁ k₁; let I₁ := Finset.univ.filter (fun i : Fin m ↦ (S i).1 0 = true)
  have hlog_nn : 0 ≤ 6 * (1 - Real.log (η / 6)) := by
    linarith [Real.log_nonpos (by positivity : 0 ≤ η / 6) (by linarith : η / 6 ≤ 1)]
  by_cases hm₁ : m₁ = 0
  · have hAll0 (i : Fin m) : (S i).1 0 = false := Bool.eq_false_iff.2 fun h ↦
      Nat.not_lt.2 hm₁.le (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
    have hmdl : (mdlLength S : ℝ) ≤ defaultProg.length := by
      rw [mdlLength_def]; exact_mod_cast mdlProgram_length_le defaultProg_mem_validOracleProg
        fun i ↦ by rw [evalOracleProg_defaultProg, h0 i (hAll0 i)]
    have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
    have hlogd_nn : 0 ≤ Real.logb 2 (disambigPrefixLen S : ℝ) := by
      rcases Nat.eq_zero_or_pos (disambigPrefixLen S) with hz | hpos <;>
        [simp [hz]; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)]
    rw [show (m₁ : ℝ) = 0 by simp [hm₁], zero_mul, zero_add]
    nlinarith [mul_nonneg C_short_nonneg (by linarith :
      0 ≤ Real.logb 2 m + Real.logb 2 (disambigPrefixLen S : ℝ) + 1),
      Nat.cast_nonneg (α := ℝ) erratum_gateOverhead]
  · let b := max (disambigPrefixLen S) 1
    have hdis := disambiguates_iff.mp ((disambiguates_disambigPrefixLen hS).mono (le_max_left _ 1))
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
        have hnot := Finset.card_le_card (Finset.filter_subset_filter (fun i ↦ ¬(S i).2 = true) hRs)
        rw [hRt, hRc] at hRsum
        rw [hIf, show I₁.card = m₁ from rfl] at hIsum
        omega
      have hkm : k' ≤ m' := hRt ▸ (Finset.card_filter_le _ _).trans_eq hRc
      have hrem := removing_duplicates_entropy_le hk₁_le (by omega : k₁ - k' ≤ k₁)
        (by omega : (m₁ - k₁) - (m' - k') ≤ m₁ - k₁) (by omega)
      rwa [show m₁ - ((k₁ - k') + ((m₁ - k₁) - (m' - k'))) = m' by omega,
        show k₁ - (k₁ - k') = k' by omega] at hrem
    rcases short_hash_table m' b x' y' hx'_inj with ⟨pTilde, htotTilde, hinterpTilde, hlenTilde⟩
    rcases erratum_gateProg_spec htotTilde with ⟨hq_val, hq_len, hq_false, hq_true⟩
    have hmdl_le_q : mdlLength S ≤ (erratum_gateProg pTilde).length := by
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
        (erratum_gateOverhead : ℝ) := by exact_mod_cast hmdl_le_q.trans hq_len
    nlinarith [Nat.cast_nonneg (α := ℝ) defaultProg.length]

private lemma erratum_filter_count_var (E : Set ((ℕ → Bool) × Bool)) (hE : MeasurableSet E)
    [DecidablePred (· ∈ E)] (m : ℕ) (hm : 1 ≤ m) :
    let P := iidSampleMeasure asymmetricNoiseSource m; let pE := asymmetricNoiseSource.real E
    let X : (Fin m → (ℕ → Bool) × Bool) → ℝ :=
      fun S ↦ ((Finset.univ.filter (fun i : Fin m ↦ S i ∈ E)).card : ℝ) / m
    Measurable X ∧ Integrable (fun S ↦ (X S - pE) ^ 2) P ∧
      ∫ S, (X S - pE) ^ 2 ∂P = pE * (1 - pE) / m := by
  intro P pE X; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let I (i : Fin m) (S : Fin m → (ℕ → Bool) × Bool) : ℝ := E.indicator (fun _ ↦ 1) (S i)
  let Z (i : Fin m) (S : Fin m → (ℕ → Bool) × Bool) : ℝ := I i S - pE
  have hI_meas (i : Fin m) : Measurable (I i) := ((measurable_const :
    Measurable fun _ : (ℕ → Bool) × Bool ↦ (1 : ℝ)).indicator hE).comp (measurable_pi_apply i)
  have hI_int (i : Fin m) : Integrable (I i) P := Integrable.of_bound
    (hI_meas i).aestronglyMeasurable 1 (ae_of_all _ fun S ↦ by by_cases h : S i ∈ E <;> simp [I, h])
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
    (((hI_meas i).sub measurable_const).mul ((hI_meas j).sub measurable_const)).aestronglyMeasurable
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
      ((iIndepFun_eval_iidSampleMeasure (D := asymmetricNoiseSource) m).indepFun hij).comp
        ((measurable_const.indicator hE).sub measurable_const)
        ((measurable_const.indicator hE).sub measurable_const)
    rw [hind.integral_fun_mul_eq_mul_integral (hZ_int i).aestronglyMeasurable
      (hZ_int j).aestronglyMeasurable, hZ_exp i, hZ_exp j, mul_zero]
  have hvar_eq : (fun S ↦ (X S - pE) ^ 2) =
      fun S ↦ (∑ i : Fin m, ∑ j : Fin m, Z i S * Z j S) / (m : ℝ) ^ 2 := funext fun S ↦ by
    have hsub : X S - pE = (∑ i : Fin m, Z i S) / m := by rw [hX_eq]; dsimp [Z]; rw
      [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hm_ne]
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

/-- Asymptotic upper bound on expected MDL description length per sample under
`asymmetricNoiseSource`: `E[mdlLength S] / m ≤ (1 / 2) * H(1 / 4) + ε` for sufficiently large
`m`. -/
theorem erratum_limsup_expected_mdlLength_div :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      (∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure asymmetricNoiseSource m)) / m ≤
        (1 / 2 : ℝ) * binEntropyBits (1 / 4) + ε := by
  classical
  intro ε hε
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * binEntropyBits (p.2 / p.1)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (ContinuousAt.mul continuousAt_fst
    (continuous_binEntropyBits.continuousAt.comp (continuousAt_snd.div continuousAt_fst
      (by norm_num))) : ContinuousAt φ (1 / 2, 3 / 8)) (ε / 4) (by linarith)
  let η := min 1 (ε / 4); have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let Cη : ℝ := (defaultProg.length : ℝ) + (erratum_gateOverhead : ℝ) + 6 * (1 - Real.log (η / 6))
  let E₁ : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true}
  let E₂ : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = true ∧ xy.2 = true}
  have hE₁ : MeasurableSet E₁ := erratum_mset_xy0 true
  have hE₂ : MeasurableSet E₂ := hE₁.inter (measurable_snd (measurableSet_singleton true))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp <| (Metric.tendsto_nhds.mp
    erratum_tendsto_logb_quenchedPrefixLen_div) (ε / (16 * (C_short + 1)))
    (by have := C_short_nonneg; positivity)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp <| (Metric.tendsto_nhds.mp
    (erratum_tendsto_logb_lin_div (2 * C_short) (2 * C_short + Cη))) (ε / 4) (by linarith)
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (erratum_tendsto_logb_lin_div 0 ((δ / 2) ^ 2)⁻¹)) (ε / 8) (by linarith))
  refine ⟨max 1 (max M₁ (max M₂ M₃)), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  let P := iidSampleMeasure asymmetricNoiseSource m
  let m₁Fn (S : Fin m → (ℕ → Bool) × Bool) := (Finset.univ.filter (fun i ↦ S i ∈ E₁)).card
  let k₁Fn (S : Fin m → (ℕ → Bool) × Bool) := (Finset.univ.filter (fun i ↦ S i ∈ E₂)).card
  let X₁ (S : Fin m → (ℕ → Bool) × Bool) : ℝ := (m₁Fn S : ℝ) / m
  let X₂ (S : Fin m → (ℕ → Bool) × Bool) : ℝ := (k₁Fn S : ℝ) / m
  let a := (1 + η) * m; let b := (1 + η) * C_short
  let K := (1 + η) * (C_short * (Real.logb 2 m + 1)) + Cη
  have hS_det0 : ∀ᵐ S ∂P, ∀ i : Fin m, (S i).1 0 = false → (S i).2 = false := ae_all_iff.2 fun i ↦
    ae_iff.2 <| by
      rw [show {S : Fin m → (ℕ → Bool) × Bool | ¬((S i).1 0 = false → (S i).2 = false)} =
          Function.eval i ⁻¹' {xy | xy.1 0 = false ∧ xy.2 = true} by ext; simp [not_imp],
        ← Measure.map_apply (measurable_pi_apply i) ((erratum_mset_xy0 false).inter
          (measurable_snd (measurableSet_singleton true))), map_eval_iidSampleMeasure i]
      simpa using erratum_asymmetric_apply MeasurableSet.univ false true
  have hae_bd : ∀ᵐ S ∂P, (mdlLength S : ℝ) ≤
      a * φ (X₁ S, X₂ S) + b * Real.logb 2 (disambigPrefixLen S : ℝ) + K := by
    filter_upwards [ae_sampleConsistent_of_labelConsistent
      erratum_labelConsistent_asymmetricNoiseSource m, hS_det0] with S hSc hS0
    have hraw := erratum_mdlLength_le_gated hm1 hSc hS0 hη_pos hη_le1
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
  obtain ⟨hX₁_m, hvar₁_int, hvar₁_eq⟩ := erratum_filter_count_var E₁ hE₁ m hm1
  obtain ⟨hX₂_m, hvar₂_int, hvar₂_eq⟩ := erratum_filter_count_var E₂ hE₂ m hm1
  rw [erratum_asymmetric_real_x0 true] at hvar₁_int hvar₁_eq
  rw [show asymmetricNoiseSource.real E₂ = 3 / 8 by
    have h := erratum_asymmetric_real_univ true true; norm_num at h; exact h] at hvar₂_int hvar₂_eq
  have hφ_int : Integrable (fun S ↦ φ (X₁ S, X₂ S)) P := Integrable.of_bound
    (hX₁_m.mul (continuous_binEntropyBits.measurable.comp (hX₂_m.div hX₁_m))).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ (Real.norm_of_nonneg (hφ_bd S).1).trans_le (hφ_bd S).2)
  have hdiff_bd (S : Fin m → (ℕ → Bool) × Bool) : φ (X₁ S, X₂ S) ≤ (1 / 2 : ℝ) *
      binEntropyBits (1 / 4) + ε / 4 + (2 / (δ / 2) ^ 2) *
        ((X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2) := by
    by_cases hclose : dist (X₁ S, X₂ S) (1 / 2, 3 / 8) < δ
    · have hlt : dist (φ (X₁ S, X₂ S)) (φ (1 / 2, 3 / 8)) < ε / 4 := hδ hclose
      have hpt : φ (1 / 2, 3 / 8) = (1 / 2 : ℝ) * binEntropyBits (1 / 4) := by
        dsimp [φ]
        rw [show (3 / 8 : ℝ) / (1 / 2 : ℝ) = 1 - 1 / 4 by norm_num, binEntropyBits_one_sub]
      rw [Real.dist_eq, hpt] at hlt
      linarith [(abs_lt.mp hlt).2, show 0 ≤ (2 / (δ / 2) ^ 2) *
        ((X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2) by positivity]
    · have hdist : δ ≤ max |X₁ S - 1 / 2| |X₂ S - 3 / 8| := by
        simpa [Prod.dist_eq, Real.dist_eq] using not_lt.mp hclose
      have hsq : δ ^ 2 ≤ (X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2 := by
        rcases le_max_iff.mp hdist with h | h <;> nlinarith [sq_abs (X₁ S - 1 / 2),
          sq_abs (X₂ S - 3 / 8), sq_nonneg (X₁ S - 1 / 2), sq_nonneg (X₂ S - 3 / 8)]
      have h8 : (2 / (δ / 2) ^ 2) * δ ^ 2 = 8 := by field_simp [hδ_pos.ne']; ring
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / (δ / 2) ^ 2)
      linarith [(hφ_bd S).2, binEntropyBits_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  have hφ_exp_le : ∫ S, φ (X₁ S, X₂ S) ∂P ≤ (1 / 2 : ℝ) * binEntropyBits (1 / 4) + 3 * ε / 8 := by
    let c₀ := (1 / 2 : ℝ) * binEntropyBits (1 / 4) + ε / 4; let kV := 2 / (δ / 2) ^ 2
    have hv12 : Integrable (fun S ↦ (X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2) P :=
      hvar₁_int.add hvar₂_int
    have hv_int : Integrable (fun S ↦ kV * ((X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2)) P :=
      hv12.const_mul kV
    have hsum_int : Integrable (fun S ↦ c₀ + kV * ((X₁ S - 1 / 2) ^ 2 + (X₂ S - 3 / 8) ^ 2)) P :=
      (integrable_const c₀).add hv_int
    have hmono := integral_mono hφ_int hsum_int hdiff_bd
    rw [integral_add (integrable_const c₀) hv_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_const_mul, integral_add hvar₁_int hvar₂_int, hvar₁_eq, hvar₂_eq] at hmono
    have hbd : ((δ / 2) ^ 2)⁻¹ * (m : ℝ)⁻¹ ≤ ε / 8 := by
      have h := (hM₃ m (by omega)).le
      rw [Real.dist_eq, zero_mul, zero_add, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv] using h
    have htail_le : kV * (1 / 2 * (1 - 1 / 2) / m + 3 / 8 * (1 - 3 / 8) / m) ≤ ε / 8 := by
      rw [show kV * (1 / 2 * (1 - 1 / 2) / m + 3 / 8 * (1 - 3 / 8) / m) =
        (31 / 32 : ℝ) * (((δ / 2) ^ 2)⁻¹ * (m : ℝ)⁻¹) by
          dsimp [kV]; field_simp [hδ_pos.ne', hm_pos.ne']; ring]; nlinarith
    dsimp only [c₀] at hmono; linarith
  have hlog_int := erratum_integrable_logb_disambigPrefixLen hm1
  have hmdl_int := integrable_mdlLength erratum_labelConsistent_asymmetricNoiseSource hm1 hlog_int
  have h12_int : Integrable
      (fun S ↦ a * φ (X₁ S, X₂ S) + b * Real.logb 2 (disambigPrefixLen S : ℝ)) P :=
    (hφ_int.const_mul a).add (hlog_int.const_mul b)
  have hadd_int : Integrable (fun S ↦ a * φ (X₁ S, X₂ S) +
      b * Real.logb 2 (disambigPrefixLen S : ℝ) + K) P := h12_int.add (integrable_const K)
  have hdiv_le : (∫ S, (mdlLength S : ℝ) ∂P) / m ≤ (1 + η) * (∫ S, φ (X₁ S, X₂ S) ∂P) +
      b * (Real.logb 2 (quenchedPrefixLen asymmetricNoiseSource m) / m) +
      b * (Real.logb 2 m + 1) / m + Cη / m := by
    rw [div_le_iff₀ hm_pos]; refine (integral_mono_ae hmdl_int hadd_int hae_bd).trans_eq ?_
    rw [integral_add h12_int (integrable_const K),
      integral_add (hφ_int.const_mul a) (hlog_int.const_mul b),
      integral_const_mul, integral_const_mul, ← logb_quenchedPrefixLen, integral_const,
      probReal_univ, smul_eq_mul, one_mul]; dsimp only [a, b, K]; field_simp [hm_pos.ne']; ring
  have hb_le : b ≤ 2 * C_short := by dsimp [b]; nlinarith [C_short_nonneg]
  have hq_bd : b * (Real.logb 2 (quenchedPrefixLen asymmetricNoiseSource m) / m) ≤ ε / 8 := by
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

end ErratumGatedBounds

end Papers.arxiv_2302_07263

end
