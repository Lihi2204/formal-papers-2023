module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Rauzy, "Multi-representation
   associated to the numbering of a subbasis and formal inclusion relations", arXiv:2311.15861,
   https://arxiv.org/abs/2311.15861, DOI: https://doi.org/10.46298/lmcs-21(3:29)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.Halting.RiceShapiro
public import Papers.arxiv_2311_15861.SemiDecidable

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Non-C.E. Singleton Open Sets and Totalization of Strong Inclusions

This module formalizes Example 6.2, the Section 6.2 totalization equivalences for arbitrary
extensions of strong inclusion relations, and Proposition 6.3 from Sections 6.1 and 6.2 of
Emmanuel Rauzy, *Multi-representation associated to the numbering of a subbasis and formal
inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.singletonSubbasis`,
  `Papers.arxiv_2311_15861.mem_rhoMin_singletonSubbasis_iff`,
  `Papers.arxiv_2311_15861.not_isSemiDecidableRelOn_eq_computableRealNumbering`,
  `Papers.arxiv_2311_15861.not_isCEOpen_singleton_zero_singletonSubbasis_rhoMin`,
  `Papers.arxiv_2311_15861.not_isComputableMap_singletonSubbasis_sierpinski`: Example 6.2,
  showing that Proposition 6.1 fails in general for `rhoMin` on the singleton basis induced by
  `computableRealNumbering`.
- `Papers.arxiv_2311_15861.NumberedSubbasis.rhoMin_totalize_eq`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.rhoMin_totalize_computablyEquiv`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.totalizeStrongInclusionAlt`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.IsStrongInclusion.totalizeStrongInclusionAlt`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.hasStrongNhdsBases_totalize_of_agrees`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.rhoStrong_totalize_eq_of_agrees`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.hasStrongNhdsBases_induced_totalize_of_agrees`,
  `Papers.arxiv_2311_15861.NumberedSubbasis.rhoSubStrong_totalize_computablyEquiv_of_agrees`:
  Section 1 and Section 6.2 totalization equivalences (`rhoMin`, `rhoStrong`, `rhoSubStrong`) for
  arbitrary extensions `r'` agreeing with `r` on the original domain.
- `Papers.arxiv_2311_15861.compRealRatRadiusSubbasis`,
  `Papers.arxiv_2311_15861.compRealRatRadiusStrongLt`,
  `Papers.arxiv_2311_15861.isStrongInclusion_compRealRatRadiusStrongLt`,
  `Papers.arxiv_2311_15861.isStrongBasis_compRealRatRadiusStrongLt`,
  `Papers.arxiv_2311_15861.hasStrongNhdsBases_compRealRatRadiusStrongLt`,
  `Papers.arxiv_2311_15861.isSemiDecidableRelOn_compRealRatRadiusStrongLt`,
  `Papers.arxiv_2311_15861.not_exists_semiDecidable_totalization_compRealRatRadius`:
  Proposition 6.3, showing that no totalization of the semi-decidable strong inclusion on open
  balls with computable real centers and rational radii can remain semi-decidable.

## Source correspondence

- `NoteRPZ.tex` Section 1 (L451–454), Section 6.1 (Example 6.2, L1274–1288), and Section 6.2
  (totalization equivalences L1291–1327, Proposition 6.3 L1328–1361).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability TauCeti.Oracle.Single

/-! ## Private rational-code and halting-approximation helpers -/

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private def ratCode (q : ℚ) : ℕ :=
  Encodable.encode (Nat.Partrec.Code.const (encodeRat q))

private theorem eval_ofNat_ratCode (q : ℚ) (k : ℕ) :
    (Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k = Part.some (encodeRat q) := by
  simp [ratCode]

private theorem mem_cauchyRepReal_const_rat (q : ℚ) :
    (q : ℝ) ∈ cauchyRepReal (fun _ ↦ encodeRat q) :=
  mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
    rw [ofNat_encodeRat, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _

private theorem ratCode_mem_dom (q : ℚ) : ratCode q ∈ computableRealNumbering.dom := by
  rw [mem_dom_computableRealNumbering_iff]
  have htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k).Dom := fun k ↦ by
    rw [eval_ofNat_ratCode]; exact Part.some_dom _
  refine ⟨htot, ?_⟩
  have hfun : (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k).get (htot k)) =
      fun _ ↦ encodeRat q := funext fun k ↦ by
    exact Part.mem_unique (Part.get_mem (htot k))
      (by rw [eval_ofNat_ratCode]; exact Part.mem_some _)
  rw [hfun]
  exact Part.dom_iff_mem.mpr ⟨(q : ℝ), mem_cauchyRepReal_const_rat q⟩

private theorem coe_eval_ratCode (q : ℚ) (hq : ratCode q ∈ computableRealNumbering.dom) :
    ((computableRealNumbering.eval (ratCode q) hq : computableRealSubring) : ℝ) = (q : ℝ) := by
  have htot : ∀ k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k).Dom := fun k ↦ by
    rw [eval_ofNat_ratCode]; exact Part.some_dom _
  have hmem := coe_eval_computableRealNumbering hq htot
  have hfun : (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k).get (htot k)) =
      fun _ ↦ encodeRat q := funext fun k ↦ by
    exact Part.mem_unique (Part.get_mem (htot k))
      (by rw [eval_ofNat_ratCode]; exact Part.mem_some _)
  rw [hfun] at hmem
  exact Part.mem_unique hmem (mem_cauchyRepReal_const_rat q)

private theorem eval_ratCode_zero (h0 : ratCode 0 ∈ computableRealNumbering.dom) :
    computableRealNumbering.eval (ratCode 0) h0 = 0 := by
  ext
  simpa using coe_eval_ratCode 0 h0

private def firstHaltCode (i : ℕ) : ℕ → ℕ
  | 0 => bif (Nat.Partrec.Code.evaln 0 (Denumerable.ofNat Nat.Partrec.Code i) i).isSome
      then 1 else 0
  | k + 1 =>
      bif decide (firstHaltCode i k = 0) then
        (bif (Nat.Partrec.Code.evaln (k + 1) (Denumerable.ofNat Nat.Partrec.Code i) i).isSome
          then k + 2 else 0)
      else firstHaltCode i k

private theorem primrec₂_firstHaltCode : Primrec₂ firstHaltCode := by
  have hbase : Primrec fun i : ℕ ↦ firstHaltCode i 0 := by
    refine Primrec.cond (Primrec.option_isSome.comp ?_) (Primrec.const 1) (Primrec.const 0)
    exact Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.const 0).pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.id)).pair Primrec.id
  have hstep : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      bif decide (p.2.2 = 0) then
        (bif (Nat.Partrec.Code.evaln (p.2.1 + 1)
          (Denumerable.ofNat Nat.Partrec.Code p.1.1) p.1.1).isSome
          then p.2.1 + 2 else 0)
      else p.2.2 := by
    have hi : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
    have hk : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
    have hih : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
    have heval : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (Nat.Partrec.Code.evaln (p.2.1 + 1)
          (Denumerable.ofNat Nat.Partrec.Code p.1.1) p.1.1).isSome :=
      Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.succ.comp hk).pair ((Primrec.ofNat Nat.Partrec.Code).comp hi)).pair hi
    exact Primrec.cond (Primrec.eq.decide.comp hih (Primrec.const 0))
      (Primrec.cond heval (Primrec.succ.comp (Primrec.succ.comp hk)) (Primrec.const 0))
      hih
  have hrec := Primrec.nat_rec' Primrec.snd (hbase.comp Primrec.fst) hstep.to₂
  refine (hrec.of_eq (g := fun p : ℕ × ℕ ↦ firstHaltCode p.1 p.2) fun p ↦ ?_).to₂
  rcases p with ⟨i, n⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [ih]
    rfl

private theorem firstHaltCode_eq_zero_of_not_halt {i : ℕ}
    (hi : i ∉ Nat.Partrec.diagonalHaltingSet) : ∀ k : ℕ, firstHaltCode i k = 0 := by
  have hnone : ∀ s : ℕ,
      (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) i).isSome = false := by
    intro s
    cases h : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) i with
    | none => rfl
    | some y =>
      exfalso
      apply hi
      rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem]
      exact ⟨y, Nat.Partrec.Code.evaln_sound h⟩
  intro k
  induction k with
  | zero => simp [firstHaltCode, hnone 0]
  | succ k ih => simp [firstHaltCode, ih, hnone (k + 1)]

private theorem exists_haltStep_firstHaltCode {i : ℕ} (hi : i ∈ Nat.Partrec.diagonalHaltingSet) :
    ∃ s₀ : ℕ, (∀ k < s₀, firstHaltCode i k = 0) ∧ (∀ k ≥ s₀, firstHaltCode i k = s₀ + 1) := by
  classical
  rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem] at hi
  obtain ⟨y, hy⟩ := hi
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  have hex : ∃ t : ℕ,
      (Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code i) i).isSome = true :=
    ⟨s, Option.isSome_iff_exists.mpr ⟨y, hs⟩⟩
  let s₀ := Nat.find hex
  have hs₀_spec :
      (Nat.Partrec.Code.evaln s₀ (Denumerable.ofNat Nat.Partrec.Code i) i).isSome = true :=
    Nat.find_spec hex
  have hs₀_min : ∀ t < s₀,
      (Nat.Partrec.Code.evaln t (Denumerable.ofNat Nat.Partrec.Code i) i).isSome = false :=
    fun t ht ↦ Bool.eq_false_iff.mpr (Nat.find_min hex ht)
  have hlt : ∀ k < s₀, firstHaltCode i k = 0 := by
    intro k
    induction k with
    | zero => intro h0; simp [firstHaltCode, hs₀_min 0 h0]
    | succ k ih =>
      intro hk
      have hk' : k < s₀ := lt_of_le_of_lt (Nat.le_succ k) hk
      simp [firstHaltCode, ih hk', hs₀_min (k + 1) hk]
  have heq : firstHaltCode i s₀ = s₀ + 1 := by
    cases hs₀ : s₀ with
    | zero =>
      rw [hs₀] at hs₀_spec
      simp [firstHaltCode, hs₀_spec]
    | succ t =>
      have ht : t < s₀ := by omega
      have h0 := hlt t ht
      rw [hs₀] at hs₀_spec
      simp [firstHaltCode, h0, hs₀_spec]
  refine ⟨s₀, hlt, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact heq
  | succ k hk ih =>
    simp [firstHaltCode, ih]

private def zeroUnlessHaltsRat (i k : ℕ) : ℚ :=
  if firstHaltCode i k = 0 then 0 else (2 : ℚ) ^ (-(firstHaltCode i k : ℤ))

private theorem computable₂_zeroUnlessHaltsRat : Computable₂ zeroUnlessHaltsRat := by
  have hf_prim : Primrec fun p : ℕ × ℕ ↦ firstHaltCode p.1 p.2 := primrec₂_firstHaltCode
  have hf : Computable fun p : ℕ × ℕ ↦ firstHaltCode p.1 p.2 := hf_prim.to_comp
  have hpow : Computable fun p : ℕ × ℕ ↦ (2 : ℚ) ^ (-(firstHaltCode p.1 p.2 : ℤ)) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hf))
  have hdec : Primrec fun p : ℕ × ℕ ↦ decide (firstHaltCode p.1 p.2 = 0) :=
    Primrec.eq.decide.comp hf_prim (Primrec.const 0)
  have hcond : Computable fun p : ℕ × ℕ ↦
      cond (decide (firstHaltCode p.1 p.2 = 0)) (0 : ℚ)
        ((2 : ℚ) ^ (-(firstHaltCode p.1 p.2 : ℤ))) :=
    Computable.cond hdec.to_comp (Computable.const (0 : ℚ)) hpow
  refine (hcond.of_eq (g := fun p : ℕ × ℕ ↦ zeroUnlessHaltsRat p.1 p.2) fun p ↦ ?_).to₂
  dsimp only [zeroUnlessHaltsRat]
  by_cases h : firstHaltCode p.1 p.2 = 0 <;> simp [h]

private theorem exists_zeroUnlessHaltsCode :
    ∃ g : ℕ → ℕ, Primrec g ∧
      (∀ i : ℕ, g i ∈ computableRealNumbering.dom) ∧
      (∀ (i : ℕ) (hg : g i ∈ computableRealNumbering.dom),
        computableRealNumbering.eval (g i) hg = 0 ↔ i ∉ Nat.Partrec.diagonalHaltingSet) := by
  have hcomp : Computable fun n : ℕ ↦
      encodeRat (zeroUnlessHaltsRat n.unpair.1 n.unpair.2) :=
    Computable.encode.comp <| computable₂_zeroUnlessHaltsRat.comp
      (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  obtain ⟨c_zuh, hc_zuh⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hcomp)
  let g : ℕ → ℕ := fun i ↦ Encodable.encode (Nat.Partrec.Code.curry c_zuh i)
  have hg_prim : Primrec g :=
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c_zuh) Primrec.id)
  have hgeval : ∀ i k : ℕ,
      (Denumerable.ofNat Nat.Partrec.Code (g i)).eval k =
        Part.some (encodeRat (zeroUnlessHaltsRat i k)) := fun i k ↦ by
    simp [g, hc_zuh]
  have htot : ∀ i k : ℕ, ((Denumerable.ofNat Nat.Partrec.Code (g i)).eval k).Dom := fun i k ↦ by
    rw [hgeval i k]; exact Part.some_dom _
  have hstream : ∀ i : ℕ,
      (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code (g i)).eval k).get (htot i k)) =
        fun k ↦ encodeRat (zeroUnlessHaltsRat i k) := fun i ↦ funext fun k ↦
    Part.mem_unique (Part.get_mem (htot i k)) (by rw [hgeval i k]; exact Part.mem_some _)
  have hmem_not : ∀ {i : ℕ}, i ∉ Nat.Partrec.diagonalHaltingSet →
      (0 : ℝ) ∈ cauchyRepReal (fun k ↦ encodeRat (zeroUnlessHaltsRat i k)) := fun {i} hi ↦ by
    have hzero : (fun k ↦ encodeRat (zeroUnlessHaltsRat i k)) = fun _ ↦ encodeRat 0 :=
      funext fun k ↦ by simp [zeroUnlessHaltsRat, firstHaltCode_eq_zero_of_not_halt hi k]
    rw [hzero]
    simpa using mem_cauchyRepReal_const_rat 0
  have hmem_halt : ∀ {i : ℕ}, i ∈ Nat.Partrec.diagonalHaltingSet →
      ∃ s₀ : ℕ, ((2 : ℝ) ^ (-((s₀ + 1 : ℕ) : ℤ))) ∈
        cauchyRepReal (fun k ↦ encodeRat (zeroUnlessHaltsRat i k)) := fun {i} hi ↦ by
    obtain ⟨s₀, hlt, hge⟩ := exists_haltStep_firstHaltCode hi
    refine ⟨s₀, mem_cauchyRepReal_iff.mpr ⟨isRapidCauchyRat_iff.mpr fun m n hmn ↦ ?_, ?_⟩⟩
    · simp only [ofNat_encodeRat]
      by_cases hn : n < s₀
      · have hm : m < s₀ := lt_of_le_of_lt hmn hn
        simp [zeroUnlessHaltsRat, hlt m hm, hlt n hn]
      · push Not at hn
        by_cases hm : m < s₀
        · simp only [zeroUnlessHaltsRat, hlt m hm, hge n hn, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Rat.cast_zero, zero_sub, abs_neg]
          push_cast
          rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
          refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
          omega
        · push Not at hm
          simp only [zeroUnlessHaltsRat, hge m hm, hge n hn, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, sub_self, abs_zero]
          exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    · refine tendsto_atTop_of_eventually_const (i₀ := s₀) fun k hk ↦ ?_
      simp only [ofNat_encodeRat, zeroUnlessHaltsRat, hge k hk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      push_cast
      rfl
  have hdom : ∀ i : ℕ, g i ∈ computableRealNumbering.dom := fun i ↦ by
    rw [mem_dom_computableRealNumbering_iff]
    refine ⟨htot i, ?_⟩
    rw [hstream i]
    by_cases hi : i ∈ Nat.Partrec.diagonalHaltingSet
    · obtain ⟨s₀, hs₀⟩ := hmem_halt hi
      exact Part.dom_iff_mem.mpr ⟨_, hs₀⟩
    · exact Part.dom_iff_mem.mpr ⟨0, hmem_not hi⟩
  refine ⟨g, hg_prim, hdom, fun i hg ↦ ?_⟩
  have heval_mem : ((computableRealNumbering.eval (g i) hg : computableRealSubring) : ℝ) ∈
      cauchyRepReal (fun k ↦ encodeRat (zeroUnlessHaltsRat i k)) := by
    have h := coe_eval_computableRealNumbering hg (htot i)
    rwa [hstream i] at h
  constructor
  · intro heq hi
    obtain ⟨s₀, hs₀⟩ := hmem_halt hi
    have h0 : ((computableRealNumbering.eval (g i) hg : computableRealSubring) : ℝ) = 0 := by
      simp [heq]
    have hval := Part.mem_unique heval_mem hs₀
    rw [h0] at hval
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((s₀ + 1 : ℕ) : ℤ)) :=
      zpow_pos (by norm_num : (0 : ℝ) < 2) _
    linarith
  · intro hi
    ext
    exact Part.mem_unique heval_mem (hmem_not hi)

/-! ## Section 6.1, Example 6.2: Singleton basis and failure of Proposition 6.1 for `rhoMin` -/

/-- Singleton numbered basis `β(n) = {ν(n)}` associated to a partial numbering `ν` of `X`
(`NoteRPZ.tex` Example 6.2). -/
def singletonSubbasis {X : Type*} (ν : Numbering X) : NumberedSubbasis X :=
  NumberedSubbasis.ofPFun fun n ↦ Part.map (fun x ↦ ({x} : Set X)) (ν.toPFun n)

theorem singletonSubbasis_def {X : Type*} (ν : Numbering X) :
    singletonSubbasis ν =
      NumberedSubbasis.ofPFun fun n ↦ Part.map (fun x ↦ ({x} : Set X)) (ν.toPFun n) := by rfl

@[simp, grind =]
theorem dom_singletonSubbasis {X : Type*} (ν : Numbering X) :
    (singletonSubbasis ν).dom = ν.dom := by
  have hdom : (singletonSubbasis ν).dom =
      PFun.Dom (fun n ↦ Part.map (fun x ↦ ({x} : Set X)) (ν.toPFun n)) :=
    NumberedSubbasis.dom_ofPFun _
  rw [hdom, Numbering.dom_def]
  ext n
  exact iff_of_eq (Part.map_Dom (fun x : X ↦ ({x} : Set X)) (ν.toPFun n))

@[simp]
theorem setAt_singletonSubbasis {X : Type*} (ν : Numbering X) (n : ℕ)
    (hn : n ∈ (singletonSubbasis ν).dom) :
    (singletonSubbasis ν).setAt n hn = {ν.eval n ((dom_singletonSubbasis ν) ▸ hn)} := by
  have hev : (singletonSubbasis ν).setAt n hn ∈ (singletonSubbasis ν).eval n :=
    (singletonSubbasis ν).mem_eval_iff.mpr ⟨hn, rfl⟩
  have heval : (singletonSubbasis ν).eval =
      ((fun m ↦ Part.map (fun x ↦ ({x} : Set X)) (ν.toPFun m)) : ℕ →. Set X) :=
    NumberedSubbasis.eval_ofPFun _
  rw [heval, Part.mem_map_iff] at hev
  obtain ⟨x, hx, hxe⟩ := hev
  obtain ⟨hn', rfl⟩ := (ν.mem_toPFun_iff).mp hx
  exact hxe.symm

@[simp]
theorem sets_singletonSubbasis {X : Type*} (ν : Numbering X) :
    (singletonSubbasis ν).sets = {U : Set X | ∃ x : X, U = {x}} := by
  ext U
  rw [NumberedSubbasis.mem_sets_iff_exists_dom]
  refine ⟨fun ⟨n, hn, hU⟩ ↦ ⟨ν.eval n ((dom_singletonSubbasis ν) ▸ hn), ?_⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [setAt_singletonSubbasis] at hU; exact hU.symm
  · obtain ⟨n, hn, hnx⟩ := ν.exists_eval_eq x
    refine ⟨n, (dom_singletonSubbasis ν).symm ▸ hn, ?_⟩
    rw [setAt_singletonSubbasis, hnx, hx]

/-- The singleton subbasis covers `X` since `ν` is surjective. -/
theorem coversUniv_singletonSubbasis {X : Type*} (ν : Numbering X) :
    (singletonSubbasis ν).CoversUniv :=
  (singletonSubbasis ν).coversUniv_iff.mpr fun x ↦ by
    obtain ⟨n, hn, hnx⟩ := ν.exists_eval_eq x
    refine ⟨n, (dom_singletonSubbasis ν).symm ▸ hn, ?_⟩
    rw [setAt_singletonSubbasis, hnx]
    exact Set.mem_singleton x

/-- The singleton subbasis forms a topological basis for its generated topology. -/
theorem isBasis_singletonSubbasis {X : Type*} (ν : Numbering X) :
    (singletonSubbasis ν).IsBasis := by
  rw [NumberedSubbasis.isBasis_iff]
  let _ : TopologicalSpace X := (singletonSubbasis ν).generatedTopology
  refine
    { exists_subset_inter := fun t₁ ht₁ t₂ ht₂ x hx ↦ ?_
      sUnion_eq := (NumberedSubbasis.coversUniv_def _).mp (coversUniv_singletonSubbasis ν)
      eq_generateFrom := NumberedSubbasis.generatedTopology_def _ }
  rw [sets_singletonSubbasis] at ht₁ ht₂
  obtain ⟨a, rfl⟩ := ht₁
  obtain ⟨b, rfl⟩ := ht₂
  have hxa : x = a := Set.mem_singleton_iff.mp hx.1
  have hxb : x = b := Set.mem_singleton_iff.mp hx.2
  subst hxa; subst hxb
  exact ⟨{x}, (sets_singletonSubbasis ν).symm ▸ ⟨x, rfl⟩, Set.mem_singleton x,
    Set.subset_inter Set.Subset.rfl Set.Subset.rfl⟩

/-- The singleton subbasis generates the discrete topology (`⊥` in Mathlib's lattice order on
`TopologicalSpace X`). -/
theorem generatedTopology_singletonSubbasis_eq_bot {X : Type*} (ν : Numbering X) :
    (singletonSubbasis ν).generatedTopology = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro U _
  let _ : TopologicalSpace X := (singletonSubbasis ν).generatedTopology
  have hU : U = ⋃ x ∈ U, ({x} : Set X) := (Set.biUnion_of_singleton U).symm
  rw [hU]
  exact isOpen_biUnion fun x _ ↦
    (singletonSubbasis ν).isOpen_generatedTopology_of_mem
      ((sets_singletonSubbasis ν).symm ▸ ⟨x, rfl⟩)

/-- Characterization of `ρ_β^min`-names for the singleton basis `singletonSubbasis ν`: `f` names
`x` iff every entry `f k` is a `ν`-name of `x` (`NoteRPZ.tex` Example 6.2). -/
theorem mem_rhoMin_singletonSubbasis_iff {X : Type*} (ν : Numbering X) {f : ℕ → ℕ} {x : X} :
    x ∈ (singletonSubbasis ν).rhoMin (coversUniv_singletonSubbasis ν) f ↔
      ∀ k : ℕ, ∃ hk : f k ∈ ν.dom, ν.eval (f k) hk = x := by
  rw [NumberedSubbasis.mem_rhoMin_iff]
  constructor
  · intro ⟨hall, _⟩ k
    obtain ⟨hk, hxk⟩ := hall k
    rw [setAt_singletonSubbasis, Set.mem_singleton_iff] at hxk
    exact ⟨(dom_singletonSubbasis ν) ▸ hk, hxk.symm⟩
  · intro hall
    refine ⟨fun k ↦ ?_, fun U hU hxU ↦ ?_⟩
    · obtain ⟨hk, hxk⟩ := hall k
      refine ⟨(dom_singletonSubbasis ν).symm ▸ hk, ?_⟩
      rw [setAt_singletonSubbasis, hxk]
      exact Set.mem_singleton x
    · obtain ⟨h0, hx0⟩ := hall 0
      refine ⟨[0], fun i hi ↦ ?_, fun y hy ↦ ?_⟩
      · have hi0 : i = 0 := List.mem_singleton.mp hi
        subst hi0
        exact (dom_singletonSubbasis ν).symm ▸ h0
      · have hy0 := Set.mem_iInter.mp hy ⟨0, List.mem_singleton_self 0⟩
        rw [setAt_singletonSubbasis, hx0, Set.mem_singleton_iff] at hy0
        exact hy0 ▸ hxU

/-- Equality on the computable real numbering `c_ℝ` is not semi-decidable (`NoteRPZ.tex`
Example 6.2). -/
theorem not_isSemiDecidableRelOn_eq_computableRealNumbering :
    ¬ IsSemiDecidableRelOn computableRealNumbering.dom
      (fun n m ↦ ∃ hn : n ∈ computableRealNumbering.dom, ∃ hm : m ∈ computableRealNumbering.dom,
        computableRealNumbering.eval n hn = computableRealNumbering.eval m hm) := by
  intro hsemi
  obtain ⟨W, hW_re, hW_iff⟩ := isSemiDecidableRelOn_iff.mp hsemi
  obtain ⟨g, hg_prim, hg_dom, hg_zero⟩ := exists_zeroUnlessHaltsCode
  have hred : (fun i : ℕ ↦ i ∉ Nat.Partrec.diagonalHaltingSet) ≤₀ W := by
    refine ⟨fun i ↦ (g i, ratCode 0), hg_prim.to_comp.pair (Computable.const (ratCode 0)),
      fun i ↦ ?_⟩
    dsimp only
    rw [← hW_iff (g i) (hg_dom i) (ratCode 0) (ratCode_mem_dom 0), ← hg_zero i (hg_dom i)]
    refine ⟨fun h0 ↦ ⟨hg_dom i, ratCode_mem_dom 0, h0.trans (eval_ratCode_zero _).symm⟩,
      fun ⟨_, _, heq⟩ ↦ heq.trans (eval_ratCode_zero _)⟩
  have hre : REPred fun i : ℕ ↦ ¬ (i ∈ Nat.Partrec.diagonalHaltingSet) :=
    hW_re.of_manyOneReducible hred
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hre

/-- In `singletonSubbasis computableRealNumbering`, the singleton `{0}` is open in the final
topology of `rhoMin` (`= ⊥`), yet it is not a `rhoMin`-c.e. open set (`NoteRPZ.tex` Example 6.2).
-/
theorem not_isCEOpen_singleton_zero_singletonSubbasis_rhoMin :
    let S := singletonSubbasis computableRealNumbering
    let hcov := coversUniv_singletonSubbasis computableRealNumbering
    ¬ IsCEOpen (S.rhoMin hcov)
      (@TopologicalSpace.Opens.mk computableRealSubring (S.rhoMin hcov).finalTopology
        {(0 : computableRealSubring)} (by
          rw [S.finalTopology_rhoMin hcov]
          exact S.isOpen_generatedTopology_of_mem
            ((sets_singletonSubbasis _).symm ▸ ⟨0, rfl⟩))) := by
  intro S hcov hce
  obtain ⟨c, hc⟩ := (isCEOpen_iff_exists_code (S.rhoMin hcov) _).mp hce
  obtain ⟨g, hg_prim, hg_dom, hg_zero⟩ := exists_zeroUnlessHaltsCode
  have hdom_iff : ∀ i : ℕ,
      (Code.eval ((fun _ : ℕ ↦ g i : ℕ → ℕ) : ℕ →. ℕ) c 0).Dom ↔
        i ∉ Nat.Partrec.diagonalHaltingSet := fun i ↦ by
    let f : ℕ → ℕ := fun _ ↦ g i
    let x : computableRealSubring := computableRealNumbering.eval (g i) (hg_dom i)
    have hxf : x ∈ S.rhoMin hcov f :=
      (mem_rhoMin_singletonSubbasis_iff computableRealNumbering).mpr fun _ ↦ ⟨hg_dom i, rfl⟩
    have hf_dom : f ∈ (S.rhoMin hcov).dom := (S.rhoMin hcov).mem_dom_iff.mpr ⟨x, hxf⟩
    rw [hc f hf_dom]
    change S.rhoMin hcov f ⊆ {(0 : computableRealSubring)} ↔ i ∉ Nat.Partrec.diagonalHaltingSet
    rw [← hg_zero i (hg_dom i)]
    refine ⟨fun hsub ↦ Set.mem_singleton_iff.mp (hsub hxf), fun hx0 y hyf ↦ ?_⟩
    obtain ⟨_, hy0⟩ := (mem_rhoMin_singletonSubbasis_iff computableRealNumbering).mp hyf 0
    exact Set.mem_singleton_iff.mpr (hy0.symm.trans hx0)
  have hσ_prim : Primrec₂ (fun (i : ℕ) (_ : ℕ) ↦ some (g i)) :=
    Primrec.option_some.comp (hg_prim.comp Primrec.fst)
  have hevaln_prim : Primrec fun p : ℕ × ℕ ↦
      (Code.evaln (fun _ ↦ some (g p.1)) p.2 c 0).isSome :=
    Primrec.option_isSome.comp <|
      (Code.primrec_evaln hσ_prim).comp <|
        Primrec.fst.pair (Primrec.snd.pair ((Primrec.const c).pair (Primrec.const 0)))
  have hdec : ComputablePred fun p : ℕ × ℕ ↦
      (Code.evaln (fun _ ↦ some (g p.1)) p.2 c 0).isSome = true :=
    Computable.computablePred (by simpa using hevaln_prim.to_comp)
  have hre : REPred fun i : ℕ ↦ ¬ (i ∈ Nat.Partrec.diagonalHaltingSet) := by
    refine (ComputablePred.rePred_exists
      (p := fun i t ↦ (Code.evaln (fun _ ↦ some (g i)) t c 0).isSome = true) hdec).of_eq
      fun i ↦ ?_
    rw [← hdom_iff i, Part.dom_iff_mem]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ht
      refine ⟨d.output, ?_⟩
      rw [Code.mem_eval_iff_exists_evaln (σ := fun _ ↦ some (g i))
        (O := ((fun _ : ℕ ↦ g i : ℕ → ℕ) : ℕ →. ℕ)) (fun _ _ ↦ by simp [eq_comm])]
      exact ⟨t, d, hd, rfl⟩
    · rintro ⟨y, hy⟩
      rw [Code.mem_eval_iff_exists_evaln (σ := fun _ ↦ some (g i))
        (O := ((fun _ : ℕ ↦ g i : ℕ → ℕ) : ℕ →. ℕ)) (fun _ _ ↦ by simp [eq_comm])] at hy
      obtain ⟨t, d, hd, _⟩ := hy
      exact ⟨t, Option.isSome_iff_exists.mpr ⟨d, hd⟩⟩
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hre

/-- **Example 6.2 (failure of Proposition 6.1 for `rhoMin`):** the basic singleton sets of
`singletonSubbasis computableRealNumbering` are not uniformly c.e. open for `rhoMin`, i.e.,
`β ≰ [ρ_β^min → ρ_Si]`. -/
theorem not_isComputableMap_singletonSubbasis_sierpinski :
    let S := singletonSubbasis computableRealNumbering
    let hcov := coversUniv_singletonSubbasis computableRealNumbering
    ¬ IsComputableMap S.numbering.toRepresentation
      (sierpinskiRep (S.rhoMin hcov))
      ((fun U : S.sets ↦
        @TopologicalSpace.Opens.mk computableRealSubring (S.rhoMin hcov).finalTopology U.1 (by
          rw [S.finalTopology_rhoMin hcov]
          exact S.isOpen_generatedTopology_of_mem U.2)) :
        S.sets →.
          @TopologicalSpace.Opens computableRealSubring (S.rhoMin hcov).finalTopology) := by
  intro S hcov hcomp
  let U₀ : S.sets := ⟨{(0 : computableRealSubring)},
    (sets_singletonSubbasis computableRealNumbering).symm ▸ ⟨0, rfl⟩⟩
  have hU₀_comp : S.numbering.toRepresentation.IsComputablePoint U₀ := by
    rw [Representation.isComputablePoint_iff]
    refine ⟨fun _ ↦ ratCode 0, Computable.const (ratCode 0), ?_⟩
    rw [Numbering.mem_toRepresentation_iff]
    have h0_dom' : ratCode 0 ∈ S.dom := by
      rw [dom_singletonSubbasis]
      exact ratCode_mem_dom 0
    have h0_dom : ratCode 0 ∈ S.numbering.dom := S.dom_def ▸ h0_dom'
    refine ⟨fun _ ↦ rfl, h0_dom, Subtype.ext ?_⟩
    rw [← S.setAt_def (ratCode 0) h0_dom', setAt_singletonSubbasis, eval_ratCode_zero]
  have hmulti := isMultiComputable_ofRepresentation_iff.mpr hcomp
  have hU₀_multi :
      (MultiRepresentation.ofRepresentation S.numbering.toRepresentation).IsComputablePoint U₀ :=
    (MultiRepresentation.isComputablePoint_ofRepresentation_iff _).mpr hU₀_comp
  have hce_multi := hmulti.isComputablePoint_of_mem hU₀_multi (Part.mem_some _)
  have hce : IsCEOpen (S.rhoMin hcov)
      (@TopologicalSpace.Opens.mk computableRealSubring (S.rhoMin hcov).finalTopology
        {(0 : computableRealSubring)} (by
          rw [S.finalTopology_rhoMin hcov]
          exact S.isOpen_generatedTopology_of_mem U₀.2)) := by
    rw [isCEOpen_iff]
    exact (MultiRepresentation.isComputablePoint_ofRepresentation_iff _).mp hce_multi
  exact not_isCEOpen_singleton_zero_singletonSubbasis_rhoMin hce

/-! ## Section 6.2: Totalization of strong inclusion relations and equivalence of representations -/

namespace NumberedSubbasis

variable {X : Type*}

/-- Alternative totalization of a relation `r` from `S.dom` to `ℕ`, relating every non-domain code
(naming `∅`) strictly below every code in `S.dom` (`NoteRPZ.tex` Section 6.2, L1318–1321). -/
def totalizeStrongInclusionAlt (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) : ℕ → ℕ → Prop :=
  fun n m ↦ (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ (n ∉ S.dom ∧ m ∈ S.dom)

theorem totalizeStrongInclusionAlt_def (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) :
    S.totalizeStrongInclusionAlt r =
      fun n m ↦ (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ (n ∉ S.dom ∧ m ∈ S.dom) := by rfl

@[simp, grind =]
theorem totalizeStrongInclusionAlt_iff (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop} {n m : ℕ} :
    S.totalizeStrongInclusionAlt r n m ↔
      (n ∈ S.dom ∧ m ∈ S.dom ∧ r n m) ∨ (n ∉ S.dom ∧ m ∈ S.dom) := Iff.rfl

/-- `S.totalizeStrongInclusionAlt r` agrees with `r` on `S.dom × S.dom`. -/
theorem totalizeStrongInclusionAlt_iff_of_mem (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    {a b : ℕ} (ha : a ∈ S.dom) (hb : b ∈ S.dom) :
    S.totalizeStrongInclusionAlt r a b ↔ r a b := by
  simp [ha, hb]

/-- If `r` is a strong inclusion for `S`, then `S.totalizeStrongInclusionAlt r` is a strong
inclusion for `S.totalize`. -/
theorem IsStrongInclusion.totalizeStrongInclusionAlt {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) :
    S.totalize.IsStrongInclusion (S.totalizeStrongInclusionAlt r) := by
  rw [isStrongInclusion_iff] at hr ⊢
  refine ⟨fun a b c _ _ _ hab hbc ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · rcases hab with ⟨ha, hb, hrab⟩ | ⟨ha, hb⟩
    · rcases hbc with ⟨_, hc, hrbc⟩ | ⟨hnb, _⟩
      · exact Or.inl ⟨ha, hc, hr.1 ha hb hc hrab hrbc⟩
      · exact absurd hb hnb
    · rcases hbc with ⟨_, hc, _⟩ | ⟨hnb, _⟩
      · exact Or.inr ⟨ha, hc⟩
      · exact absurd hb hnb
  · rcases hab with ⟨ha', hb', hrab⟩ | ⟨hna, _⟩
    · rw [S.setAt_totalize_of_mem ha' ha, S.setAt_totalize_of_mem hb' hb]
      exact hr.2 ha' hb' hrab
    · rw [S.setAt_totalize_of_notMem hna ha]
      exact Set.empty_subset _

/-- Totalization preserves covering of `X`. -/
theorem coversUniv_totalize_of_coversUniv {S : NumberedSubbasis X} (hcov : S.CoversUniv) :
    S.totalize.CoversUniv :=
  S.totalize.coversUniv_iff.mpr fun x ↦ by
    obtain ⟨n, hn, hxn⟩ := S.coversUniv_iff.mp hcov x
    have hnt : n ∈ S.totalize.dom := S.dom_totalize.symm ▸ trivial
    refine ⟨n, hnt, ?_⟩
    rw [S.setAt_totalize_of_mem hn hnt]
    exact hxn

/-- Strong neighborhood bases in `S.totalize` for any relation `r'` agreeing with `r` on `S.dom`
coincide with strong neighborhood bases in `S` for `r` (`NoteRPZ.tex` Section 6.2, L1323–1326). -/
theorem isStrongNhdsBasis_totalize_iff_of_agrees {S : NumberedSubbasis X} {r r' : ℕ → ℕ → Prop}
    (hagree : ∀ a ∈ S.dom, ∀ b ∈ S.dom, r' a b ↔ r a b) {x : X} {A : Set ℕ} :
    S.totalize.IsStrongNhdsBasis r' x A ↔ S.IsStrongNhdsBasis r x A := by
  have hmem_dom : ∀ {b : ℕ} (hb : b ∈ S.totalize.dom),
      x ∈ S.totalize.setAt b hb → b ∈ S.dom := fun {b} hb hxb ↦ by
    by_contra hnb
    rw [S.setAt_totalize_of_notMem hnb hb] at hxb
    exact hxb
  rw [isStrongNhdsBasis_iff, isStrongNhdsBasis_iff]
  constructor
  · rintro ⟨⟨hA_tot, hA_mem⟩, hA_ref⟩
    have hA_dom : A ⊆ S.dom := fun b hb ↦ hmem_dom (hA_tot hb) (hA_mem b hb)
    refine ⟨⟨hA_dom, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · have h := hA_mem b hb
      rwa [S.setAt_totalize_of_mem (hA_dom hb) (hA_tot hb)] at h
    · have hb₁t : b₁ ∈ S.totalize.dom := S.dom_totalize.symm ▸ trivial
      have hxb₁' : x ∈ S.totalize.setAt b₁ hb₁t := by
        rwa [S.setAt_totalize_of_mem hb₁ hb₁t]
      obtain ⟨b₂, hb₂A, hr'⟩ := hA_ref b₁ hb₁t hxb₁'
      exact ⟨b₂, hb₂A, (hagree b₂ (hA_dom hb₂A) b₁ hb₁).mp hr'⟩
  · rintro ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩
    have hA_tot : A ⊆ S.totalize.dom := fun _ _ ↦ S.dom_totalize.symm ▸ trivial
    refine ⟨⟨hA_tot, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · rw [S.setAt_totalize_of_mem (hA_dom hb) (hA_tot hb)]
      exact hA_mem b hb
    · have hb₁_dom : b₁ ∈ S.dom := hmem_dom hb₁ hxb₁
      rw [S.setAt_totalize_of_mem hb₁_dom hb₁] at hxb₁
      obtain ⟨b₂, hb₂A, hr⟩ := hA_ref b₁ hb₁_dom hxb₁
      exact ⟨b₂, hb₂A, (hagree b₂ (hA_dom hb₂A) b₁ hb₁_dom).mpr hr⟩

/-- Existence of strong neighborhood bases transfers to `S.totalize` for any extension `r'`
agreeing with `r` on `S.dom`. -/
theorem hasStrongNhdsBases_totalize_of_agrees {S : NumberedSubbasis X} {r r' : ℕ → ℕ → Prop}
    (hstrong : S.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.dom, ∀ b ∈ S.dom, r' a b ↔ r a b) :
    S.totalize.HasStrongNhdsBases r' := by
  rw [hasStrongNhdsBases_iff] at hstrong ⊢
  intro x
  obtain ⟨A, hA⟩ := hstrong x
  exact ⟨A, (isStrongNhdsBasis_totalize_iff_of_agrees hagree).mpr hA⟩

/-- **Section 1 (L451–454):** totalizing `S` by assigning `∅` outside `S.dom` leaves `rhoMin`
extensionally unchanged (`S.totalize.rhoMin = S.rhoMin`). -/
theorem rhoMin_totalize_eq {S : NumberedSubbasis X} (hcov : S.CoversUniv)
    (hcov' : S.totalize.CoversUniv) :
    S.totalize.rhoMin hcov' = S.rhoMin hcov := by
  refine MultiRepresentation.ext fun f x ↦ ?_
  rw [mem_rhoMin_iff, mem_rhoMin_iff]
  constructor
  · rintro ⟨hmem, hsub⟩
    have hdom : ∀ k : ℕ, f k ∈ S.dom := fun k ↦ by
      by_contra hnot
      have hxk := (hmem k).2
      rw [S.setAt_totalize_of_notMem hnot (S.dom_totalize.symm ▸ trivial)] at hxk
      exact hxk
    refine ⟨fun k ↦ ⟨hdom k, ?_⟩, fun U hU hxU ↦ ?_⟩
    · have hxk := (hmem k).2
      rwa [S.setAt_totalize_of_mem (hdom k) (S.dom_totalize.symm ▸ trivial)] at hxk
    · obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hU
      have hnt : n ∈ S.totalize.dom := S.dom_totalize.symm ▸ trivial
      have hU' : S.setAt n hn ∈ S.totalize.sets :=
        S.setAt_totalize_of_mem hn hnt ▸ S.totalize.setAt_mem_sets hnt
      obtain ⟨L, _, hLsub⟩ := hsub (S.setAt n hn) hU' hxU
      refine ⟨L, fun i hi ↦ hdom i, fun y hy ↦ hLsub ?_⟩
      rw [Set.mem_iInter] at hy ⊢
      rintro ⟨i, hi⟩
      rw [S.setAt_totalize_of_mem (hdom i) (S.dom_totalize.symm ▸ trivial)]
      exact hy ⟨i, hi⟩
  · rintro ⟨hmem, hsub⟩
    have hdom : ∀ k : ℕ, f k ∈ S.dom := fun k ↦ (hmem k).1
    refine ⟨fun k ↦ ⟨S.dom_totalize.symm ▸ trivial, ?_⟩, fun U hU hxU ↦ ?_⟩
    · rw [S.setAt_totalize_of_mem (hdom k) (S.dom_totalize.symm ▸ trivial)]
      exact (hmem k).2
    · obtain ⟨n, hnt, rfl⟩ := S.totalize.mem_sets_iff_exists_dom.mp hU
      by_cases hn : n ∈ S.dom
      · rw [S.setAt_totalize_of_mem hn hnt] at hxU ⊢
        obtain ⟨L, _, hLsub⟩ := hsub (S.setAt n hn) (S.setAt_mem_sets hn) hxU
        refine ⟨L, fun _ _ ↦ S.dom_totalize.symm ▸ trivial, fun y hy ↦ hLsub ?_⟩
        rw [Set.mem_iInter] at hy ⊢
        rintro ⟨i, hi⟩
        have hyi := hy ⟨i, hi⟩
        rwa [S.setAt_totalize_of_mem (hdom i) (S.dom_totalize.symm ▸ trivial)] at hyi
      · rw [S.setAt_totalize_of_notMem hn hnt] at hxU
        exact absurd hxU (Set.notMem_empty x)

/-- Extensional `rhoMin` totalization equality specialized to `coversUniv_totalize_of_coversUniv`.
-/
theorem rhoMin_eq_totalize (S : NumberedSubbasis X) (hcov : S.CoversUniv) :
    S.totalize.rhoMin (coversUniv_totalize_of_coversUniv hcov) = S.rhoMin hcov :=
  rhoMin_totalize_eq hcov (coversUniv_totalize_of_coversUniv hcov)

/-- **Section 1 (L451–454):** `S.totalize.rhoMin` and `S.rhoMin` are computably equivalent via the
identity on Baire space. -/
theorem rhoMin_totalize_computablyEquiv {S : NumberedSubbasis X} (hcov : S.CoversUniv)
    (hcov' : S.totalize.CoversUniv) :
    ComputablyEquiv (S.totalize.rhoMin hcov') (S.rhoMin hcov) := by
  rw [rhoMin_totalize_eq hcov hcov']

/-- **Section 6.2 (direct-basis totalization equivalence):** for any extension `r'` of `r` agreeing
with `r` on `S.dom`, the multi-representation `S.totalize.rhoStrong r'` is extensionally equal to
`S.rhoStrong r` (hence computably equivalent). -/
theorem rhoStrong_totalize_eq_of_agrees {S : NumberedSubbasis X} {r r' : ℕ → ℕ → Prop}
    (hcov : S.CoversUniv) (hcov' : S.totalize.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.dom, ∀ b ∈ S.dom, r' a b ↔ r a b) :
    S.totalize.rhoStrong r' hcov' (hasStrongNhdsBases_totalize_of_agrees hstrong hagree) =
      S.rhoStrong r hcov hstrong :=
  MultiRepresentation.ext fun _ _ ↦ by
    rw [mem_rhoStrong_iff, mem_rhoStrong_iff]
    exact isStrongNhdsBasis_totalize_iff_of_agrees hagree

/-- Computable equivalence `ρ_{β̃}^{r'} ≡ ρ_β^r` for any extension `r'` agreeing with `r` on
`S.dom`. -/
theorem rhoStrong_totalize_computablyEquiv_of_agrees {S : NumberedSubbasis X} {r r' : ℕ → ℕ → Prop}
    (hcov : S.CoversUniv) (hcov' : S.totalize.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.dom, ∀ b ∈ S.dom, r' a b ↔ r a b) :
    ComputablyEquiv
      (S.totalize.rhoStrong r' hcov' (hasStrongNhdsBases_totalize_of_agrees hstrong hagree))
      (S.rhoStrong r hcov hstrong) := by
  rw [rhoStrong_totalize_eq_of_agrees hcov hcov' hstrong hagree]

/-- Instantiation of `rhoStrong_totalize_eq_of_agrees` for the alternative totalization
`S.totalizeStrongInclusionAlt r`. -/
theorem rhoStrong_totalizeStrongInclusionAlt_eq {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    S.totalize.rhoStrong (S.totalizeStrongInclusionAlt r)
      (coversUniv_totalize_of_coversUniv hcov)
      (hasStrongNhdsBases_totalize_of_agrees hstrong
        fun _ ha _ hb ↦ S.totalizeStrongInclusionAlt_iff_of_mem ha hb) =
      S.rhoStrong r hcov hstrong :=
  rhoStrong_totalize_eq_of_agrees hcov (coversUniv_totalize_of_coversUniv hcov) hstrong
    fun _ ha _ hb ↦ S.totalizeStrongInclusionAlt_iff_of_mem ha hb

/-- Instantiation of `rhoStrong_totalize_eq_of_agrees` for a reflexive relation `r` and the
diagonal totalization `S.totalizeStrongInclusion r`. -/
theorem rhoStrong_totalizeStrongInclusion_eq_of_isReflexiveOn {S : NumberedSubbasis X}
    {r : ℕ → ℕ → Prop} (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r)
    (hrefl : IsReflexiveOn S.dom r) :
    S.totalize.rhoStrong (S.totalizeStrongInclusion r)
      (coversUniv_totalize_of_coversUniv hcov)
      (hasStrongNhdsBases_totalize_of_agrees hstrong fun a ha b hb ↦ by
        simp only [totalizeStrongInclusion_iff, ha, hb, true_and]
        exact ⟨fun h ↦ h.elim id (fun hab ↦ hab ▸ isReflexiveOn_iff.mp hrefl a ha), Or.inl⟩) =
      S.rhoStrong r hcov hstrong :=
  rhoStrong_totalize_eq_of_agrees hcov (coversUniv_totalize_of_coversUniv hcov) hstrong
    fun a ha b hb ↦ by
      simp only [totalizeStrongInclusion_iff, ha, hb, true_and]
      exact ⟨fun h ↦ h.elim id (fun hab ↦ hab ▸ isReflexiveOn_iff.mp hrefl a ha), Or.inl⟩

/-- Strong neighborhood bases in `S.totalize.inducedBasis` for any relation `r'` agreeing with `r`
on `S.inducedBasis.dom` coincide with strong neighborhood bases in `S.inducedBasis` for `r`. -/
theorem isStrongNhdsBasis_induced_totalize_iff_of_agrees {S : NumberedSubbasis X}
    {r r' : ℕ → ℕ → Prop}
    (hagree : ∀ a ∈ S.inducedBasis.dom, ∀ b ∈ S.inducedBasis.dom, r' a b ↔ r a b)
    {x : X} {A : Set ℕ} :
    S.totalize.inducedBasis.IsStrongNhdsBasis r' x A ↔ S.inducedBasis.IsStrongNhdsBasis r x A := by
  have hmem_dom : ∀ {b : ℕ} (hb : b ∈ S.totalize.inducedBasis.dom),
      x ∈ S.totalize.inducedBasis.setAt b hb → b ∈ S.inducedBasis.dom := fun {b} hb hxb ↦ by
    rw [S.totalize.setAt_inducedBasis_eq, Set.mem_iInter] at hxb
    rw [S.mem_dom_inducedBasis_iff]
    intro k hk
    by_contra hnk
    have hkx := hxb ⟨k, hk⟩
    rw [S.setAt_totalize_of_notMem hnk (S.totalize.mem_dom_inducedBasis_iff.mp hb k hk)] at hkx
    exact hkx
  have hset_eq : ∀ {b : ℕ} (hb : b ∈ S.inducedBasis.dom) (hbt : b ∈ S.totalize.inducedBasis.dom),
      S.totalize.inducedBasis.setAt b hbt = S.inducedBasis.setAt b hb := fun {b} hb hbt ↦ by
    rw [S.totalize.setAt_inducedBasis_eq, S.setAt_inducedBasis_eq]
    exact Set.iInter_congr fun ⟨k, hk⟩ ↦
      S.setAt_totalize_of_mem (S.mem_dom_inducedBasis_iff.mp hb k hk)
        (S.totalize.mem_dom_inducedBasis_iff.mp hbt k hk)
  rw [isStrongNhdsBasis_iff, isStrongNhdsBasis_iff]
  constructor
  · rintro ⟨⟨hA_tot, hA_mem⟩, hA_ref⟩
    have hA_dom : A ⊆ S.inducedBasis.dom := fun b hb ↦ hmem_dom (hA_tot hb) (hA_mem b hb)
    refine ⟨⟨hA_dom, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · have h := hA_mem b hb
      rwa [hset_eq (hA_dom hb) (hA_tot hb)] at h
    · have hb₁t : b₁ ∈ S.totalize.inducedBasis.dom :=
        S.totalize.mem_dom_inducedBasis_iff.mpr fun _ _ ↦ S.dom_totalize.symm ▸ trivial
      have hxb₁' : x ∈ S.totalize.inducedBasis.setAt b₁ hb₁t := by
        rwa [hset_eq hb₁ hb₁t]
      obtain ⟨b₂, hb₂A, hr'⟩ := hA_ref b₁ hb₁t hxb₁'
      exact ⟨b₂, hb₂A, (hagree b₂ (hA_dom hb₂A) b₁ hb₁).mp hr'⟩
  · rintro ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩
    have hA_tot : A ⊆ S.totalize.inducedBasis.dom := fun _ _ ↦
      S.totalize.mem_dom_inducedBasis_iff.mpr fun _ _ ↦ S.dom_totalize.symm ▸ trivial
    refine ⟨⟨hA_tot, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · rw [hset_eq (hA_dom hb) (hA_tot hb)]
      exact hA_mem b hb
    · have hb₁_dom : b₁ ∈ S.inducedBasis.dom := hmem_dom hb₁ hxb₁
      rw [hset_eq hb₁_dom hb₁] at hxb₁
      obtain ⟨b₂, hb₂A, hr⟩ := hA_ref b₁ hb₁_dom hxb₁
      exact ⟨b₂, hb₂A, (hagree b₂ (hA_dom hb₂A) b₁ hb₁_dom).mpr hr⟩

/-- Existence of strong neighborhood bases transfers from `S.inducedBasis` to
`S.totalize.inducedBasis` for any extension `r'` agreeing with `r` on `S.inducedBasis.dom`. -/
theorem hasStrongNhdsBases_induced_totalize_of_agrees {S : NumberedSubbasis X}
    {r r' : ℕ → ℕ → Prop} (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.inducedBasis.dom, ∀ b ∈ S.inducedBasis.dom, r' a b ↔ r a b) :
    S.totalize.inducedBasis.HasStrongNhdsBases r' := by
  rw [hasStrongNhdsBases_iff] at hstrong ⊢
  intro x
  obtain ⟨A, hA⟩ := hstrong x
  exact ⟨A, (isStrongNhdsBasis_induced_totalize_iff_of_agrees hagree).mpr hA⟩

/-- **Section 6.2 (subbasis totalization equality):** `S.totalize.rhoSubStrong r'` is extensionally
equal to `S.rhoSubStrong r` for any `r'` agreeing with `r` on `S.inducedBasis.dom`. -/
theorem rhoSubStrong_totalize_eq_of_agrees {S : NumberedSubbasis X} {r r' : ℕ → ℕ → Prop}
    (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.inducedBasis.dom, ∀ b ∈ S.inducedBasis.dom, r' a b ↔ r a b) :
    S.totalize.rhoSubStrong r' (hasStrongNhdsBases_induced_totalize_of_agrees hstrong hagree) =
      S.rhoSubStrong r hstrong :=
  MultiRepresentation.ext fun _ _ ↦ by
    rw [mem_rhoSubStrong_iff, mem_rhoSubStrong_iff]
    exact isStrongNhdsBasis_induced_totalize_iff_of_agrees hagree

/-- **Section 6.2 (subbasis totalization equivalence):** `S.totalize.rhoSubStrong r'` is computably
equivalent to `S.rhoSubStrong r` for any `r'` agreeing with `r` on `S.inducedBasis.dom`. -/
theorem rhoSubStrong_totalize_computablyEquiv_of_agrees {S : NumberedSubbasis X}
    {r r' : ℕ → ℕ → Prop} (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hagree : ∀ a ∈ S.inducedBasis.dom, ∀ b ∈ S.inducedBasis.dom, r' a b ↔ r a b) :
    ComputablyEquiv
      (S.totalize.rhoSubStrong r' (hasStrongNhdsBases_induced_totalize_of_agrees hstrong hagree))
      (S.rhoSubStrong r hstrong) := by
  rw [rhoSubStrong_totalize_eq_of_agrees hstrong hagree]

/-- Instantiation of `rhoSubStrong_totalize_computablyEquiv_of_agrees` for
`S.inducedBasis.totalizeStrongInclusionAlt r`. -/
theorem rhoSubStrong_totalizeStrongInclusionAlt_computablyEquiv {S : NumberedSubbasis X}
    {r : ℕ → ℕ → Prop} (hstrong : S.inducedBasis.HasStrongNhdsBases r) :
    ComputablyEquiv
      (S.totalize.rhoSubStrong (S.inducedBasis.totalizeStrongInclusionAlt r)
        (hasStrongNhdsBases_induced_totalize_of_agrees hstrong
          fun _ ha _ hb ↦ S.inducedBasis.totalizeStrongInclusionAlt_iff_of_mem ha hb))
      (S.rhoSubStrong r hstrong) :=
  rhoSubStrong_totalize_computablyEquiv_of_agrees hstrong
    fun _ ha _ hb ↦ S.inducedBasis.totalizeStrongInclusionAlt_iff_of_mem ha hb

/-- Instantiation of `rhoSubStrong_totalize_computablyEquiv_of_agrees` for a reflexive relation `r`
on `S.inducedBasis.dom` and `S.inducedBasis.totalizeStrongInclusion r`. -/
theorem rhoSubStrong_totalizeStrongInclusion_computablyEquiv_of_isReflexiveOn
    {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop}
    (hstrong : S.inducedBasis.HasStrongNhdsBases r)
    (hrefl : IsReflexiveOn S.inducedBasis.dom r) :
    ComputablyEquiv
      (S.totalize.rhoSubStrong (S.inducedBasis.totalizeStrongInclusion r)
        (hasStrongNhdsBases_induced_totalize_of_agrees hstrong fun a ha b hb ↦ by
          simp only [totalizeStrongInclusion_iff, ha, hb, true_and]
          exact ⟨fun h ↦ h.elim id (fun hab ↦ hab ▸ isReflexiveOn_iff.mp hrefl a ha), Or.inl⟩))
      (S.rhoSubStrong r hstrong) :=
  rhoSubStrong_totalize_computablyEquiv_of_agrees hstrong fun a ha b hb ↦ by
    simp only [totalizeStrongInclusion_iff, ha, hb, true_and]
    exact ⟨fun h ↦ h.elim id (fun hab ↦ hab ▸ isReflexiveOn_iff.mp hrefl a ha), Or.inl⟩

end NumberedSubbasis

/-! ## Section 6.2, Proposition 6.3: Non-semi-decidability of totalized strong inclusions -/

/-- Numbered basis of open balls in `ℝ` with computable real centers and positive rational radii
(`NoteRPZ.tex` Section 6.2, L1328–1338). -/
noncomputable def compRealRatRadiusSubbasis : NumberedSubbasis ℝ :=
  NumberedSubbasis.ofPFun fun p ↦
    ⟨p.unpair.1 ∈ computableRealNumbering.dom ∧ (0 : ℚ) < Denumerable.ofNat ℚ p.unpair.2,
      fun hp ↦ Metric.ball
        ((computableRealNumbering.eval p.unpair.1 hp.1 : computableRealSubring) : ℝ)
        (Denumerable.ofNat ℚ p.unpair.2 : ℝ)⟩

theorem compRealRatRadiusSubbasis_def :
    compRealRatRadiusSubbasis =
      NumberedSubbasis.ofPFun fun p ↦
        ⟨p.unpair.1 ∈ computableRealNumbering.dom ∧ (0 : ℚ) < Denumerable.ofNat ℚ p.unpair.2,
          fun hp ↦ Metric.ball
            ((computableRealNumbering.eval p.unpair.1 hp.1 : computableRealSubring) : ℝ)
            (Denumerable.ofNat ℚ p.unpair.2 : ℝ)⟩ := by rfl

@[simp, grind =]
theorem mem_dom_compRealRatRadiusSubbasis_iff {p : ℕ} :
    p ∈ compRealRatRadiusSubbasis.dom ↔
      p.unpair.1 ∈ computableRealNumbering.dom ∧ (0 : ℚ) < Denumerable.ofNat ℚ p.unpair.2 := by
  have hdom : compRealRatRadiusSubbasis.dom =
      PFun.Dom (fun n ↦
        ⟨n.unpair.1 ∈ computableRealNumbering.dom ∧ (0 : ℚ) < Denumerable.ofNat ℚ n.unpair.2,
          fun hp ↦ Metric.ball
            ((computableRealNumbering.eval n.unpair.1 hp.1 : computableRealSubring) : ℝ)
            (Denumerable.ofNat ℚ n.unpair.2 : ℝ)⟩) :=
    NumberedSubbasis.dom_ofPFun _
  rw [hdom]
  rfl

@[simp]
theorem setAt_compRealRatRadiusSubbasis (p : ℕ) (hp : p ∈ compRealRatRadiusSubbasis.dom) :
    compRealRatRadiusSubbasis.setAt p hp =
      Metric.ball
        ((computableRealNumbering.eval p.unpair.1
          (mem_dom_compRealRatRadiusSubbasis_iff.mp hp).1 : computableRealSubring) : ℝ)
        (Denumerable.ofNat ℚ p.unpair.2 : ℝ) := by
  have hev : compRealRatRadiusSubbasis.setAt p hp ∈ compRealRatRadiusSubbasis.eval p :=
    compRealRatRadiusSubbasis.mem_eval_iff.mpr ⟨hp, rfl⟩
  have heval : compRealRatRadiusSubbasis.eval =
      ((fun n ↦
        ⟨n.unpair.1 ∈ computableRealNumbering.dom ∧ (0 : ℚ) < Denumerable.ofNat ℚ n.unpair.2,
          fun hp ↦ Metric.ball
            ((computableRealNumbering.eval n.unpair.1 hp.1 : computableRealSubring) : ℝ)
            (Denumerable.ofNat ℚ n.unpair.2 : ℝ)⟩) : ℕ →. Set ℝ) :=
    NumberedSubbasis.eval_ofPFun _
  rw [heval] at hev
  exact (Part.mem_mk_iff.mp hev).2.symm

/-- `compRealRatRadiusSubbasis` forms a topological basis for the standard Euclidean topology on
`ℝ`. -/
theorem isTopologicalBasis_compRealRatRadiusSubbasis :
    TopologicalSpace.IsTopologicalBasis compRealRatRadiusSubbasis.sets := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro U hU
    obtain ⟨p, hp, rfl⟩ := compRealRatRadiusSubbasis.mem_sets_iff_exists_dom.mp hU
    rw [setAt_compRealRatRadiusSubbasis]
    exact Metric.isOpen_ball
  · intro x U hxU hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - ε / 4 < x + ε / 4 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hr_pos : (0 : ℚ) < r := by
      have : (0 : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast this
    let p := Nat.pair (ratCode q) (encodeRat r)
    have hp : p ∈ compRealRatRadiusSubbasis.dom := by
      rw [mem_dom_compRealRatRadiusSubbasis_iff, Nat.unpair_pair, ofNat_encodeRat]
      exact ⟨ratCode_mem_dom q, hr_pos⟩
    have hset : compRealRatRadiusSubbasis.setAt p hp = Metric.ball (q : ℝ) (r : ℝ) := by
      rw [setAt_compRealRatRadiusSubbasis]
      have hp1 : p.unpair.1 = ratCode q := by simp [p]
      have hp2 : Denumerable.ofNat ℚ p.unpair.2 = r := by
        dsimp only [p]
        rw [Nat.unpair_pair, ofNat_encodeRat]
      have hcenter :
          ((computableRealNumbering.eval p.unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hp).1 : computableRealSubring) : ℝ) =
            (q : ℝ) := by
        have h1 : ∀ h' : p.unpair.1 ∈ computableRealNumbering.dom,
            ((computableRealNumbering.eval p.unpair.1 h' : computableRealSubring) : ℝ) =
              (q : ℝ) := by
          rw [hp1]
          exact coe_eval_ratCode q
        exact h1 (mem_dom_compRealRatRadiusSubbasis_iff.mp hp).1
      exact congrArg₂ Metric.ball hcenter (by rw [hp2])
    refine ⟨compRealRatRadiusSubbasis.setAt p hp, compRealRatRadiusSubbasis.setAt_mem_sets hp,
      ?_, ?_⟩
    · rw [hset, Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · intro y hy
      rw [hset, Metric.mem_ball, Real.dist_eq] at hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have hxq : |x - (q : ℝ)| < ε / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      calc |y - x| ≤ |y - (q : ℝ)| + |(q : ℝ) - x| := abs_sub_le y (q : ℝ) x
        _ = |y - (q : ℝ)| + |x - (q : ℝ)| := by rw [abs_sub_comm (q : ℝ) x]
        _ < (r : ℝ) + ε / 4 := add_lt_add hy hxq
        _ < ε := by linarith

/-- `compRealRatRadiusSubbasis` generates the standard topology on `ℝ`. -/
theorem generatedTopology_compRealRatRadiusSubbasis_eq :
    compRealRatRadiusSubbasis.generatedTopology = (inferInstance : TopologicalSpace ℝ) := by
  rw [NumberedSubbasis.generatedTopology_def]
  exact isTopologicalBasis_compRealRatRadiusSubbasis.eq_generateFrom.symm

/-- `compRealRatRadiusSubbasis` is a numbered topological basis for its generated topology. -/
theorem isBasis_compRealRatRadiusSubbasis : compRealRatRadiusSubbasis.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, generatedTopology_compRealRatRadiusSubbasis_eq]
  exact isTopologicalBasis_compRealRatRadiusSubbasis

/-- `compRealRatRadiusSubbasis` covers `ℝ`. -/
theorem coversUniv_compRealRatRadiusSubbasis : compRealRatRadiusSubbasis.CoversUniv :=
  isBasis_compRealRatRadiusSubbasis.coversUniv

/-- Formal strict inclusion relation `⟨n₁, m₁⟩ ⊆̊ ⟨n₂, m₂⟩` on `compRealRatRadiusSubbasis`,
holding iff `|c_ℝ(n₁) - c_ℝ(n₂)| + c_ℚ(m₁) < c_ℚ(m₂)` (`NoteRPZ.tex` Section 6.2, L1339–1342). -/
def compRealRatRadiusStrongLt (p₁ p₂ : ℕ) : Prop :=
  ∃ hp₁ : p₁ ∈ compRealRatRadiusSubbasis.dom, ∃ hp₂ : p₂ ∈ compRealRatRadiusSubbasis.dom,
    |((computableRealNumbering.eval p₁.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₁).1 : computableRealSubring) : ℝ) -
      ((computableRealNumbering.eval p₂.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₂).1 : computableRealSubring) : ℝ)| +
      (Denumerable.ofNat ℚ p₁.unpair.2 : ℝ) <
      (Denumerable.ofNat ℚ p₂.unpair.2 : ℝ)

theorem compRealRatRadiusStrongLt_def (p₁ p₂ : ℕ) :
    compRealRatRadiusStrongLt p₁ p₂ =
      (∃ hp₁ : p₁ ∈ compRealRatRadiusSubbasis.dom, ∃ hp₂ : p₂ ∈ compRealRatRadiusSubbasis.dom,
        |((computableRealNumbering.eval p₁.unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₁).1 : computableRealSubring) : ℝ) -
          ((computableRealNumbering.eval p₂.unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₂).1 : computableRealSubring) : ℝ)| +
          (Denumerable.ofNat ℚ p₁.unpair.2 : ℝ) <
          (Denumerable.ofNat ℚ p₂.unpair.2 : ℝ)) := by rfl

@[grind =]
theorem compRealRatRadiusStrongLt_iff {p₁ p₂ : ℕ} :
    compRealRatRadiusStrongLt p₁ p₂ ↔
      ∃ hp₁ : p₁ ∈ compRealRatRadiusSubbasis.dom, ∃ hp₂ : p₂ ∈ compRealRatRadiusSubbasis.dom,
        |((computableRealNumbering.eval p₁.unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₁).1 : computableRealSubring) : ℝ) -
          ((computableRealNumbering.eval p₂.unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₂).1 : computableRealSubring) : ℝ)| +
          (Denumerable.ofNat ℚ p₁.unpair.2 : ℝ) <
          (Denumerable.ofNat ℚ p₂.unpair.2 : ℝ) := Iff.rfl

/-- `compRealRatRadiusStrongLt` is a strong inclusion relation for `compRealRatRadiusSubbasis`. -/
theorem isStrongInclusion_compRealRatRadiusStrongLt :
    compRealRatRadiusSubbasis.IsStrongInclusion compRealRatRadiusStrongLt := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun a b c ha hb hc hab hbc ↦ ?_, fun a b ha hb hab x hx ↦ ?_⟩
  · obtain ⟨_, _, h₁⟩ := compRealRatRadiusStrongLt_iff.mp hab
    obtain ⟨_, _, h₂⟩ := compRealRatRadiusStrongLt_iff.mp hbc
    refine ⟨ha, hc, ?_⟩
    have htri := abs_sub_le
      ((computableRealNumbering.eval a.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp ha).1 : computableRealSubring) : ℝ)
      ((computableRealNumbering.eval b.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hb).1 : computableRealSubring) : ℝ)
      ((computableRealNumbering.eval c.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hc).1 : computableRealSubring) : ℝ)
    linarith
  · obtain ⟨_, _, hlt⟩ := compRealRatRadiusStrongLt_iff.mp hab
    rw [setAt_compRealRatRadiusSubbasis, Metric.mem_ball, Real.dist_eq] at hx ⊢
    have htri := abs_sub_le x
      ((computableRealNumbering.eval a.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp ha).1 : computableRealSubring) : ℝ)
      ((computableRealNumbering.eval b.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hb).1 : computableRealSubring) : ℝ)
    linarith

/-- `compRealRatRadiusStrongLt` satisfies Spreen's strong basis condition. -/
theorem isStrongBasis_compRealRatRadiusStrongLt :
    compRealRatRadiusSubbasis.IsStrongBasis compRealRatRadiusStrongLt := by
  rw [NumberedSubbasis.isStrongBasis_iff]
  intro a b ha hb x hx
  have hxa :
      |x - ((computableRealNumbering.eval a.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp ha).1 : computableRealSubring) : ℝ)| <
      (Denumerable.ofNat ℚ a.unpair.2 : ℝ) := by
    simpa [setAt_compRealRatRadiusSubbasis, Metric.mem_ball, Real.dist_eq] using hx.1
  have hxb :
      |x - ((computableRealNumbering.eval b.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hb).1 : computableRealSubring) : ℝ)| <
      (Denumerable.ofNat ℚ b.unpair.2 : ℝ) := by
    simpa [setAt_compRealRatRadiusSubbasis, Metric.mem_ball, Real.dist_eq] using hx.2
  let ca : ℝ := (computableRealNumbering.eval a.unpair.1
    (mem_dom_compRealRatRadiusSubbasis_iff.mp ha).1 : computableRealSubring)
  let cb : ℝ := (computableRealNumbering.eval b.unpair.1
    (mem_dom_compRealRatRadiusSubbasis_iff.mp hb).1 : computableRealSubring)
  let ra : ℝ := Denumerable.ofNat ℚ a.unpair.2
  let rb : ℝ := Denumerable.ofNat ℚ b.unpair.2
  let δ : ℝ := min (ra - |x - ca|) (rb - |x - cb|)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - δ / 4 < x + δ / 4 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hr_pos : (0 : ℚ) < r := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  let c := Nat.pair (ratCode q) (encodeRat r)
  have hc : c ∈ compRealRatRadiusSubbasis.dom := by
    rw [mem_dom_compRealRatRadiusSubbasis_iff, Nat.unpair_pair, ofNat_encodeRat]
    exact ⟨ratCode_mem_dom q, hr_pos⟩
  have hc_center :
      ((computableRealNumbering.eval c.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hc).1 : computableRealSubring) : ℝ) =
        (q : ℝ) := by
    have h1 : ∀ h' : c.unpair.1 ∈ computableRealNumbering.dom,
        ((computableRealNumbering.eval c.unpair.1 h' : computableRealSubring) : ℝ) = (q : ℝ) := by
      have : c.unpair.1 = ratCode q := by simp [c]
      rw [this]
      exact coe_eval_ratCode q
    exact h1 (mem_dom_compRealRatRadiusSubbasis_iff.mp hc).1
  have hc_rad : (Denumerable.ofNat ℚ c.unpair.2 : ℝ) = (r : ℝ) := by
    dsimp only [c]
    rw [Nat.unpair_pair, ofNat_encodeRat]
  have hxq : |x - (q : ℝ)| < δ / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hqx : |(q : ℝ) - x| < δ / 4 := by rwa [abs_sub_comm]
  refine ⟨c, hc, ?_, ⟨hc, ha, ?_⟩, ⟨hc, hb, ?_⟩⟩
  · rw [setAt_compRealRatRadiusSubbasis, hc_center, hc_rad, Metric.mem_ball, Real.dist_eq]
    linarith
  · rw [hc_center, hc_rad]
    have htri := abs_sub_le (q : ℝ) x ca
    have hδa : δ ≤ ra - |x - ca| := min_le_left _ _
    linarith
  · rw [hc_center, hc_rad]
    have htri := abs_sub_le (q : ℝ) x cb
    have hδb : δ ≤ rb - |x - cb| := min_le_right _ _
    linarith

/-- Every point of `ℝ` admits a strong neighborhood basis in `compRealRatRadiusSubbasis` for
`compRealRatRadiusStrongLt`. -/
theorem hasStrongNhdsBases_compRealRatRadiusStrongLt :
    compRealRatRadiusSubbasis.HasStrongNhdsBases compRealRatRadiusStrongLt :=
  NumberedSubbasis.hasStrongNhdsBases_of_isStrongBasis isStrongBasis_compRealRatRadiusStrongLt

/-- `compRealRatRadiusStrongLt` is semi-decidable on `compRealRatRadiusSubbasis.dom`
(`NoteRPZ.tex` Section 6.2, L1339–1342). -/
theorem isSemiDecidableRelOn_compRealRatRadiusStrongLt :
    IsSemiDecidableRelOn compRealRatRadiusSubbasis.dom compRealRatRadiusStrongLt := by
  let e1 : (ℕ × ℕ) × ℕ → Option ℕ := fun q ↦
    Nat.Partrec.Code.evaln q.2.unpair.2.unpair.1
      (Denumerable.ofNat Nat.Partrec.Code q.1.1.unpair.1) q.2.unpair.1
  let e2 : (ℕ × ℕ) × ℕ → Option ℕ := fun q ↦
    Nat.Partrec.Code.evaln q.2.unpair.2.unpair.2
      (Denumerable.ofNat Nat.Partrec.Code q.1.2.unpair.1) q.2.unpair.1
  have he1_prim : Primrec e1 :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp
          (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))).pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have he2_prim : Primrec e2 :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.snd.comp
          (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))).pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hgetD : Primrec fun o : Option ℕ ↦ o.getD 0 := by
    refine (Primrec.option_casesOn Primrec.id (Primrec.const 0) Primrec₂.right).of_eq fun o ↦ ?_
    cases o <;> rfl
  let lhs : (ℕ × ℕ) × ℕ → ℚ := fun q ↦
    |Denumerable.ofNat ℚ ((e1 q).getD 0) - Denumerable.ofNat ℚ ((e2 q).getD 0)| +
      Denumerable.ofNat ℚ q.1.1.unpair.2 + (2 : ℚ) ^ (1 - (q.2.unpair.1 : ℤ))
  let rhs : (ℕ × ℕ) × ℕ → ℚ := fun q ↦ Denumerable.ofNat ℚ q.1.2.unpair.2
  have hlhs_comp : Computable lhs := by
    have hq1 : Computable fun q : (ℕ × ℕ) × ℕ ↦ Denumerable.ofNat ℚ ((e1 q).getD 0) :=
      (Computable.ofNat ℚ).comp (hgetD.to_comp.comp he1_prim.to_comp)
    have hq2 : Computable fun q : (ℕ × ℕ) × ℕ ↦ Denumerable.ofNat ℚ ((e2 q).getD 0) :=
      (Computable.ofNat ℚ).comp (hgetD.to_comp.comp he2_prim.to_comp)
    have hr1 : Computable fun q : (ℕ × ℕ) × ℕ ↦ Denumerable.ofNat ℚ q.1.1.unpair.2 :=
      (Computable.ofNat ℚ).comp
        (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
    have hk : Computable fun q : (ℕ × ℕ) × ℕ ↦ (1 : ℤ) - (q.2.unpair.1 : ℤ) :=
      primrec_int_sub.to_comp.comp (Computable.const (1 : ℤ))
        (primrec_int_ofNat.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    exact computable_rat_add.comp
      (computable_rat_add.comp
        (computable_rat_abs.comp (computable_rat_sub.comp hq1 hq2)) hr1)
      (computable_rat_zpow.comp (Computable.const (2 : ℚ)) hk)
  have hrhs_comp : Computable rhs :=
    (Computable.ofNat ℚ).comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
  let P : (ℕ × ℕ) → ℕ → Prop := fun p t ↦
    (e1 (p, t)).isSome = true ∧ (e2 (p, t)).isSome = true ∧ lhs (p, t) < rhs (p, t)
  have hlt_comp : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ lhs q < rhs q := by
    obtain ⟨inst, hrat_lt⟩ := computablePred_rat_lt
    exact ⟨fun q ↦ inst (lhs q, rhs q), hrat_lt.comp (hlhs_comp.pair hrhs_comp)⟩
  have hP_comp : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ P q.1 q.2 :=
    (Computable.computablePred (by simpa using (Primrec.option_isSome.comp he1_prim).to_comp)).and
      ((Computable.computablePred
        (by simpa using (Primrec.option_isSome.comp he2_prim).to_comp)).and hlt_comp)
  refine isSemiDecidableRelOn_iff.mpr
    ⟨fun p ↦ ∃ t : ℕ, P p t, ComputablePred.rePred_exists hP_comp, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hp₁' := (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₁).1
  have hp₂' := (mem_dom_compRealRatRadiusSubbasis_iff.mp hp₂).1
  obtain ⟨htot₁, _⟩ := mem_dom_computableRealNumbering_iff.mp hp₁'
  obtain ⟨htot₂, _⟩ := mem_dom_computableRealNumbering_iff.mp hp₂'
  have hmem₁ := coe_eval_computableRealNumbering hp₁' htot₁
  have hmem₂ := coe_eval_computableRealNumbering hp₂' htot₂
  let x₁ : ℝ := (computableRealNumbering.eval p₁.unpair.1 hp₁' : computableRealSubring)
  let x₂ : ℝ := (computableRealNumbering.eval p₂.unpair.1 hp₂' : computableRealSubring)
  let f₁ : ℕ → ℕ := fun k ↦
    ((Denumerable.ofNat Nat.Partrec.Code p₁.unpair.1).eval k).get (htot₁ k)
  let f₂ : ℕ → ℕ := fun k ↦
    ((Denumerable.ofNat Nat.Partrec.Code p₂.unpair.1).eval k).get (htot₂ k)
  constructor
  · intro hlt
    obtain ⟨_, _, hineq⟩ := compRealRatRadiusStrongLt_iff.mp hlt
    let ε : ℝ := (Denumerable.ofNat ℚ p₂.unpair.2 : ℝ) -
      (|x₁ - x₂| + (Denumerable.ofNat ℚ p₁.unpair.2 : ℝ))
    have hε : 0 < ε := by dsimp only [ε, x₁, x₂]; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
    have hpow_lt : (2 : ℝ) ^ (2 - (k : ℤ)) < ε := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hk_lt : (k : ℝ) < (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h4_lt : (4 : ℝ) / (2 : ℝ) ^ k < ε := by
        rw [div_lt_iff₀ h2k_pos]
        have h4 : 4 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
        nlinarith
      have heq : (2 : ℝ) ^ (2 - (k : ℤ)) = (4 : ℝ) / (2 : ℝ) ^ k := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        norm_num
      rwa [heq]
    obtain ⟨s₁, hs₁⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (htot₁ k))
    obtain ⟨s₂, hs₂⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (htot₂ k))
    rw [Option.mem_def] at hs₁ hs₂
    refine ⟨Nat.pair k (Nat.pair s₁ s₂), ?_, ?_, ?_⟩
    · simp [e1, hs₁]
    · simp [e2, hs₂]
    · have hreal : (lhs ((p₁, p₂), Nat.pair k (Nat.pair s₁ s₂)) : ℝ) <
          (rhs ((p₁, p₂), Nat.pair k (Nat.pair s₁ s₂)) : ℝ) := by
        simp only [lhs, rhs, e1, e2, Nat.unpair_pair, hs₁, hs₂, Option.getD_some]
        push_cast
        have h1 := abs_sub_ofNat_le_of_mem_cauchyRepReal hmem₁ k
        have h2 := abs_sub_ofNat_le_of_mem_cauchyRepReal hmem₂ k
        have htri : |(Denumerable.ofNat ℚ (f₁ k) : ℝ) - (Denumerable.ofNat ℚ (f₂ k) : ℝ)| ≤
            |x₁ - x₂| + (2 : ℝ) ^ (1 - (k : ℤ)) := by
          have hstep1 := abs_sub_le (Denumerable.ofNat ℚ (f₁ k) : ℝ) x₁
            (Denumerable.ofNat ℚ (f₂ k) : ℝ)
          have hstep2 := abs_sub_le x₁ x₂ (Denumerable.ofNat ℚ (f₂ k) : ℝ)
          have hcomm : |(Denumerable.ofNat ℚ (f₁ k) : ℝ) - x₁| =
              |x₁ - (Denumerable.ofNat ℚ (f₁ k) : ℝ)| := abs_sub_comm _ _
          have h2pow : (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (1 - (k : ℤ)) := by
            rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            ring_nf
          dsimp only [x₁, x₂, f₁, f₂] at *
          linarith
        have hdouble : (2 : ℝ) ^ (1 - (k : ℤ)) + (2 : ℝ) ^ (1 - (k : ℤ)) =
            (2 : ℝ) ^ (2 - (k : ℤ)) := by
          rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          ring_nf
        dsimp only [ε, f₁, f₂] at hpow_lt htri
        linarith
      exact_mod_cast hreal
  · rintro ⟨t, he1, he2, hlt⟩
    obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp he1
    obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp he2
    have ha₁_eq : a₁ = f₁ t.unpair.1 :=
      Part.mem_unique (Nat.Partrec.Code.evaln_sound ha₁) (Part.get_mem (htot₁ t.unpair.1))
    have ha₂_eq : a₂ = f₂ t.unpair.1 :=
      Part.mem_unique (Nat.Partrec.Code.evaln_sound ha₂) (Part.get_mem (htot₂ t.unpair.1))
    have hreal : (lhs ((p₁, p₂), t) : ℝ) < (rhs ((p₁, p₂), t) : ℝ) := by exact_mod_cast hlt
    simp only [lhs, rhs, ha₁, ha₂, ha₁_eq, ha₂_eq, Option.getD_some] at hreal
    push_cast at hreal
    have h1 := abs_sub_ofNat_le_of_mem_cauchyRepReal hmem₁ t.unpair.1
    have h2 := abs_sub_ofNat_le_of_mem_cauchyRepReal hmem₂ t.unpair.1
    have htri : |x₁ - x₂| ≤
        |(Denumerable.ofNat ℚ (f₁ t.unpair.1) : ℝ) - (Denumerable.ofNat ℚ (f₂ t.unpair.1) : ℝ)| +
          (2 : ℝ) ^ (1 - (t.unpair.1 : ℤ)) := by
      have hstep1 := abs_sub_le x₁ (Denumerable.ofNat ℚ (f₁ t.unpair.1) : ℝ) x₂
      have hstep2 := abs_sub_le (Denumerable.ofNat ℚ (f₁ t.unpair.1) : ℝ)
        (Denumerable.ofNat ℚ (f₂ t.unpair.1) : ℝ) x₂
      have hcomm : |(Denumerable.ofNat ℚ (f₂ t.unpair.1) : ℝ) - x₂| =
          |x₂ - (Denumerable.ofNat ℚ (f₂ t.unpair.1) : ℝ)| := abs_sub_comm _ _
      have h2pow : (2 : ℝ) ^ (-(t.unpair.1 : ℤ)) + (2 : ℝ) ^ (-(t.unpair.1 : ℤ)) =
          (2 : ℝ) ^ (1 - (t.unpair.1 : ℤ)) := by
        rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      dsimp only [x₁, x₂, f₁, f₂] at *
      linarith
    refine ⟨hp₁, hp₂, ?_⟩
    dsimp only [x₁, x₂] at htri
    linarith

private def mkWaitZeroCode (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.comp (Nat.Partrec.Code.const (encodeRat 0)) c

private theorem primrec_mkWaitZeroCode : Primrec mkWaitZeroCode :=
  Nat.Partrec.Code.primrec₂_comp.comp
    (Primrec.const (Nat.Partrec.Code.const (encodeRat 0))) Primrec.id

private theorem eval_mkWaitZeroCode_dom_iff (c : Nat.Partrec.Code) (k : ℕ) :
    ((mkWaitZeroCode c).eval k).Dom ↔ (c.eval k).Dom := by
  change (Part.bind (c.eval k)
    fun y ↦ (Nat.Partrec.Code.const (encodeRat 0)).eval y).Dom ↔ (c.eval k).Dom
  rw [Part.bind_dom]
  simp

private theorem eval_mkWaitZeroCode_of_dom (c : Nat.Partrec.Code) (k : ℕ) (hk : (c.eval k).Dom) :
    (mkWaitZeroCode c).eval k = Part.some (encodeRat 0) := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hk
  have hck : c.eval k = Part.some y := Part.eq_some_iff.mpr hy
  change Part.bind (c.eval k)
    (fun y ↦ (Nat.Partrec.Code.const (encodeRat 0)).eval y) = Part.some (encodeRat 0)
  rw [hck, Part.bind_some]
  simp

/-- **Proposition 6.3:** for any strong inclusion `r'` on `compRealRatRadiusSubbasis.totalize`
extending `compRealRatRadiusStrongLt`, `r'` is not semi-decidable on `ℕ × ℕ` (`NoteRPZ.tex`
Section 6.2, L1344–1361). -/
theorem not_exists_semiDecidable_totalization_compRealRatRadius
    {r' : ℕ → ℕ → Prop}
    (hr' : compRealRatRadiusSubbasis.totalize.IsStrongInclusion r')
    (hagree : ∀ a ∈ compRealRatRadiusSubbasis.dom, ∀ b ∈ compRealRatRadiusSubbasis.dom,
      r' a b ↔ compRealRatRadiusStrongLt a b) :
    ¬ IsSemiDecidableRelOn Set.univ r' := by
  intro hsemi
  have hre_r' : REPred fun p : ℕ × ℕ ↦ r' p.1 p.2 :=
    isSemiDecidableRelOn_univ_iff.mp hsemi
  let n₀ : ℕ := Nat.pair (ratCode 0) (encodeRat 1)
  have hn₀_dom : n₀ ∈ compRealRatRadiusSubbasis.dom := by
    rw [mem_dom_compRealRatRadiusSubbasis_iff, Nat.unpair_pair, ofNat_encodeRat]
    exact ⟨ratCode_mem_dom 0, by norm_num⟩
  have hn₀_center :
      ((computableRealNumbering.eval n₀.unpair.1
        (mem_dom_compRealRatRadiusSubbasis_iff.mp hn₀_dom).1 : computableRealSubring) : ℝ) = 0 := by
    have h1 : ∀ h' : n₀.unpair.1 ∈ computableRealNumbering.dom,
        ((computableRealNumbering.eval n₀.unpair.1 h' : computableRealSubring) : ℝ) = 0 := by
      have : n₀.unpair.1 = ratCode 0 := by simp [n₀]
      rw [this]
      intro h'
      simpa using coe_eval_ratCode 0 h'
    exact h1 (mem_dom_compRealRatRadiusSubbasis_iff.mp hn₀_dom).1
  have hn₀_rad : (Denumerable.ofNat ℚ n₀.unpair.2 : ℝ) = 1 := by
    dsimp only [n₀]
    rw [Nat.unpair_pair, ofNat_encodeRat]
    norm_num
  let m : Nat.Partrec.Code → ℕ := fun c ↦
    Nat.pair (Encodable.encode (mkWaitZeroCode c)) (encodeRat 2)
  have hm_comp : Computable m :=
    (Primrec.encode.comp
      ((Primrec.encode.comp primrec_mkWaitZeroCode).pair (Primrec.const (encodeRat 2)))).to_comp
  have hred : (· ∈ Nat.Partrec.Code.totalSet) ≤₀ (fun p : ℕ × ℕ ↦ r' p.1 p.2) := by
    refine ⟨fun c ↦ (n₀, m c), (Computable.const n₀).pair hm_comp, fun c ↦ ?_⟩
    dsimp only
    rw [Nat.Partrec.Code.mem_totalSet]
    constructor
    · intro htot
      have htot' : ∀ k : ℕ,
          ((Denumerable.ofNat Nat.Partrec.Code (Encodable.encode (mkWaitZeroCode c))).eval k).Dom :=
        fun k ↦ by rw [Denumerable.ofNat_encode, eval_mkWaitZeroCode_dom_iff]; exact htot k
      have hstream :
          (fun k ↦ ((Denumerable.ofNat Nat.Partrec.Code
            (Encodable.encode (mkWaitZeroCode c))).eval k).get (htot' k)) =
            fun _ ↦ encodeRat 0 := funext fun k ↦
        Part.mem_unique (Part.get_mem (htot' k))
          (by rw [Denumerable.ofNat_encode, eval_mkWaitZeroCode_of_dom c k (htot k)]
              exact Part.mem_some _)
      have hmc_real : Encodable.encode (mkWaitZeroCode c) ∈ computableRealNumbering.dom := by
        rw [mem_dom_computableRealNumbering_iff]
        refine ⟨htot', ?_⟩
        rw [hstream]
        exact Part.dom_iff_mem.mpr ⟨0, by simpa using mem_cauchyRepReal_const_rat 0⟩
      have hmc_dom : m c ∈ compRealRatRadiusSubbasis.dom := by
        rw [mem_dom_compRealRatRadiusSubbasis_iff, Nat.unpair_pair, ofNat_encodeRat]
        exact ⟨hmc_real, by norm_num⟩
      have hmc_center :
          ((computableRealNumbering.eval (m c).unpair.1
            (mem_dom_compRealRatRadiusSubbasis_iff.mp hmc_dom).1 : computableRealSubring) : ℝ) =
            0 := by
        have h1 : ∀ h' : (m c).unpair.1 ∈ computableRealNumbering.dom,
            ((computableRealNumbering.eval (m c).unpair.1 h' : computableRealSubring) : ℝ) = 0 := by
          have hpair : (m c).unpair.1 = Encodable.encode (mkWaitZeroCode c) := by simp [m]
          rw [hpair]
          intro h'
          have hmem := coe_eval_computableRealNumbering h' htot'
          rw [hstream] at hmem
          exact Part.mem_unique hmem (by simpa using mem_cauchyRepReal_const_rat 0)
        exact h1 (mem_dom_compRealRatRadiusSubbasis_iff.mp hmc_dom).1
      have hmc_rad : (Denumerable.ofNat ℚ (m c).unpair.2 : ℝ) = 2 := by
        dsimp only [m]
        rw [Nat.unpair_pair, ofNat_encodeRat]
        norm_num
      rw [hagree n₀ hn₀_dom (m c) hmc_dom]
      refine ⟨hn₀_dom, hmc_dom, ?_⟩
      rw [hn₀_center, hmc_center, hn₀_rad, hmc_rad]
      norm_num
    · intro hr'c
      by_contra hnot_tot
      push Not at hnot_tot
      obtain ⟨k₀, hk₀⟩ := hnot_tot
      have hnot_dom : m c ∉ compRealRatRadiusSubbasis.dom := by
        intro hdom
        rw [mem_dom_compRealRatRadiusSubbasis_iff, Nat.unpair_pair] at hdom
        obtain ⟨htot', _⟩ := mem_dom_computableRealNumbering_iff.mp hdom.1
        have h := htot' k₀
        rw [Denumerable.ofNat_encode, eval_mkWaitZeroCode_dom_iff] at h
        exact hk₀ h
      have hn₀_t : n₀ ∈ compRealRatRadiusSubbasis.totalize.dom :=
        compRealRatRadiusSubbasis.dom_totalize.symm ▸ trivial
      have hmc_t : m c ∈ compRealRatRadiusSubbasis.totalize.dom :=
        compRealRatRadiusSubbasis.dom_totalize.symm ▸ trivial
      have hsub := (NumberedSubbasis.isStrongInclusion_iff _).mp hr' |>.2 hn₀_t hmc_t hr'c
      rw [compRealRatRadiusSubbasis.setAt_totalize_of_mem hn₀_dom hn₀_t,
        compRealRatRadiusSubbasis.setAt_totalize_of_notMem hnot_dom hmc_t,
        setAt_compRealRatRadiusSubbasis, hn₀_center, hn₀_rad] at hsub
      have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := by simp
      exact hsub h0_mem
  exact Nat.Partrec.Code.not_rePred_totalSet (hre_r'.of_manyOneReducible hred)

end Papers.arxiv_2311_15861
