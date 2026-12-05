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

public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2311_15861.Admissibility
public import Papers.arxiv_2311_15861.MetricSpace
public import Papers.arxiv_2311_15861.MetricCauchy

import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Computable-Real and Rational Open-Ball Subbases under `ρ^max` and `ρ^⊆̊`

This module formalizes Section 7.1 of Emmanuel Rauzy, *Multi-representation associated to the
numbering of a subbasis and formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in
Computer Science 21(3):29, 2025), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.ratBallSubbasis` and `Papers.arxiv_2311_15861.ratBallStrongLt`:
  numbered basis `β_ℚ` of open balls in `ℝ` with rational centers and positive rational radii,
  together with its strict metric strong inclusion.
- `Papers.arxiv_2311_15861.compRealBallSubbasis` and
  `Papers.arxiv_2311_15861.compRealBallStrongLt`: numbered basis `β_ℝ` of open balls in `ℝ` with
  computable real centers and positive computable real radii, plus totalization properties for
  `compRealBallSubbasis.totalize` (`β̃_ℝ`).
- Proposition 7.1 (`not_exists_isComputablePoint_rhoMax_compRealBall`,
  `isComputablePoint_rhoMax_ratBall_zero`, `not_computablyEquiv_rhoMax_compRealBall_ratBall`):
  no point of `ℝ` is `ρ_{β_ℝ}^max`-computable, so `ρ_{β_ℝ}^max ≢ ρ_{β_ℚ}^max`.
- Proposition 7.2 (`NumberedSubbasis.rhoMax_eq_totalize`,
  `NumberedSubbasis.rhoMax_computablyEquiv_totalize`,
  `rhoMax_compRealBall_computablyEquiv_totalize`,
  `not_computablyEquiv_rhoMax_totalizeCompRealBall_ratBall`): `ρ_{β_ℝ}^max ≡ ρ_{β̃_ℝ}^max` via the
  identity on Baire space, even though `β̃_ℝ` is total.
- Proposition 7.3 (`rhoStrong_ratBall_computablyEquiv_cauchyRepReal`,
  `rhoStrong_compRealBall_computablyEquiv_cauchyRepReal`,
  `rhoStrong_compRealBall_computablyEquiv_ratBall`,
  `rhoStrong_totalizeCompRealBall_computablyEquiv_compRealBall`,
  `rhoStrong_totalizeCompRealBall_computablyEquiv_ratBall`): under the metric strong inclusion
  `⊆̊`, `ρ_{β_ℝ}^⊆̊ ≡ ρ_{β̃_ℝ}^⊆̊ ≡ ρ_{β_ℚ}^⊆̊ ≡ ρ_C`.

## Source correspondence

- `NoteRPZ.tex` Section 7.1 (`subsec:Representation--max`, L1371–1461):
  - `β_ℚ`, `β_ℝ`, `β̃_ℝ` (L1388–1431)
  - Proposition 7.1 (L1434–1443)
  - Proposition 7.2 (L1444–1453)
  - Proposition 7.3 (L1454–1461)

## Formalization Notes

None in this module (`NoteRPZ.tex` L1445 writes `\hat{\beta}_{\mathbb{R}}` as a typographic
variant for `\tilde{\beta}_{\mathbb{R}}`, which is explicit at L1446).
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

/-! ## Private encoding and computability helpers -/

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private noncomputable def ratCode (q : ℚ) : ℕ :=
  Encodable.encode (Nat.Partrec.Code.const (encodeRat q))

private theorem computable_ratCode : Computable ratCode :=
  Computable.encode.comp
    (Nat.Partrec.Code.primrec_const.to_comp.comp Computable.encode)

private theorem ratCode_eval_dom (q : ℚ) (m : ℕ) :
    ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval m).Dom := by
  have hcode : Denumerable.ofNat Nat.Partrec.Code (ratCode q) =
      Nat.Partrec.Code.const (encodeRat q) := Denumerable.ofNat_encode _
  rw [hcode, Nat.Partrec.Code.eval_const]
  exact Part.some_dom _

private theorem ratCode_eval_get (q : ℚ) (m : ℕ) :
    ((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval m).get (ratCode_eval_dom q m) =
      encodeRat q := by
  have hcode : Denumerable.ofNat Nat.Partrec.Code (ratCode q) =
      Nat.Partrec.Code.const (encodeRat q) := Denumerable.ofNat_encode _
  exact Part.mem_unique (Part.get_mem _)
    (by rw [hcode, Nat.Partrec.Code.eval_const]; exact Part.mem_some _)

private theorem ratCode_mem_dom (q : ℚ) : ratCode q ∈ computableRealNumbering.dom := by
  rw [mem_dom_computableRealNumbering_iff]
  refine ⟨ratCode_eval_dom q, Part.dom_iff_mem.mpr
    ⟨(q : ℝ), mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩⟩
  rw [ratCode_eval_get q m, ofNat_encodeRat, sub_self, abs_zero]
  exact zpow_nonneg (by positivity) _

private theorem coe_eval_ratCode (q : ℚ) :
    ((computableRealNumbering.eval (ratCode q) (ratCode_mem_dom q) : computableRealSubring) : ℝ) =
      (q : ℝ) := by
  have hmem := coe_eval_computableRealNumbering (ratCode_mem_dom q) (ratCode_eval_dom q)
  have hp_eq : (fun k : ℕ ↦ (Denumerable.ofNat ℚ
      (((Denumerable.ofNat Nat.Partrec.Code (ratCode q)).eval k).get
        (ratCode_eval_dom q k)) : ℝ)) = fun _ ↦ (q : ℝ) :=
    funext fun k ↦ by rw [ratCode_eval_get q k, ofNat_encodeRat]
  have htend := (mem_cauchyRepReal_iff.mp hmem).2
  rw [hp_eq] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem coe_eval_computableReal_eq_of_eq {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (h₁ : n₁ ∈ computableRealNumbering.dom) (h₂ : n₂ ∈ computableRealNumbering.dom) :
    (computableRealNumbering.eval n₁ h₁ : ℝ) = (computableRealNumbering.eval n₂ h₂ : ℝ) := by
  subst h; rfl

private theorem computable_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).find? (p a) := by
  have hmap : Computable fun a ↦ (f a).map (fun b ↦ (p a b, b)) :=
    Computable.list_map hf (hp.pair Computable.snd).to₂
  have hfind : Primrec fun l : List (Bool × β) ↦ (l.find? Prod.fst).map Prod.snd :=
    Primrec.option_map (Primrec.list_find? Primrec.id (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  refine (hfind.to_comp.comp hmap).of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons b bs ih =>
    cases hpb : p a b
    · simp only [List.map_cons, List.find?, hpb]; exact ih
    · simp [hpb]

private theorem zpow_two_neg_lt_of_lt {m n : ℕ} (h : m < n) :
    (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-(m : ℤ)) :=
  (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)

/-! ## Section 7.1: Rational and computable-real ball subbases on `ℝ` -/

private def ratBallPFun : ℕ →. Set ℝ := fun k ↦
  ⟨0 < Denumerable.ofNat ℚ k.unpair.2,
    fun _ ↦ Metric.ball (Denumerable.ofNat ℚ k.unpair.1 : ℝ) (Denumerable.ofNat ℚ k.unpair.2 : ℝ)⟩

/-- Numbered basis `β_ℚ` of open balls in `ℝ` with rational centers and positive rational radii:
`dom(β_ℚ) = {⟨n, m⟩ | 0 < c_ℚ(m)}` and `β_ℚ(⟨n, m⟩) = B(c_ℚ(n), c_ℚ(m))`. -/
def ratBallSubbasis : NumberedSubbasis ℝ := NumberedSubbasis.ofPFun ratBallPFun

@[simp, grind =]
theorem mem_dom_ratBallSubbasis_iff {k : ℕ} :
    k ∈ ratBallSubbasis.dom ↔ 0 < Denumerable.ofNat ℚ k.unpair.2 := by
  rw [ratBallSubbasis, NumberedSubbasis.dom_ofPFun]; rfl

/-- Membership characterization for paired indices in `ratBallSubbasis.dom`. -/
theorem pair_mem_dom_ratBallSubbasis_iff {n m : ℕ} :
    Nat.pair n m ∈ ratBallSubbasis.dom ↔ 0 < Denumerable.ofNat ℚ m := by
  simp only [mem_dom_ratBallSubbasis_iff, Nat.unpair_pair]

/-- Evaluation formula for `ratBallSubbasis`. -/
theorem setAt_ratBallSubbasis (k : ℕ) (hk : k ∈ ratBallSubbasis.dom) :
    ratBallSubbasis.setAt k hk =
      Metric.ball (Denumerable.ofNat ℚ k.unpair.1 : ℝ) (Denumerable.ofNat ℚ k.unpair.2 : ℝ) :=
  NumberedSubbasis.setAt_ofPFun ratBallPFun k hk

/-- Evaluation formula for `ratBallSubbasis` at paired indices `Nat.pair n m`. -/
theorem setAt_ratBallSubbasis_pair {n m : ℕ} (hk : Nat.pair n m ∈ ratBallSubbasis.dom) :
    ratBallSubbasis.setAt (Nat.pair n m) hk =
      Metric.ball (Denumerable.ofNat ℚ n : ℝ) (Denumerable.ofNat ℚ m : ℝ) := by
  rw [setAt_ratBallSubbasis, Nat.unpair_pair]

/-- The domain of `ratBallSubbasis` is computable (recursive). -/
theorem computablePred_dom_ratBallSubbasis :
    ComputablePred (· ∈ ratBallSubbasis.dom) :=
  ComputablePred.computable_of_manyOneReducible
    ⟨fun k ↦ ((0 : ℚ), Denumerable.ofNat ℚ k.unpair.2),
      (Computable.const (0 : ℚ)).pair
        ((Computable.ofNat ℚ).comp (Computable.snd.comp Computable.unpair)),
      fun _ ↦ mem_dom_ratBallSubbasis_iff⟩
    computablePred_rat_lt

/-- Rational open balls form a topological basis for the Euclidean topology on `ℝ`. -/
theorem isTopologicalBasis_ratBallSubbasis :
    TopologicalSpace.IsTopologicalBasis ratBallSubbasis.sets := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ ?_) (fun x U hx hU ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := ratBallSubbasis.mem_sets_iff_exists_dom.mp hU
    rw [setAt_ratBallSubbasis]; exact Metric.isOpen_ball
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q, hq_pos_real, _⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨c, hc_lt⟩ := exists_rat_near x hq_pos_real
    let k := Nat.pair (encodeRat c) (encodeRat q)
    have hk : k ∈ ratBallSubbasis.dom := pair_mem_dom_ratBallSubbasis_iff.mpr
      (by rw [ofNat_encodeRat]; exact Rat.cast_pos.mp hq_pos_real)
    refine ⟨ratBallSubbasis.setAt k hk, ratBallSubbasis.setAt_mem_sets hk, ?_, fun z hz ↦ ?_⟩
    · rw [setAt_ratBallSubbasis_pair hk, ofNat_encodeRat, ofNat_encodeRat, Metric.mem_ball,
        Real.dist_eq]; exact hc_lt
    · rw [setAt_ratBallSubbasis_pair hk, ofNat_encodeRat, ofNat_encodeRat, Metric.mem_ball,
        Real.dist_eq] at hz
      refine hball (Metric.mem_ball.mpr ?_); rw [Real.dist_eq]
      linarith [abs_sub_le z (c : ℝ) x, abs_sub_comm (c : ℝ) x]

/-- The topology generated by `ratBallSubbasis` is the Euclidean topology on `ℝ`. -/
theorem generatedTopology_ratBallSubbasis_eq :
    ratBallSubbasis.generatedTopology = (inferInstance : TopologicalSpace ℝ) := by
  rw [NumberedSubbasis.generatedTopology_def]
  exact isTopologicalBasis_ratBallSubbasis.eq_generateFrom.symm

/-- `ratBallSubbasis` is a numbered topological basis of `ℝ`. -/
theorem isBasis_ratBallSubbasis : ratBallSubbasis.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, generatedTopology_ratBallSubbasis_eq]
  exact isTopologicalBasis_ratBallSubbasis

/-- `ratBallSubbasis` covers `ℝ`. -/
theorem coversUniv_ratBallSubbasis : ratBallSubbasis.CoversUniv :=
  isBasis_ratBallSubbasis.coversUniv

private noncomputable def compRealBallPFun : ℕ →. Set ℝ := fun k ↦
  ⟨k.unpair.1 ∈ computableRealNumbering.dom ∧
      ∃ hm : k.unpair.2 ∈ computableRealNumbering.dom,
        (0 : ℝ) < (computableRealNumbering.eval k.unpair.2 hm : ℝ),
    fun hk ↦ Metric.ball
      (computableRealNumbering.eval k.unpair.1 hk.1 : ℝ)
      (computableRealNumbering.eval k.unpair.2 hk.2.choose : ℝ)⟩

/-- Numbered basis `β_ℝ` of open balls in `ℝ` with computable real centers and positive
computable real radii. -/
noncomputable def compRealBallSubbasis : NumberedSubbasis ℝ :=
  NumberedSubbasis.ofPFun compRealBallPFun

@[simp, grind =]
theorem mem_dom_compRealBallSubbasis_iff {k : ℕ} :
    k ∈ compRealBallSubbasis.dom ↔
      k.unpair.1 ∈ computableRealNumbering.dom ∧
        ∃ hm : k.unpair.2 ∈ computableRealNumbering.dom,
          (0 : ℝ) < (computableRealNumbering.eval k.unpair.2 hm : ℝ) := by
  rw [compRealBallSubbasis, NumberedSubbasis.dom_ofPFun]; rfl

/-- Membership characterization for paired indices in `compRealBallSubbasis.dom`. -/
theorem pair_mem_dom_compRealBallSubbasis_iff {n m : ℕ} :
    Nat.pair n m ∈ compRealBallSubbasis.dom ↔
      n ∈ computableRealNumbering.dom ∧
        ∃ hm : m ∈ computableRealNumbering.dom,
          (0 : ℝ) < (computableRealNumbering.eval m hm : ℝ) := by
  simp only [mem_dom_compRealBallSubbasis_iff, Nat.unpair_pair]

/-- Evaluation formula for `compRealBallSubbasis` given explicit domain proofs. -/
theorem setAt_compRealBallSubbasis {k : ℕ} (hk : k ∈ compRealBallSubbasis.dom)
    (hn : k.unpair.1 ∈ computableRealNumbering.dom)
    (hm : k.unpair.2 ∈ computableRealNumbering.dom) :
    compRealBallSubbasis.setAt k hk =
      Metric.ball (computableRealNumbering.eval k.unpair.1 hn : ℝ)
        (computableRealNumbering.eval k.unpair.2 hm : ℝ) :=
  (NumberedSubbasis.setAt_ofPFun compRealBallPFun k hk).trans <| congrArg₂ Metric.ball
    (coe_eval_computableReal_eq_of_eq rfl _ hn) (coe_eval_computableReal_eq_of_eq rfl _ hm)

/-- Evaluation formula for `compRealBallSubbasis` at paired indices `Nat.pair n m`. -/
theorem setAt_compRealBallSubbasis_pair {n m : ℕ} (hk : Nat.pair n m ∈ compRealBallSubbasis.dom)
    (hn : n ∈ computableRealNumbering.dom) (hm : m ∈ computableRealNumbering.dom) :
    compRealBallSubbasis.setAt (Nat.pair n m) hk =
      Metric.ball (computableRealNumbering.eval n hn : ℝ)
        (computableRealNumbering.eval m hm : ℝ) := by
  have hk' := mem_dom_compRealBallSubbasis_iff.mp hk
  rw [setAt_compRealBallSubbasis hk hk'.1 hk'.2.choose]
  exact congrArg₂ Metric.ball
    (coe_eval_computableReal_eq_of_eq (congrArg Prod.fst (Nat.unpair_pair n m)) hk'.1 hn)
    (coe_eval_computableReal_eq_of_eq (congrArg Prod.snd (Nat.unpair_pair n m)) hk'.2.choose hm)

/-- Positivity of the radius encoded by `k ∈ compRealBallSubbasis.dom`. -/
theorem radius_pos_compRealBallSubbasis {k : ℕ} (hk : k ∈ compRealBallSubbasis.dom)
    (hm : k.unpair.2 ∈ computableRealNumbering.dom) :
    (0 : ℝ) < (computableRealNumbering.eval k.unpair.2 hm : ℝ) :=
  (mem_dom_compRealBallSubbasis_iff.mp hk).2.choose_spec

/-- Computable-real open balls form a topological basis for the Euclidean topology on `ℝ`. -/
theorem isTopologicalBasis_compRealBallSubbasis :
    TopologicalSpace.IsTopologicalBasis compRealBallSubbasis.sets := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ ?_) (fun x U hx hU ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := compRealBallSubbasis.mem_sets_iff_exists_dom.mp hU
    rw [setAt_compRealBallSubbasis hk (mem_dom_compRealBallSubbasis_iff.mp hk).1
      (mem_dom_compRealBallSubbasis_iff.mp hk).2.choose]
    exact Metric.isOpen_ball
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q, hq_pos_real, _⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨c, hc_lt⟩ := exists_rat_near x hq_pos_real
    let k := Nat.pair (ratCode c) (ratCode q)
    have hk : k ∈ compRealBallSubbasis.dom := pair_mem_dom_compRealBallSubbasis_iff.mpr
      ⟨ratCode_mem_dom c, ratCode_mem_dom q, by rwa [coe_eval_ratCode]⟩
    refine ⟨compRealBallSubbasis.setAt k hk, compRealBallSubbasis.setAt_mem_sets hk,
      ?_, fun z hz ↦ ?_⟩
    · rw [setAt_compRealBallSubbasis_pair hk (ratCode_mem_dom c) (ratCode_mem_dom q),
        coe_eval_ratCode, coe_eval_ratCode, Metric.mem_ball, Real.dist_eq]; exact hc_lt
    · rw [setAt_compRealBallSubbasis_pair hk (ratCode_mem_dom c) (ratCode_mem_dom q),
        coe_eval_ratCode, coe_eval_ratCode, Metric.mem_ball, Real.dist_eq] at hz
      refine hball (Metric.mem_ball.mpr ?_); rw [Real.dist_eq]
      linarith [abs_sub_le z (c : ℝ) x, abs_sub_comm (c : ℝ) x]

/-- The topology generated by `compRealBallSubbasis` is the Euclidean topology on `ℝ`. -/
theorem generatedTopology_compRealBallSubbasis_eq :
    compRealBallSubbasis.generatedTopology = (inferInstance : TopologicalSpace ℝ) := by
  rw [NumberedSubbasis.generatedTopology_def]
  exact isTopologicalBasis_compRealBallSubbasis.eq_generateFrom.symm

/-- `compRealBallSubbasis` is a numbered topological basis of `ℝ`. -/
theorem isBasis_compRealBallSubbasis : compRealBallSubbasis.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, generatedTopology_compRealBallSubbasis_eq]
  exact isTopologicalBasis_compRealBallSubbasis

/-- `compRealBallSubbasis` covers `ℝ`. -/
theorem coversUniv_compRealBallSubbasis : compRealBallSubbasis.CoversUniv :=
  isBasis_compRealBallSubbasis.coversUniv

/-! ### Metric strong inclusion relations on `ratBallSubbasis` and `compRealBallSubbasis` -/

/-- Strict metric strong inclusion on `ratBallSubbasis`. -/
def ratBallStrongLt (k₁ k₂ : ℕ) : Prop :=
  k₁ ∈ ratBallSubbasis.dom ∧ k₂ ∈ ratBallSubbasis.dom ∧
    |(Denumerable.ofNat ℚ k₁.unpair.1 : ℝ) - (Denumerable.ofNat ℚ k₂.unpair.1 : ℝ)| +
      (Denumerable.ofNat ℚ k₁.unpair.2 : ℝ) < (Denumerable.ofNat ℚ k₂.unpair.2 : ℝ)

theorem ratBallStrongLt_def (k₁ k₂ : ℕ) :
    ratBallStrongLt k₁ k₂ =
      (k₁ ∈ ratBallSubbasis.dom ∧ k₂ ∈ ratBallSubbasis.dom ∧
        |(Denumerable.ofNat ℚ k₁.unpair.1 : ℝ) - (Denumerable.ofNat ℚ k₂.unpair.1 : ℝ)| +
          (Denumerable.ofNat ℚ k₁.unpair.2 : ℝ) < (Denumerable.ofNat ℚ k₂.unpair.2 : ℝ)) := by rfl

@[simp, grind =]
theorem ratBallStrongLt_iff {k₁ k₂ : ℕ} :
    ratBallStrongLt k₁ k₂ ↔
      k₁ ∈ ratBallSubbasis.dom ∧ k₂ ∈ ratBallSubbasis.dom ∧
        |(Denumerable.ofNat ℚ k₁.unpair.1 : ℝ) - (Denumerable.ofNat ℚ k₂.unpair.1 : ℝ)| +
          (Denumerable.ofNat ℚ k₁.unpair.2 : ℝ) < (Denumerable.ofNat ℚ k₂.unpair.2 : ℝ) := Iff.rfl

/-- Domain-specialized characterization of `ratBallStrongLt`. -/
theorem ratBallStrongLt_iff_of_dom {k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ ratBallSubbasis.dom) (h₂ : k₂ ∈ ratBallSubbasis.dom) :
    ratBallStrongLt k₁ k₂ ↔
      |(Denumerable.ofNat ℚ k₁.unpair.1 : ℝ) - (Denumerable.ofNat ℚ k₂.unpair.1 : ℝ)| +
        (Denumerable.ofNat ℚ k₁.unpair.2 : ℝ) < (Denumerable.ofNat ℚ k₂.unpair.2 : ℝ) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- `ratBallStrongLt` is a strong inclusion relation for `ratBallSubbasis`. -/
theorem isStrongInclusion_ratBallStrongLt :
    ratBallSubbasis.IsStrongInclusion ratBallStrongLt := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun a b c ha hb hc hab hbc ↦ ?_, fun a b ha hb hab x hx ↦ ?_⟩
  · rw [ratBallStrongLt_iff_of_dom ha hb] at hab
    rw [ratBallStrongLt_iff_of_dom hb hc] at hbc
    rw [ratBallStrongLt_iff_of_dom ha hc]
    linarith [abs_sub_le (Denumerable.ofNat ℚ a.unpair.1 : ℝ)
      (Denumerable.ofNat ℚ b.unpair.1 : ℝ) (Denumerable.ofNat ℚ c.unpair.1 : ℝ)]
  · rw [ratBallStrongLt_iff_of_dom ha hb] at hab
    rw [setAt_ratBallSubbasis, Metric.mem_ball, Real.dist_eq] at hx ⊢
    linarith [abs_sub_le x (Denumerable.ofNat ℚ a.unpair.1 : ℝ)
      (Denumerable.ofNat ℚ b.unpair.1 : ℝ)]

/-- `ratBallStrongLt` satisfies Spreen's strong basis property on `ratBallSubbasis`. -/
theorem isStrongBasis_ratBallStrongLt :
    ratBallSubbasis.IsStrongBasis ratBallStrongLt := by
  rw [NumberedSubbasis.isStrongBasis_iff]
  intro a b ha hb x hx
  rw [Set.mem_inter_iff, setAt_ratBallSubbasis, setAt_ratBallSubbasis,
    Metric.mem_ball, Metric.mem_ball, Real.dist_eq, Real.dist_eq] at hx
  let δ := min ((Denumerable.ofNat ℚ a.unpair.2 : ℝ) - |x - Denumerable.ofNat ℚ a.unpair.1|)
    ((Denumerable.ofNat ℚ b.unpair.2 : ℝ) - |x - Denumerable.ofNat ℚ b.unpair.1|)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨q, hq_pos_real, hq_half⟩ := exists_rat_btwn (half_pos hδ)
  have hq_pos : 0 < q := Rat.cast_pos.mp hq_pos_real
  obtain ⟨y, hy_lt⟩ := exists_rat_near x hq_pos_real
  let c := Nat.pair (encodeRat y) (encodeRat q)
  have hc : c ∈ ratBallSubbasis.dom :=
    pair_mem_dom_ratBallSubbasis_iff.mpr (by rwa [ofNat_encodeRat])
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · rw [setAt_ratBallSubbasis_pair hc, ofNat_encodeRat, ofNat_encodeRat,
      Metric.mem_ball, Real.dist_eq]
    exact hy_lt
  · rw [ratBallStrongLt_iff_of_dom hc ha, Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat]
    have hδa : δ ≤ (Denumerable.ofNat ℚ a.unpair.2 : ℝ) -
        |x - Denumerable.ofNat ℚ a.unpair.1| := min_le_left _ _
    linarith [abs_sub_le (y : ℝ) x (Denumerable.ofNat ℚ a.unpair.1 : ℝ),
      abs_sub_comm (y : ℝ) x]
  · rw [ratBallStrongLt_iff_of_dom hc hb, Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat]
    have hδb : δ ≤ (Denumerable.ofNat ℚ b.unpair.2 : ℝ) -
        |x - Denumerable.ofNat ℚ b.unpair.1| := min_le_right _ _
    linarith [abs_sub_le (y : ℝ) x (Denumerable.ofNat ℚ b.unpair.1 : ℝ),
      abs_sub_comm (y : ℝ) x]

/-- Every real has a strong neighborhood basis in `ratBallSubbasis` under `ratBallStrongLt`. -/
theorem hasStrongNhdsBases_ratBallStrongLt :
    ratBallSubbasis.HasStrongNhdsBases ratBallStrongLt :=
  ratBallSubbasis.hasStrongNhdsBases_of_isStrongBasis isStrongBasis_ratBallStrongLt

/-- Strict metric strong inclusion on `compRealBallSubbasis`. -/
noncomputable def compRealBallStrongLt (k₁ k₂ : ℕ) : Prop :=
  ∃ h₁ : k₁ ∈ compRealBallSubbasis.dom, ∃ h₂ : k₂ ∈ compRealBallSubbasis.dom,
    |(computableRealNumbering.eval k₁.unpair.1
        (mem_dom_compRealBallSubbasis_iff.mp h₁).1 : ℝ) -
      (computableRealNumbering.eval k₂.unpair.1
        (mem_dom_compRealBallSubbasis_iff.mp h₂).1 : ℝ)| +
      (computableRealNumbering.eval k₁.unpair.2
        (mem_dom_compRealBallSubbasis_iff.mp h₁).2.choose : ℝ) <
      (computableRealNumbering.eval k₂.unpair.2
        (mem_dom_compRealBallSubbasis_iff.mp h₂).2.choose : ℝ)

theorem compRealBallStrongLt_def (k₁ k₂ : ℕ) :
    compRealBallStrongLt k₁ k₂ =
      ∃ h₁ : k₁ ∈ compRealBallSubbasis.dom, ∃ h₂ : k₂ ∈ compRealBallSubbasis.dom,
        |(computableRealNumbering.eval k₁.unpair.1
            (mem_dom_compRealBallSubbasis_iff.mp h₁).1 : ℝ) -
          (computableRealNumbering.eval k₂.unpair.1
            (mem_dom_compRealBallSubbasis_iff.mp h₂).1 : ℝ)| +
          (computableRealNumbering.eval k₁.unpair.2
            (mem_dom_compRealBallSubbasis_iff.mp h₁).2.choose : ℝ) <
          (computableRealNumbering.eval k₂.unpair.2
            (mem_dom_compRealBallSubbasis_iff.mp h₂).2.choose : ℝ) := by rfl

@[simp, grind =]
theorem compRealBallStrongLt_iff {k₁ k₂ : ℕ} :
    compRealBallStrongLt k₁ k₂ ↔
      ∃ h₁ : k₁ ∈ compRealBallSubbasis.dom, ∃ h₂ : k₂ ∈ compRealBallSubbasis.dom,
        |(computableRealNumbering.eval k₁.unpair.1
            (mem_dom_compRealBallSubbasis_iff.mp h₁).1 : ℝ) -
          (computableRealNumbering.eval k₂.unpair.1
            (mem_dom_compRealBallSubbasis_iff.mp h₂).1 : ℝ)| +
          (computableRealNumbering.eval k₁.unpair.2
            (mem_dom_compRealBallSubbasis_iff.mp h₁).2.choose : ℝ) <
          (computableRealNumbering.eval k₂.unpair.2
            (mem_dom_compRealBallSubbasis_iff.mp h₂).2.choose : ℝ) := Iff.rfl

/-- Domain-specialized characterization of `compRealBallStrongLt`. -/
theorem compRealBallStrongLt_iff_of_dom {k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ compRealBallSubbasis.dom) (h₂ : k₂ ∈ compRealBallSubbasis.dom)
    (hn₁ : k₁.unpair.1 ∈ computableRealNumbering.dom)
    (hm₁ : k₁.unpair.2 ∈ computableRealNumbering.dom)
    (hn₂ : k₂.unpair.1 ∈ computableRealNumbering.dom)
    (hm₂ : k₂.unpair.2 ∈ computableRealNumbering.dom) :
    compRealBallStrongLt k₁ k₂ ↔
      |(computableRealNumbering.eval k₁.unpair.1 hn₁ : ℝ) -
        (computableRealNumbering.eval k₂.unpair.1 hn₂ : ℝ)| +
        (computableRealNumbering.eval k₁.unpair.2 hm₁ : ℝ) <
        (computableRealNumbering.eval k₂.unpair.2 hm₂ : ℝ) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- `compRealBallStrongLt` is a strong inclusion relation for `compRealBallSubbasis`. -/
theorem isStrongInclusion_compRealBallStrongLt :
    compRealBallSubbasis.IsStrongInclusion compRealBallStrongLt := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun a b c ha hb hc hab hbc ↦ ?_, fun a b ha hb hab x hx ↦ ?_⟩
  · obtain ⟨ha₁, ha₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp ha
    obtain ⟨hb₁, hb₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp hb
    obtain ⟨hc₁, hc₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp hc
    rw [compRealBallStrongLt_iff_of_dom ha hb ha₁ ha₂ hb₁ hb₂] at hab
    rw [compRealBallStrongLt_iff_of_dom hb hc hb₁ hb₂ hc₁ hc₂] at hbc
    rw [compRealBallStrongLt_iff_of_dom ha hc ha₁ ha₂ hc₁ hc₂]
    linarith [abs_sub_le (computableRealNumbering.eval a.unpair.1 ha₁ : ℝ)
      (computableRealNumbering.eval b.unpair.1 hb₁ : ℝ)
      (computableRealNumbering.eval c.unpair.1 hc₁ : ℝ)]
  · obtain ⟨ha₁, ha₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp ha
    obtain ⟨hb₁, hb₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp hb
    rw [compRealBallStrongLt_iff_of_dom ha hb ha₁ ha₂ hb₁ hb₂] at hab
    rw [setAt_compRealBallSubbasis ha ha₁ ha₂, Metric.mem_ball, Real.dist_eq] at hx
    rw [setAt_compRealBallSubbasis hb hb₁ hb₂, Metric.mem_ball, Real.dist_eq]
    linarith [abs_sub_le x (computableRealNumbering.eval a.unpair.1 ha₁ : ℝ)
      (computableRealNumbering.eval b.unpair.1 hb₁ : ℝ)]

/-- `compRealBallStrongLt` satisfies Spreen's strong basis property on `compRealBallSubbasis`. -/
theorem isStrongBasis_compRealBallStrongLt :
    compRealBallSubbasis.IsStrongBasis compRealBallStrongLt := by
  rw [NumberedSubbasis.isStrongBasis_iff]
  intro a b ha hb x hx
  obtain ⟨ha₁, ha₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp ha
  obtain ⟨hb₁, hb₂, _⟩ := mem_dom_compRealBallSubbasis_iff.mp hb
  rw [Set.mem_inter_iff, setAt_compRealBallSubbasis ha ha₁ ha₂,
    setAt_compRealBallSubbasis hb hb₁ hb₂, Metric.mem_ball, Metric.mem_ball,
    Real.dist_eq, Real.dist_eq] at hx
  let δ := min ((computableRealNumbering.eval a.unpair.2 ha₂ : ℝ) -
      |x - computableRealNumbering.eval a.unpair.1 ha₁|)
    ((computableRealNumbering.eval b.unpair.2 hb₂ : ℝ) -
      |x - computableRealNumbering.eval b.unpair.1 hb₁|)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨q, hq_pos_real, hq_half⟩ := exists_rat_btwn (half_pos hδ)
  obtain ⟨y, hy_lt⟩ := exists_rat_near x hq_pos_real
  let c := Nat.pair (ratCode y) (ratCode q)
  have hc : c ∈ compRealBallSubbasis.dom := pair_mem_dom_compRealBallSubbasis_iff.mpr
    ⟨ratCode_mem_dom y, ratCode_mem_dom q, by rwa [coe_eval_ratCode]⟩
  have hc₁ : c.unpair.1 ∈ computableRealNumbering.dom := by
    simpa [c, Nat.unpair_pair] using ratCode_mem_dom y
  have hc₂ : c.unpair.2 ∈ computableRealNumbering.dom := by
    simpa [c, Nat.unpair_pair] using ratCode_mem_dom q
  have hce₁ : (computableRealNumbering.eval c.unpair.1 hc₁ : ℝ) = (y : ℝ) := by
    simp only [c, Nat.unpair_pair] at hc₁ ⊢; exact coe_eval_ratCode y
  have hce₂ : (computableRealNumbering.eval c.unpair.2 hc₂ : ℝ) = (q : ℝ) := by
    simp only [c, Nat.unpair_pair] at hc₂ ⊢; exact coe_eval_ratCode q
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · rw [setAt_compRealBallSubbasis hc hc₁ hc₂, hce₁, hce₂, Metric.mem_ball, Real.dist_eq]
    exact hy_lt
  · rw [compRealBallStrongLt_iff_of_dom hc ha hc₁ hc₂ ha₁ ha₂, hce₁, hce₂]
    have hδa : δ ≤ (computableRealNumbering.eval a.unpair.2 ha₂ : ℝ) -
        |x - computableRealNumbering.eval a.unpair.1 ha₁| := min_le_left _ _
    linarith [abs_sub_le (y : ℝ) x (computableRealNumbering.eval a.unpair.1 ha₁ : ℝ),
      abs_sub_comm (y : ℝ) x]
  · rw [compRealBallStrongLt_iff_of_dom hc hb hc₁ hc₂ hb₁ hb₂, hce₁, hce₂]
    have hδb : δ ≤ (computableRealNumbering.eval b.unpair.2 hb₂ : ℝ) -
        |x - computableRealNumbering.eval b.unpair.1 hb₁| := min_le_right _ _
    linarith [abs_sub_le (y : ℝ) x (computableRealNumbering.eval b.unpair.1 hb₁ : ℝ),
      abs_sub_comm (y : ℝ) x]

/-- Every real has a strong neighborhood basis in `compRealBallSubbasis` under
`compRealBallStrongLt`. -/
theorem hasStrongNhdsBases_compRealBallStrongLt :
    compRealBallSubbasis.HasStrongNhdsBases compRealBallStrongLt :=
  compRealBallSubbasis.hasStrongNhdsBases_of_isStrongBasis isStrongBasis_compRealBallStrongLt

/-! ### General `totalize` preservation lemmas -/

/-- Totalizing a covering numbered subbasis preserves `CoversUniv`. -/
theorem NumberedSubbasis.CoversUniv.totalize {X : Type*} {S : NumberedSubbasis X}
    (hcov : S.CoversUniv) : S.totalize.CoversUniv :=
  S.totalize.coversUniv_iff.mpr fun x ↦ by
    obtain ⟨n, hn, hxn⟩ := S.coversUniv_iff.mp hcov x
    have ht : n ∈ S.totalize.dom := S.dom_totalize ▸ trivial
    exact ⟨n, ht, by rwa [S.setAt_totalize_of_mem hn ht]⟩

/-- Totalizing a numbered topological basis preserves `IsBasis`. -/
theorem NumberedSubbasis.IsBasis.totalize {X : Type*} {S : NumberedSubbasis X}
    (hbasis : S.IsBasis) : S.totalize.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff]
  refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds X S.totalize.generatedTopology
    S.totalize.sets (fun _ hU ↦ S.totalize.isOpen_generatedTopology_of_mem hU)
    (fun x U hx hU ↦ ?_)
  rw [S.generatedTopology_totalize_eq] at hU
  have hbase : @TopologicalSpace.IsTopologicalBasis X S.generatedTopology S.sets :=
    S.isBasis_iff.mp hbasis
  obtain ⟨V, hV, hxV, hVU⟩ := @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open X
    S.generatedTopology S.sets hbase x U hx hU
  obtain ⟨n, hn, rfl⟩ := S.mem_sets_iff_exists_dom.mp hV
  have ht : n ∈ S.totalize.dom := S.dom_totalize ▸ trivial
  refine ⟨S.totalize.setAt n ht, S.totalize.setAt_mem_sets ht, ?_, ?_⟩ <;>
    rwa [S.setAt_totalize_of_mem hn ht]

/-- `S.totalizeStrongInclusion r` is a strong inclusion for `S.totalize` whenever `r` is a strong
inclusion for `S`. -/
theorem NumberedSubbasis.IsStrongInclusion.totalizeStrongInclusion {X : Type*}
    {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop} (hr : S.IsStrongInclusion r) :
    S.totalize.IsStrongInclusion (S.totalizeStrongInclusion r) := by
  rw [NumberedSubbasis.isStrongInclusion_iff] at hr ⊢
  refine ⟨fun a b c _ _ _ hab hbc ↦ ?_, fun a b ha' hb' hab x hx ↦ ?_⟩
  · rw [NumberedSubbasis.totalizeStrongInclusion_iff] at hab hbc ⊢
    rcases hab with ⟨ha, hb, hab⟩ | rfl
    · rcases hbc with ⟨_, hc, hbc⟩ | rfl
      · exact Or.inl ⟨ha, hc, hr.1 ha hb hc hab hbc⟩
      · exact Or.inl ⟨ha, hb, hab⟩
    · exact hbc
  · rw [NumberedSubbasis.totalizeStrongInclusion_iff] at hab
    rcases hab with ⟨ha, hb, hab⟩ | rfl
    · rw [S.setAt_totalize_of_mem ha ha'] at hx
      rw [S.setAt_totalize_of_mem hb hb']; exact hr.2 ha hb hab hx
    · exact hx

/-- `HasStrongNhdsBases` transfers from `(S, r)` to `(S.totalize, S.totalizeStrongInclusion r)`. -/
theorem NumberedSubbasis.HasStrongNhdsBases.totalizeStrongInclusion {X : Type*}
    {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop} (hstrong : S.HasStrongNhdsBases r) :
    S.totalize.HasStrongNhdsBases (S.totalizeStrongInclusion r) := by
  rw [NumberedSubbasis.hasStrongNhdsBases_iff] at hstrong ⊢
  refine fun x ↦ let ⟨A, hA⟩ := hstrong x; ?_
  obtain ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩ := S.isStrongNhdsBasis_iff.mp hA
  refine ⟨A, S.totalize.isStrongNhdsBasis_iff.mpr ⟨⟨fun _ _ ↦ S.dom_totalize ▸ trivial,
    fun b hb ↦ by rw [S.setAt_totalize_of_mem (hA_dom hb) _]; exact hA_mem b hb⟩,
    fun b₁ hb₁' hxb₁ ↦ ?_⟩⟩
  by_cases hb₁_dom : b₁ ∈ S.dom
  · rw [S.setAt_totalize_of_mem hb₁_dom hb₁'] at hxb₁
    obtain ⟨b₂, hb₂, hrb⟩ := hA_ref b₁ hb₁_dom hxb₁
    refine ⟨b₂, hb₂, ?_⟩
    rw [NumberedSubbasis.totalizeStrongInclusion_iff]
    exact Or.inl ⟨hA_dom hb₂, hb₁_dom, hrb⟩
  · rw [S.setAt_totalize_of_notMem hb₁_dom hb₁'] at hxb₁; exact absurd hxb₁ (Set.notMem_empty x)

/-- Any strong basis `(S, r)` also keeps `IsStrongInclusion` on `S.totalize` when `r` is restricted
to `S.dom × S.dom` or simply used directly on `S.totalize`. -/
theorem NumberedSubbasis.IsStrongInclusion.totalize_direct {X : Type*}
    {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop} (hr : S.IsStrongInclusion r)
    (hr_dom : ∀ ⦃a b : ℕ⦄, r a b → a ∈ S.dom ∧ b ∈ S.dom) :
    S.totalize.IsStrongInclusion r := by
  rw [NumberedSubbasis.isStrongInclusion_iff] at hr ⊢
  refine ⟨fun _ _ _ _ _ _ hab hbc ↦ hr.1 (hr_dom hab).1 (hr_dom hab).2 (hr_dom hbc).2 hab hbc,
    fun _ _ ha' hb' hab _ hx ↦ ?_⟩
  rw [S.setAt_totalize_of_mem (hr_dom hab).1 ha'] at hx
  rw [S.setAt_totalize_of_mem (hr_dom hab).2 hb']
  exact hr.2 (hr_dom hab).1 (hr_dom hab).2 hab hx

/-- `HasStrongNhdsBases` transfers directly from `(S, r)` to `(S.totalize, r)`. -/
theorem NumberedSubbasis.HasStrongNhdsBases.totalize_direct {X : Type*}
    {S : NumberedSubbasis X} {r : ℕ → ℕ → Prop} (hstrong : S.HasStrongNhdsBases r) :
    S.totalize.HasStrongNhdsBases r := by
  rw [NumberedSubbasis.hasStrongNhdsBases_iff] at hstrong ⊢
  refine fun x ↦ let ⟨A, hA⟩ := hstrong x; ?_
  obtain ⟨⟨hA_dom, hA_mem⟩, hA_ref⟩ := S.isStrongNhdsBasis_iff.mp hA
  refine ⟨A, S.totalize.isStrongNhdsBasis_iff.mpr ⟨⟨fun _ _ ↦ S.dom_totalize ▸ trivial,
    fun b hb ↦ by rw [S.setAt_totalize_of_mem (hA_dom hb) _]; exact hA_mem b hb⟩,
    fun b₁ hb₁' hxb₁ ↦ ?_⟩⟩
  by_cases hb₁_dom : b₁ ∈ S.dom
  · rw [S.setAt_totalize_of_mem hb₁_dom hb₁'] at hxb₁; exact hA_ref b₁ hb₁_dom hxb₁
  · rw [S.setAt_totalize_of_notMem hb₁_dom hb₁'] at hxb₁; exact absurd hxb₁ (Set.notMem_empty x)

private theorem range_subset_dom_of_mem_totalize {X : Type*} {S : NumberedSubbasis X}
    {f : ℕ → ℕ} {x : X}
    (hmem : ∀ b ∈ Set.range f, x ∈ S.totalize.setAt b (S.dom_totalize ▸ trivial)) :
    Set.range f ⊆ S.dom := fun b hb ↦ by
  by_contra hnot
  have hxb := hmem b hb
  rwa [S.setAt_totalize_of_notMem hnot (S.dom_totalize ▸ trivial)] at hxb

/-- For a strong inclusion `r` satisfying `S.IsStrongBasis r`, `S.totalize.rhoStrong
(S.totalizeStrongInclusion r)` equals `S.rhoStrong r` extensionally on streams. -/
theorem NumberedSubbasis.rhoStrong_totalizeStrongInclusion_eq {X : Type*}
    (S : NumberedSubbasis X) {r : ℕ → ℕ → Prop}
    (hr : S.IsStrongInclusion r) (hbasis : S.IsStrongBasis r)
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    S.totalize.rhoStrong (S.totalizeStrongInclusion r) hcov.totalize
        hstrong.totalizeStrongInclusion =
      S.rhoStrong r hcov hstrong := by
  rw [NumberedSubbasis.isStrongInclusion_iff] at hr
  rw [NumberedSubbasis.isStrongBasis_iff] at hbasis
  refine MultiRepresentation.ext fun f x ↦ ?_
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.mem_rhoStrong_iff,
    NumberedSubbasis.isStrongNhdsBasis_iff, NumberedSubbasis.isStrongNhdsBasis_iff]
  refine ⟨fun ⟨⟨_, hmem⟩, href⟩ ↦ ?_, fun ⟨⟨hdom, hmem⟩, href⟩ ↦ ?_⟩
  · have hdom' := range_subset_dom_of_mem_totalize (S := S) hmem
    refine ⟨⟨hdom', fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · have hxb := hmem b hb; rwa [S.setAt_totalize_of_mem (hdom' hb) _] at hxb
    · obtain ⟨b₀, hb₀, hxb₀, hr₀₁, _⟩ := hbasis hb₁ hb₁ ⟨hxb₁, hxb₁⟩
      have hxb₀' : x ∈ S.totalize.setAt b₀ (S.dom_totalize ▸ trivial) := by
        rwa [S.setAt_totalize_of_mem hb₀ _]
      obtain ⟨b₂, hb₂, hr₂₀⟩ := href b₀ (S.dom_totalize ▸ trivial) hxb₀'
      rw [NumberedSubbasis.totalizeStrongInclusion_iff] at hr₂₀
      rcases hr₂₀ with ⟨hb₂_dom, _, hr₂₀⟩ | rfl
      · exact ⟨b₂, hb₂, hr.1 hb₂_dom hb₀ hb₁ hr₂₀ hr₀₁⟩
      · exact ⟨_, hb₂, hr₀₁⟩
  · refine ⟨⟨fun _ _ ↦ S.dom_totalize ▸ trivial,
      fun b hb ↦ by rw [S.setAt_totalize_of_mem (hdom hb) _]; exact hmem b hb⟩,
      fun b₁ hb₁' hxb₁ ↦ ?_⟩
    by_cases hb₁_dom : b₁ ∈ S.dom
    · rw [S.setAt_totalize_of_mem hb₁_dom hb₁'] at hxb₁
      obtain ⟨b₂, hb₂, hrb⟩ := href b₁ hb₁_dom hxb₁
      refine ⟨b₂, hb₂, ?_⟩
      rw [NumberedSubbasis.totalizeStrongInclusion_iff]
      exact Or.inl ⟨hdom hb₂, hb₁_dom, hrb⟩
    · rw [S.setAt_totalize_of_notMem hb₁_dom hb₁'] at hxb₁; exact absurd hxb₁ (Set.notMem_empty x)

/-- Direct `S.totalize.rhoStrong r` coincides extensionally with `S.rhoStrong r`. -/
theorem NumberedSubbasis.rhoStrong_totalize_direct_eq {X : Type*}
    (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop)
    (hcov : S.CoversUniv) (hstrong : S.HasStrongNhdsBases r) :
    S.totalize.rhoStrong r hcov.totalize hstrong.totalize_direct = S.rhoStrong r hcov hstrong := by
  refine MultiRepresentation.ext fun f x ↦ ?_
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.mem_rhoStrong_iff,
    NumberedSubbasis.isStrongNhdsBasis_iff, NumberedSubbasis.isStrongNhdsBasis_iff]
  refine ⟨fun ⟨⟨_, hmem⟩, href⟩ ↦ ?_, fun ⟨⟨hdom, hmem⟩, href⟩ ↦ ?_⟩
  · have hdom' := range_subset_dom_of_mem_totalize (S := S) hmem
    refine ⟨⟨hdom', fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    · have hxb := hmem b hb; rwa [S.setAt_totalize_of_mem (hdom' hb) _] at hxb
    · exact href b₁ (S.dom_totalize ▸ trivial) (by rwa [S.setAt_totalize_of_mem hb₁ _])
  · refine ⟨⟨fun _ _ ↦ S.dom_totalize ▸ trivial,
      fun b hb ↦ by rw [S.setAt_totalize_of_mem (hdom hb) _]; exact hmem b hb⟩,
      fun b₁ hb₁' hxb₁ ↦ ?_⟩
    by_cases hb₁_dom : b₁ ∈ S.dom
    · rw [S.setAt_totalize_of_mem hb₁_dom hb₁'] at hxb₁; exact href b₁ hb₁_dom hxb₁
    · rw [S.setAt_totalize_of_notMem hb₁_dom hb₁'] at hxb₁; exact absurd hxb₁ (Set.notMem_empty x)

/-- `compRealBallSubbasis.totalize` covers `ℝ`. -/
theorem coversUniv_totalize_compRealBallSubbasis :
    compRealBallSubbasis.totalize.CoversUniv :=
  coversUniv_compRealBallSubbasis.totalize

/-- `compRealBallSubbasis.totalize` is a numbered topological basis of `ℝ`. -/
theorem isBasis_totalize_compRealBallSubbasis :
    compRealBallSubbasis.totalize.IsBasis :=
  isBasis_compRealBallSubbasis.totalize

/-- `compRealBallSubbasis.totalize` generates the Euclidean topology on `ℝ`. -/
theorem generatedTopology_totalize_compRealBallSubbasis_eq :
    compRealBallSubbasis.totalize.generatedTopology = (inferInstance : TopologicalSpace ℝ) := by
  rw [NumberedSubbasis.generatedTopology_totalize_eq, generatedTopology_compRealBallSubbasis_eq]

/-- `compRealBallSubbasis.totalizeStrongInclusion compRealBallStrongLt` is a strong inclusion for
`compRealBallSubbasis.totalize`. -/
theorem isStrongInclusion_totalize_compRealBallStrongLt :
    compRealBallSubbasis.totalize.IsStrongInclusion
      (compRealBallSubbasis.totalizeStrongInclusion compRealBallStrongLt) :=
  isStrongInclusion_compRealBallStrongLt.totalizeStrongInclusion

/-- Every real has a strong neighborhood basis in `compRealBallSubbasis.totalize` under
`totalizeStrongInclusion compRealBallStrongLt`. -/
theorem hasStrongNhdsBases_totalize_compRealBallStrongLt :
    compRealBallSubbasis.totalize.HasStrongNhdsBases
      (compRealBallSubbasis.totalizeStrongInclusion compRealBallStrongLt) :=
  hasStrongNhdsBases_compRealBallStrongLt.totalizeStrongInclusion

/-! ## Proposition 7.1: `rhoMax` on `compRealBallSubbasis` vs. `ratBallSubbasis` -/

private def avoidStep (μ : ℕ → ℕ → ℚ) (k : ℕ) (lr : ℚ × ℚ) : ℚ × ℚ :=
  let mid := (lr.1 + lr.2) / 2
  let d := (lr.2 - lr.1) / 4
  if μ k (2 * k + 3) ≤ mid then (lr.2 - d, lr.2) else (lr.1, lr.1 + d)

private def avoidSeq (μ : ℕ → ℕ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k + 1 => avoidStep μ k (avoidSeq μ k)

private theorem computable_decide_of_pred {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : ComputablePred p) : Computable fun a ↦ decide (p a) := by
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hp
  exact hb.of_eq fun a ↦ by
    have ha : p a = (b a = true) := congrFun hbeq a
    cases hba : b a
    · exact (decide_eq_false (by rw [ha, hba]; exact Bool.false_ne_true)).symm
    · exact (decide_eq_true (by rw [ha, hba])).symm

private theorem computable_decide_rat_le : Computable fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2) :=
  computable_decide_of_pred computablePred_rat_le

private theorem computable_decide_rat_lt : Computable fun p : ℚ × ℚ ↦ decide (p.1 < p.2) :=
  computable_decide_of_pred computablePred_rat_lt

private theorem computable_avoidStep {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (avoidStep μ) := by
  have hμ_val : Computable fun p : ℕ × ℚ × ℚ ↦ μ p.1 (2 * p.1 + 3) :=
    (hμ.comp Computable.fst (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst)
      (Computable.const 3))).of_eq fun _ ↦ rfl
  have hmid : Computable fun p : ℕ × ℚ × ℚ ↦ (p.2.1 + p.2.2) / 2 :=
    (computable_rat_div.comp (computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)) (Computable.const 2)).of_eq fun _ ↦ rfl
  have hd : Computable fun p : ℕ × ℚ × ℚ ↦ (p.2.2 - p.2.1) / 4 :=
    (computable_rat_div.comp (computable_rat_sub.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd)) (Computable.const 4)).of_eq fun _ ↦ rfl
  have hcond : Computable fun p : ℕ × ℚ × ℚ ↦
      decide (μ p.1 (2 * p.1 + 3) ≤ (p.2.1 + p.2.2) / 2) :=
    (computable_decide_rat_le.comp (hμ_val.pair hmid)).of_eq fun _ ↦ rfl
  have hleft : Computable fun p : ℕ × ℚ × ℚ ↦ (p.2.2 - (p.2.2 - p.2.1) / 4, p.2.2) :=
    ((computable_rat_sub.comp (Computable.snd.comp Computable.snd) hd).pair
      (Computable.snd.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hright : Computable fun p : ℕ × ℚ × ℚ ↦ (p.2.1, p.2.1 + (p.2.2 - p.2.1) / 4) :=
    ((Computable.fst.comp Computable.snd).pair
      (computable_rat_add.comp (Computable.fst.comp Computable.snd) hd)).of_eq fun _ ↦ rfl
  exact Computable₂.mk <| (Computable.cond hcond hleft hright).of_eq fun ⟨k, lr⟩ ↦ by
    dsimp only [avoidStep]; by_cases h : μ k (2 * k + 3) ≤ (lr.1 + lr.2) / 2 <;> simp [h]

private theorem computable_avoidSeq {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable (avoidSeq μ) := by
  have hstep : Computable₂ fun (_ : ℕ) (q : ℕ × (ℚ × ℚ)) ↦ avoidStep μ q.1 q.2 :=
    Computable₂.mk <| (computable_avoidStep hμ).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  have heq : ∀ k m : ℕ,
      Nat.rec ((0 : ℚ), (1 : ℚ)) (fun y ih ↦ avoidStep μ y ih) k = avoidSeq μ k := fun k _ ↦ by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [avoidSeq]; rw [ih]
  exact (Computable.nat_rec (α := ℕ) Computable.id (Computable.const ((0 : ℚ), (1 : ℚ)))
    hstep).of_eq fun k ↦ heq k k

private theorem exists_compReal_Icc_not_mem_range {a : ℕ → ℝ} {μ : ℕ → ℕ → ℚ}
    (hμ : Computable₂ μ)
    (happrox : ∀ k ℓ : ℕ, |a k - (μ k ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    ∃ z : ℝ, z ∈ computableRealSubring ∧ z ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k : ℕ, z ≠ a k := by
  let seq := avoidSeq μ
  have hlen : ∀ k : ℕ, (seq k).2 - (seq k).1 = (1 / 4 : ℚ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [seq, avoidSeq]
    | succ k ih =>
      change (avoidStep μ k (seq k)).2 - (avoidStep μ k (seq k)).1 = (1 / 4 : ℚ) ^ (k + 1)
      dsimp only [avoidStep]; split_ifs <;> · rw [pow_succ]; linarith
  have hstep_sub : ∀ k : ℕ, (seq k).1 ≤ (seq (k + 1)).1 ∧ (seq (k + 1)).2 ≤ (seq k).2 := by
    intro k
    change (seq k).1 ≤ (avoidStep μ k (seq k)).1 ∧ (avoidStep μ k (seq k)).2 ≤ (seq k).2
    have hpos : (0 : ℚ) ≤ (seq k).2 - (seq k).1 := (hlen k).symm ▸ by positivity
    dsimp only [avoidStep]; split_ifs <;> constructor <;> linarith
  have hmono : ∀ ⦃k n : ℕ⦄, k ≤ n → (seq k).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq k).2 := by
    intro k n hkn
    induction hkn with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | @step m _ ih => exact ⟨ih.1.trans (hstep_sub m).1, (hstep_sub m).2.trans ih.2⟩
  have hlt : ∀ k : ℕ, (seq k).1 < (seq k).2 := fun k ↦ by
    have hpos : (0 : ℚ) < (1 / 4 : ℚ) ^ k := by positivity
    linarith [hlen k]
  let p : ℕ → ℕ := fun k ↦ encodeRat (seq (k + 1)).1
  have hp_comp : Computable p :=
    Computable.encode.comp (Computable.fst.comp ((computable_avoidSeq hμ).comp Computable.succ))
  have hp_cauchy : IsRapidCauchyRat p := by
    rw [isRapidCauchyRat_iff]
    intro m n hmn
    have hbound := hmono (Nat.add_le_add_right hmn 1)
    have hm_lt : (seq (m + 1)).1 ≤ (seq (n + 1)).1 := hbound.1
    have hn_le : (seq (n + 1)).1 ≤ (seq (m + 1)).2 := (hlt (n + 1)).le.trans hbound.2
    rw [show Denumerable.ofNat ℚ (p m) = (seq (m + 1)).1 from ofNat_encodeRat _,
      show Denumerable.ofNat ℚ (p n) = (seq (n + 1)).1 from ofNat_encodeRat _,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hm_lt))]
    have hdiff : ((seq (n + 1)).1 : ℝ) - ((seq (m + 1)).1 : ℝ) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
      have h1 : ((seq (m + 1)).2 : ℝ) - ((seq (m + 1)).1 : ℝ) = (1 / 4 : ℝ) ^ (m + 1) := by
        have h := congrArg (Rat.cast : ℚ → ℝ) (hlen (m + 1)); push_cast at h; exact h
      have h2 : ((seq (n + 1)).1 : ℝ) ≤ ((seq (m + 1)).2 : ℝ) := by exact_mod_cast hn_le
      linarith
    refine hdiff.trans ?_
    have h2m : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    calc (1 / 4 : ℝ) ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) (by norm_num) (m + 1)
      _ = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ := pow_succ _ m
      _ ≤ (2 : ℝ)⁻¹ ^ m * 1 := mul_le_mul_of_nonneg_left (by norm_num) h2m
      _ = (2 : ℝ) ^ (-(m : ℤ)) := by rw [mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]
  have hp_dom : (cauchyRepReal p).Dom := dom_cauchyRepReal_iff.mpr hp_cauchy
  let z : ℝ := cauchyRepReal.eval p hp_dom
  have hz_mem : z ∈ cauchyRepReal p := cauchyRepReal.isName_eval hp_dom
  have hz_comp : z ∈ computableRealSubring := mem_computableRealSubring_iff.mpr
    (Representation.isComputablePoint_iff.mpr ⟨p, hp_comp, hz_mem⟩)
  have hp_eq : (fun n : ℕ ↦ (Denumerable.ofNat ℚ (p n) : ℝ)) = fun n ↦ ((seq (n + 1)).1 : ℝ) :=
    funext fun n ↦ by dsimp only [p]; rw [ofNat_encodeRat]
  have hz_tend : Filter.Tendsto (fun n : ℕ ↦ ((seq (n + 1)).1 : ℝ)) Filter.atTop (𝓝 z) := by
    have ht := (mem_cauchyRepReal_iff.mp hz_mem).2; rwa [hp_eq] at ht
  have hz_in : ∀ k : ℕ, ((seq k).1 : ℝ) ≤ z ∧ z ≤ ((seq k).2 : ℝ) := fun k ↦ by
    have hz_shift : Filter.Tendsto (fun n ↦ ((seq (n + k + 1)).1 : ℝ)) Filter.atTop (𝓝 z) :=
      (Filter.tendsto_add_atTop_iff_nat k).mpr hz_tend
    refine ⟨ge_of_tendsto hz_shift (Filter.Eventually.of_forall fun n ↦ ?_),
        le_of_tendsto hz_shift (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    · exact_mod_cast (hmono (Nat.le_trans (Nat.le_add_left k n) (Nat.le_succ _))).1
    · exact_mod_cast
        (hlt (n + k + 1)).le.trans (hmono (Nat.le_trans (Nat.le_add_left k n) (Nat.le_succ _))).2
  refine ⟨z, hz_comp, by simpa [seq, avoidSeq] using hz_in 0, fun k hzk ↦ ?_⟩
  have hz_k1 := hz_in (k + 1)
  have hlen_k : ((seq k).2 : ℝ) - ((seq k).1 : ℝ) = (1 / 4 : ℝ) ^ k := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (hlen k); push_cast at h; exact h
  have ha_err : |a k - (μ k (2 * k + 3) : ℝ)| ≤ (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) :=
    happrox k (2 * k + 3)
  have h2pow : (2 : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) = (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, pow_add, pow_mul, mul_inv, ← inv_pow,
      show (2 : ℝ) ^ 3 = 8 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, show (8 : ℝ)⁻¹ = 1 / 8 by norm_num,
      mul_comm ((1 / 4 : ℝ) ^ k)]
  rw [h2pow] at ha_err
  have ha_bnds := abs_le.mp ha_err
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
  change ((avoidStep μ k (seq k)).1 : ℝ) ≤ z ∧ z ≤ ((avoidStep μ k (seq k)).2 : ℝ) at hz_k1
  dsimp only [avoidStep] at hz_k1
  split_ifs at hz_k1 with hcond
  · have hcond_r : (μ k (2 * k + 3) : ℝ) ≤ (((seq k).1 : ℝ) + ((seq k).2 : ℝ)) / 2 := by
      exact_mod_cast hcond
    push_cast at hz_k1; linarith [hz_k1.1]
  · have hcond_r : (((seq k).1 : ℝ) + ((seq k).2 : ℝ)) / 2 < (μ k (2 * k + 3) : ℝ) := by
      exact_mod_cast not_le.mp hcond
    push_cast at hz_k1; linarith [hz_k1.2]

/-- **Proposition 7.1 (strong claim)**: No real number is `ρ_{β_ℝ}^max`-computable. -/
theorem not_exists_isComputablePoint_rhoMax_compRealBall :
    ∀ x : ℝ,
      ¬ (compRealBallSubbasis.rhoMax coversUniv_compRealBallSubbasis).IsComputablePoint x := by
  intro x hx
  obtain ⟨f, hf_comp, hxf⟩ := (MultiRepresentation.isComputablePoint_iff _).mp hx
  rw [NumberedSubbasis.mem_rhoMax_iff] at hxf
  have hf_dom : ∀ i : ℕ, f i ∈ compRealBallSubbasis.dom := fun i ↦ by
    have hmem : f i ∈ Set.range f := Set.mem_range_self i; rw [hxf] at hmem; exact hmem.1
  have hcenter_dom : ∀ i : ℕ, (f i).unpair.1 ∈ computableRealNumbering.dom := fun i ↦
    (mem_dom_compRealBallSubbasis_iff.mp (hf_dom i)).1
  let a : ℕ → ℝ := fun i ↦
    ((computableRealNumbering.eval (f i).unpair.1 (hcenter_dom i) : computableRealSubring) : ℝ)
  let g : ℕ × ℕ →. ℕ := fun p ↦ (Denumerable.ofNat Nat.Partrec.Code (f p.1).unpair.1).eval p.2
  have hg_part : Partrec g := Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp
      (Computable.fst.comp (Computable.unpair.comp (hf_comp.comp Computable.fst))))
    Computable.snd
  have hg_dom : ∀ p : ℕ × ℕ, (g p).Dom := fun p ↦
    (mem_dom_computableRealNumbering_iff.mp (hcenter_dom p.1)).choose p.2
  have hψ : Computable fun p : ℕ × ℕ ↦ (g p).get (hg_dom p) :=
    Partrec.of_eq hg_part fun p ↦ Part.ext fun m ↦
      ⟨fun hm ↦ Part.mem_some_iff.mpr (Part.mem_unique hm (Part.get_mem (hg_dom p))),
        fun hm ↦ Part.mem_some_iff.mp hm ▸ Part.get_mem (hg_dom p)⟩
  let μ : ℕ → ℕ → ℚ := fun i ℓ ↦ Denumerable.ofNat ℚ ((g (i, ℓ)).get (hg_dom (i, ℓ)))
  have hμ_comp : Computable₂ μ := ((Computable.ofNat ℚ).comp hψ).to₂
  have happrox : ∀ i ℓ : ℕ, |a i - (μ i ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := fun i ℓ ↦
    abs_sub_ofNat_le_of_mem_cauchyRepReal (coe_eval_computableRealNumbering (hcenter_dom i)
      (fun m ↦ hg_dom (i, m))) ℓ
  obtain ⟨z, hz_comp, _, hz_ne⟩ := exists_compReal_Icc_not_mem_range hμ_comp happrox
  obtain ⟨n, hn, hnz⟩ := computableRealNumbering.exists_eval_eq ⟨z, hz_comp⟩
  obtain ⟨M, hM⟩ := exists_nat_gt |x - z|
  let k := Nat.pair n (ratCode (M : ℚ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (abs_nonneg _) hM
  have hk_dom : k ∈ compRealBallSubbasis.dom := pair_mem_dom_compRealBallSubbasis_iff.mpr
    ⟨hn, ratCode_mem_dom (M : ℚ), by rwa [coe_eval_ratCode, Rat.cast_natCast]⟩
  have hxk : x ∈ compRealBallSubbasis.setAt k hk_dom := by
    rw [setAt_compRealBallSubbasis_pair hk_dom hn (ratCode_mem_dom (M : ℚ)),
      congrArg Subtype.val hnz, coe_eval_ratCode, Rat.cast_natCast, Metric.mem_ball, Real.dist_eq]
    exact hM
  obtain ⟨i, hi⟩ : k ∈ Set.range f := by rw [hxf]; exact ⟨hk_dom, hxk⟩
  exact hz_ne i ((congrArg Subtype.val hnz).symm.trans
    (coe_eval_computableReal_eq_of_eq (by rw [hi, Nat.unpair_pair]) hn (hcenter_dom i)))

/-- `0` is `ρ_{β_ℚ}^max`-computable. -/
theorem isComputablePoint_rhoMax_ratBall_zero :
    (ratBallSubbasis.rhoMax coversUniv_ratBallSubbasis).IsComputablePoint (0 : ℝ) := by
  let f : ℕ → ℕ := fun k ↦
    cond (decide ((0 : ℚ) < Denumerable.ofNat ℚ k.unpair.2) &&
        decide (|Denumerable.ofNat ℚ k.unpair.1| < Denumerable.ofNat ℚ k.unpair.2))
      k (Nat.pair (encodeRat 0) (encodeRat 1))
  have hq₁ : Computable fun k : ℕ ↦ Denumerable.ofNat ℚ k.unpair.1 :=
    (Computable.ofNat ℚ).comp (Computable.fst.comp Computable.unpair)
  have hq₂ : Computable fun k : ℕ ↦ Denumerable.ofNat ℚ k.unpair.2 :=
    (Computable.ofNat ℚ).comp (Computable.snd.comp Computable.unpair)
  have hcond1 : Computable fun k : ℕ ↦ decide ((0 : ℚ) < Denumerable.ofNat ℚ k.unpair.2) :=
    (computable_decide_rat_lt.comp ((Computable.const (0 : ℚ)).pair hq₂)).of_eq fun _ ↦ rfl
  have hcond2 : Computable fun k : ℕ ↦
      decide (|Denumerable.ofNat ℚ k.unpair.1| < Denumerable.ofNat ℚ k.unpair.2) :=
    (computable_decide_rat_lt.comp ((computable_rat_abs.comp hq₁).pair hq₂)).of_eq fun _ ↦ rfl
  have hcond : Computable fun k : ℕ ↦
      decide ((0 : ℚ) < Denumerable.ofNat ℚ k.unpair.2) &&
        decide (|Denumerable.ofNat ℚ k.unpair.1| < Denumerable.ofNat ℚ k.unpair.2) :=
    (Primrec.and.to_comp.comp hcond1 hcond2).of_eq fun _ ↦ rfl
  have hf_comp : Computable f := (Computable.cond hcond Computable.id
    (Computable.const (Nat.pair (encodeRat 0) (encodeRat 1)))).of_eq fun _ ↦ rfl
  refine (MultiRepresentation.isComputablePoint_iff _).mpr ⟨f, hf_comp, ?_⟩
  rw [NumberedSubbasis.mem_rhoMax_iff]
  ext k; refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    dsimp only [f]
    cases hb : decide ((0 : ℚ) < Denumerable.ofNat ℚ i.unpair.2) &&
        decide (|Denumerable.ofNat ℚ i.unpair.1| < Denumerable.ofNat ℚ i.unpair.2)
    · rw [Bool.cond_false]
      have hdom : Nat.pair (encodeRat 0) (encodeRat 1) ∈ ratBallSubbasis.dom := by
        rw [pair_mem_dom_ratBallSubbasis_iff, ofNat_encodeRat]; norm_num
      refine ⟨hdom, ?_⟩
      rw [setAt_ratBallSubbasis_pair hdom, ofNat_encodeRat, ofNat_encodeRat, Rat.cast_zero,
        Rat.cast_one, Metric.mem_ball, dist_self]; norm_num
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      rw [Bool.cond_true]
      refine ⟨mem_dom_ratBallSubbasis_iff.mpr hb.1, ?_⟩
      rw [setAt_ratBallSubbasis, Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg, ← Rat.cast_abs]
      exact Rat.cast_lt.mpr hb.2
  · rintro ⟨hk, hxk⟩
    rw [setAt_ratBallSubbasis, Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg] at hxk
    have h1 : 0 < Denumerable.ofNat ℚ k.unpair.2 := mem_dom_ratBallSubbasis_iff.mp hk
    have h2 : |Denumerable.ofNat ℚ k.unpair.1| < Denumerable.ofNat ℚ k.unpair.2 := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_abs]; exact hxk
    refine ⟨k, ?_⟩
    dsimp only [f]
    rw [decide_eq_true h1, decide_eq_true h2, Bool.and_self, Bool.cond_true]

/-- **Proposition 7.1**: The representations `ρ_{β_ℝ}^max` and `ρ_{β_ℚ}^max` are not computably
equivalent. -/
theorem not_computablyEquiv_rhoMax_compRealBall_ratBall :
    ¬ ComputablyEquiv
      (compRealBallSubbasis.rhoMax coversUniv_compRealBallSubbasis)
      (ratBallSubbasis.rhoMax coversUniv_ratBallSubbasis) := fun heq ↦
  not_exists_isComputablePoint_rhoMax_compRealBall 0
    (heq.isComputablePoint_iff.mpr isComputablePoint_rhoMax_ratBall_zero)

/-! ## Proposition 7.2: Totalization preserves `rhoMax` -/

/-- For any covering numbered subbasis `S`, `S.totalize.rhoMax` coincides extensionally with
`S.rhoMax`. -/
theorem NumberedSubbasis.rhoMax_eq_totalize {X : Type*} (S : NumberedSubbasis X)
    (hcov : S.CoversUniv) :
    S.totalize.rhoMax hcov.totalize = S.rhoMax hcov := by
  refine MultiRepresentation.ext fun f x ↦ ?_
  rw [NumberedSubbasis.mem_rhoMax_iff, NumberedSubbasis.mem_rhoMax_iff]
  have hset : {n : ℕ | ∃ hn : n ∈ S.totalize.dom, x ∈ S.totalize.setAt n hn} =
      {n : ℕ | ∃ hn : n ∈ S.dom, x ∈ S.setAt n hn} := by
    ext n; refine ⟨fun ⟨ht, hxt⟩ ↦ ?_, fun ⟨hn, hxn⟩ ↦ ⟨S.dom_totalize ▸ trivial, ?_⟩⟩
    · by_cases hn : n ∈ S.dom
      · exact ⟨hn, by rwa [← S.setAt_totalize_of_mem hn ht]⟩
      · rw [S.setAt_totalize_of_notMem hn ht] at hxt; exact absurd hxt (Set.notMem_empty x)
    · rwa [S.setAt_totalize_of_mem hn _]
  rw [hset]

/-- `S.rhoMax` and `S.totalize.rhoMax` are computably equivalent via the identity on Baire
space. -/
theorem NumberedSubbasis.rhoMax_computablyEquiv_totalize {X : Type*} (S : NumberedSubbasis X)
    (hcov : S.CoversUniv) :
    ComputablyEquiv (S.rhoMax hcov) (S.totalize.rhoMax hcov.totalize) := by
  rw [S.rhoMax_eq_totalize hcov]

/-- **Proposition 7.2 (first part)**: `ρ_{β_ℝ}^max ≡ ρ_{β̃_ℝ}^max` via the identity on Baire
space. -/
theorem rhoMax_compRealBall_computablyEquiv_totalize :
    ComputablyEquiv
      (compRealBallSubbasis.rhoMax coversUniv_compRealBallSubbasis)
      (compRealBallSubbasis.totalize.rhoMax coversUniv_totalize_compRealBallSubbasis) :=
  compRealBallSubbasis.rhoMax_computablyEquiv_totalize coversUniv_compRealBallSubbasis

/-- **Proposition 7.2 (second part)**: `ρ_{β̃_ℝ}^max` and `ρ_{β_ℚ}^max` are not computably
equivalent, even though `compRealBallSubbasis.totalize` is a total numbering. -/
theorem not_computablyEquiv_rhoMax_totalizeCompRealBall_ratBall :
    ¬ ComputablyEquiv
      (compRealBallSubbasis.totalize.rhoMax coversUniv_totalize_compRealBallSubbasis)
      (ratBallSubbasis.rhoMax coversUniv_ratBallSubbasis) := fun heq ↦
  not_computablyEquiv_rhoMax_compRealBall_ratBall
    (rhoMax_compRealBall_computablyEquiv_totalize.trans heq)

/-! ## Proposition 7.3: Equivalence under metric strong inclusion `⊆̊` -/

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length)
    (a : α) : l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem computable_neg_int {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a ↦ -(f a : ℤ) :=
  (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hf)).of_eq fun a ↦ by
    simp [Int.ofNat_eq_natCast]

private theorem exists_two_pow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  exact (htend.eventually (gt_mem_nhds hε)).exists

private theorem isType2Computable_map {g : ℕ → ℕ} (hg : Computable g) :
    IsType2Computable (fun f : ℕ → ℕ ↦ Part.some fun k ↦ g (f k)) :=
  IsType2Computable.of_req_out (req := fun _ k ↦ k + 1) (out := fun w k ↦ g (w.getD k 0))
    (Computable.succ.comp Computable.snd).to₂
    (hg.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun u v k huv hlen ↦ by
      have hku : k < u.length := by omega
      have hkv : k < v.length := lt_of_lt_of_le hku huv.length_le
      rw [list_getD_eq_getElem hkv 0, list_getD_eq_getElem hku 0, huv.getElem hku])
    (fun f k ↦ ⟨k + 1, le_rfl, by rw [getD_prefixWord f (Nat.lt_succ_self k) 0]⟩)

private def evalBallApprox (pick : ℕ → ℕ) (w : List ℕ) (n s : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln s.unpair.2
    (Denumerable.ofNat Nat.Partrec.Code (pick (w.getD s.unpair.1 0))) (n + 3)

private theorem computable_evalBallApprox {pick : ℕ → ℕ} (hpick : Computable pick) :
    Computable fun q : (List ℕ × ℕ) × ℕ ↦ evalBallApprox pick q.1.1 q.1.2 q.2 := by
  have hitem : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1.getD q.2.unpair.1 0 :=
    ((Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))).of_eq fun _ ↦ rfl
  have ht : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hc : Computable fun q : (List ℕ × ℕ) × ℕ ↦
      Denumerable.ofNat Nat.Partrec.Code (pick (q.1.1.getD q.2.unpair.1 0)) :=
    (Computable.ofNat Nat.Partrec.Code).comp (hpick.comp hitem)
  have hn3 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 + 3 :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.const 3)).of_eq fun _ ↦ rfl
  exact (Nat.Partrec.Code.primrec_evaln.to_comp.comp ((ht.pair hc).pair hn3)).of_eq fun _ ↦ rfl

private theorem cauchyRepReal_computablyTranslates_rhoStrong_ratBall :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation cauchyRepReal)
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt) := by
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun p n ↦
    Nat.pair (p (n + 1)) (encodeRat ((2 : ℚ) ^ (-(n : ℤ))))
  let out : List ℕ → ℕ → ℕ := fun w n ↦
    Nat.pair (w.getD (n + 1) 0) (encodeRat ((2 : ℚ) ^ (-(n : ℤ))))
  have hout_comp : Computable₂ out :=
    (Primrec₂.natPair.to_comp.comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Computable.succ.comp Computable.snd))
      (Computable.encode.comp (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_int Computable.snd)))).to₂
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
    IsType2Computable.of_req_out (req := fun _ n ↦ n + 2)
      (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂ hout_comp
      (fun _ _ _ _ _ ↦ rfl)
      (fun u v n huv hlen ↦ by
        have hnu : n + 1 < u.length := by omega
        have hnv : n + 1 < v.length := lt_of_lt_of_le hnu huv.length_le
        dsimp only [out]
        rw [list_getD_eq_getElem hnv 0, list_getD_eq_getElem hnu 0, huv.getElem hnu])
      (fun p n ↦ ⟨n + 2, le_rfl, by dsimp only [out, F]; rw [getD_prefixWord p (by omega) 0]⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hF, fun p _ ↦ ⟨F p, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff]
  have hdom : ∀ n : ℕ, F p n ∈ ratBallSubbasis.dom := fun n ↦ by
    dsimp only [F]
    rw [pair_mem_dom_ratBallSubbasis_iff, ofNat_encodeRat]
    exact zpow_pos (by positivity) _
  refine ⟨⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hdom n, ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [setAt_ratBallSubbasis]
    dsimp only [F]
    rw [Nat.unpair_pair, ofNat_encodeRat, Metric.mem_ball, Real.dist_eq,
      Rat.cast_zpow, Rat.cast_ofNat]
    exact (abs_sub_ofNat_le_of_mem_cauchyRepReal hx (n + 1)).trans_lt
      (zpow_two_neg_lt_of_lt (Nat.lt_succ_self n))
  · rw [setAt_ratBallSubbasis, Metric.mem_ball, Real.dist_eq] at hxb₁
    have hδ : 0 < (Denumerable.ofNat ℚ b₁.unpair.2 : ℝ) -
        |x - (Denumerable.ofNat ℚ b₁.unpair.1 : ℝ)| := sub_pos.mpr hxb₁
    obtain ⟨n, hn⟩ := exists_two_pow_neg_lt (ε := ((Denumerable.ofNat ℚ b₁.unpair.2 : ℝ) -
      |x - (Denumerable.ofNat ℚ b₁.unpair.1 : ℝ)|) / 2) (by linarith)
    refine ⟨F p n, Set.mem_range_self n, ?_⟩
    rw [ratBallStrongLt_iff_of_dom (hdom n) hb₁]
    dsimp only [F]
    rw [Nat.unpair_pair, ofNat_encodeRat, Rat.cast_zpow, Rat.cast_ofNat]
    have hle := (abs_sub_ofNat_le_of_mem_cauchyRepReal hx (n + 1)).trans_lt
      (zpow_two_neg_lt_of_lt (Nat.lt_succ_self n))
    have htri := abs_sub_le (Denumerable.ofNat ℚ (p (n + 1)) : ℝ) x
      (Denumerable.ofNat ℚ b₁.unpair.1 : ℝ)
    rw [abs_sub_comm (Denumerable.ofNat ℚ (p (n + 1)) : ℝ) x] at htri
    linarith

private theorem rhoStrong_ratBall_computablyTranslates_compRealBall :
    ComputablyTranslates
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt)
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt) := by
  let g : ℕ → ℕ := fun k ↦
    Nat.pair (ratCode (Denumerable.ofNat ℚ k.unpair.1)) (ratCode (Denumerable.ofNat ℚ k.unpair.2))
  have hg : Computable g :=
    (Primrec₂.natPair.to_comp.comp
      (computable_ratCode.comp ((Computable.ofNat ℚ).comp (Computable.fst.comp Computable.unpair)))
      (computable_ratCode.comp
        ((Computable.ofNat ℚ).comp (Computable.snd.comp Computable.unpair)))).of_eq fun _ ↦ rfl
  refine computablyTranslates_iff_subset.mpr
    ⟨_, isType2Computable_map hg, fun f _ ↦ ⟨fun k ↦ g (f k), Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx ⊢
  have hdom : ∀ k : ℕ, g (f k) ∈ compRealBallSubbasis.dom := fun k ↦ by
    have hk : f k ∈ ratBallSubbasis.dom := hx.1.1 (Set.mem_range_self k)
    have hpos : (0 : ℝ) < (Denumerable.ofNat ℚ (f k).unpair.2 : ℝ) :=
      Rat.cast_pos.mpr (mem_dom_ratBallSubbasis_iff.mp hk)
    dsimp only [g]
    exact pair_mem_dom_compRealBallSubbasis_iff.mpr
      ⟨ratCode_mem_dom _, ratCode_mem_dom _, by rwa [coe_eval_ratCode]⟩
  refine ⟨⟨fun _ ⟨k, hk⟩ ↦ hk ▸ hdom k, ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    have hxk := hx.1.2 (f k) (Set.mem_range_self k)
    rw [setAt_ratBallSubbasis] at hxk
    dsimp only [g]
    rwa [setAt_compRealBallSubbasis_pair (hdom k) (ratCode_mem_dom _) (ratCode_mem_dom _),
      coe_eval_ratCode, coe_eval_ratCode]
  · have hb₁₁ := (mem_dom_compRealBallSubbasis_iff.mp hb₁).1
    have hb₁₂ := (mem_dom_compRealBallSubbasis_iff.mp hb₁).2.choose
    rw [setAt_compRealBallSubbasis hb₁ hb₁₁ hb₁₂, Metric.mem_ball, Real.dist_eq] at hxb₁
    let δ : ℝ := (computableRealNumbering.eval b₁.unpair.2 hb₁₂ : ℝ) -
      |x - (computableRealNumbering.eval b₁.unpair.1 hb₁₁ : ℝ)|
    obtain ⟨q₂, hq₂_pos, hq₂_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
    obtain ⟨q₁, hq₁_lt⟩ := exists_rat_near x hq₂_pos
    let b₀ := Nat.pair (encodeRat q₁) (encodeRat q₂)
    have hb₀ : b₀ ∈ ratBallSubbasis.dom := by
      rw [pair_mem_dom_ratBallSubbasis_iff, ofNat_encodeRat]; exact Rat.cast_pos.mp hq₂_pos
    have hxb₀ : x ∈ ratBallSubbasis.setAt b₀ hb₀ := by
      rw [setAt_ratBallSubbasis_pair hb₀, ofNat_encodeRat, ofNat_encodeRat, Metric.mem_ball,
        Real.dist_eq]
      exact hq₁_lt
    obtain ⟨_, ⟨k, rfl⟩, hstr⟩ := hx.2 b₀ hb₀ hxb₀
    have hk : f k ∈ ratBallSubbasis.dom := hx.1.1 (Set.mem_range_self k)
    rw [ratBallStrongLt_iff_of_dom hk hb₀, Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat]
      at hstr
    have hgk₁ : (g (f k)).unpair.1 ∈ computableRealNumbering.dom := by
      dsimp only [g]; rw [Nat.unpair_pair]; exact ratCode_mem_dom _
    have hgk₂ : (g (f k)).unpair.2 ∈ computableRealNumbering.dom := by
      dsimp only [g]; rw [Nat.unpair_pair]; exact ratCode_mem_dom _
    refine ⟨g (f k), Set.mem_range_self k, ?_⟩
    rw [compRealBallStrongLt_iff_of_dom (hdom k) hb₁ hgk₁ hgk₂ hb₁₁ hb₁₂]
    have hc_eq : (computableRealNumbering.eval (g (f k)).unpair.1 hgk₁ : ℝ) =
        (Denumerable.ofNat ℚ (f k).unpair.1 : ℝ) :=
      (coe_eval_computableReal_eq_of_eq (by dsimp only [g]; rw [Nat.unpair_pair])
        hgk₁ (ratCode_mem_dom _)).trans (coe_eval_ratCode _)
    have hr_eq : (computableRealNumbering.eval (g (f k)).unpair.2 hgk₂ : ℝ) =
        (Denumerable.ofNat ℚ (f k).unpair.2 : ℝ) :=
      (coe_eval_computableReal_eq_of_eq (by dsimp only [g]; rw [Nat.unpair_pair])
        hgk₂ (ratCode_mem_dom _)).trans (coe_eval_ratCode _)
    rw [hc_eq, hr_eq]
    have htri := abs_sub_le (Denumerable.ofNat ℚ (f k).unpair.1 : ℝ) (q₁ : ℝ)
      (computableRealNumbering.eval b₁.unpair.1 hb₁₁ : ℝ)
    have htri₂ := abs_sub_le (q₁ : ℝ) x (computableRealNumbering.eval b₁.unpair.1 hb₁₁ : ℝ)
    rw [abs_sub_comm (q₁ : ℝ) x] at htri₂
    linarith

private theorem rhoStrong_compRealBall_computablyTranslates_cauchyRepReal :
    ComputablyTranslates
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt)
      (MultiRepresentation.ofRepresentation cauchyRepReal) := by
  let evalC := evalBallApprox fun k ↦ k.unpair.1
  let evalR := evalBallApprox fun k ↦ k.unpair.2
  let P : (List ℕ × ℕ) → ℕ → Bool := fun wn s ↦
    ((evalC wn.1 wn.2 s).isSome && (evalR wn.1 wn.2 s).isSome) &&
      decide (Denumerable.ofNat ℚ ((evalR wn.1 wn.2 s).getD 0) <
        2 * (2 : ℚ) ^ (-((wn.2 + 3 : ℕ) : ℤ)))
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    ((List.range w.length).find? (P (w, n))).bind (evalC w n)
  have hevalC := computable_evalBallApprox (Computable.fst.comp Computable.unpair)
  have hevalR := computable_evalBallApprox (Computable.snd.comp Computable.unpair)
  have hP_comp : Computable₂ P := by
    have hn3 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 + 3 :=
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.const 3)).of_eq fun _ ↦ rfl
    have hqrad := (Computable.ofNat ℚ).comp (Primrec.option_getD.to_comp.comp hevalR
      (Computable.const 0))
    have hrhs := computable_rat_mul.comp (Computable.const (2 : ℚ))
      (computable_rat_zpow.comp (Computable.const (2 : ℚ)) (computable_neg_int hn3))
    exact Computable₂.mk <| (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.option_isSome.to_comp.comp hevalC) (Primrec.option_isSome.to_comp.comp hevalR))
      (computable_decide_rat_lt.comp (hqrad.pair hrhs))).of_eq fun _ ↦ rfl
  have hcomp_step : Computable₂ step := by
    have hfind := computable_list_find?
      (Primrec.list_range.to_comp.comp (Computable.list_length.comp Computable.fst)) hP_comp
    exact Computable₂.mk <| (Computable.option_bind hfind hevalC.to₂).of_eq fun _ ↦ rfl
  have hcons_step : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv n b hb
    dsimp only [step] at hb ⊢
    obtain ⟨s, hs_find, hs_eval⟩ := Option.bind_eq_some_iff.mp hb
    have hitem_eq : ∀ j ∈ List.range u.length,
        v.getD j.unpair.1 0 = u.getD j.unpair.1 0 := fun j hj ↦ by
      have hju : j.unpair.1 < u.length := (Nat.unpair_left_le j).trans_lt (List.mem_range.mp hj)
      have hjv : j.unpair.1 < v.length := hju.trans_le huv.length_le
      rw [list_getD_eq_getElem hjv 0, list_getD_eq_getElem hju 0, huv.getElem hju]
    have hevalC_eq : ∀ j ∈ List.range u.length, evalC v n j = evalC u n j := fun j hj ↦ by
      dsimp only [evalC, evalBallApprox]; rw [hitem_eq j hj]
    have hevalR_eq : ∀ j ∈ List.range u.length, evalR v n j = evalR u n j := fun j hj ↦ by
      dsimp only [evalR, evalBallApprox]; rw [hitem_eq j hj]
    have hP_congr : ∀ j ∈ List.range u.length, P (v, n) j = P (u, n) j := fun j hj ↦ by
      have h1 := hevalC_eq j hj
      have h2 := hevalR_eq j hj
      dsimp only [P]
      simp only [h1, h2]
    have hfind_v : (List.range v.length).find? (P (v, n)) = some s := by
      rw [(Nat.add_sub_cancel' huv.length_le).symm, List.range_add, List.find?_append,
        List.find?_congr hP_congr, hs_find]
      rfl
    rw [hfind_v, Option.bind_some, hevalC_eq s (List.mem_of_find?_eq_some hs_find)]
    exact hs_eval
  refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
      hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun f hf ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (compRealBallSubbasis.rhoStrong compRealBallStrongLt
    coversUniv_compRealBallSubbasis hasStrongNhdsBases_compRealBallStrongLt).mem_dom_iff.mp hf
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx₀
  have hstep_ex : ∀ n : ℕ, ∃ m : ℕ, ∃ b : ℕ, step (prefixWord f m) n = some b := fun n ↦ by
    obtain ⟨c₀, hc₀⟩ := exists_rat_near x₀ (zpow_pos (by positivity : (0 : ℝ) < 2)
      (-((n + 4 : ℕ) : ℤ)))
    let r₀ : ℚ := (2 : ℚ) ^ (-((n + 3 : ℕ) : ℤ))
    let b₁ := Nat.pair (ratCode c₀) (ratCode r₀)
    have hb₁ : b₁ ∈ compRealBallSubbasis.dom :=
      pair_mem_dom_compRealBallSubbasis_iff.mpr ⟨ratCode_mem_dom c₀, ratCode_mem_dom r₀, by
        rw [coe_eval_ratCode]; exact Rat.cast_pos.mpr (zpow_pos (by positivity) _)⟩
    have hxb₁ : x₀ ∈ compRealBallSubbasis.setAt b₁ hb₁ := by
      rw [setAt_compRealBallSubbasis_pair hb₁ (ratCode_mem_dom c₀) (ratCode_mem_dom r₀),
        coe_eval_ratCode, coe_eval_ratCode, Metric.mem_ball, Real.dist_eq]
      dsimp only [r₀]; rw [Rat.cast_zpow, Rat.cast_ofNat]
      exact hc₀.trans (zpow_two_neg_lt_of_lt (Nat.lt_succ_self (n + 3)))
    obtain ⟨_, ⟨k, rfl⟩, hstr⟩ := hx₀.2 b₁ hb₁ hxb₁
    have hk : f k ∈ compRealBallSubbasis.dom := hx₀.1.1 (Set.mem_range_self k)
    have hk₁ := (mem_dom_compRealBallSubbasis_iff.mp hk).1
    have hk₂ := (mem_dom_compRealBallSubbasis_iff.mp hk).2.choose
    have hb₁₁ : b₁.unpair.1 ∈ computableRealNumbering.dom := by
      dsimp only [b₁]; rw [Nat.unpair_pair]; exact ratCode_mem_dom c₀
    have hb₁₂ : b₁.unpair.2 ∈ computableRealNumbering.dom := by
      dsimp only [b₁]; rw [Nat.unpair_pair]; exact ratCode_mem_dom r₀
    rw [compRealBallStrongLt_iff_of_dom hk hb₁ hk₁ hk₂ hb₁₁ hb₁₂] at hstr
    have hbr_eq : (computableRealNumbering.eval b₁.unpair.2 hb₁₂ : ℝ) =
        (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) := by
      refine (coe_eval_computableReal_eq_of_eq (by dsimp only [b₁]; rw [Nat.unpair_pair])
        hb₁₂ (ratCode_mem_dom r₀)).trans ?_
      rw [coe_eval_ratCode]; dsimp only [r₀]; rw [Rat.cast_zpow, Rat.cast_ofNat]
    have hr_lt : (computableRealNumbering.eval (f k).unpair.2 hk₂ : ℝ) <
        (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) := by
      linarith [abs_nonneg ((computableRealNumbering.eval (f k).unpair.1 hk₁ : ℝ) -
        (computableRealNumbering.eval b₁.unpair.1 hb₁₁ : ℝ))]
    obtain ⟨htot₁, _⟩ := mem_dom_computableRealNumbering_iff.mp hk₁
    obtain ⟨htot₂, _⟩ := mem_dom_computableRealNumbering_iff.mp hk₂
    let c := ((Denumerable.ofNat Nat.Partrec.Code (f k).unpair.1).eval (n + 3)).get (htot₁ (n + 3))
    let rad := ((Denumerable.ofNat Nat.Partrec.Code (f k).unpair.2).eval (n + 3)).get
      (htot₂ (n + 3))
    obtain ⟨t₁, ht₁⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (htot₁ (n + 3)))
    obtain ⟨t₂, ht₂⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (htot₂ (n + 3)))
    have hec := Nat.Partrec.Code.evaln_mono (le_max_left t₁ t₂) ht₁
    have her := Nat.Partrec.Code.evaln_mono (le_max_right t₁ t₂) ht₂
    have hrad_err := abs_sub_ofNat_le_of_mem_cauchyRepReal
      (coe_eval_computableRealNumbering hk₂ htot₂) (n + 3)
    have hrad_lt : Denumerable.ofNat ℚ rad < 2 * (2 : ℚ) ^ (-((n + 3 : ℕ) : ℤ)) := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zpow, Rat.cast_ofNat]
      have h1 := (abs_sub_le_iff.mp hrad_err).2
      change (Denumerable.ofNat ℚ rad : ℝ) -
        (computableRealNumbering.eval (f k).unpair.2 hk₂ : ℝ) ≤ _ at h1
      linarith
    let s := Nat.pair k (max t₁ t₂)
    let m := s + 1
    have hkm : k < m := Nat.lt_succ_of_le (by simpa [s] using Nat.unpair_left_le s)
    have hs_oc : evalC (prefixWord f m) n s = some c := by
      dsimp only [evalC, evalBallApprox, s]
      rw [Nat.unpair_pair]; dsimp only; rw [getD_prefixWord f hkm 0]; exact hec
    have hs_orad : evalR (prefixWord f m) n s = some rad := by
      dsimp only [evalR, evalBallApprox, s]
      rw [Nat.unpair_pair]; dsimp only; rw [getD_prefixWord f hkm 0]; exact her
    have hs_P : P (prefixWord f m, n) s = true := by
      dsimp only [P]; rw [hs_oc, hs_orad]; exact decide_eq_true hrad_lt
    have hs_mem : s ∈ List.range (prefixWord f m).length :=
      List.mem_range.mpr (by rw [length_prefixWord]; exact Nat.lt_succ_self s)
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨s, hs_mem, hs_P⟩)
    have hs'_P := List.find?_some hs'
    simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hs'_P
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs'_P.1.1
    refine ⟨m, b, ?_⟩
    dsimp only [step]; rw [hs', Option.bind_some]; exact hb
  let p : ℕ → ℕ := fun n ↦ (hstep_ex n).choose_spec.choose
  have hp_step : ∀ n : ℕ, ∃ m : ℕ, step (prefixWord f m) n = some (p n) :=
    fun n ↦ ⟨(hstep_ex n).choose, (hstep_ex n).choose_spec.choose_spec⟩
  refine ⟨p, hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hp_step, fun x hx ↦ ?_⟩
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx
  rw [MultiRepresentation.mem_ofRepresentation_iff]
  refine mem_cauchyRepReal_of_abs_sub_le fun n ↦ ?_
  obtain ⟨m, hm⟩ := hp_step n
  dsimp only [step] at hm
  obtain ⟨s, hs_find, hs_eval⟩ := Option.bind_eq_some_iff.mp hm
  have hkm : s.unpair.1 < m := lt_of_le_of_lt (Nat.unpair_left_le s)
    (by simpa [length_prefixWord] using List.mem_range.mp (List.mem_of_find?_eq_some hs_find))
  have hs_P := List.find?_some hs_find
  simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hs_P
  obtain ⟨rad, hrad⟩ := Option.isSome_iff_exists.mp hs_P.1.2
  let k := s.unpair.1
  have hget : (prefixWord f m).getD k 0 = f k := getD_prefixWord f hkm 0
  dsimp only [evalC, evalBallApprox] at hs_eval
  dsimp only [evalR, evalBallApprox] at hrad
  rw [hget] at hs_eval hrad
  have hrad_lt : (Denumerable.ofNat ℚ rad : ℝ) < 2 * (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) := by
    have hq : Denumerable.ofNat ℚ rad < 2 * (2 : ℚ) ^ (-((n + 3 : ℕ) : ℤ)) := by
      have hs_rad := hs_P.2
      dsimp only [evalR, evalBallApprox] at hs_rad
      rwa [hget, hrad] at hs_rad
    have h := Rat.cast_lt (K := ℝ).mpr hq
    rwa [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zpow, Rat.cast_ofNat] at h
  have hk_dom : f k ∈ compRealBallSubbasis.dom := hx.1.1 (Set.mem_range_self k)
  have hk₁ := (mem_dom_compRealBallSubbasis_iff.mp hk_dom).1
  have hk₂ := (mem_dom_compRealBallSubbasis_iff.mp hk_dom).2.choose
  obtain ⟨htot₁, _⟩ := mem_dom_computableRealNumbering_iff.mp hk₁
  obtain ⟨htot₂, _⟩ := mem_dom_computableRealNumbering_iff.mp hk₂
  have hxk := hx.1.2 (f k) (Set.mem_range_self k)
  rw [setAt_compRealBallSubbasis hk_dom hk₁ hk₂, Metric.mem_ball, Real.dist_eq] at hxk
  have hc_err := abs_sub_ofNat_le_of_mem_cauchyRepReal
    (coe_eval_computableRealNumbering hk₁ htot₁) (n + 3)
  have hr_err := abs_sub_ofNat_le_of_mem_cauchyRepReal
    (coe_eval_computableRealNumbering hk₂ htot₂) (n + 3)
  rw [Part.mem_unique (Part.get_mem (htot₁ (n + 3))) (Nat.Partrec.Code.evaln_sound hs_eval)]
    at hc_err
  rw [Part.mem_unique (Part.get_mem (htot₂ (n + 3))) (Nat.Partrec.Code.evaln_sound hrad)]
    at hr_err
  have hr_bnd : (computableRealNumbering.eval (f k).unpair.2 hk₂ : ℝ) <
      3 * (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) := by
    have h1 := (abs_sub_le_iff.mp hr_err).1; linarith
  have h4 : (4 : ℝ) * (2 : ℝ) ^ (-((n + 3 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
      show (2 : ℤ) + -((n + 3 : ℕ) : ℤ) = -((n : ℤ) + 1) by omega]
  have htri := abs_sub_le x (computableRealNumbering.eval (f k).unpair.1 hk₁ : ℝ)
    (Denumerable.ofNat ℚ (p n) : ℝ)
  linarith

/-- **Proposition 7.3 (`β_ℚ` vs. `β_ℝ`)**: `ρ_{β_ℚ}^⊆̊ ≡ ρ_{β_ℝ}^⊆̊`. -/
theorem rhoStrong_ratBall_computablyEquiv_compRealBall :
    ComputablyEquiv
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt)
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt) :=
  computablyEquiv_iff.mpr
    ⟨rhoStrong_ratBall_computablyTranslates_compRealBall,
      rhoStrong_compRealBall_computablyTranslates_cauchyRepReal.trans
        cauchyRepReal_computablyTranslates_rhoStrong_ratBall⟩

/-- **Proposition 7.3 (rational balls vs. Cauchy reals)**: `ρ_{β_ℚ}^⊆̊ ≡ ρ_C`. -/
theorem rhoStrong_ratBall_computablyEquiv_cauchyRepReal :
    ComputablyEquiv
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt)
      (MultiRepresentation.ofRepresentation cauchyRepReal) :=
  computablyEquiv_iff.mpr
    ⟨rhoStrong_ratBall_computablyTranslates_compRealBall.trans
        rhoStrong_compRealBall_computablyTranslates_cauchyRepReal,
      cauchyRepReal_computablyTranslates_rhoStrong_ratBall⟩

/-- **Proposition 7.3 (computable-real balls vs. Cauchy reals)**: `ρ_{β_ℝ}^⊆̊ ≡ ρ_C`. -/
theorem rhoStrong_compRealBall_computablyEquiv_cauchyRepReal :
    ComputablyEquiv
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt)
      (MultiRepresentation.ofRepresentation cauchyRepReal) :=
  rhoStrong_ratBall_computablyEquiv_compRealBall.symm.trans
    rhoStrong_ratBall_computablyEquiv_cauchyRepReal

/-- **Proposition 7.3 (`β_ℝ` vs. `β_ℚ`)**: `ρ_{β_ℝ}^⊆̊ ≡ ρ_{β_ℚ}^⊆̊`. -/
theorem rhoStrong_compRealBall_computablyEquiv_ratBall :
    ComputablyEquiv
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt)
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt) :=
  rhoStrong_ratBall_computablyEquiv_compRealBall.symm

/-- **Proposition 7.3 (`β̃_ℝ` vs. `β_ℝ`)**: `ρ_{β̃_ℝ}^⊆̊ ≡ ρ_{β_ℝ}^⊆̊`. -/
theorem rhoStrong_totalizeCompRealBall_computablyEquiv_compRealBall :
    ComputablyEquiv
      (compRealBallSubbasis.totalize.rhoStrong
        (compRealBallSubbasis.totalizeStrongInclusion compRealBallStrongLt)
        coversUniv_totalize_compRealBallSubbasis
        hasStrongNhdsBases_totalize_compRealBallStrongLt)
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt) := by
  rw [compRealBallSubbasis.rhoStrong_totalizeStrongInclusion_eq
    isStrongInclusion_compRealBallStrongLt isStrongBasis_compRealBallStrongLt
    coversUniv_compRealBallSubbasis hasStrongNhdsBases_compRealBallStrongLt]

/-- **Proposition 7.3 (`β̃_ℝ` direct vs. `β_ℝ`)**: `ρ_{β̃_ℝ}^⊆̊ ≡ ρ_{β_ℝ}^⊆̊` under the direct
strong inclusion relation `compRealBallStrongLt`. -/
theorem rhoStrong_totalizeCompRealBall_direct_computablyEquiv_compRealBall :
    ComputablyEquiv
      (compRealBallSubbasis.totalize.rhoStrong compRealBallStrongLt
        coversUniv_totalize_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt.totalize_direct)
      (compRealBallSubbasis.rhoStrong compRealBallStrongLt coversUniv_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt) := by
  rw [compRealBallSubbasis.rhoStrong_totalize_direct_eq compRealBallStrongLt
    coversUniv_compRealBallSubbasis hasStrongNhdsBases_compRealBallStrongLt]

/-- **Proposition 7.3 (`β̃_ℝ` vs. `β_ℚ`)**: `ρ_{β̃_ℝ}^⊆̊ ≡ ρ_{β_ℚ}^⊆̊`. -/
theorem rhoStrong_totalizeCompRealBall_computablyEquiv_ratBall :
    ComputablyEquiv
      (compRealBallSubbasis.totalize.rhoStrong
        (compRealBallSubbasis.totalizeStrongInclusion compRealBallStrongLt)
        coversUniv_totalize_compRealBallSubbasis
        hasStrongNhdsBases_totalize_compRealBallStrongLt)
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt) :=
  rhoStrong_totalizeCompRealBall_computablyEquiv_compRealBall.trans
    rhoStrong_compRealBall_computablyEquiv_ratBall

/-- **Proposition 7.3 (`β̃_ℝ` direct vs. `β_ℚ`)**: `ρ_{β̃_ℝ}^⊆̊ ≡ ρ_{β_ℚ}^⊆̊` under the direct
strong inclusion relation `compRealBallStrongLt`. -/
theorem rhoStrong_totalizeCompRealBall_direct_computablyEquiv_ratBall :
    ComputablyEquiv
      (compRealBallSubbasis.totalize.rhoStrong compRealBallStrongLt
        coversUniv_totalize_compRealBallSubbasis
        hasStrongNhdsBases_compRealBallStrongLt.totalize_direct)
      (ratBallSubbasis.rhoStrong ratBallStrongLt coversUniv_ratBallSubbasis
        hasStrongNhdsBases_ratBallStrongLt) :=
  rhoStrong_totalizeCompRealBall_direct_computablyEquiv_compRealBall.trans
    rhoStrong_compRealBall_computablyEquiv_ratBall

end Papers.arxiv_2311_15861
