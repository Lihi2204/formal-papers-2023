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
public import Papers.arxiv_2311_15861.Defs

import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Computable Metric Spaces, Metric Strong Inclusions, and Induced-Basis Equivalence

This module formalizes non-necessarily effectively separable computable metric spaces, rational
distance extraction, the numbered basis of open balls with rational radii, the strict and
non-strict metric strong inclusion relations, and the general computable equivalence between
`ρ_β^⊆̊` directly on a subbasis and on its induced finite-intersection basis from Sections 1
and 2.6 of Emmanuel Rauzy, *Multi-representation associated to the numbering of a subbasis and
formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29,
2025), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.ComputableMetricSpace`: Hertling's non-necessarily effectively
  separable computable metric spaces, `IsEffectivelySeparable`, `exists_ratApprox_dist`,
  `exists_total_ratApprox_dist`, `ballNumbering`,
  `IsEffectivelySeparable.computablePred_dom_ballNumbering`, `totalBallNumbering`, `strongLt`,
  `strongLe`, `isStrongInclusion_strongLt`, `isStrongInclusion_strongLe`, `isStrongBasis_strongLt`,
  and `rhoStrong_strongLt_computablyEquiv_rhoStrong_strongLe`.
- `Papers.arxiv_2311_15861.NumberedSubbasis.rhoStrong_computablyEquiv_rhoSubStrong` and
  `Papers.arxiv_2311_15861.ComputableMetricSpace.rhoStrong_strongLt_computablyEquiv_rhoSubStrong`:
  computable equivalence between direct subbasis `rhoStrong` and induced-basis `rhoSubStrong`.

## Source correspondence

- `NoteRPZ.tex` Section 1 (L307–342), Section 2.4 (L643–666), and Section 2.6
  (`subsec:Computable-metric-spaces`, L757–835).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private def pairWord (n m k : ℕ) : List ℕ :=
  (List.range k).map fun i ↦ bif i.bodd then m else n

private theorem pairWord_eq_prefixWord (n m k : ℕ) :
    pairWord n m k = prefixWord (pairStream (fun _ ↦ n) (fun _ ↦ m)) k := by
  refine List.ext_getElem (by simp [pairWord]) fun i hi _ ↦ ?_
  rw [getElem_prefixWord, pairStream_apply]
  simp [pairWord]

private theorem computable_pairWord :
    Computable fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ pairWord p.1.1.1 p.1.1.2 p.2 :=
  Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
    (Computable.cond (Computable.nat_bodd.comp Computable.snd)
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))).to₂

private theorem ratApprox_nat_of_machine (φ : List ℕ → List ℕ)
    (hφ_comp : Computable φ) (hφ_mono : IsPrefixMonotone φ) :
    ∃ μ : ℕ → ℕ → ℕ →. ℕ,
      Partrec (fun p : (ℕ × ℕ) × ℕ ↦ μ p.1.1 p.1.2 p.2) ∧
        ∀ (n m ℓ : ℕ) (qs : ℕ → ℕ),
          qs ∈ evalWordMachine φ (pairStream (fun _ ↦ n) (fun _ ↦ m)) → qs ℓ ∈ μ n m ℓ := by
  let stepOpt : ((ℕ × ℕ) × ℕ) × ℕ → Option ℕ :=
    fun q ↦ (φ (pairWord q.1.1.1 q.1.1.2 q.2))[q.1.2]?
  have hopt_comp : Computable stepOpt :=
    Computable.list_getElem?.comp (hφ_comp.comp computable_pairWord)
      (Computable.snd.comp Computable.fst)
  let pBool : (ℕ × ℕ) × ℕ → ℕ → Bool := fun a k ↦ (stepOpt (a, k)).isSome
  let search : (ℕ × ℕ) × ℕ → Part ℕ := fun a ↦ Nat.rfind (pBool a)
  have hsearch_part : Partrec search :=
    Partrec.rfind (Primrec.option_isSome.to_comp.comp hopt_comp).to₂.partrec₂
  let decodeNat : (ℕ × ℕ) × ℕ → ℕ → ℕ := fun a k ↦ (stepOpt (a, k)).getD 0
  have hdecode_comp : Computable₂ decodeNat :=
    (Primrec.option_getD.to_comp.comp hopt_comp (Computable.const 0)).to₂
  refine ⟨fun n m ℓ ↦ (search ((n, m), ℓ)).map (decodeNat ((n, m), ℓ)),
    hsearch_part.map hdecode_comp, fun n m ℓ qs hqs_eval ↦ ?_⟩
  let w := pairStream (fun _ ↦ n) (fun _ ↦ m)
  obtain ⟨k₀, hk₀⟩ := hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hqs_eval ℓ
  have hsome₀ : pBool ((n, m), ℓ) k₀ = true := by
    dsimp only [pBool, stepOpt]
    rw [pairWord_eq_prefixWord, hk₀]; rfl
  obtain ⟨k, hk_mem, hk_le⟩ := Nat.rfind_min' (p := pBool ((n, m), ℓ)) hsome₀
  have htrue : (stepOpt (((n, m), ℓ), k)).isSome = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hk_mem)).symm
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp htrue
  have hb_pref : (φ (prefixWord w k))[ℓ]? = some b := by
    dsimp only [stepOpt] at hb
    rwa [pairWord_eq_prefixWord] at hb
  have hb_eq : b = qs ℓ :=
    Option.some.inj
      ((hφ_mono.getElem?_eq_some (prefixWord_isPrefix_iff.mpr hk_le) hb_pref).symm.trans hk₀)
  have hdec : decodeNat ((n, m), ℓ) k = qs ℓ := by
    dsimp only [decodeNat]
    rw [hb, hb_eq]; rfl
  exact hdec ▸ Part.mem_map (decodeNat ((n, m), ℓ)) hk_mem

/-! ## Computable metric spaces and rational distance approximation -/

/-- A non-necessarily effectively separable computable metric space `(X, A, ν, d)` in the sense
of Hertling: a metric space equipped with a dense subset `denseSet`, a partial numbering
`numbering` of `denseSet`, and a `(ν × ν, c_ℝ)`-computable distance function on `denseSet`. -/
structure ComputableMetricSpace (X : Type*) [MetricSpace X] where
  /-- Dense countable subset `A ⊆ X`. -/
  denseSet : Set X
  /-- Density of `denseSet` in `X`. -/
  dense : Dense denseSet
  /-- Partial surjective numbering `ν : ℕ →. denseSet`. -/
  numbering : Numbering denseSet
  /-- Computability of the restricted metric `d : denseSet × denseSet → ℝ` under
  `(ν.toRepresentation.prod ν.toRepresentation, cauchyRepReal)`. -/
  dist_computable :
    IsComputableMap (numbering.toRepresentation.prod numbering.toRepresentation) cauchyRepReal
      ((fun p : denseSet × denseSet ↦ dist p.1.1 p.2.1) : denseSet × denseSet →. ℝ)

namespace ComputableMetricSpace

variable {X : Type*} [MetricSpace X]

/-- Point `ν(n) : X` indexed by `n ∈ M.numbering.dom`. -/
def pt (M : ComputableMetricSpace X) (n : ℕ) (hn : n ∈ M.numbering.dom) : X :=
  (M.numbering.eval n hn).1

theorem pt_def (M : ComputableMetricSpace X) (n : ℕ) (hn : n ∈ M.numbering.dom) :
    M.pt n hn = (M.numbering.eval n hn).1 := by rfl

/-- Every indexed point `M.pt n hn` lies in `M.denseSet`. -/
theorem pt_mem_denseSet (M : ComputableMetricSpace X) {n : ℕ} (hn : n ∈ M.numbering.dom) :
    M.pt n hn ∈ M.denseSet :=
  (M.numbering.eval n hn).2

/-- A computable metric space is effectively separable (a standard CMS) if its dense-set
numbering `M.numbering` is total. -/
def IsEffectivelySeparable (M : ComputableMetricSpace X) : Prop :=
  M.numbering.IsTotal

theorem isEffectivelySeparable_def (M : ComputableMetricSpace X) :
    M.IsEffectivelySeparable = M.numbering.IsTotal := by rfl

@[simp, grind =]
theorem isEffectivelySeparable_iff (M : ComputableMetricSpace X) :
    M.IsEffectivelySeparable ↔ ∀ n : ℕ, n ∈ M.numbering.dom := by
  rw [isEffectivelySeparable_def, Numbering.isTotal_iff]

/-- Effective extraction of rational distance approximations from `M.dist_computable`: there is a
partial recursive `μ : ℕ → ℕ → ℕ →. ℚ` defined on `M.numbering.dom × M.numbering.dom × ℕ` within
`2 ^ (-ℓ)` of `dist (M.pt n hn) (M.pt m hm)`. -/
theorem exists_ratApprox_dist (M : ComputableMetricSpace X) :
    ∃ μ : ℕ → ℕ → ℕ →. ℚ,
      Partrec (fun p : (ℕ × ℕ) × ℕ ↦ μ p.1.1 p.1.2 p.2) ∧
        ∀ (n : ℕ) (hn : n ∈ M.numbering.dom) (m : ℕ) (hm : m ∈ M.numbering.dom) (ℓ : ℕ),
          ∃ q ∈ μ n m ℓ,
            |dist (M.pt n hn) (M.pt m hm) - (q : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  classical
  obtain ⟨F, hF_comp, hreal⟩ := isComputableMap_iff.mp M.dist_computable
  rw [isType2Computable_iff] at hF_comp
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := hF_comp
  obtain ⟨μ₀, hμ₀_part, hμ₀_eval⟩ := ratApprox_nat_of_machine φ hφ_comp hφ_mono
  have hofNat : Computable₂ (fun (_ : (ℕ × ℕ) × ℕ) (q : ℕ) ↦ Denumerable.ofNat ℚ q) :=
    ((Computable.ofNat ℚ).comp Computable.snd).to₂
  refine ⟨fun n m ℓ ↦ (μ₀ n m ℓ).map (Denumerable.ofNat ℚ),
    hμ₀_part.map hofNat, fun n hn m hm ℓ ↦ ?_⟩
  let w := pairStream (fun _ ↦ n) (fun _ ↦ m)
  have hprod : (M.numbering.eval n hn, M.numbering.eval m hm) ∈
      (M.numbering.toRepresentation.prod M.numbering.toRepresentation) w := by
    rw [Representation.mem_prod_iff, ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq,
      fstStream_pairStream, sndStream_pairStream]
    exact ⟨M.numbering.mem_toRepresentation_iff.mpr ⟨fun _ ↦ rfl, hn, rfl⟩,
      M.numbering.mem_toRepresentation_iff.mpr ⟨fun _ ↦ rfl, hm, rfl⟩⟩
  obtain ⟨qs, hqs_eval, hqs_dist⟩ := isRealizer_lift_iff.mp hreal hprod
  exact ⟨Denumerable.ofNat ℚ (qs ℓ),
    Part.mem_map (Denumerable.ofNat ℚ) (hμ₀_eval n m ℓ qs hqs_eval),
    abs_sub_ofNat_le_of_mem_cauchyRepReal hqs_dist ℓ⟩

/-- Total computable rational distance approximation on an effectively separable computable metric
space. -/
theorem exists_total_ratApprox_dist (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    ∃ μ : ℕ → ℕ → ℕ → ℚ,
      Computable (fun p : (ℕ × ℕ) × ℕ ↦ μ p.1.1 p.1.2 p.2) ∧
        ∀ n m ℓ : ℕ,
          |dist (M.pt n (M.isEffectivelySeparable_iff.mp htot n))
              (M.pt m (M.isEffectivelySeparable_iff.mp htot m)) - (μ n m ℓ : ℝ)| ≤
            (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have htot' := M.isEffectivelySeparable_iff.mp htot
  obtain ⟨μ, hμ_part, hμ_approx⟩ := M.exists_ratApprox_dist
  have hdom : ∀ p : (ℕ × ℕ) × ℕ, (μ p.1.1 p.1.2 p.2).Dom := fun p ↦ by
    obtain ⟨q, hq, _⟩ := hμ_approx p.1.1 (htot' p.1.1) p.1.2 (htot' p.1.2) p.2
    exact Part.dom_iff_mem.mpr ⟨q, hq⟩
  let μTot : ℕ → ℕ → ℕ → ℚ := fun n m ℓ ↦ (μ n m ℓ).get (hdom ((n, m), ℓ))
  have hcomp : Computable (fun p : (ℕ × ℕ) × ℕ ↦ μTot p.1.1 p.1.2 p.2) :=
    Partrec.of_eq hμ_part fun p ↦
      Part.ext fun q ↦
        ⟨fun hq ↦ Part.mem_some_iff.mpr (Part.mem_unique hq (Part.get_mem (hdom p))),
          fun hq ↦ Part.mem_some_iff.mp hq ▸ Part.get_mem (hdom p)⟩
  refine ⟨μTot, hcomp, fun n m ℓ ↦ ?_⟩
  obtain ⟨q, hq, hbound⟩ := hμ_approx n (htot' n) m (htot' m) ℓ
  have heq : μTot n m ℓ = q := Part.mem_unique (Part.get_mem (hdom ((n, m), ℓ))) hq
  rwa [heq]

/-! ## Numbered basis of open rational balls -/

private def ballPFun (M : ComputableMetricSpace X) : ℕ →. Set X := fun k ↦
  ⟨k.unpair.1 ∈ M.numbering.dom ∧ 0 < Denumerable.ofNat ℚ k.unpair.2,
    fun hk ↦ Metric.ball (M.pt k.unpair.1 hk.1) (Denumerable.ofNat ℚ k.unpair.2 : ℝ)⟩

/-- Numbering `β` of open balls centered at `M.denseSet` with positive rational radii:
`dom(β) = {⟨n, m⟩ | n ∈ dom(ν) ∧ c_ℚ(m) > 0}` and `β(⟨n, m⟩) = B(ν(n), c_ℚ(m))`. -/
def ballNumbering (M : ComputableMetricSpace X) : NumberedSubbasis X :=
  NumberedSubbasis.ofPFun (ballPFun M)

@[simp, grind =]
theorem mem_dom_ballNumbering_iff (M : ComputableMetricSpace X) {k : ℕ} :
    k ∈ M.ballNumbering.dom ↔
      k.unpair.1 ∈ M.numbering.dom ∧ 0 < Denumerable.ofNat ℚ k.unpair.2 := by
  rw [show M.ballNumbering.dom = (ballPFun M).Dom from NumberedSubbasis.dom_ofPFun (ballPFun M)]
  rfl

/-- Center `ν(k.unpair.1) : X` of the open ball indexed by `k ∈ M.ballNumbering.dom`. -/
def center (M : ComputableMetricSpace X) (k : ℕ) (hk : k ∈ M.ballNumbering.dom) : X :=
  M.pt k.unpair.1 (M.mem_dom_ballNumbering_iff.mp hk).1

theorem center_def (M : ComputableMetricSpace X) (k : ℕ) (hk : k ∈ M.ballNumbering.dom) :
    M.center k hk = M.pt k.unpair.1 (M.mem_dom_ballNumbering_iff.mp hk).1 := by rfl

/-- Positive rational radius `c_ℚ(k.unpair.2) : ℚ` of the open ball indexed by
`k ∈ M.ballNumbering.dom`. -/
def radius (M : ComputableMetricSpace X) (k : ℕ) (_ : k ∈ M.ballNumbering.dom) : ℚ :=
  Denumerable.ofNat ℚ k.unpair.2

theorem radius_def (M : ComputableMetricSpace X) (k : ℕ) (hk : k ∈ M.ballNumbering.dom) :
    M.radius k hk = Denumerable.ofNat ℚ k.unpair.2 := by rfl

/-- The radius of any indexed ball in `M.ballNumbering` is strictly positive. -/
theorem radius_pos (M : ComputableMetricSpace X) {k : ℕ} (hk : k ∈ M.ballNumbering.dom) :
    0 < M.radius k hk :=
  (M.mem_dom_ballNumbering_iff.mp hk).2

/-- Evaluation of `M.ballNumbering` at `k ∈ M.ballNumbering.dom` as `Metric.ball`. -/
theorem setAt_ballNumbering (M : ComputableMetricSpace X) (k : ℕ) (hk : k ∈ M.ballNumbering.dom) :
    M.ballNumbering.setAt k hk = Metric.ball (M.center k hk) (M.radius k hk : ℝ) :=
  NumberedSubbasis.setAt_ofPFun (ballPFun M) k hk

/-- Pairing a point code `n` and rational radius code `m` into a ball code. -/
theorem pair_mem_dom_ballNumbering_iff (M : ComputableMetricSpace X) {n m : ℕ} :
    Nat.pair n m ∈ M.ballNumbering.dom ↔
      n ∈ M.numbering.dom ∧ 0 < Denumerable.ofNat ℚ m := by
  simp only [M.mem_dom_ballNumbering_iff, Nat.unpair_pair]

theorem center_pair (M : ComputableMetricSpace X) {n m : ℕ}
    (hk : Nat.pair n m ∈ M.ballNumbering.dom) :
    M.center (Nat.pair n m) hk =
      M.pt n (M.pair_mem_dom_ballNumbering_iff.mp hk).1 := by
  simp only [center, pt, Nat.unpair_pair]

theorem radius_pair (M : ComputableMetricSpace X) {n m : ℕ}
    (hk : Nat.pair n m ∈ M.ballNumbering.dom) :
    M.radius (Nat.pair n m) hk = Denumerable.ofNat ℚ m := by
  simp only [radius_def, Nat.unpair_pair]

theorem setAt_ballNumbering_pair (M : ComputableMetricSpace X) {n m : ℕ}
    (hk : Nat.pair n m ∈ M.ballNumbering.dom) :
    M.ballNumbering.setAt (Nat.pair n m) hk =
      Metric.ball (M.pt n (M.pair_mem_dom_ballNumbering_iff.mp hk).1)
        (Denumerable.ofNat ℚ m : ℝ) := by
  rw [M.setAt_ballNumbering, M.center_pair hk, M.radius_pair hk]

/-- The rational-radius balls centered in `M.denseSet` form a topological basis for the ambient
metric topology on `X`. -/
theorem isTopologicalBasis_ballNumbering (M : ComputableMetricSpace X) :
    TopologicalSpace.IsTopologicalBasis M.ballNumbering.sets := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ ?_) (fun x U hx hU ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := M.ballNumbering.mem_sets_iff_exists_dom.mp hU
    rw [M.setAt_ballNumbering]
    exact Metric.isOpen_ball
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨y, hy_dense, hxy⟩ := Metric.mem_closure_iff.mp (M.dense x) (ε / 2) (half_pos hε)
    obtain ⟨q, hxy_q, _⟩ := exists_rat_btwn hxy
    have hq_pos : 0 < q := Rat.cast_pos.mp ((dist_nonneg).trans_lt hxy_q)
    obtain ⟨n, hn, hny⟩ := M.numbering.exists_eval_eq ⟨y, hy_dense⟩
    have hpt : M.pt n hn = y := congrArg Subtype.val hny
    let k := Nat.pair n (encodeRat q)
    have hk : k ∈ M.ballNumbering.dom :=
      M.pair_mem_dom_ballNumbering_iff.mpr ⟨hn, by rwa [ofNat_encodeRat]⟩
    refine ⟨M.ballNumbering.setAt k hk, M.ballNumbering.setAt_mem_sets hk, ?_, ?_⟩
    · rw [M.setAt_ballNumbering_pair hk, hpt, ofNat_encodeRat, Metric.mem_ball]
      exact hxy_q
    · intro z hz
      rw [M.setAt_ballNumbering_pair hk, hpt, ofNat_encodeRat, Metric.mem_ball] at hz
      refine hball (Metric.mem_ball.mpr ?_)
      linarith [dist_triangle z y x, dist_comm y x]

/-- The topology generated by `M.ballNumbering` coincides with the metric topology on `X`. -/
theorem generatedTopology_ballNumbering_eq (M : ComputableMetricSpace X) :
    M.ballNumbering.generatedTopology = (inferInstance : TopologicalSpace X) := by
  rw [NumberedSubbasis.generatedTopology_def]
  exact M.isTopologicalBasis_ballNumbering.eq_generateFrom.symm

/-- `M.ballNumbering` is a numbered topological basis on `X`. -/
theorem isBasis_ballNumbering (M : ComputableMetricSpace X) : M.ballNumbering.IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, M.generatedTopology_ballNumbering_eq]
  exact M.isTopologicalBasis_ballNumbering

/-- `M.ballNumbering` covers `X`. -/
theorem coversUniv_ballNumbering (M : ComputableMetricSpace X) : M.ballNumbering.CoversUniv :=
  M.isBasis_ballNumbering.coversUniv

/-- **Section 2.6 (L814–815):** when `M` is effectively separable (`M.numbering` is total),
`M.ballNumbering.dom` is computable (recursive). -/
theorem IsEffectivelySeparable.computablePred_dom_ballNumbering
    {M : ComputableMetricSpace X} (htot : M.IsEffectivelySeparable) :
    ComputablePred (· ∈ M.ballNumbering.dom) := by
  have hiff : ∀ k : ℕ, k ∈ M.ballNumbering.dom ↔ (0 : ℚ) < Denumerable.ofNat ℚ k.unpair.2 :=
    fun k ↦ by
      rw [M.mem_dom_ballNumbering_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨M.isEffectivelySeparable_iff.mp htot k.unpair.1, h⟩⟩
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun k ↦ ((0 : ℚ), Denumerable.ofNat ℚ k.unpair.2),
      (Computable.const (0 : ℚ)).pair
        ((Computable.ofNat ℚ).comp (Computable.snd.comp Computable.unpair)),
      hiff⟩
    computablePred_rat_lt

/-- Domain-normalizing map for `totalBallNumbering`: keeps codes with positive rational radius and
redirects off-domain codes to `Nat.pair 0 (encodeRat 1)`. -/
def totalBallCode (k : ℕ) : ℕ :=
  if 0 < Denumerable.ofNat ℚ k.unpair.2 then k else Nat.pair 0 (encodeRat 1)

theorem computable_totalBallCode : Computable totalBallCode := by
  have hpred : ComputablePred (fun k : ℕ ↦ 0 < Denumerable.ofNat ℚ k.unpair.2) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun k ↦ ((0 : ℚ), Denumerable.ofNat ℚ k.unpair.2),
        (Computable.const (0 : ℚ)).pair
          ((Computable.ofNat ℚ).comp (Computable.snd.comp Computable.unpair)),
        fun _ ↦ Iff.rfl⟩
      computablePred_rat_lt
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp hpred
  refine (Computable.cond hb_comp Computable.id
    (Computable.const (Nat.pair 0 (encodeRat 1)))).of_eq fun k ↦ ?_
  have hkb : 0 < Denumerable.ofNat ℚ k.unpair.2 ↔ b k = true := by
    rw [congrFun hb_eq k]
  dsimp only [totalBallCode]
  cases hval : b k
  · have hnot : ¬ (0 < Denumerable.ofNat ℚ k.unpair.2) := by
      rw [hkb, hval]; exact Bool.false_ne_true
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
  · have hpos : 0 < Denumerable.ofNat ℚ k.unpair.2 := by rw [hkb, hval]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hpos h).symm

theorem totalBallCode_eq_self {k : ℕ} (hk : 0 < Denumerable.ofNat ℚ k.unpair.2) :
    totalBallCode k = k := by
  dsimp only [totalBallCode]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

theorem totalBallCode_mem_dom (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) (k : ℕ) :
    totalBallCode k ∈ M.ballNumbering.dom := by
  rw [M.mem_dom_ballNumbering_iff]
  refine ⟨M.isEffectivelySeparable_iff.mp htot _, ?_⟩
  dsimp only [totalBallCode]
  split_ifs with hpos
  · exact hpos
  · rw [Nat.unpair_pair, ofNat_encodeRat]; norm_num

/-- **Section 2.6 (L814–815):** totalized ball basis on an effectively separable computable metric
space, redirecting off-domain indices via `totalBallCode` so its family of basic sets equals
`M.ballNumbering.sets`. -/
def totalBallNumbering (M : ComputableMetricSpace X) (htot : M.IsEffectivelySeparable) :
    NumberedSubbasis X :=
  NumberedSubbasis.ofTotal fun k ↦
    M.ballNumbering.setAt (totalBallCode k) (M.totalBallCode_mem_dom htot k)

@[simp, grind =]
theorem dom_totalBallNumbering (M : ComputableMetricSpace X) (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).dom = Set.univ := NumberedSubbasis.dom_ofTotal _

theorem isTotal_totalBallNumbering (M : ComputableMetricSpace X) (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).numbering.IsTotal :=
  NumberedSubbasis.isTotal_numbering_ofTotal _

theorem setAt_totalBallNumbering (M : ComputableMetricSpace X) (htot : M.IsEffectivelySeparable)
    (k : ℕ) (hk : k ∈ (M.totalBallNumbering htot).dom) :
    (M.totalBallNumbering htot).setAt k hk =
      M.ballNumbering.setAt (totalBallCode k) (M.totalBallCode_mem_dom htot k) :=
  NumberedSubbasis.setAt_ofTotal _ k hk

theorem setAt_totalBallNumbering_of_mem (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) {k : ℕ} (hk' : k ∈ M.ballNumbering.dom)
    (hk : k ∈ (M.totalBallNumbering htot).dom) :
    (M.totalBallNumbering htot).setAt k hk = M.ballNumbering.setAt k hk' := by
  rw [M.setAt_totalBallNumbering htot k hk]
  have heq : totalBallCode k = k := totalBallCode_eq_self (M.mem_dom_ballNumbering_iff.mp hk').2
  have : ∀ (m : ℕ) (hm : m ∈ M.ballNumbering.dom), m = k →
      M.ballNumbering.setAt m hm = M.ballNumbering.setAt k hk' := by
    intro m hm hmk; subst hmk; rfl
  exact this (totalBallCode k) (M.totalBallCode_mem_dom htot k) heq

theorem sets_totalBallNumbering_eq (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).sets = M.ballNumbering.sets := by
  ext U
  rw [NumberedSubbasis.mem_sets_iff_exists_dom, NumberedSubbasis.mem_sets_iff_exists_dom]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [M.setAt_totalBallNumbering htot k hk]
    exact ⟨totalBallCode k, M.totalBallCode_mem_dom htot k, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hkt : k ∈ (M.totalBallNumbering htot).dom := (M.dom_totalBallNumbering htot) ▸ trivial
    exact ⟨k, hkt, M.setAt_totalBallNumbering_of_mem htot hk hkt⟩

theorem isTopologicalBasis_totalBallNumbering (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    TopologicalSpace.IsTopologicalBasis (M.totalBallNumbering htot).sets := by
  rw [M.sets_totalBallNumbering_eq htot]
  exact M.isTopologicalBasis_ballNumbering

theorem generatedTopology_totalBallNumbering_eq (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).generatedTopology = (inferInstance : TopologicalSpace X) := by
  rw [NumberedSubbasis.generatedTopology_def, M.sets_totalBallNumbering_eq htot]
  exact M.isTopologicalBasis_ballNumbering.eq_generateFrom.symm

theorem isBasis_totalBallNumbering (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).IsBasis := by
  rw [NumberedSubbasis.isBasis_iff, M.generatedTopology_totalBallNumbering_eq htot]
  exact M.isTopologicalBasis_totalBallNumbering htot

theorem coversUniv_totalBallNumbering (M : ComputableMetricSpace X)
    (htot : M.IsEffectivelySeparable) :
    (M.totalBallNumbering htot).CoversUniv :=
  (M.isBasis_totalBallNumbering htot).coversUniv

/-! ## Metric strong inclusion relations -/

/-- Strict metric strong inclusion: `k₁ ≺ k₂` iff `k₁, k₂ ∈ dom(β)` and
`d(c₁, c₂) + r₁ < r₂`. -/
def strongLt (M : ComputableMetricSpace X) (k₁ k₂ : ℕ) : Prop :=
  ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
    dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) < (M.radius k₂ h₂ : ℝ)

theorem strongLt_def (M : ComputableMetricSpace X) (k₁ k₂ : ℕ) :
    M.strongLt k₁ k₂ =
      ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
        dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) < (M.radius k₂ h₂ : ℝ) := by
  rfl

@[grind =]
theorem strongLt_iff (M : ComputableMetricSpace X) {k₁ k₂ : ℕ} :
    M.strongLt k₁ k₂ ↔
      ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
        dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) < (M.radius k₂ h₂ : ℝ) :=
  Iff.rfl

theorem strongLt_iff_of_dom (M : ComputableMetricSpace X) {k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ M.ballNumbering.dom) (h₂ : k₂ ∈ M.ballNumbering.dom) :
    M.strongLt k₁ k₂ ↔
      dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) < (M.radius k₂ h₂ : ℝ) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- Non-strict metric strong inclusion: `k₁ ≼ k₂` iff `k₁, k₂ ∈ dom(β)` and
`d(c₁, c₂) + r₁ ≤ r₂`. -/
def strongLe (M : ComputableMetricSpace X) (k₁ k₂ : ℕ) : Prop :=
  ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
    dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) ≤ (M.radius k₂ h₂ : ℝ)

theorem strongLe_def (M : ComputableMetricSpace X) (k₁ k₂ : ℕ) :
    M.strongLe k₁ k₂ =
      ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
        dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) ≤ (M.radius k₂ h₂ : ℝ) := by
  rfl

@[grind =]
theorem strongLe_iff (M : ComputableMetricSpace X) {k₁ k₂ : ℕ} :
    M.strongLe k₁ k₂ ↔
      ∃ h₁ : k₁ ∈ M.ballNumbering.dom, ∃ h₂ : k₂ ∈ M.ballNumbering.dom,
        dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) ≤ (M.radius k₂ h₂ : ℝ) :=
  Iff.rfl

theorem strongLe_iff_of_dom (M : ComputableMetricSpace X) {k₁ k₂ : ℕ}
    (h₁ : k₁ ∈ M.ballNumbering.dom) (h₂ : k₂ ∈ M.ballNumbering.dom) :
    M.strongLe k₁ k₂ ↔
      dist (M.center k₁ h₁) (M.center k₂ h₂) + (M.radius k₁ h₁ : ℝ) ≤ (M.radius k₂ h₂ : ℝ) :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- Strict metric strong inclusion implies non-strict metric strong inclusion. -/
theorem strongLe_of_strongLt (M : ComputableMetricSpace X) {k₁ k₂ : ℕ} (h : M.strongLt k₁ k₂) :
    M.strongLe k₁ k₂ := by
  obtain ⟨h₁, h₂, hlt⟩ := h
  exact ⟨h₁, h₂, le_of_lt hlt⟩

/-- `M.strongLt` is a strong inclusion relation for `M.ballNumbering`. -/
theorem isStrongInclusion_strongLt (M : ComputableMetricSpace X) :
    M.ballNumbering.IsStrongInclusion M.strongLt := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun k₁ k₂ k₃ h₁ h₂ h₃ h₁₂ h₂₃ ↦ ?_, fun k₁ k₂ h₁ h₂ h₁₂ x hx ↦ ?_⟩
  · rw [M.strongLt_iff_of_dom h₁ h₂] at h₁₂
    rw [M.strongLt_iff_of_dom h₂ h₃] at h₂₃
    rw [M.strongLt_iff_of_dom h₁ h₃]
    linarith [dist_triangle (M.center k₁ h₁) (M.center k₂ h₂) (M.center k₃ h₃)]
  · rw [M.strongLt_iff_of_dom h₁ h₂] at h₁₂
    rw [M.setAt_ballNumbering, Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x (M.center k₁ h₁) (M.center k₂ h₂)]

/-- `M.strongLe` is a strong inclusion relation for `M.ballNumbering`. -/
theorem isStrongInclusion_strongLe (M : ComputableMetricSpace X) :
    M.ballNumbering.IsStrongInclusion M.strongLe := by
  rw [NumberedSubbasis.isStrongInclusion_iff]
  refine ⟨fun k₁ k₂ k₃ h₁ h₂ h₃ h₁₂ h₂₃ ↦ ?_, fun k₁ k₂ h₁ h₂ h₁₂ x hx ↦ ?_⟩
  · rw [M.strongLe_iff_of_dom h₁ h₂] at h₁₂
    rw [M.strongLe_iff_of_dom h₂ h₃] at h₂₃
    rw [M.strongLe_iff_of_dom h₁ h₃]
    linarith [dist_triangle (M.center k₁ h₁) (M.center k₂ h₂) (M.center k₃ h₃)]
  · rw [M.strongLe_iff_of_dom h₁ h₂] at h₁₂
    rw [M.setAt_ballNumbering, Metric.mem_ball] at hx ⊢
    linarith [dist_triangle x (M.center k₁ h₁) (M.center k₂ h₂)]

/-- `M.strongLe` is reflexive on `M.ballNumbering.dom`. -/
theorem isReflexiveOn_strongLe (M : ComputableMetricSpace X) :
    IsReflexiveOn M.ballNumbering.dom M.strongLe := by
  rw [isReflexiveOn_iff]
  intro k hk
  rw [M.strongLe_iff_of_dom hk hk, dist_self, zero_add]

/-- `M.strongLt` satisfies Spreen's strong basis property on `M.ballNumbering`. -/
theorem isStrongBasis_strongLt (M : ComputableMetricSpace X) :
    M.ballNumbering.IsStrongBasis M.strongLt := by
  rw [NumberedSubbasis.isStrongBasis_iff]
  intro k₁ k₂ h₁ h₂ x hx
  rw [Set.mem_inter_iff, M.setAt_ballNumbering, M.setAt_ballNumbering, Metric.mem_ball,
    Metric.mem_ball] at hx
  let δ := min ((M.radius k₁ h₁ : ℝ) - dist x (M.center k₁ h₁))
    ((M.radius k₂ h₂ : ℝ) - dist x (M.center k₂ h₂))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨q, hq_pos_real, hq_half⟩ := exists_rat_btwn (half_pos hδ)
  have hq_pos : 0 < q := Rat.cast_pos.mp hq_pos_real
  obtain ⟨y, hy_dense, hxy⟩ := Metric.mem_closure_iff.mp (M.dense x) (q : ℝ) hq_pos_real
  obtain ⟨n, hn, hny⟩ := M.numbering.exists_eval_eq ⟨y, hy_dense⟩
  have hpt : M.pt n hn = y := congrArg Subtype.val hny
  let k := Nat.pair n (encodeRat q)
  have hk : k ∈ M.ballNumbering.dom :=
    M.pair_mem_dom_ballNumbering_iff.mpr ⟨hn, by rwa [ofNat_encodeRat]⟩
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · rw [M.setAt_ballNumbering_pair hk, hpt, ofNat_encodeRat, Metric.mem_ball]
    exact hxy
  · rw [M.strongLt_iff_of_dom hk h₁, M.center_pair hk, hpt, M.radius_pair hk, ofNat_encodeRat]
    have hδ₁ : δ ≤ (M.radius k₁ h₁ : ℝ) - dist x (M.center k₁ h₁) := min_le_left _ _
    linarith [dist_triangle y x (M.center k₁ h₁), dist_comm y x]
  · rw [M.strongLt_iff_of_dom hk h₂, M.center_pair hk, hpt, M.radius_pair hk, ofNat_encodeRat]
    have hδ₂ : δ ≤ (M.radius k₂ h₂ : ℝ) - dist x (M.center k₂ h₂) := min_le_right _ _
    linarith [dist_triangle y x (M.center k₂ h₂), dist_comm y x]

/-- Every point of `X` has a strong neighborhood basis in `M.ballNumbering` under `M.strongLt`. -/
theorem hasStrongNhdsBases_strongLt (M : ComputableMetricSpace X) :
    M.ballNumbering.HasStrongNhdsBases M.strongLt :=
  M.ballNumbering.hasStrongNhdsBases_of_isStrongBasis M.isStrongBasis_strongLt

/-- Every point of `X` has a strong neighborhood basis in `M.ballNumbering` under `M.strongLe`. -/
theorem hasStrongNhdsBases_strongLe (M : ComputableMetricSpace X) :
    M.ballNumbering.HasStrongNhdsBases M.strongLe :=
  M.ballNumbering.hasStrongNhdsBases_of_isReflexiveOn M.isReflexiveOn_strongLe

/-- `rhoStrong` with `M.strongLt` and `M.strongLe` coincide pointwise on streams and are
computably equivalent via `PFun.id (ℕ → ℕ)` in both directions. -/
theorem rhoStrong_strongLt_computablyEquiv_rhoStrong_strongLe (M : ComputableMetricSpace X) :
    ComputablyEquiv
      (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLt)
      (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLe) := by
  rw [computablyEquiv_iff]
  refine ⟨computablyTranslates_of_subset fun f _ x hx ↦ ?_,
    computablyTranslates_of_subset fun f _ x hx ↦ ?_⟩
  · rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx ⊢
    refine ⟨hx.1, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    obtain ⟨b₂, hb₂, hlt⟩ := hx.2 b₁ hb₁ hxb₁
    exact ⟨b₂, hb₂, M.strongLe_of_strongLt hlt⟩
  · rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx ⊢
    refine ⟨hx.1, fun b₁ hb₁ hxb₁ ↦ ?_⟩
    obtain ⟨b₀, hb₀, hxb₀, h₀₁, _⟩ :=
      (NumberedSubbasis.isStrongBasis_iff _).mp M.isStrongBasis_strongLt hb₁ hb₁ ⟨hxb₁, hxb₁⟩
    obtain ⟨b₂, hb₂, h₂₀⟩ := hx.2 b₀ hb₀ hxb₀
    refine ⟨b₂, hb₂, ?_⟩
    obtain ⟨h₂, h₀, hle₂₀⟩ := h₂₀
    obtain ⟨_, h₁, hlt₀₁⟩ := h₀₁
    rw [M.strongLt_iff_of_dom h₂ h₁]
    linarith [dist_triangle (M.center b₂ h₂) (M.center b₀ h₀) (M.center b₁ h₁)]

end ComputableMetricSpace

private theorem find?_prefixWord_ne_zero {g : ℕ → ℕ} {a₀ n : ℕ}
    (ha₀ : g a₀ ≠ 0) (hmin : ∀ j < a₀, g j = 0) (hn : a₀ + 1 ≤ n) :
    (prefixWord g n).find? (fun x ↦ decide (x ≠ 0)) = some (g a₀) := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp [ha₀], prefixWord g a₀,
    List.ofFn fun i : Fin (n - (a₀ + 1)) ↦ g (a₀ + 1 + i.1), ?_, fun y hy ↦ ?_⟩
  · refine List.ext_getElem (by simp [length_prefixWord]; omega) fun idx h1 h2 ↦ ?_
    rw [getElem_prefixWord]
    simp only [List.getElem_append, length_prefixWord, List.getElem_cons, List.getElem_ofFn]
    split_ifs with hlt1 hlt2
    · rw [getElem_prefixWord]
    · have heq : idx = a₀ := by omega
      subst heq; rfl
    · have heq : a₀ + 1 + (idx - a₀ - 1) = idx := by omega
      rw [heq]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [length_prefixWord] at hi
    rw [getElem_prefixWord]
    simp [hmin i hi]

/-- For any covering numbered subbasis `S` and relation `r`, `S.rhoStrong r` and
`S.rhoSubStrong (S.inducedStrongInclusion r)` are computably equivalent. -/
theorem NumberedSubbasis.rhoStrong_computablyEquiv_rhoSubStrong {X : Type*}
    (S : NumberedSubbasis X) (r : ℕ → ℕ → Prop) (hcov : S.CoversUniv)
    (hstrong : S.HasStrongNhdsBases r) :
    ComputablyEquiv
      (S.rhoStrong r hcov hstrong)
      (S.rhoSubStrong (S.inducedStrongInclusion r) hstrong.inducedStrongInclusion) := by
  rw [computablyEquiv_iff]
  refine ⟨?_, ?_⟩
  · let out : List ℕ → ℕ → ℕ :=
      fun w n ↦ Finset.equivBitIndices.symm ((n.bitIndices.map fun i ↦ w.getD i 0).toFinset)
    have hout_comp : Computable₂ out :=
      (Primrec.equivBitIndices_symm_toFinset.comp
        (Primrec.list_map (Primrec.nat_bitIndices.comp Primrec.snd)
          ((Primrec.list_getD (0 : ℕ)).comp
            (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to_comp.to₂
    have hbit_lt : ∀ {n i : ℕ}, i ∈ n.bitIndices → i < n := fun {n i} hi ↦ by
      have htb : n.testBit i = true := Nat.mem_bitIndices.mp hi
      exact i.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit htb)
    have hF : IsType2Computable
        (fun f : ℕ → ℕ ↦ Part.some fun n ↦ out (prefixWord f n) n) :=
      IsType2Computable.of_req_out (req := fun _ n ↦ n) (out := out)
        Computable.snd hout_comp (fun _ _ _ _ _ ↦ rfl)
        (fun u v n huv hle ↦ by
          dsimp only [out]; congr 2
          refine List.map_congr_left fun i hi ↦ ?_
          have hil : i < u.length := lt_of_lt_of_le (hbit_lt hi) hle
          have hiv : i < v.length := lt_of_lt_of_le hil huv.length_le
          rw [list_getD_eq_getElem hiv 0, list_getD_eq_getElem hil 0, huv.getElem hil])
        (fun f n ↦ ⟨n, by simp, rfl⟩)
    refine computablyTranslates_iff_subset.mpr ⟨_, hF, fun f hf ↦ ?_⟩
    rw [MultiRepresentation.mem_dom_iff] at hf
    let g : ℕ → ℕ := fun n ↦ out (prefixWord f n) n
    refine ⟨g, Part.mem_some g, fun x hx ↦ ?_⟩
    rw [S.mem_rhoStrong_iff, S.isStrongNhdsBasis_iff] at hx
    rw [S.mem_rhoSubStrong_iff, S.inducedBasis.isStrongNhdsBasis_iff]
    have hg_bits : ∀ n : ℕ, Finset.equivBitIndices (g n) = (Finset.equivBitIndices n).image f := by
      intro n
      dsimp only [g, out]
      rw [Finset.equivBitIndices.apply_symm_apply]
      ext p
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.equivBitIndices_apply]
      refine ⟨fun ⟨i, hi, hip⟩ ↦ ⟨i, hi, ?_⟩, fun ⟨i, hi, hip⟩ ↦ ⟨i, hi, ?_⟩⟩
      · have hil : i < n := hbit_lt hi
        rwa [getD_prefixWord f hil 0] at hip
      · have hil : i < n := hbit_lt hi
        rwa [getD_prefixWord f hil 0]
    obtain ⟨hf_dom, hf_mem⟩ := hx.1
    have hg_dom : Set.range g ⊆ S.inducedBasis.dom := by
      rintro _ ⟨n, rfl⟩
      rw [S.mem_dom_inducedBasis_iff, hg_bits]
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hf_dom (Set.mem_range_self i)
    refine ⟨⟨hg_dom, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
      rintro ⟨p, hp⟩
      rw [hg_bits] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hf_mem (f i) (Set.mem_range_self i)
    · intro m₁ hm₁ hxm₁
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hxm₁
      have hchoose : ∀ k : {k // k ∈ Finset.equivBitIndices m₁},
          ∃ i : ℕ, r (f i) k.1 := fun k ↦ by
        obtain ⟨b, ⟨i, rfl⟩, hrb⟩ :=
          hx.2 k.1 (S.mem_dom_inducedBasis_iff.mp hm₁ k.1 k.2) (hxm₁ k)
        exact ⟨i, hrb⟩
      let s : Finset ℕ := (Finset.equivBitIndices m₁).attach.image fun k ↦ (hchoose k).choose
      let n := Finset.equivBitIndices.symm s
      refine ⟨g n, Set.mem_range_self n, S.inducedStrongInclusion_iff.mpr fun k hk ↦ ?_⟩
      rw [hg_bits, Finset.equivBitIndices.apply_symm_apply]
      refine ⟨f (hchoose ⟨k, hk⟩).choose, Finset.mem_image_of_mem f ?_,
        (hchoose ⟨k, hk⟩).choose_spec⟩
      exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
  · let step : List ℕ → ℕ → Option ℕ := fun w k ↦
      if k.unpair.1 < w.length then
        if k.unpair.2 ∈ Finset.equivBitIndices (w.getD k.unpair.1 0) then some k.unpair.2
        else (w.find? (fun x ↦ decide (x ≠ 0))).bind fun x₀ ↦ x₀.bitIndices[0]?
      else none
    have hcomp_step : Computable₂ step := by
      have hcond1 : PrimrecPred fun p : List ℕ × ℕ ↦ p.2.unpair.1 < p.1.length :=
        Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.list_length.comp Primrec.fst)
      have hcond2 : PrimrecPred fun p : List ℕ × ℕ ↦
          p.2.unpair.2 ∈ Finset.equivBitIndices (p.1.getD p.2.unpair.1 0) :=
        Primrec.mem_equivBitIndices.comp
          ((Primrec.list_getD (0 : ℕ)).comp Primrec.fst
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      have hfind : Primrec fun w : List ℕ ↦ w.find? (fun x ↦ decide (x ≠ 0)) :=
        Primrec.list_find? Primrec.id
          (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))).to₂
      have hfb : Primrec fun w : List ℕ ↦
          (w.find? (fun x ↦ decide (x ≠ 0))).bind fun x₀ ↦ x₀.bitIndices[0]? :=
        Primrec.option_bind hfind
          (Primrec.list_getElem?.comp (Primrec.nat_bitIndices.comp Primrec.snd) (Primrec.const 0))
      have hsome : Primrec fun p : List ℕ × ℕ ↦ some p.2.unpair.2 :=
        Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      exact (Primrec.ite hcond1 (Primrec.ite hcond2 hsome (hfb.comp Primrec.fst))
        (Primrec.const none)).to_comp.to₂
    have hcons_step : IsPrefixConsistent step := by
      rw [isPrefixConsistent_iff]
      intro u v huv k b hb
      dsimp only [step] at hb ⊢
      split_ifs at hb with hlen hmem
      · have hlen_v : k.unpair.1 < v.length := lt_of_lt_of_le hlen huv.length_le
        have hget : v.getD k.unpair.1 0 = u.getD k.unpair.1 0 := by
          rw [list_getD_eq_getElem hlen_v 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen_v h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hget ▸ hmem) h)]
        exact hb
      · have hlen_v : k.unpair.1 < v.length := lt_of_lt_of_le hlen huv.length_le
        have hget : v.getD k.unpair.1 0 = u.getD k.unpair.1 0 := by
          rw [list_getD_eq_getElem hlen_v 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen_v h),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hget ▸ h) hmem)]
        obtain ⟨t, rfl⟩ := huv
        rw [List.find?_append]
        cases hf : u.find? (fun x ↦ decide (x ≠ 0)) with
        | none => rw [hf] at hb; simp at hb
        | some x₀ => rw [hf] at hb; simpa using hb
    refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
      isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
        hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun g hg ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := (S.rhoSubStrong (S.inducedStrongInclusion r)
      hstrong.inducedStrongInclusion).mem_dom_iff.mp hg
    rw [S.mem_rhoSubStrong_iff, S.inducedBasis.isStrongNhdsBasis_iff] at hx₀
    have hex_nz : ∃ n₀ : ℕ, g n₀ ≠ 0 := by
      obtain ⟨b₁, hb₁, hxb₁⟩ := S.coversUniv_iff.mp hcov x₀
      let m₁ := Finset.equivBitIndices.symm {b₁}
      have hm₁ : m₁ ∈ S.inducedBasis.dom := by
        rw [S.mem_dom_inducedBasis_iff]
        intro k hk
        rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
        exact hk ▸ hb₁
      have hxm₁ : x₀ ∈ S.inducedBasis.setAt m₁ hm₁ := by
        rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
        rintro ⟨k, hk⟩
        have hkb : k = b₁ := by simpa [m₁] using hk
        subst hkb; exact hxb₁
      obtain ⟨_, ⟨n₀, rfl⟩, hr₀⟩ := hx₀.2 m₁ hm₁ hxm₁
      rw [S.inducedStrongInclusion_iff] at hr₀
      obtain ⟨p₀, hp₀, _⟩ := hr₀ b₁ (by simp [m₁])
      refine ⟨n₀, fun h0 ↦ ?_⟩
      rw [h0] at hp₀
      simp at hp₀
    classical
    let a₀ := Nat.find hex_nz
    have ha₀_ne : g a₀ ≠ 0 := Nat.find_spec hex_nz
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℕ, (g a₀).bitIndices[0]? = some p₀ := by
      cases hbits : (g a₀).bitIndices with
      | nil =>
        have hsum := Nat.sum_map_two_pow_bitIndices (g a₀)
        rw [hbits] at hsum
        exact absurd hsum.symm ha₀_ne
      | cons head _ => exact ⟨head, rfl⟩
    have hstep_ex : ∀ k : ℕ, ∃ m : ℕ, ∃ b : ℕ, step (prefixWord g m) k = some b := by
      intro k
      let m := max (k.unpair.1 + 1) (a₀ + 1)
      have hk_lt : k.unpair.1 < (prefixWord g m).length := by
        rw [length_prefixWord]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      by_cases hmem : k.unpair.2 ∈ Finset.equivBitIndices ((prefixWord g m).getD k.unpair.1 0)
      · refine ⟨m, k.unpair.2, ?_⟩
        dsimp only [step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      · have hfind_w := find?_prefixWord_ne_zero (n := m) ha₀_ne
          (fun j hj ↦ not_ne_iff.mp (Nat.find_min hex_nz hj)) (le_max_right _ _)
        refine ⟨m, p₀, ?_⟩
        dsimp only [step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), hfind_w]
        exact hp₀
    let f : ℕ → ℕ := fun k ↦ (hstep_ex k).choose_spec.choose
    have hf_step : ∀ k : ℕ, ∃ m : ℕ, step (prefixWord g m) k = some (f k) :=
      fun k ↦ ⟨(hstep_ex k).choose, (hstep_ex k).choose_spec.choose_spec⟩
    have hf_mem : f ∈ evalWordMachine (wordMachineOfStep step) g :=
      hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hf_step
    have hstep_in_bits : ∀ {m k b : ℕ}, step (prefixWord g m) k = some b →
        ∃ n : ℕ, b ∈ Finset.equivBitIndices (g n) := by
      intro m k b hb
      dsimp only [step] at hb
      split_ifs at hb with hlen hmem
      · rw [Option.some.injEq] at hb
        have hlen' : k.unpair.1 < m := by simpa using hlen
        rw [getD_prefixWord g hlen' 0] at hmem
        exact ⟨k.unpair.1, hb ▸ hmem⟩
      · obtain ⟨x₁, hx₁_find, hx₁_bit⟩ := Option.bind_eq_some_iff.mp hb
        have hx₁_mem := List.mem_of_find?_eq_some hx₁_find
        obtain ⟨⟨n, hn_lt⟩, rfl⟩ := List.mem_iff_get.mp hx₁_mem
        simp only [List.get_eq_getElem, getElem_prefixWord] at hx₁_bit
        refine ⟨n, ?_⟩
        rw [Finset.equivBitIndices_apply, List.mem_toFinset]
        exact List.mem_of_getElem? hx₁_bit
    refine ⟨f, hf_mem, fun x hx ↦ ?_⟩
    rw [S.mem_rhoSubStrong_iff, S.inducedBasis.isStrongNhdsBasis_iff] at hx
    rw [S.mem_rhoStrong_iff, S.isStrongNhdsBasis_iff]
    obtain ⟨hg_dom, hg_mem⟩ := hx.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := hf_step k
      obtain ⟨n, hn_bit⟩ := hstep_in_bits hm
      exact S.mem_dom_inducedBasis_iff.mp (hg_dom (Set.mem_range_self n)) _ hn_bit
    · rintro _ ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := hf_step k
      obtain ⟨n, hn_bit⟩ := hstep_in_bits hm
      have hxn := hg_mem (g n) (Set.mem_range_self n)
      rw [S.setAt_inducedBasis_eq, Set.mem_iInter] at hxn
      exact hxn ⟨f k, hn_bit⟩
    · intro b₁ hb₁ hxb₁
      let m₁ := Finset.equivBitIndices.symm {b₁}
      have hm₁ : m₁ ∈ S.inducedBasis.dom := by
        rw [S.mem_dom_inducedBasis_iff]
        intro k hk
        rw [Finset.equivBitIndices.apply_symm_apply, Finset.mem_singleton] at hk
        exact hk ▸ hb₁
      have hxm₁ : x ∈ S.inducedBasis.setAt m₁ hm₁ := by
        rw [S.setAt_inducedBasis_eq, Set.mem_iInter]
        rintro ⟨k, hk⟩
        have hkb : k = b₁ := by simpa [m₁] using hk
        subst hkb; exact hxb₁
      obtain ⟨_, ⟨n, rfl⟩, hrn⟩ := hx.2 m₁ hm₁ hxm₁
      rw [S.inducedStrongInclusion_iff] at hrn
      obtain ⟨p, hp_bit, hrp⟩ := hrn b₁ (by simp [m₁])
      let k := Nat.pair n p
      let m := n + 1
      have hstep_k : step (prefixWord g m) k = some p := by
        have hk_lt : k.unpair.1 < (prefixWord g m).length := by simp [k, m]
        have hget : (prefixWord g m).getD k.unpair.1 0 = g n := by
          simp only [k, Nat.unpair_pair]
          exact getD_prefixWord g (by simp [m]) 0
        dsimp only [step]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h), hget]
        simp only [k, Nat.unpair_pair, hp_bit, ↓reduceIte]
      obtain ⟨m', hm'⟩ := hf_step k
      have h1 := isPrefixConsistent_iff.mp hcons_step
        (prefixWord_isPrefix_iff.mpr (le_max_left m m')) hstep_k
      have h2 := isPrefixConsistent_iff.mp hcons_step
        (prefixWord_isPrefix_iff.mpr (le_max_right m m')) hm'
      have hfk : f k = p := Option.some.inj (h2.symm.trans h1)
      exact ⟨p, ⟨k, hfk⟩, hrp⟩

/-- For any computable metric space `M`, `rhoStrong` and `rhoSubStrong` associated to `M.strongLt`
are computably equivalent. -/
theorem ComputableMetricSpace.rhoStrong_strongLt_computablyEquiv_rhoSubStrong
    {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X) :
    ComputablyEquiv
      (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLt)
      (M.ballNumbering.rhoSubStrong (M.ballNumbering.inducedStrongInclusion M.strongLt)
        M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) :=
  M.ballNumbering.rhoStrong_computablyEquiv_rhoSubStrong M.strongLt
    M.coversUniv_ballNumbering M.hasStrongNhdsBases_strongLt

end Papers.arxiv_2311_15861
